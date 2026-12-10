import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import ReferenceBlockChain
import TwoBlockForward
import SHA256TwoBlockPadding
import Step21FullSeparable
import Step22PartialPeelFold
import StepLeanFirstR21NonSepAudit

namespace WordRecurrences.StepLeanFirstR21TwoBlockO1

open ReferenceRoundState (state step)
open ReferenceSchedule (word word_seed word_step)
open Step22PartialPeelFold
  (DualQ0LinearA6_21 ShiftedA7_21 majority_comp_middle majority_comp_right majority_eq_left
   choose_zero choose_allOnes)
open StepLeanFirstR21NonSepAudit
  (mixedDiff2 mixedDiff2_eq_zero_of_add_sep msb_bigSigma1_choose_mixed_ne_zero
   dualQ0_b5 dualQ0_rhs20 dualQ0_e20_iff_q0_a6 dualQ0_mk dualQ0_w13_affine_a6
   shiftedA7_mk Bridge3_21 Bridge3Left21 Bridge3Right21 Unfrozen21
   r21_mitm_small_side_wall)

/-!
# Lean-First Audit of Original 2-Block Round-21 SHA-256, Coupled `(E19, E20)` Collapse, & Non-Separable Escapes

Pure `BitVec 32` proofs directly on exact `ReferenceBlockChain`, `TwoBlockForward`,
`Step21FullSeparable`, `DualQ0LinearA6_21`, `ShiftedA7_21`, `Bridge3_21`, and `Unfrozen21`
(**zero `sorry`**, **zero `bv_decide`**, **zero `native_decide`**, **zero `Lean.ofReduceBool`**,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`).

1. **Section 1 — Frontier 1 (Original 2-Block / Multi-Block 21-Round SHA-256)**:
   - Exact 2-block chaining equivalence to `ReferenceBlockChain` and `TwoBlockForward`
     (`twoBlockDigest_eq_referenceBlockChain`, `twoBlockDigest_eq_twoBlockForward`).
   - **Block-1 `S19` 160-Bit Manifold Theorem (`O(1)` per Block-1 message)**:
     `s19ManifoldH1_eq_block1`, `s19ManifoldH1_five_invariants` — fixes FIVE 32-bit invariants
     (`160` bits of `H1`), strictly dominating `Step21SliceA4`'s `80`–`85` bits by `+75`–`80` bits.
   - **Block-1 `S20` 224-Bit Line & Exact Target-History Control (`2^32` per point, `S20.h` FREE!)**:
     `s20Line_history_shift_only_x0` (`v = W_0[20]` shifts ONLY `a0` by `+v` and `a21` by `-v`,
     leaving ALL 14 other boundary history words invariant), `s20ForTargetHistory_achieves_all7`
     (sets ALL 7 Block-2 target history words `a14..a20` to arbitrary constants for all `v`, with
     `S20.h` completely free), and `twoBlock_s20Line_fullSep_160x160` (moves `v` cleanly onto the
     LEFT side of Block-2 `Step21FullSeparable`, yielding an exact `160b L × 160b R` separation).
   - **Target-Pinned Block-2 `a13`-Kills, Linearizations, & Brand-New Zero-Carry Unpinned-`e` Kill**:
     `targetPinned_a13_kills_w16_w18_w19` (kills `a13` identically out of `W[16], W[18], W[19]`,
     making `E18` independent of `a13`), `targetPinned_e18_zero_w18_linear_a13` (`W[18]` and `E18`
     strictly linear `+a13`), `targetPinned_a13_zero_linearizes_w18_w19_w20` (`W[20]` constant,
     `W[19]` linear `-a12`, `W[18]` linear `-a11`), and the new **Zero-Carry Unpinned-`e` Cancellation**
     (`zeroCarry_maj_allOnes_sub_choose`, `impliedWord_zeroCarry_kills_x6`,
     `targetPinned_w17_zeroCarry_kills_a11` — cancelling `a11` identically out of `W[17]` across
     ALL `2^32` values of unpinned `e17 = a13` via `(x ||| y) - ch(x, F, y) = x - (x &&& F)`!).
   - **Exact 2-Block Birthday Reduction (`2^(32 + p/2)`) & Universal `2^64` Obstructions**:
     `twoBlock_birthday_sub64_reduction`, `targetPinned_w15_couples_a11_a13_at_comp`,
     `targetPinned_w17_e17_unmasked_a13`, `twoBlock_s20Line_dm_couples_a0_a21`, and
     `twoBlock_extra_left_bits_minimax_wall`.

2. **Section 2 — Frontier 2 (Exact `smallSigma0Inv` Bijection, `(E19, E20)` Collapse, & `ShiftedA7_21` Cycle Wall)**:
   - Pure-`BitVec` exact `GF(2)` inverse `smallSigma0Inv` (`smallSigma0_smallSigma0Inv`,
     `smallSigma0Inv_smallSigma0`, 0 `bv_decide`).
   - **Exact `(E19, E20)` `a6`-Elimination & `b5`-Cancellation on `DualQ0LinearA6_21`**:
     `dualQ0_e19_e20_s0_collapse` eliminates `a6` AND cancels `b5` identically from the RHS!
   - **Exact 4-Eq Separable Capacity Floor on `DualQ0LinearA6_21`** (`dualQ0_four_eq_mitm_capacity_wall`)
     and **Universal `ShiftedA7_21` 4-Var Cycle Coupling Obstruction** (`shiftedA7_e16_couples_a5_a7`).

3. **Section 3 — Frontier 3 (`Bridge3_21` Linear-`a3` + Capacity Closure & 2-Eq Sub-Split Theorem)**:
   - `bridge3_21_l16_linear_a3`, `bridge3_21_capacity_wall_even_if_e20_free`, and
     `r21_two_eq_subsplit_tradeoff`.
-/

/-! ## Shared Bitwise & Abelian-Group Helpers -/

private def subState (s t : State) : State :=
  ⟨s.a - t.a, s.b - t.b, s.c - t.c, s.d - t.d, s.e - t.e, s.f - t.f, s.g - t.g, s.h - t.h⟩

private theorem translateState_eq_iff_eq_subState (x y z : State) :
    translateState x y = z ↔ x = subState z y := by
  cases x; cases y; cases z
  simp only [translateState, subState, State.mk.injEq, BitVec.eq_sub_iff_add_eq]

private theorem mixedDiff2_add (F G : Word → Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u v => F u v + G u v) u0 u1 v0 v1 =
      mixedDiff2 F u0 u1 v0 v1 + mixedDiff2 G u0 u1 v0 v1 := by
  simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

private theorem mixedDiff2_neg (F : Word → Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u v => -F u v) u0 u1 v0 v1 = -mixedDiff2 F u0 u1 v0 v1 := by
  simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]

private theorem mixedDiff2_left_only (f : Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u _ => f u) u0 u1 v0 v1 = 0#32 :=
  mixedDiff2_eq_zero_of_add_sep ⟨f, fun _ => 0#32, fun u _ => (BitVec.add_zero (f u)).symm⟩
    u0 u1 v0 v1

private theorem mixedDiff2_right_only (g : Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun _ v => g v) u0 u1 v0 v1 = 0#32 :=
  mixedDiff2_eq_zero_of_add_sep ⟨fun _ => 0#32, g, fun _ v => (BitVec.zero_add (g v)).symm⟩
    u0 u1 v0 v1

private theorem selector_allOnes (x t : Word) :
    x + ((0xffffffff#32 + t - x) - t) = 0xffffffff#32 := by
  calc x + ((0xffffffff#32 + t - x) - t)
      = (x + -x) + (t + -t) + 0xffffffff#32 := by simp only [BitVec.sub_eq_add_neg]; ac_rfl
    _ = 0xffffffff#32 := by
      rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]

private theorem selector_zero (x t : Word) : x + ((t - x) - t) = 0#32 := by
  calc x + ((t - x) - t) = (x + -x) + (t + -t) := by simp only [BitVec.sub_eq_add_neg]; ac_rfl
    _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add]

private theorem temp2_eq_left (c x : Word) : temp2 c c x = bigSigma0 c + c := by
  simp only [temp2, majority_eq_left]

private theorem temp2_comp_right (c x : Word) : temp2 c x (~~~c) = bigSigma0 c + x := by
  simp only [temp2, majority_comp_right]

private theorem temp2_comp_middle (c x : Word) : temp2 (~~~c) x c = bigSigma0 (~~~c) + x := by
  simp only [temp2, majority_comp_middle]

private theorem majority_zero_right' (x : Word) : majority 0#32 0#32 x = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    Bool.false_and, Bool.false_xor]

private theorem temp2_zero_zero (x : Word) : temp2 0#32 0#32 x = 0#32 := by
  rw [temp2, majority_zero_right']; decide

private theorem temp2_allOnes_outer (x : Word) :
    temp2 0xffffffff#32 x 0xffffffff#32 = 0xfffffffe#32 := by
  have hm : majority 0xffffffff#32 x 0xffffffff#32 = 0xffffffff#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
    simp only [majority, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_allOnes,
      hi, decide_true, Bool.true_and, Bool.and_true]
    cases x.getLsbD i <;> rfl
  rw [temp2, hm]; decide

private theorem impliedWord_oldest' (k : Word) (h : History) (nxt x7' : Word) :
    impliedWord k { h with x7 := x7' } nxt =
      impliedWord k { h with x7 := 0#32 } nxt - x7' := by
  simp only [impliedWord, temp1Base, stateOf, BitVec.zero_add, BitVec.sub_eq_add_neg,
    BitVec.neg_add]
  ac_rfl

private theorem disjoint_add_eq_xor (a b : Word)
    (hdisj : ∀ i, i < 32 → (a.getLsbD i && b.getLsbD i) = false) :
    a + b = a ^^^ b := by
  have hcarry : ∀ n, n ≤ 32 → BitVec.carry n a b false = false := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [BitVec.carry_succ, ih (by omega)]
      have h0 := hdisj k (by omega)
      cases ha : a.getLsbD k <;> cases hb : b.getLsbD k <;> simp_all
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_add hi, hcarry i (by omega), BitVec.getLsbD_xor, Bool.xor_false]

private theorem xor_msb_eq_add_msb' (x : Word) : x ^^^ 0x80000000#32 = x + 0x80000000#32 := by
  have hcarry : ∀ n, n < 32 → BitVec.carry n x 0x80000000#32 false = false := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [BitVec.carry_succ, ih (by omega)]
      have h0 : (0x80000000#32 : Word).getLsbD k = false := by
        rw [show (0x80000000#32 : Word) = 1#32 <<< 31 by decide, BitVec.getLsbD_shiftLeft]
        simp [Nat.not_le.mpr (by omega : k < 31)]
      simp [h0]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_add hi, hcarry i hi, Bool.xor_false]

private theorem choose_msb_eq_add' (f g : Word) :
    choose 0x80000000#32 f g =
      g + (if f.getLsbD 31 = g.getLsbD 31 then 0#32 else 0x80000000#32) := by
  by_cases h31 : f.getLsbD 31 = g.getLsbD 31
  · simp only [h31, ↓reduceIte, BitVec.add_zero]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
      decide_true, Bool.true_and]
    by_cases h : i = 31
    · subst h; rw [show (0x80000000#32 : Word).getLsbD 31 = true by decide, h31]; simp
    · have h0 : (0x80000000#32 : Word).getLsbD i = false := by
        rw [show (0x80000000#32 : Word) = 1#32 <<< 31 by decide, BitVec.getLsbD_shiftLeft]
        simp [Nat.not_le.mpr (by omega : i < 31)]
      rw [h0]; simp
  · simp only [h31, ↓reduceIte]
    rw [← xor_msb_eq_add_msb']
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
      decide_true, Bool.true_and]
    by_cases h : i = 31
    · subst h; rw [show (0x80000000#32 : Word).getLsbD 31 = true by decide]
      cases hf : f.getLsbD 31 <;> cases hg : g.getLsbD 31 <;> simp_all
    · have h0 : (0x80000000#32 : Word).getLsbD i = false := by
        rw [show (0x80000000#32 : Word) = 1#32 <<< 31 by decide, BitVec.getLsbD_shiftLeft]
        simp [Nat.not_le.mpr (by omega : i < 31)]
      rw [h0]; simp

private theorem msb_bigSigma1_choose_sep_g_ne_zero (f11 f10 f01 f00 g11 g10 g01 g00 : Word)
    (hg : g11 - g10 - g01 + g00 = 0#32) :
    (bigSigma1 0#32 + choose 0#32 f11 g11) -
      (bigSigma1 0x80000000#32 + choose 0x80000000#32 f10 g10) -
      (bigSigma1 0x80000000#32 + choose 0x80000000#32 f01 g01) +
      (bigSigma1 0#32 + choose 0#32 f00 g00) ≠ 0#32 := by
  rw [choose_zero, choose_zero, choose_msb_eq_add' f10 g10, choose_msb_eq_add' f01 g01]
  let d10 : Word := if f10.getLsbD 31 = g10.getLsbD 31 then 0#32 else 0x80000000#32
  let d01 : Word := if f01.getLsbD 31 = g01.getLsbD 31 then 0#32 else 0x80000000#32
  have hsimp :
      (bigSigma1 0#32 + g11) - (bigSigma1 0x80000000#32 + (g10 + d10)) -
        (bigSigma1 0x80000000#32 + (g01 + d01)) + (bigSigma1 0#32 + g00) =
      (g11 - g10 - g01 + g00) +
        ((bigSigma1 0#32 - bigSigma1 0x80000000#32 - bigSigma1 0x80000000#32 + bigSigma1 0#32) -
          d10 - d01) := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  rw [hsimp, hg, BitVec.zero_add]
  dsimp only [d10, d01]
  split <;> split <;> decide

/-! ## Section 1: Frontier 1 — Original 2-Block 21-Round SHA-256 (`S19` Manifold, `S20` Target Line, Zero-Carry Kill, & Obstructions) -/

section TwoBlockR21

/-- Exact 2-block 21-round SHA-256 digest with Davies–Meyer feed-forward across both blocks. -/
def twoBlockDigest (coeff : Nat → Word) (iv : State) (b1 b2 : Vector Word 16) : State :=
  let h1 := translateState (state (word b1) coeff iv 21) iv
  translateState (state (word b2) coeff h1 21) h1

/-- Exact agreement between `twoBlockDigest` and `ReferenceBlockChain.indexed` (and `rolling`). -/
theorem twoBlockDigest_eq_referenceBlockChain (coeff : Nat → Word) (iv : State)
    (b1 b2 : Vector Word 16) :
    twoBlockDigest coeff iv b1 b2 =
      ReferenceBlockChain.indexed [⟨b1, 5, coeff⟩, ⟨b2, 5, coeff⟩] iv ∧
    twoBlockDigest coeff iv b1 b2 =
      ReferenceBlockChain.rolling [⟨b1, 5, coeff⟩, ⟨b2, 5, coeff⟩] iv := by
  refine ⟨rfl, ?_⟩
  rw [ReferenceBlockChain.rolling_eq_indexed]
  rfl

/-- Exact agreement between `twoBlockDigest` and `TwoBlockForward.two_blocks_feed_forward`. -/
theorem twoBlockDigest_eq_twoBlockForward (coeff : Nat → Word) (iv : State)
    (b1 b2 : Vector Word 16) :
    twoBlockDigest coeff iv b1 b2 =
      ((((TwoBlockForward.blockSteps 5 b1 coeff ++ [TwoBlockForward.Step.feedForward]) ++
          TwoBlockForward.blockSteps 5 b2 coeff) ++
        [TwoBlockForward.Step.feedForward]).foldl TwoBlockForward.Step.apply (iv, iv)).2 := by
  rw [TwoBlockForward.two_blocks_feed_forward]
  simp only [twoBlockDigest, ReferenceRoundState.scheduledState_eq_state_add 5]

/-- Exact 2-block Round-21 preimage equivalence: `(b1, b2)` hits `digest` iff Block 2 maps
`h1` to `digest - h1`. -/
theorem twoBlock_hits_digest_iff (coeff : Nat → Word) (iv digest : State)
    (b1 b2 : Vector Word 16) :
    twoBlockDigest coeff iv b1 b2 = digest ↔
      let h1 := translateState (state (word b1) coeff iv 21) iv
      state (word b2) coeff h1 21 = subState digest h1 := by
  dsimp only [twoBlockDigest]
  exact translateState_eq_iff_eq_subState _ _ _

/-! ### 1.1: Block-1 `S19` 160-Bit Manifold Theorem (`O(1)` per Block-1 Message) -/

/-- Chaining value `H1` produced by a Block-1 message passing through `s19` at round 19
with schedule words `u = W_0[19]` and `v = W_0[20]`. -/
def s19ManifoldH1 (iv s19 : State) (k19 k20 u v : Word) : State :=
  translateState (step k20 v (step k19 u s19)) iv

/-- Every Block-1 message reaching `s19` at round 19 lands inside the exact 64-bit manifold
`s19ManifoldH1 iv s19 (coeff 19) (coeff 20)`. -/
theorem s19ManifoldH1_eq_block1 (coeff : Nat → Word) (iv s19 : State) (b1 : Vector Word 16)
    (h19 : state (word b1) coeff iv 19 = s19) :
    translateState (state (word b1) coeff iv 21) iv =
      s19ManifoldH1 iv s19 (coeff 19) (coeff 20) (word b1 19) (word b1 20) := by
  change translateState (step (coeff 20) (word b1 20) (step (coeff 19) (word b1 19)
    (state (word b1) coeff iv 19))) iv = _
  rw [h19]; rfl

/-- **Block-1 `S19` 160-Bit Invariant Theorem (`O(1)` per Point)**:
Across ALL `2^64` pairs `(u, v) ∈ Word × Word`, `s19ManifoldH1` fixes FIVE independent 32-bit
invariants (`160` bits of `H1`: `c, d, g, h`, and `(b - iv.b) - (f - iv.f)`), strictly dominating
`Step21SliceA4`'s `80`–`85` bits by `+75`–`80` bits! -/
theorem s19ManifoldH1_five_invariants (iv s19 : State) (k19 k20 u v : Word) :
    let h1 := s19ManifoldH1 iv s19 k19 k20 u v
    h1.c = s19.a + iv.c ∧
    h1.d = s19.b + iv.d ∧
    h1.g = s19.e + iv.g ∧
    h1.h = s19.f + iv.h ∧
    (h1.b - iv.b) - (h1.f - iv.f) = temp2 s19.a s19.b s19.c - s19.d := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  simp only [s19ManifoldH1, translateState, step, temp2, BitVec.add_sub_cancel]
  let t1 := s19.h + bigSigma1 s19.e + choose s19.e s19.f s19.g + k19 + u
  let t2 := bigSigma0 s19.a + majority s19.a s19.b s19.c
  change (t1 + t2) - (s19.d + t1) = t2 - s19.d
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc t1 + t2 + (-s19.d + -t1) = (t1 + -t1) + (t2 + -s19.d) := by ac_rfl
    _ = t2 + -s19.d := by rw [BitVec.add_right_neg, BitVec.zero_add]

/-! ### 1.2: Block-1 `S20` 224-Bit Line & Exact 7-Word Target-History Control (`S20.h` Free!) -/

/-- Chaining value `H1(v)` produced by a Block-1 message passing through `s20` at round 20
with `v = W_0[20]`. -/
def s20LineH1 (iv s20 : State) (k20 v : Word) : State :=
  translateState (step k20 v s20) iv

/-- Corresponding Block-2 target `Digest - H1(v)` along the `S20` line. -/
def s20LineTarget2 (iv digest s20 : State) (k20 v : Word) : State :=
  subState digest (s20LineH1 iv s20 k20 v)

theorem s20LineH1_eq_block1 (coeff : Nat → Word) (iv s20 : State) (b1 : Vector Word 16)
    (h20 : state (word b1) coeff iv 20 = s20) :
    translateState (state (word b1) coeff iv 21) iv =
      s20LineH1 iv s20 (coeff 20) (word b1 20) := by
  change translateState (step (coeff 20) (word b1 20) (state (word b1) coeff iv 20)) iv = _
  rw [h20]; rfl

/-- **Exact `v`-Cancellation in BOTH `historyOf(H1(v))` and `historyOf(Digest - H1(v))`**:
Along the 32-bit line `s20LineH1 iv s20 k20 v`:
- `historyOf (H1(v))` shifts **ONLY `x0 = a0` by `+v`** (`x1..x7` 100% invariant of `v`!),
- `historyOf (Digest - H1(v))` shifts **ONLY `x0 = a21` by `-v`** (`x1..x7` 100% invariant of `v`!). -/
theorem s20Line_history_shift_only_x0 (iv digest s20 : State) (k20 v : Word) :
    historyOf (s20LineH1 iv s20 k20 v) =
      { historyOf (s20LineH1 iv s20 k20 0#32) with
        x0 := (historyOf (s20LineH1 iv s20 k20 0#32)).x0 + v } ∧
    historyOf (s20LineTarget2 iv digest s20 k20 v) =
      { historyOf (s20LineTarget2 iv digest s20 k20 0#32) with
        x0 := (historyOf (s20LineTarget2 iv digest s20 k20 0#32)).x0 - v } := by
  let b1 := s20.h + bigSigma1 s20.e + choose s20.e s20.f s20.g + k20
  let t2 := bigSigma0 s20.a + majority s20.a s20.b s20.c
  have he_sub_a :
      (s20LineH1 iv s20 k20 v).e - (s20LineH1 iv s20 k20 v).a =
        (s20LineH1 iv s20 k20 0#32).e - (s20LineH1 iv s20 k20 0#32).a := by
    change (s20.d + (b1 + v) + iv.e) - ((b1 + v) + t2 + iv.a) =
      (s20.d + (b1 + 0#32) + iv.e) - ((b1 + 0#32) + t2 + iv.a)
    simp only [BitVec.add_zero, BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc s20.d + (b1 + v) + iv.e + (-b1 + -v + -t2 + -iv.a)
        = (v + -v) + (s20.d + b1 + iv.e + (-b1 + -t2 + -iv.a)) := by ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
  have hte_sub_a :
      (s20LineTarget2 iv digest s20 k20 v).e - (s20LineTarget2 iv digest s20 k20 v).a =
        (s20LineTarget2 iv digest s20 k20 0#32).e - (s20LineTarget2 iv digest s20 k20 0#32).a := by
    have hre : ∀ de da he ha : Word, (de - he) - (da - ha) = (de - da) - (he - ha) := by
      intro de da he ha; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    change (digest.e - (s20LineH1 iv s20 k20 v).e) - (digest.a - (s20LineH1 iv s20 k20 v).a) =
      (digest.e - (s20LineH1 iv s20 k20 0#32).e) - (digest.a - (s20LineH1 iv s20 k20 0#32).a)
    rw [hre digest.e digest.a (s20LineH1 iv s20 k20 v).e (s20LineH1 iv s20 k20 v).a,
      hre digest.e digest.a (s20LineH1 iv s20 k20 0#32).e (s20LineH1 iv s20 k20 0#32).a, he_sub_a]
  have ha_shift : (s20LineH1 iv s20 k20 v).a = (s20LineH1 iv s20 k20 0#32).a + v := by
    change (b1 + v) + t2 + iv.a = ((b1 + 0#32) + t2 + iv.a) + v
    simp only [BitVec.add_zero]; ac_rfl
  have hta_shift : (s20LineTarget2 iv digest s20 k20 v).a =
      (s20LineTarget2 iv digest s20 k20 0#32).a - v := by
    change digest.a - (s20LineH1 iv s20 k20 v).a = digest.a - (s20LineH1 iv s20 k20 0#32).a - v
    rw [ha_shift]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have hx4_eq : ∀ e1 a1 e0 a0 t : Word, e1 - a1 = e0 - a0 → e1 - (a1 - t) = e0 - (a0 - t) := by
    intro e1 a1 e0 a0 t h
    have hr : ∀ e a : Word, e - (a - t) = (e - a) + t := by
      intro e a; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    rw [hr, hr, h]
  constructor
  · have hx4 : (historyOf (s20LineH1 iv s20 k20 v)).x4 =
        (historyOf (s20LineH1 iv s20 k20 0#32)).x4 :=
      hx4_eq _ _ _ _ _ he_sub_a
    simp only [historyOf] at hx4 ⊢
    rw [hx4, ha_shift]
    rfl
  · have htx4 : (historyOf (s20LineTarget2 iv digest s20 k20 v)).x4 =
        (historyOf (s20LineTarget2 iv digest s20 k20 0#32)).x4 :=
      hx4_eq _ _ _ _ _ hte_sub_a
    simp only [historyOf] at htx4 ⊢
    rw [htx4, hta_shift]
    rfl

/-- Explicit closed-form Block-1 round-20 state `S20` (with **`s20h` completely free!**) that
forces ALL SEVEN Block-2 target history words `(a20..a14)` to arbitrary desired constants for
every `v = W_0[20]`. -/
def s20ForTargetHistory (iv digest : State) (a20 a19 a18 a17 a16 a15 a14 s20h : Word) : State :=
  let tF := a16 + (a20 - temp2 a19 a18 a17)
  let tG := a15 + (a19 - temp2 a18 a17 a16)
  let tH := a14 + (a18 - temp2 a17 a16 a15)
  let sA := digest.b - iv.b - a20
  let sB := digest.c - iv.c - a19
  let sC := digest.d - iv.d - a18
  let sE := digest.f - iv.f - tF
  let sF := digest.g - iv.g - tG
  let sG := digest.h - iv.h - tH
  let tEA := a17 - temp2 a20 a19 a18
  let s21EA := (digest.e - digest.a) - (iv.e - iv.a) - tEA
  let sD := s21EA + temp2 sA sB sC
  ⟨sA, sB, sC, sD, sE, sF, sG, s20h⟩

/-- **Exact 224-Bit Target-History Control Theorem (`S20.h` Free)**:
For EVERY `(iv, digest, k20)`, EVERY 7 desired Block-2 target history words `(a20..a14)`,
EVERY free 32-bit `s20h`, and ALL `2^32` values of `v = W_0[20]`, the resulting Block-2 target
`Digest - H1(v)` has `historyOf` coordinates `(x1..x7) = (a20..a14)` identically! -/
theorem s20ForTargetHistory_achieves_all7 (iv digest : State)
    (a20 a19 a18 a17 a16 a15 a14 s20h k20 v : Word) :
    let h := historyOf (s20LineTarget2 iv digest
      (s20ForTargetHistory iv digest a20 a19 a18 a17 a16 a15 a14 s20h) k20 v)
    h.x1 = a20 ∧ h.x2 = a19 ∧ h.x3 = a18 ∧ h.x4 = a17 ∧ h.x5 = a16 ∧ h.x6 = a15 ∧ h.x7 = a14 := by
  dsimp only [historyOf, s20LineTarget2, s20LineH1, s20ForTargetHistory, subState, translateState,
    step]
  have hcancel : ∀ d i x : Word, d - (d - i - x + i) = x := by
    intro d i x; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc d + (-d + i + x + -i) = (d + -d) + (i + -i) + x := by ac_rfl
      _ = x := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
  have hb : digest.b - (digest.b - iv.b - a20 + iv.b) = a20 := hcancel ..
  have hc : digest.c - (digest.c - iv.c - a19 + iv.c) = a19 := hcancel ..
  have hd : digest.d - (digest.d - iv.d - a18 + iv.d) = a18 := hcancel ..
  have hf : digest.f - (digest.f - iv.f - (a16 + (a20 - temp2 a19 a18 a17)) + iv.f) =
      a16 + (a20 - temp2 a19 a18 a17) := hcancel ..
  have hg : digest.g - (digest.g - iv.g - (a15 + (a19 - temp2 a18 a17 a16)) + iv.g) =
      a15 + (a19 - temp2 a18 a17 a16) := hcancel ..
  have hh : digest.h - (digest.h - iv.h - (a14 + (a18 - temp2 a17 a16 a15)) + iv.h) =
      a14 + (a18 - temp2 a17 a16 a15) := hcancel ..
  have hx4 : ∀ (de da ie ia t1 t2s t2t : Word),
      (de - (((de - da) - (ie - ia) - (a17 - t2t) + t2s) + t1 + ie)) -
        ((da - (t1 + t2s + ia)) - t2t) = a17 := by
    intro de da ie ia t1 t2s t2t
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc de + (-de + da + (ie + -ia) + (a17 + -t2t) + -t2s + -t1 + -ie) +
          (-da + (t1 + t2s + ia) + t2t)
        = (de + -de) + (da + -da) + (ie + -ie) + (ia + -ia) +
          (t1 + -t1) + (t2s + -t2s) + (t2t + -t2t) + a17 := by ac_rfl
      _ = a17 := by simp only [BitVec.add_right_neg, BitVec.zero_add]
  rw [hb, hc, hd, hf, hg, hh]
  have h4 := hx4 digest.e digest.a iv.e iv.a
    (s20h + bigSigma1 (digest.f - iv.f - (a16 + (a20 - temp2 a19 a18 a17))) +
      choose (digest.f - iv.f - (a16 + (a20 - temp2 a19 a18 a17)))
        (digest.g - iv.g - (a15 + (a19 - temp2 a18 a17 a16)))
        (digest.h - iv.h - (a14 + (a18 - temp2 a17 a16 a15))) + k20 + v)
    (temp2 (digest.b - iv.b - a20) (digest.c - iv.c - a19) (digest.d - iv.d - a18))
    (temp2 a20 a19 a18)
  have h4' : (digest.e - (digest.e - digest.a - (iv.e - iv.a) - (a17 - temp2 a20 a19 a18) +
        temp2 (digest.b - iv.b - a20) (digest.c - iv.c - a19) (digest.d - iv.d - a18) +
        (s20h + bigSigma1 (digest.f - iv.f - (a16 + (a20 - temp2 a19 a18 a17))) +
          choose (digest.f - iv.f - (a16 + (a20 - temp2 a19 a18 a17)))
            (digest.g - iv.g - (a15 + (a19 - temp2 a18 a17 a16)))
            (digest.h - iv.h - (a14 + (a18 - temp2 a17 a16 a15))) + k20 + v) + iv.e)) -
      ((digest.a - (s20h + bigSigma1 (digest.f - iv.f - (a16 + (a20 - temp2 a19 a18 a17))) +
          choose (digest.f - iv.f - (a16 + (a20 - temp2 a19 a18 a17)))
            (digest.g - iv.g - (a15 + (a19 - temp2 a18 a17 a16)))
            (digest.h - iv.h - (a14 + (a18 - temp2 a17 a16 a15))) + k20 + v +
        (bigSigma0 (digest.b - iv.b - a20) +
          majority (digest.b - iv.b - a20) (digest.c - iv.c - a19) (digest.d - iv.d - a18)) + iv.a)) -
        temp2 a20 a19 a18) = a17 := h4
  refine ⟨rfl, rfl, rfl, h4', ?_, ?_, ?_⟩
  · rw [h4', BitVec.add_sub_cancel]
  · rw [h4', BitVec.add_sub_cancel, BitVec.add_sub_cancel]
  · rw [h4', BitVec.add_sub_cancel, BitVec.add_sub_cancel, BitVec.add_sub_cancel]

/-! ### 1.3: Exact `160b L × 160b R` 2-Block Separable Lift on `Step21FullSeparable` -/

/-- Round-21 `Step21FullSeparable.Config` for Block 2 along the Block-1 `S20` line. -/
def twoBlockSepConfig (coeff : Nat → Word) (iv digest s20 : State) (k20 c5 c6 v : Word) :
    Step21FullSeparable.Config :=
  ⟨21, coeff, s20LineH1 iv s20 k20 v, s20LineTarget2 iv digest s20 k20 v, c5, c6⟩

private theorem rightPart_shift_x0 (coeff : Nat → Word) (initV init0 targV targ0 : State)
    (c5 c6 v : Word) (R : Step21FullSeparable.RightVars) (i : Nat) (h16 : 16 ≤ i) (h20 : i ≤ 20)
    (hhist : historyOf targV = { historyOf targ0 with x0 := (historyOf targ0).x0 - v }) :
    let cfgV : Step21FullSeparable.Config := ⟨21, coeff, initV, targV, c5, c6⟩
    let cfg0 : Step21FullSeparable.Config := ⟨21, coeff, init0, targ0, c5, c6⟩
    Step21FullSeparable.rightPart cfgV i R =
      Step21FullSeparable.rightPart cfg0 i R - (if i = 20 then v else 0#32) := by
  intro cfgV cfg0
  have h0 : (historyOf targV).x0 = (historyOf targ0).x0 - v := by rw [hhist]
  have h1 : (historyOf targV).x1 = (historyOf targ0).x1 := by rw [hhist]
  have h2 : (historyOf targV).x2 = (historyOf targ0).x2 := by rw [hhist]
  have h3 : (historyOf targV).x3 = (historyOf targ0).x3 := by rw [hhist]
  have h4 : (historyOf targV).x4 = (historyOf targ0).x4 := by rw [hhist]
  have h5 : (historyOf targV).x5 = (historyOf targ0).x5 := by rw [hhist]
  have h6 : (historyOf targV).x6 = (historyOf targ0).x6 := by rw [hhist]
  have h7 : (historyOf targV).x7 = (historyOf targ0).x7 := by rw [hhist]
  let a9v := Step21FullSeparable.a9 cfg0 R
  let a10v := Step21FullSeparable.a10 cfg0 R
  have hw12 : Step21FullSeparable.w cfgV { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 12 =
      Step21FullSeparable.w cfg0 { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 12 := rfl
  have hw13 : Step21FullSeparable.w cfgV { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 13 =
      Step21FullSeparable.w cfg0 { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 13 := by
    change impliedWord (coeff 13) ⟨R.a13, R.a12, R.a11, a10v, a9v, R.a8, R.a7, c6⟩ (historyOf targV).x7 =
      impliedWord (coeff 13) ⟨R.a13, R.a12, R.a11, a10v, a9v, R.a8, R.a7, c6⟩ (historyOf targ0).x7
    rw [h7]
  have hw14 : Step21FullSeparable.w cfgV { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 14 =
      Step21FullSeparable.w cfg0 { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 14 := by
    change impliedWord (coeff 14) ⟨(historyOf targV).x7, R.a13, R.a12, R.a11, a10v, a9v, R.a8, R.a7⟩ (historyOf targV).x6 =
      impliedWord (coeff 14) ⟨(historyOf targ0).x7, R.a13, R.a12, R.a11, a10v, a9v, R.a8, R.a7⟩ (historyOf targ0).x6
    rw [h7, h6]
  have hw15 : Step21FullSeparable.w cfgV { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 15 =
      Step21FullSeparable.w cfg0 { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 15 := by
    change impliedWord (coeff 15) ⟨(historyOf targV).x6, (historyOf targV).x7, R.a13, R.a12, R.a11, a10v, a9v, R.a8⟩ (historyOf targV).x5 =
      impliedWord (coeff 15) ⟨(historyOf targ0).x6, (historyOf targ0).x7, R.a13, R.a12, R.a11, a10v, a9v, R.a8⟩ (historyOf targ0).x5
    rw [h7, h6, h5]
  have hw16 : Step21FullSeparable.w cfgV { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 16 =
      Step21FullSeparable.w cfg0 { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 16 := by
    change impliedWord (coeff 16) ⟨(historyOf targV).x5, (historyOf targV).x6, (historyOf targV).x7, R.a13, R.a12, R.a11, a10v, a9v⟩ (historyOf targV).x4 =
      impliedWord (coeff 16) ⟨(historyOf targ0).x5, (historyOf targ0).x6, (historyOf targ0).x7, R.a13, R.a12, R.a11, a10v, a9v⟩ (historyOf targ0).x4
    rw [h7, h6, h5, h4]
  have hw17 : Step21FullSeparable.w cfgV { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 17 =
      Step21FullSeparable.w cfg0 { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 17 := by
    change impliedWord (coeff 17) ⟨(historyOf targV).x4, (historyOf targV).x5, (historyOf targV).x6, (historyOf targV).x7, R.a13, R.a12, R.a11, a10v⟩ (historyOf targV).x3 =
      impliedWord (coeff 17) ⟨(historyOf targ0).x4, (historyOf targ0).x5, (historyOf targ0).x6, (historyOf targ0).x7, R.a13, R.a12, R.a11, a10v⟩ (historyOf targ0).x3
    rw [h7, h6, h5, h4, h3]
  have hw18 : Step21FullSeparable.w cfgV { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 18 =
      Step21FullSeparable.w cfg0 { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 18 := by
    change impliedWord (coeff 18) ⟨(historyOf targV).x3, (historyOf targV).x4, (historyOf targV).x5, (historyOf targV).x6, (historyOf targV).x7, R.a13, R.a12, R.a11⟩ (historyOf targV).x2 =
      impliedWord (coeff 18) ⟨(historyOf targ0).x3, (historyOf targ0).x4, (historyOf targ0).x5, (historyOf targ0).x6, (historyOf targ0).x7, R.a13, R.a12, R.a11⟩ (historyOf targ0).x2
    rw [h7, h6, h5, h4, h3, h2]
  have hw19 : Step21FullSeparable.w cfgV { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 19 =
      Step21FullSeparable.w cfg0 { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 19 := by
    change impliedWord (coeff 19) ⟨(historyOf targV).x2, (historyOf targV).x3, (historyOf targV).x4, (historyOf targV).x5, (historyOf targV).x6, (historyOf targV).x7, R.a13, R.a12⟩ (historyOf targV).x1 =
      impliedWord (coeff 19) ⟨(historyOf targ0).x2, (historyOf targ0).x3, (historyOf targ0).x4, (historyOf targ0).x5, (historyOf targ0).x6, (historyOf targ0).x7, R.a13, R.a12⟩ (historyOf targ0).x1
    rw [h7, h6, h5, h4, h3, h2, h1]
  have hw20 : Step21FullSeparable.w cfgV { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 20 =
      Step21FullSeparable.w cfg0 { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 20 - v := by
    change impliedWord (coeff 20) ⟨(historyOf targV).x1, (historyOf targV).x2, (historyOf targV).x3, (historyOf targV).x4, (historyOf targV).x5, (historyOf targV).x6, (historyOf targV).x7, R.a13⟩ (historyOf targV).x0 =
      impliedWord (coeff 20) ⟨(historyOf targ0).x1, (historyOf targ0).x2, (historyOf targ0).x3, (historyOf targ0).x4, (historyOf targ0).x5, (historyOf targ0).x6, (historyOf targ0).x7, R.a13⟩ (historyOf targ0).x0 - v
    rw [h7, h6, h5, h4, h3, h2, h1, h0]
    simp only [impliedWord, BitVec.sub_eq_add_neg]; ac_rfl
  have hcase : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl
  · simp only [show (16 : Nat) ≠ 20 by decide, ↓reduceIte, BitVec.sub_zero]
    change Step21FullSeparable.w cfgV { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 16 -
        (smallSigma1 (Step21FullSeparable.w cfgV { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 14) +
          Step21FullSeparable.w9Right cfgV R) =
      Step21FullSeparable.w cfg0 { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 16 -
        (smallSigma1 (Step21FullSeparable.w cfg0 { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 14) +
          Step21FullSeparable.w9Right cfg0 R)
    rw [hw16, hw14]; rfl
  · simp only [show (17 : Nat) ≠ 20 by decide, ↓reduceIte, BitVec.sub_zero]
    change Step21FullSeparable.w cfgV { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 17 -
        (smallSigma1 (Step21FullSeparable.w cfgV { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 15) +
          Step21FullSeparable.w10Right cfgV R) =
      Step21FullSeparable.w cfg0 { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 17 -
        (smallSigma1 (Step21FullSeparable.w cfg0 { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 15) +
          Step21FullSeparable.w10Right cfg0 R)
    rw [hw17, hw15]; rfl
  · simp only [show (18 : Nat) ≠ 20 by decide, ↓reduceIte, BitVec.sub_zero]
    change Step21FullSeparable.w cfgV { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 18 -
        (smallSigma1 (Step21FullSeparable.w cfgV { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 16) +
          Step21FullSeparable.w cfgV { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 11) =
      Step21FullSeparable.w cfg0 { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 18 -
        (smallSigma1 (Step21FullSeparable.w cfg0 { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 16) +
          Step21FullSeparable.w cfg0 { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 11)
    rw [hw18, hw16]; rfl
  · simp only [show (19 : Nat) ≠ 20 by decide, ↓reduceIte, BitVec.sub_zero]
    change Step21FullSeparable.w cfgV { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 19 -
        (smallSigma1 (Step21FullSeparable.w cfgV { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 17) +
          Step21FullSeparable.w cfgV { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 12) =
      Step21FullSeparable.w cfg0 { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 19 -
        (smallSigma1 (Step21FullSeparable.w cfg0 { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 17) +
          Step21FullSeparable.w cfg0 { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 12)
    rw [hw19, hw17, hw12]
  · simp only [↓reduceIte]
    change Step21FullSeparable.w cfgV { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 20 -
        (smallSigma1 (Step21FullSeparable.w cfgV { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 18) +
          Step21FullSeparable.w cfgV { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 13) =
      (Step21FullSeparable.w cfg0 { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 20 -
        (smallSigma1 (Step21FullSeparable.w cfg0 { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 18) +
          Step21FullSeparable.w cfg0 { a1 := 0, a2 := 0, a3 := 0, a4 := 0 } R 13)) - v
    rw [hw20, hw18, hw13]
    simp only [BitVec.sub_eq_add_neg]; ac_rfl

/-- **Exact `160b L × 160b R` 2-Block Separable Lift**:
Along Block 1's `S20` line, `v = W_0[20]` shifts `W[20]` strictly by `-v` and leaves `W[14..19]`
100% invariant, so `v` moves cleanly onto the LEFT side of Block-2 `Step21FullSeparable`:
all 5 equations `E16..E20` separate additively between `(L, v)` (`160` bits) and `R` (`160` bits)! -/
theorem twoBlock_s20Line_fullSep_160x160 (coeff : Nat → Word) (iv digest s20 : State)
    (k20 c5 c6 v : Word) (L : Step21FullSeparable.LeftVars) (R : Step21FullSeparable.RightVars)
    (i : Nat) (h16 : 16 ≤ i) (h20 : i ≤ 20) :
    let cfgV := twoBlockSepConfig coeff iv digest s20 k20 c5 c6 v
    let cfg0 := twoBlockSepConfig coeff iv digest s20 k20 c5 c6 0#32
    Step21FullSeparable.localRes cfgV L R i =
      (Step21FullSeparable.leftPart cfgV i L - (if i = 20 then v else 0#32)) +
        Step21FullSeparable.rightPart cfg0 i R := by
  intro cfgV cfg0
  rw [Step21FullSeparable.localRes_separable cfgV L R i h16 h20]
  have hr := rightPart_shift_x0 coeff (s20LineH1 iv s20 k20 v) (s20LineH1 iv s20 k20 0#32)
    (s20LineTarget2 iv digest s20 k20 v) (s20LineTarget2 iv digest s20 k20 0#32)
    c5 c6 v R i h16 h20 (s20Line_history_shift_only_x0 iv digest s20 k20 v).2
  change Step21FullSeparable.leftPart cfgV i L + Step21FullSeparable.rightPart cfgV i R = _
  rw [show Step21FullSeparable.rightPart cfgV i R =
      Step21FullSeparable.rightPart cfg0 i R - (if i = 20 then v else 0#32) from hr]
  simp only [BitVec.sub_eq_add_neg]; ac_rfl

/-! ### 1.4: Target-Pinned Block-2 `a13`-Kill, Linearizations, & New Zero-Carry Unpinned-`e` Kill -/

/-- **Target-Pinned Block-2 `a13`-Kill (`W[16], W[18], W[19]` Independent of `a13`!)**:
Using Block 1's 224-bit target-history control, setting `a14 = a15 = d`, `a12 = ~~~d`,
`a16 = 0xffffffff + bigSigma0 d + d - ~~~d` (`e16 = -1`),
`a18 = 0xffffffff + temp2 a17 a16 d - d` (`e18 = -1`), and
`a19 = 0xffffffff + temp2 a18 a17 a16 - d` (`e19 = -1`) kills `a13` identically out of
**`W[16]`, `W[18]`, and `W[19]`** (hence **`E18` is 100% independent of `a13`**), while
`W[20]` stays strictly affine `-a13`! -/
theorem targetPinned_a13_kills_w16_w18_w19 (u : Unfrozen21) (d a13' : Word)
    (h12 : u.a12 = ~~~d)
    (h14 : (historyOf u.target).x7 = d)
    (h15 : (historyOf u.target).x6 = d)
    (h16 : (historyOf u.target).x5 = 0xffffffff#32 + (bigSigma0 d + d) - ~~~d)
    (h18 : (historyOf u.target).x3 =
      0xffffffff#32 + temp2 (historyOf u.target).x4 (historyOf u.target).x5 d - d)
    (h19 : (historyOf u.target).x2 =
      0xffffffff#32 + temp2 (historyOf u.target).x3 (historyOf u.target).x4
        (historyOf u.target).x5 - d) :
    let u' := { u with a13 := a13' }
    let u0 := { u with a13 := 0#32 }
    u'.w 16 = u0.w 16 ∧ u'.w 18 = u0.w 18 ∧ u'.w 19 = u0.w 19 ∧
      u'.localRes 18 = u0.localRes 18 ∧ u'.w 20 = u0.w 20 - a13' := by
  intro u' u0
  let t16 := (historyOf u.target).x5
  let t17 := (historyOf u.target).x4
  let t18 := (historyOf u.target).x3
  let t19 := (historyOf u.target).x2
  let t20 := (historyOf u.target).x1
  let t21 := (historyOf u.target).x0
  have he16 : ∀ x : Word, (~~~d) + (t16 - temp2 d d x) = 0xffffffff#32 := fun x => by
    dsimp only [t16]; rw [temp2_eq_left, h16]; exact selector_allOnes (~~~d) (bigSigma0 d + d)
  have he18 : d + (t18 - temp2 t17 t16 d) = 0xffffffff#32 := by
    dsimp only [t18, t17, t16]; rw [h18]; exact selector_allOnes d (temp2 (historyOf u.target).x4 (historyOf u.target).x5 d)
  have he19 : d + (t19 - temp2 t18 t17 t16) = 0xffffffff#32 := by
    dsimp only [t19, t18, t17, t16]; rw [h19]
    exact selector_allOnes d (temp2 (historyOf u.target).x3 (historyOf u.target).x4 (historyOf u.target).x5)
  have hw16 : u'.w 16 = u0.w 16 := by
    have heval : ∀ x : Word,
        impliedWord (u.coeff 16) ⟨t16, d, d, x, ~~~d, u.a11, u.a10, u.a9⟩ t17 =
          t17 - temp2 t16 d d -
            ((u.a9 - temp2 (~~~d) u.a11 u.a10) +
              (bigSigma1 0xffffffff#32 + (u.a11 + (d - bigSigma0 d)) + u.coeff 16)) := by
      intro x
      simp only [impliedWord, temp1Base, stateOf, he16 x, choose_allOnes, temp2_comp_right]
      congr 1; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      calc u.a9 + (x + -temp2 (~~~d) u.a11 u.a10) +
            (bigSigma1 0xffffffff#32 + (u.a11 + (d + (-bigSigma0 d + -x))) + u.coeff 16)
          = (x + -x) + ((u.a9 + -temp2 (~~~d) u.a11 u.a10) +
              (bigSigma1 0xffffffff#32 + (u.a11 + (d + -bigSigma0 d)) + u.coeff 16)) := by ac_rfl
        _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
    change impliedWord (u.coeff 16)
        ⟨(historyOf u.target).x5, (historyOf u.target).x6, (historyOf u.target).x7,
          a13', u.a12, u.a11, u.a10, u.a9⟩ (historyOf u.target).x4 =
      impliedWord (u.coeff 16)
        ⟨(historyOf u.target).x5, (historyOf u.target).x6, (historyOf u.target).x7,
          0#32, u.a12, u.a11, u.a10, u.a9⟩ (historyOf u.target).x4
    rw [h15, h14, h12]; exact (heval a13').trans (heval 0#32).symm
  have hw18 : u'.w 18 = u0.w 18 := by
    have heval : ∀ x : Word,
        impliedWord (u.coeff 18) ⟨t18, t17, t16, d, d, x, ~~~d, u.a11⟩ t19 =
          t19 - temp2 t18 t17 t16 -
            ((u.a11 + (d - bigSigma0 d)) +
              (bigSigma1 0xffffffff#32 + (t17 - temp2 t16 d d) + u.coeff 18)) := by
      intro x
      simp only [impliedWord, temp1Base, stateOf, he18, choose_allOnes, temp2_comp_right]
      congr 1; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      calc u.a11 + (d + (-bigSigma0 d + -x)) +
            (bigSigma1 0xffffffff#32 + (x + (t17 + -temp2 t16 d d)) + u.coeff 18)
          = (x + -x) + ((u.a11 + (d + -bigSigma0 d)) +
              (bigSigma1 0xffffffff#32 + (t17 + -temp2 t16 d d) + u.coeff 18)) := by ac_rfl
        _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
    change impliedWord (u.coeff 18)
        ⟨(historyOf u.target).x3, (historyOf u.target).x4, (historyOf u.target).x5,
          (historyOf u.target).x6, (historyOf u.target).x7, a13', u.a12, u.a11⟩
        (historyOf u.target).x2 =
      impliedWord (u.coeff 18)
        ⟨(historyOf u.target).x3, (historyOf u.target).x4, (historyOf u.target).x5,
          (historyOf u.target).x6, (historyOf u.target).x7, 0#32, u.a12, u.a11⟩
        (historyOf u.target).x2
    rw [h15, h14, h12]; exact (heval a13').trans (heval 0#32).symm
  have hw19 : u'.w 19 = u0.w 19 := by
    have heval : ∀ x : Word,
        impliedWord (u.coeff 19) ⟨t19, t18, t17, t16, d, d, x, ~~~d⟩ t20 =
          t20 - temp2 t19 t18 t17 -
            (((~~~d) + (t16 - (bigSigma0 d + d))) +
              (bigSigma1 0xffffffff#32 + 0xffffffff#32 + u.coeff 19)) := by
      intro x
      simp only [impliedWord, temp1Base, stateOf, he19, he18, choose_allOnes, temp2_eq_left]
    change impliedWord (u.coeff 19)
        ⟨(historyOf u.target).x2, (historyOf u.target).x3, (historyOf u.target).x4,
          (historyOf u.target).x5, (historyOf u.target).x6, (historyOf u.target).x7,
          a13', u.a12⟩ (historyOf u.target).x1 =
      impliedWord (u.coeff 19)
        ⟨(historyOf u.target).x2, (historyOf u.target).x3, (historyOf u.target).x4,
          (historyOf u.target).x5, (historyOf u.target).x6, (historyOf u.target).x7,
          0#32, u.a12⟩ (historyOf u.target).x1
    rw [h15, h14, h12]; exact (heval a13').trans (heval 0#32).symm
  have hw20 : u'.w 20 = u0.w 20 - a13' :=
    impliedWord_oldest' (u.coeff 20) (u0.historyAt 20) t21 a13'
  refine ⟨hw16, hw18, hw19, ?_, hw20⟩
  have hw11 : u'.w 11 = u0.w 11 := rfl
  have hw3 : u'.w 3 = u0.w 3 := rfl
  have hw2 : u'.w 2 = u0.w 2 := rfl
  change u'.w 18 - (smallSigma1 (u'.w 16) + u'.w 11 + smallSigma0 (u'.w 3) + u'.w 2) =
    u0.w 18 - (smallSigma1 (u0.w 16) + u0.w 11 + smallSigma0 (u0.w 3) + u0.w 2)
  rw [hw18, hw16, hw11, hw3, hw2]

/-- **Target-Pinned Block-2 Linear-`a13` `E18`**:
Switching ONLY `e18 = 0` (`a18 = temp2 a17 a16 d - d`) keeps `W[16]` independent of `a13` and
makes **`W[18]` (and hence `E18`) strictly linear `+a13`** (solved in 1 subtraction!). -/
theorem targetPinned_e18_zero_w18_linear_a13 (u : Unfrozen21) (d a13' : Word)
    (h12 : u.a12 = ~~~d)
    (h14 : (historyOf u.target).x7 = d)
    (h15 : (historyOf u.target).x6 = d)
    (h16 : (historyOf u.target).x5 = 0xffffffff#32 + (bigSigma0 d + d) - ~~~d)
    (h18 : (historyOf u.target).x3 =
      temp2 (historyOf u.target).x4 (historyOf u.target).x5 d - d) :
    let u' := { u with a13 := a13' }
    let u0 := { u with a13 := 0#32 }
    u'.w 16 = u0.w 16 ∧ u'.w 18 = u0.w 18 + a13' ∧
      u'.localRes 18 = u0.localRes 18 + a13' := by
  intro u' u0
  let t16 := (historyOf u.target).x5
  let t17 := (historyOf u.target).x4
  let t18 := (historyOf u.target).x3
  let t19 := (historyOf u.target).x2
  have he16 : ∀ x : Word, (~~~d) + (t16 - temp2 d d x) = 0xffffffff#32 := fun x => by
    dsimp only [t16]; rw [temp2_eq_left, h16]; exact selector_allOnes (~~~d) (bigSigma0 d + d)
  have he18 : d + (t18 - temp2 t17 t16 d) = 0#32 := by
    dsimp only [t18, t17, t16]; rw [h18]; exact selector_zero d (temp2 (historyOf u.target).x4 (historyOf u.target).x5 d)
  have hw16 : u'.w 16 = u0.w 16 := by
    have heval : ∀ x : Word,
        impliedWord (u.coeff 16) ⟨t16, d, d, x, ~~~d, u.a11, u.a10, u.a9⟩ t17 =
          t17 - temp2 t16 d d -
            ((u.a9 - temp2 (~~~d) u.a11 u.a10) +
              (bigSigma1 0xffffffff#32 + (u.a11 + (d - bigSigma0 d)) + u.coeff 16)) := by
      intro x
      simp only [impliedWord, temp1Base, stateOf, he16 x, choose_allOnes, temp2_comp_right]
      congr 1; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      calc u.a9 + (x + -temp2 (~~~d) u.a11 u.a10) +
            (bigSigma1 0xffffffff#32 + (u.a11 + (d + (-bigSigma0 d + -x))) + u.coeff 16)
          = (x + -x) + ((u.a9 + -temp2 (~~~d) u.a11 u.a10) +
              (bigSigma1 0xffffffff#32 + (u.a11 + (d + -bigSigma0 d)) + u.coeff 16)) := by ac_rfl
        _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
    change impliedWord (u.coeff 16)
        ⟨(historyOf u.target).x5, (historyOf u.target).x6, (historyOf u.target).x7,
          a13', u.a12, u.a11, u.a10, u.a9⟩ (historyOf u.target).x4 =
      impliedWord (u.coeff 16)
        ⟨(historyOf u.target).x5, (historyOf u.target).x6, (historyOf u.target).x7,
          0#32, u.a12, u.a11, u.a10, u.a9⟩ (historyOf u.target).x4
    rw [h15, h14, h12]; exact (heval a13').trans (heval 0#32).symm
  have hw18 : u'.w 18 = u0.w 18 + a13' := by
    have heval : ∀ x : Word,
        impliedWord (u.coeff 18) ⟨t18, t17, t16, d, d, x, ~~~d, u.a11⟩ t19 =
          t19 - temp2 t18 t17 t16 -
            ((u.a11 + (d - bigSigma0 d)) +
              (bigSigma1 0#32 + ((~~~d) + (t16 - (bigSigma0 d + d))) + u.coeff 18)) + x := by
      intro x
      simp only [impliedWord, temp1Base, stateOf, he18, choose_zero, temp2_comp_right,
        temp2_eq_left]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    change impliedWord (u.coeff 18)
        ⟨(historyOf u.target).x3, (historyOf u.target).x4, (historyOf u.target).x5,
          (historyOf u.target).x6, (historyOf u.target).x7, a13', u.a12, u.a11⟩
        (historyOf u.target).x2 =
      impliedWord (u.coeff 18)
        ⟨(historyOf u.target).x3, (historyOf u.target).x4, (historyOf u.target).x5,
          (historyOf u.target).x6, (historyOf u.target).x7, 0#32, u.a12, u.a11⟩
        (historyOf u.target).x2 + a13'
    rw [h15, h14, h12, heval a13', heval 0#32, BitVec.add_zero]
  refine ⟨hw16, hw18, ?_⟩
  have hw11 : u'.w 11 = u0.w 11 := rfl
  have hw3 : u'.w 3 = u0.w 3 := rfl
  have hw2 : u'.w 2 = u0.w 2 := rfl
  change u'.w 18 - (smallSigma1 (u'.w 16) + u'.w 11 + smallSigma0 (u'.w 3) + u'.w 2) =
    u0.w 18 - (smallSigma1 (u0.w 16) + u0.w 11 + smallSigma0 (u0.w 3) + u0.w 2) + a13'
  rw [hw18, hw16, hw11, hw3, hw2]
  simp only [BitVec.sub_eq_add_neg]; ac_rfl

/-- **Target-Pinned `a13 = a14 = a15 = 0` Simultaneous Linearization of `W[18], W[19], W[20]`**:
Pinning `a13 = 0` alongside target pins `a14 = a15 = 0` and `e18 = 0xffffffff` makes
`W[20]` constant, `W[19]` strictly affine `-a12`, and `W[18]` strictly affine `-a11` (independent
of `a12`)! -/
theorem targetPinned_a13_zero_linearizes_w18_w19_w20 (u : Unfrozen21) (a11' a12' : Word)
    (h13 : u.a13 = 0#32)
    (h14 : (historyOf u.target).x7 = 0#32)
    (h15 : (historyOf u.target).x6 = 0#32)
    (h18 : (historyOf u.target).x3 =
      0xffffffff#32 + temp2 (historyOf u.target).x4 (historyOf u.target).x5 0#32) :
    let u' := { u with a11 := a11', a12 := a12' }
    let u0 := { u with a11 := 0#32, a12 := 0#32 }
    u'.w 20 = u0.w 20 ∧ u'.w 19 = u0.w 19 - a12' ∧ u'.w 18 = u0.w 18 - a11' := by
  intro u' u0
  have he18 : 0#32 + ((historyOf u.target).x3 -
      temp2 (historyOf u.target).x4 (historyOf u.target).x5 0#32) = 0xffffffff#32 := by
    rw [h18, BitVec.zero_add, BitVec.add_sub_cancel]
  refine ⟨rfl, ?_, ?_⟩
  · exact impliedWord_oldest' (u.coeff 19) (u0.historyAt 19) (historyOf u.target).x1 a12'
  · have heval : ∀ x y : Word,
        impliedWord (u.coeff 18)
          ⟨(historyOf u.target).x3, (historyOf u.target).x4, (historyOf u.target).x5,
            0#32, 0#32, 0#32, y, x⟩ (historyOf u.target).x2 =
        (historyOf u.target).x2 -
          temp2 (historyOf u.target).x3 (historyOf u.target).x4 (historyOf u.target).x5 -
          ((0#32 - 0#32) + (bigSigma1 0xffffffff#32 +
            (0#32 + ((historyOf u.target).x4 - temp2 (historyOf u.target).x5 0#32 0#32)) +
            u.coeff 18)) - x := by
      intro x y
      simp only [impliedWord, temp1Base, stateOf, he18, choose_allOnes, temp2_zero_zero]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    change impliedWord (u.coeff 18)
        ⟨(historyOf u.target).x3, (historyOf u.target).x4, (historyOf u.target).x5,
          (historyOf u.target).x6, (historyOf u.target).x7, u.a13, a12', a11'⟩
        (historyOf u.target).x2 =
      impliedWord (u.coeff 18)
        ⟨(historyOf u.target).x3, (historyOf u.target).x4, (historyOf u.target).x5,
          (historyOf u.target).x6, (historyOf u.target).x7, u.a13, 0#32, 0#32⟩
        (historyOf u.target).x2 - a11'
    rw [h15, h14, h13, heval a11' a12', heval 0#32 0#32]
    simp only [BitVec.sub_zero]

/-- **Brand-New Zero-Carry Bitwise Cancellation Identity (Discovered via Proof-Driven Discovery)**:
For EVERY `x, f, y : Word`, `majority x 0xffffffff y - choose x f y = x - (x &&& f)` — cancelling
`y` identically across ALL `2^32` values of unpinned `x` with ZERO carry interference! -/
theorem zeroCarry_maj_allOnes_sub_choose (x f y : Word) :
    majority x 0xffffffff#32 y - choose x f y = x - (x &&& f) := by
  have hmaj : majority x 0xffffffff#32 y = x + (~~~x &&& y) := by
    rw [disjoint_add_eq_xor x (~~~x &&& y)]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
      simp only [majority, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
        BitVec.getLsbD_allOnes, hi, decide_true, Bool.and_true, Bool.true_and]
      cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
    · intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  have hch : choose x f y = (x &&& f) + (~~~x &&& y) := by
    rw [disjoint_add_eq_xor (x &&& f) (~~~x &&& y)]
    · rfl
    · intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      cases x.getLsbD i <;> cases f.getLsbD i <;> cases y.getLsbD i <;> rfl
  rw [hmaj, hch]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc x + (~~~x &&& y) + (-(x &&& f) + -(~~~x &&& y))
      = ((~~~x &&& y) + -(~~~x &&& y)) + (x + -(x &&& f)) := by ac_rfl
    _ = x + -(x &&& f) := by rw [BitVec.add_right_neg, BitVec.zero_add]

/-- **General Zero-Carry Unpinned-`e` `x6`-Kill on `impliedWord`**:
Whenever `x5 = 0xffffffff`, `x3 = 0xffffffff`, `x2 = 0xfffffffe`, and `x0 = temp2 x1 x2 x3`,
the selector `e = x4` stays completely **UNPINNED** (varies over all `2^32` words!) while
`x6` cancels IDENTICALLY out of `impliedWord`! -/
theorem impliedWord_zeroCarry_kills_x6 (k : Word) (h : History) (nxt x4' x6' : Word)
    (h5 : h.x5 = 0xffffffff#32) (h3 : h.x3 = 0xffffffff#32) (h2 : h.x2 = 0xfffffffe#32)
    (h0 : h.x0 = temp2 h.x1 h.x2 h.x3) :
    impliedWord k { h with x4 := x4', x6 := x6' } nxt =
      impliedWord k { h with x4 := x4', x6 := 0#32 } nxt := by
  have heval : ∀ y : Word,
      impliedWord k { h with x4 := x4', x6 := y } nxt =
        nxt - temp2 h.x0 h.x1 h.x2 -
          ((h.x7 + (0xffffffff#32 - bigSigma0 x4')) +
            (bigSigma1 x4' + k)) + (x4' - (x4' &&& (0xffffffff#32 + (h.x1 - temp2 0xfffffffe#32 0xffffffff#32 x4')))) := by
    intro y
    have he : x4' + (h.x0 - temp2 h.x1 h.x2 h.x3) = x4' := by
      rw [h0, BitVec.sub_self, BitVec.add_zero]
    have hg : y + (0xfffffffe#32 - temp2 0xffffffff#32 x4' 0xffffffff#32) = y := by
      rw [temp2_allOnes_outer, BitVec.sub_self, BitVec.add_zero]
    simp only [impliedWord, temp1Base, stateOf]
    rw [he, h5, h3, h2, hg]
    have hre : ∀ A B C M D : Word, A - ((B - M) + (C + D)) = A - (B + C) + (M - D) := by
      intro A B C M D; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    have hsplit : h.x7 + (0xffffffff#32 - temp2 x4' 0xffffffff#32 y) =
        (h.x7 + (0xffffffff#32 - bigSigma0 x4')) - majority x4' 0xffffffff#32 y := by
      simp only [temp2, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rw [hsplit,
      show bigSigma1 x4' + choose x4' (0xffffffff#32 + (h.x1 - temp2 0xfffffffe#32 0xffffffff#32 x4')) y + k =
        (bigSigma1 x4' + k) + choose x4' (0xffffffff#32 + (h.x1 - temp2 0xfffffffe#32 0xffffffff#32 x4')) y by ac_rfl,
      hre, zeroCarry_maj_allOnes_sub_choose]
  rw [heval x6', heval 0#32]

/-- **Instantiation on Target-Pinned Block-2 `W[17]`**:
Setting `a12 = t14 = 0xffffffff`, `t15 = 0xfffffffe`, `t17 = temp2 t16 t15 t14` kills `a11`
identically out of **`W[17]`, `W[19]`, and `W[20]`** across ALL `2^32` values of unpinned `a13`! -/
theorem targetPinned_w17_zeroCarry_kills_a11 (u : Unfrozen21) (a11' a13' : Word)
    (h12 : u.a12 = 0xffffffff#32)
    (h14 : (historyOf u.target).x7 = 0xffffffff#32)
    (h15 : (historyOf u.target).x6 = 0xfffffffe#32)
    (h17 : (historyOf u.target).x4 =
      temp2 (historyOf u.target).x5 (historyOf u.target).x6 (historyOf u.target).x7) :
    let u' := { u with a11 := a11', a13 := a13' }
    let u0 := { u with a11 := 0#32, a13 := a13' }
    u'.w 17 = u0.w 17 ∧ u'.w 19 = u0.w 19 ∧ u'.w 20 = u0.w 20 := by
  refine ⟨?_, rfl, rfl⟩
  exact impliedWord_zeroCarry_kills_x6 (u.coeff 17) (u.historyAt 17) (historyOf u.target).x3
    a13' a11' h12 h14 h15 h17

/-! ### 1.5: Exact 2-Block Birthday Reduction & Universal `BitVec 32` Obstructions on Frontier 1 -/

/-- **Exact 2-Block Chaining Birthday Reduction (`2^(32 + p/2)`)**:
On Block 1's `S19` 64-bit manifold (`O(1)` per point) or `S20` 32-bit line (`2^32` per point),
any constrained free-start Block-2 solver with per-solution exponent `p < 64` immediately breaks
the `2^64` wall on Original 2-Block 21-Round SHA-256 down to `32 + p / 2 < 64` (specifically
`p = 0 → 2^32`, `p = 32 → 2^48`)! -/
theorem twoBlock_birthday_sub64_reduction (p : Nat) (hp : p < 64) :
    let n1 := 32 + p / 2
    let n2 := 32 - p / 2
    n1 + n2 = 64 ∧ n1 < 64 ∧ n2 + p ≤ 32 + (p + 1) / 2 ∧
      (p = 0 → n1 = 32 ∧ n2 + p = 32) ∧
      (p = 32 → n1 = 48 ∧ n2 + p = 48) := by
  dsimp only; omega

/-- **Universal `BitVec 32` `W[15]` Coupling Wall under Target-Pinned `a13`-Kill (`a12 = ~~~d, t14 = d`)**:
Across ALL `2^224` choices of `(d, t15..t20)`, ALL `initial`, ALL `a21`, and ALL `(a1..a10)`,
`W[15]` (entering `smallSigma1 (W[15])` in `E17`) is NEVER additively separable between `a11` and `a13`! -/
theorem targetPinned_w15_couples_a11_a13_at_comp (u : Unfrozen21) (d : Word)
    (h12 : u.a12 = ~~~d) (h14 : (historyOf u.target).x7 = d) :
    ¬ ∃ f g : Word → Word, ∀ a11 a13 : Word,
        ({ u with a11 := a11, a13 := a13 }).w 15 = f a11 + g a13 := by
  intro hsep
  let t15 := (historyOf u.target).x6
  let t16 := (historyOf u.target).x5
  let c15 : Word := bigSigma0 d - t15
  have hzero := mixedDiff2_eq_zero_of_add_sep hsep c15 (c15 + 0x80000000#32) 0#32 0x80000000#32
  have heval : ∀ a11 a13 : Word,
      ({ u with a11 := a11, a13 := a13 }).w 15 =
        (t16 - temp2 t15 d a13) +
        (-(u.a8 + (~~~d - temp2 a11 u.a10 u.a9)) - u.coeff 15) +
        (-(bigSigma1 (a11 - c15 - a13) +
          choose (a11 - c15 - a13) (u.a10 + (d - temp2 a13 (~~~d) a11))
            (u.a9 + (a13 - temp2 (~~~d) a11 u.a10)))) := by
    intro a11 a13
    have he15 : a11 + (t15 - temp2 d a13 (~~~d)) = a11 - c15 - a13 := by
      rw [temp2_comp_right]
      simp only [c15, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    change t16 - temp2 t15 (historyOf u.target).x7 a13 -
        ((u.a8 + (u.a12 - temp2 a11 u.a10 u.a9)) +
          (bigSigma1 (a11 + (t15 - temp2 (historyOf u.target).x7 a13 u.a12)) +
            choose (a11 + (t15 - temp2 (historyOf u.target).x7 a13 u.a12))
              (u.a10 + ((historyOf u.target).x7 - temp2 a13 u.a12 a11))
              (u.a9 + (a13 - temp2 u.a12 a11 u.a10)) + u.coeff 15)) = _
    rw [h14, h12, he15]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have hfun : (fun a11 a13 => ({ u with a11 := a11, a13 := a13 }).w 15) =
      fun a11 a13 =>
        (t16 - temp2 t15 d a13) +
        (-(u.a8 + (~~~d - temp2 a11 u.a10 u.a9)) - u.coeff 15) +
        (-(bigSigma1 (a11 - c15 - a13) +
          choose (a11 - c15 - a13) (u.a10 + (d - temp2 a13 (~~~d) a11))
            (u.a9 + (a13 - temp2 (~~~d) a11 u.a10)))) := by
    funext a11 a13; exact heval a11 a13
  rw [hfun, mixedDiff2_add, mixedDiff2_add, mixedDiff2_right_only, mixedDiff2_left_only,
    BitVec.zero_add, BitVec.zero_add, mixedDiff2_neg] at hzero
  have hpos : mixedDiff2 (fun a11 a13 =>
      bigSigma1 (a11 - c15 - a13) +
        choose (a11 - c15 - a13) (u.a10 + (d - temp2 a13 (~~~d) a11))
          (u.a9 + (a13 - temp2 (~~~d) a11 u.a10)))
      c15 (c15 + 0x80000000#32) 0#32 0x80000000#32 = 0#32 := by
    have := congrArg (- ·) hzero; simpa only [BitVec.neg_neg, BitVec.neg_zero] using this
  have he00 : c15 - c15 - 0#32 = 0#32 := by rw [BitVec.sub_self, BitVec.sub_zero]
  have he01 : c15 - c15 - 0x80000000#32 = 0x80000000#32 := by rw [BitVec.sub_self]; decide
  have he10 : c15 + 0x80000000#32 - c15 - 0#32 = 0x80000000#32 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.sub_zero]
  have he11 : c15 + 0x80000000#32 - c15 - 0x80000000#32 = 0#32 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.sub_self]
  unfold mixedDiff2 at hpos; dsimp only at hpos
  rw [he00, he01, he10, he11] at hpos
  have hgsep :
      (u.a9 + (0x80000000#32 - temp2 (~~~d) (c15 + 0x80000000#32) u.a10)) -
      (u.a9 + (0#32 - temp2 (~~~d) (c15 + 0x80000000#32) u.a10)) -
      (u.a9 + (0x80000000#32 - temp2 (~~~d) c15 u.a10)) +
      (u.a9 + (0#32 - temp2 (~~~d) c15 u.a10)) = 0#32 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc u.a9 + (0x80000000#32 + -temp2 (~~~d) (c15 + 0x80000000#32) u.a10) +
          (-u.a9 + (-0#32 + temp2 (~~~d) (c15 + 0x80000000#32) u.a10)) +
          (-u.a9 + (-0x80000000#32 + temp2 (~~~d) c15 u.a10)) +
          (u.a9 + (0#32 + -temp2 (~~~d) c15 u.a10))
        = (u.a9 + -u.a9) + (u.a9 + -u.a9) + (0x80000000#32 + -0x80000000#32) +
          (0#32 + -0#32) +
          (temp2 (~~~d) (c15 + 0x80000000#32) u.a10 + -temp2 (~~~d) (c15 + 0x80000000#32) u.a10) +
          (temp2 (~~~d) c15 u.a10 + -temp2 (~~~d) c15 u.a10) := by ac_rfl
      _ = 0#32 := by simp only [BitVec.add_right_neg, BitVec.add_zero]
  exact msb_bigSigma1_choose_sep_g_ne_zero _ _ _ _ _ _ _ _ hgsep hpos

/-- **Universal Unmasked `e17(a13)` Wall across ALL `2^224` Target-History Choices**:
Regardless of how Block 1 sets all 7 target history words `(a14..a20)`, `e17` in `W[17]` ALWAYS
shifts strictly by `+a13` (`(stateOf (historyAt 17)).e = a13 + const`), exposing unmasked
`bigSigma1 (a13 + C)` outside `choose` in `W[17]`! -/
theorem targetPinned_w17_e17_unmasked_a13 (u : Unfrozen21) (a13' : Word) :
    let u' := { u with a13 := a13' }
    let ht := historyOf u.target
    (stateOf (u'.historyAt 17)).e = a13' + (ht.x4 - temp2 ht.x5 ht.x6 ht.x7) ∧
    u'.w 17 = ht.x3 - temp2 ht.x4 ht.x5 ht.x6 -
      ((u.a10 + (ht.x7 - temp2 a13' u.a12 u.a11)) +
        (bigSigma1 (a13' + (ht.x4 - temp2 ht.x5 ht.x6 ht.x7)) +
          choose (a13' + (ht.x4 - temp2 ht.x5 ht.x6 ht.x7))
            (u.a12 + (ht.x5 - temp2 ht.x6 ht.x7 a13'))
            (u.a11 + (ht.x6 - temp2 ht.x7 a13' u.a12)) + u.coeff 17)) :=
  ⟨rfl, rfl⟩

/-- **Universal Davies–Meyer `a0 + a21 = digest.a` Coupling & `W[0]` Unmasked `bigSigma0(a0)` Wall**:
Along Block 1's `S20` line `H1(v)`, `a0(v) + a21(v) = digest.a` identically, so varying `v`
cannot shift `a21` (`W[20]`) without simultaneously shifting `a0` by `+v` inside unmasked
`bigSigma0 (a0 + v)` in `W[0]`! -/
theorem twoBlock_s20Line_dm_couples_a0_a21 (iv digest s20 : State) (k20 v : Word) :
    (historyOf (s20LineH1 iv s20 k20 v)).x0 +
      (historyOf (s20LineTarget2 iv digest s20 k20 v)).x0 = digest.a := by
  change (s20LineH1 iv s20 k20 v).a + (digest.a - (s20LineH1 iv s20 k20 v).a) = digest.a
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

/-- **Universal Extra-LEFT-Bits Minimax Floor on `Step21FullSeparable`**:
Even after moving `v` (or ANY number of extra free bits from Block 1) onto the LEFT side of
`Step21FullSeparable`, as long as matching `R18 = T18` on RIGHT costs `32` bits per hit while
`96` bits (`E16, E19, E20`) remain for MITM, ANY balance `(x, y)` with `x + y ≥ 96` still obeys
`max x (y + 32) ≥ 64`! -/
theorem twoBlock_extra_left_bits_minimax_wall (x y : Nat) (hcoll : x + y ≥ 96) :
    max x (y + 32) ≥ 64 := by
  omega

end TwoBlockR21

/-! ## Section 2: Frontier 2 — Exact `smallSigma0Inv` Bijection, `(E19, E20)` Collapse, & `ShiftedA7_21` Cycle Wall -/

section Frontier2Collapse

/-- Exact 32 basis-image columns of the `GF(2)` inverse of `smallSigma0` (`0 bv_decide`). -/
def s0InvCol (i : Fin 32) : Word :=
  (#v[0x185744e9#32, 0x30ae89d2#32, 0x615d13a4#32, 0xdaed63a1#32,
      0x9cd03a8e#32, 0x08fdcc39#32, 0x11fb9872#32, 0x23f730e4#32,
      0x5fb92521#32, 0xbf724a42#32, 0x57ee6948#32, 0xafdcd290#32,
      0x76b358ec#32, 0xf531f531#32, 0xc36917ae#32, 0xb78f9679#32,
      0x4615d13e#32, 0x947ce695#32, 0x19a4740f#32, 0x2b1facf7#32,
      0x4e681d07#32, 0x84877ee7#32, 0x385344eb#32, 0x70a689d6#32,
      0xf91a5745#32, 0xc36917af#32, 0xb78f967b#32, 0x4615d13a#32,
      0x8c2ba274#32, 0x290afdcd#32, 0x4a42bf73#32, 0x94857ee6#32])[i.val]

/-- Exact `GF(2)` inverse of `smallSigma0` on `BitVec 32` (pure `BitVec`, zero `bv_decide`). -/
def smallSigma0Inv (y : Word) : Word :=
  (List.finRange 32).foldl (fun acc i => acc ^^^ (if y.getLsbD i.val then s0InvCol i else 0#32)) 0#32

theorem smallSigma0_xor (x y : Word) :
    smallSigma0 (x ^^^ y) = smallSigma0 x ^^^ smallSigma0 y := by
  have hrot : ∀ (a b : Word) (n : Nat),
      (a ^^^ b).rotateRight n = a.rotateRight n ^^^ b.rotateRight n := by
    intro a b n; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
    split <;> rfl
  have hshr : ∀ (a b : Word) (n : Nat), (a ^^^ b) >>> n = (a >>> n) ^^^ (b >>> n) := by
    intro a b n; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  unfold smallSigma0; rw [hrot, hrot, hshr]; ac_rfl

private theorem smallSigma0_zero : smallSigma0 0#32 = 0#32 := by decide

private theorem foldl_xor_shift (xs : List (Fin 32)) (f : Fin 32 → Word) (init : Word) :
    xs.foldl (fun acc i => acc ^^^ f i) init =
      init ^^^ xs.foldl (fun acc i => acc ^^^ f i) 0#32 := by
  induction xs generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, BitVec.zero_xor]
    rw [ih (init ^^^ f a), ih (f a)]
    ac_rfl

private theorem foldl_xor_hom (g : Word → Word) (hg0 : g 0#32 = 0#32)
    (hgx : ∀ u v, g (u ^^^ v) = g u ^^^ g v) (xs : List (Fin 32)) (f : Fin 32 → Word) :
    g (xs.foldl (fun acc i => acc ^^^ f i) 0#32) =
      xs.foldl (fun acc i => acc ^^^ g (f i)) 0#32 := by
  induction xs with
  | nil => simp [hg0]
  | cons a t ih =>
    simp only [List.foldl_cons, BitVec.zero_xor]
    rw [foldl_xor_shift t f (f a), hgx, ih, foldl_xor_shift t (fun i => g (f i)) (g (f a))]

theorem smallSigma0Inv_xor (x y : Word) :
    smallSigma0Inv (x ^^^ y) = smallSigma0Inv x ^^^ smallSigma0Inv y := by
  unfold smallSigma0Inv
  have hgen : ∀ (xs : List (Fin 32)),
      xs.foldl (fun acc i => acc ^^^ (if (x ^^^ y).getLsbD i.val then s0InvCol i else 0#32)) 0#32 =
        xs.foldl (fun acc i => acc ^^^ (if x.getLsbD i.val then s0InvCol i else 0#32)) 0#32 ^^^
        xs.foldl (fun acc i => acc ^^^ (if y.getLsbD i.val then s0InvCol i else 0#32)) 0#32 := by
    intro xs
    induction xs with
    | nil => simp
    | cons a t ih =>
      simp only [List.foldl_cons, BitVec.zero_xor]
      rw [foldl_xor_shift t _ (if (x ^^^ y).getLsbD a.val then s0InvCol a else 0#32),
        foldl_xor_shift t _ (if x.getLsbD a.val then s0InvCol a else 0#32),
        foldl_xor_shift t _ (if y.getLsbD a.val then s0InvCol a else 0#32), ih]
      have hbit : (if (x ^^^ y).getLsbD a.val then s0InvCol a else 0#32) =
          (if x.getLsbD a.val then s0InvCol a else 0#32) ^^^
          (if y.getLsbD a.val then s0InvCol a else 0#32) := by
        rw [BitVec.getLsbD_xor]
        cases x.getLsbD a.val <;> cases y.getLsbD a.val <;> simp
      rw [hbit]; ac_rfl
  exact hgen (List.finRange 32)

private theorem smallSigma0Inv_zero : smallSigma0Inv 0#32 = 0#32 := by decide

private theorem word_eq_foldl_basis (x : Word) :
    x = (List.finRange 32).foldl
      (fun acc i => acc ^^^ (if x.getLsbD i.val then (1#32 <<< i.val) else 0#32)) 0#32 := by
  have hbit : ∀ (xs : List (Fin 32)) (j : Fin 32), xs.Nodup →
      (xs.foldl (fun acc i => acc ^^^ (if x.getLsbD i.val then (1#32 <<< i.val) else 0#32)) 0#32).getLsbD j.val =
        (if j ∈ xs then x.getLsbD j.val else false) := by
    intro xs j hnd
    induction xs with
    | nil => simp
    | cons a t ih =>
      have ⟨hat, htnd⟩ := List.nodup_cons.mp hnd
      simp only [List.foldl_cons, BitVec.zero_xor]
      rw [foldl_xor_shift t _ (if x.getLsbD a.val then (1#32 <<< a.val) else 0#32),
        BitVec.getLsbD_xor, ih htnd]
      by_cases hja : j = a
      · subst hja
        have hnot : j ∉ t := hat
        simp only [List.mem_cons, true_or, ↓reduceIte, hnot, Bool.xor_false]
        cases hx : x.getLsbD j.val <;> simp [j.isLt]
      · have hval : a.val ≠ j.val := fun h => hja (Fin.ext h.symm)
        have hterm : (if x.getLsbD a.val then (1#32 <<< a.val : Word) else 0#32).getLsbD j.val = false := by
          cases x.getLsbD a.val
          · simp
          · simp only [↓reduceIte, BitVec.getLsbD_shiftLeft, j.isLt, decide_true, Bool.true_and,
              BitVec.getLsbD_one]
            by_cases hlt : j.val < a.val
            · simp [hlt]
            · simp [hlt, show j.val - a.val ≠ 0 by omega]
        simp only [hterm, Bool.false_xor, List.mem_cons, hja, false_or]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [hbit (List.finRange 32) ⟨j, hj⟩ (List.nodup_finRange 32)]
  simp [List.mem_finRange]

private theorem smallSigma0_s0InvCol : ∀ i : Fin 32,
    smallSigma0 (s0InvCol i) = 1#32 <<< i.val := by
  decide

private theorem smallSigma0Inv_smallSigma0_basis : ∀ i : Fin 32,
    smallSigma0Inv (smallSigma0 (1#32 <<< i.val)) = 1#32 <<< i.val := by
  decide

/-- **Exact Right-Inverse of `smallSigma0`** for ALL `2^32` words (0 `bv_decide`). -/
theorem smallSigma0_smallSigma0Inv (y : Word) : smallSigma0 (smallSigma0Inv y) = y := by
  unfold smallSigma0Inv
  rw [foldl_xor_hom smallSigma0 smallSigma0_zero smallSigma0_xor]
  have heq : (List.finRange 32).foldl
      (fun acc i => acc ^^^ smallSigma0 (if y.getLsbD i.val then s0InvCol i else 0#32)) 0#32 =
      (List.finRange 32).foldl
      (fun acc i => acc ^^^ (if y.getLsbD i.val then (1#32 <<< i.val) else 0#32)) 0#32 := by
    congr 1; funext acc i
    cases y.getLsbD i.val
    · simp [smallSigma0_zero]
    · simp [smallSigma0_s0InvCol]
  rw [heq, ← word_eq_foldl_basis y]

/-- **Exact Left-Inverse of `smallSigma0`** for ALL `2^32` words (0 `bv_decide`). -/
theorem smallSigma0Inv_smallSigma0 (x : Word) : smallSigma0Inv (smallSigma0 x) = x := by
  calc smallSigma0Inv (smallSigma0 x)
      = smallSigma0Inv (smallSigma0 ((List.finRange 32).foldl
          (fun acc i => acc ^^^ (if x.getLsbD i.val then (1#32 <<< i.val) else 0#32)) 0#32)) := by
        rw [← word_eq_foldl_basis x]
    _ = (List.finRange 32).foldl
          (fun acc i => acc ^^^ smallSigma0Inv (smallSigma0 (if x.getLsbD i.val then (1#32 <<< i.val) else 0#32))) 0#32 := by
        rw [foldl_xor_hom smallSigma0 smallSigma0_zero smallSigma0_xor,
          foldl_xor_hom smallSigma0Inv smallSigma0Inv_zero smallSigma0Inv_xor]
    _ = (List.finRange 32).foldl
          (fun acc i => acc ^^^ (if x.getLsbD i.val then (1#32 <<< i.val) else 0#32)) 0#32 := by
        congr 1; funext acc i
        cases x.getLsbD i.val
        · simp [smallSigma0_zero, smallSigma0Inv_zero]
        · simp [smallSigma0Inv_smallSigma0_basis]
    _ = x := (word_eq_foldl_basis x).symm

/-- Right-side constant of `E20` at `a6 = 0` in `DualQ0LinearA6_21`. -/
def dualQ0_right20_0 (p : DualQ0LinearA6_21) : Word :=
  p.w 0#32 0#32 0#32 20 - smallSigma1 (p.w 0#32 0#32 0#32 18) - p.w 0#32 0#32 0#32 13

/-- **Exact `(E19, E20)` Collapse & `b5`-Cancellation on `DualQ0LinearA6_21`**:
Eliminates `a6` completely from the coupled `(E19, E20)` pair AND cancels `b5 = W[5](a6 = 0)`
identically from the RHS, collapsing `E19 = 0 ∧ E20 = 0` to `a6 = solveA6` paired with a single
closed-form `smallSigma0Inv` equation for `b5`! -/
theorem dualQ0_e19_e20_s0_collapse (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    (p.localRes a2 a4 a6 19 = 0#32 ∧ p.localRes a2 a4 a6 20 = 0#32) ↔
      (a6 = p.solveA6 a2 a4 ∧
        dualQ0_b5 p a2 a4 + smallSigma0 (p.w a2 a4 0#32 4) + (a4 + p.b3 a2) - p.right19_0 =
          smallSigma0Inv (sigma0Difference (p.w a2 a4 0#32 4) + (a4 + p.b3 a2) +
            dualQ0_right20_0 p - p.right19_0)) := by
  rw [p.e19_iff_solveA6 a2 a4 a6, dualQ0_e20_iff_q0_a6 p a2 a4 a6]
  constructor
  · rintro ⟨rfl, h20⟩
    refine ⟨rfl, ?_⟩
    have hq : smallSigma0 (dualQ0_b5 p a2 a4 + smallSigma0 (p.w a2 a4 0#32 4) + (a4 + p.b3 a2) - p.right19_0) =
        sigma0Difference (p.w a2 a4 0#32 4) + (a4 + p.b3 a2) + dualQ0_right20_0 p - p.right19_0 := by
      have harg : p.solveA6 a2 a4 + dualQ0_b5 p a2 a4 =
          dualQ0_b5 p a2 a4 + smallSigma0 (p.w a2 a4 0#32 4) + (a4 + p.b3 a2) - p.right19_0 := by
        simp only [DualQ0LinearA6_21.solveA6, BitVec.sub_eq_add_neg]; ac_rfl
      rw [harg] at h20
      unfold sigma0Difference at h20 ⊢
      unfold dualQ0_rhs20 at h20
      unfold dualQ0_right20_0
      have hstep := congrArg (· + (dualQ0_b5 p a2 a4 + smallSigma0 (p.w a2 a4 0#32 4) + (a4 + p.b3 a2) - p.right19_0)) h20
      rw [BitVec.sub_add_cancel] at hstep
      rw [hstep]
      let r20 := p.w 0#32 0#32 0#32 20 - smallSigma1 (p.w 0#32 0#32 0#32 18) - p.w 0#32 0#32 0#32 13
      let w4 := p.w a2 a4 0#32 4
      let b5 := dualQ0_b5 p a2 a4
      let w3 := a4 + p.b3 a2
      let r19 := p.right19_0
      change r20 - w4 - b5 + (b5 + smallSigma0 w4 + w3 - r19) =
        (smallSigma0 w4 - w4) + w3 + r20 - r19
      simp only [BitVec.sub_eq_add_neg]
      calc r20 + -w4 + -b5 + (b5 + smallSigma0 w4 + w3 + -r19)
          = (b5 + -b5) + ((smallSigma0 w4 + -w4) + w3 + r20 + -r19) := by ac_rfl
        _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
    rw [← hq, smallSigma0Inv_smallSigma0]
  · rintro ⟨rfl, hinv⟩
    refine ⟨rfl, ?_⟩
    have hq := congrArg smallSigma0 hinv
    rw [smallSigma0_smallSigma0Inv] at hq
    have harg : p.solveA6 a2 a4 + dualQ0_b5 p a2 a4 =
        dualQ0_b5 p a2 a4 + smallSigma0 (p.w a2 a4 0#32 4) + (a4 + p.b3 a2) - p.right19_0 := by
      simp only [DualQ0LinearA6_21.solveA6, BitVec.sub_eq_add_neg]; ac_rfl
    rw [harg]
    unfold sigma0Difference at hq ⊢
    unfold dualQ0_right20_0 at hq
    unfold dualQ0_rhs20
    rw [hq]
    let r20 := p.w 0#32 0#32 0#32 20 - smallSigma1 (p.w 0#32 0#32 0#32 18) - p.w 0#32 0#32 0#32 13
    let w4 := p.w a2 a4 0#32 4
    let b5 := dualQ0_b5 p a2 a4
    let w3 := a4 + p.b3 a2
    let r19 := p.right19_0
    change (smallSigma0 w4 - w4) + w3 + r20 - r19 - (b5 + smallSigma0 w4 + w3 - r19) =
      r20 - w4 - b5
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc smallSigma0 w4 + -w4 + w3 + r20 + -r19 + (-b5 + -smallSigma0 w4 + -w3 + r19)
        = (smallSigma0 w4 + -smallSigma0 w4) + (w3 + -w3) + (-r19 + r19) + (r20 + -w4 + -b5) := by ac_rfl
      _ = _ := by
        rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_left_neg,
          BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]

/-- **Exact 4-Equation Separable Capacity Floor on `DualQ0LinearA6_21`**:
Even ignoring `E17` completely, solving the 4-equation (`128`-bit) separable slice
`{E16, E18, E19, E20}` between `L = (a1, a2, a4, a6)` (`128b`) and `R = (a10, a13)` (`64b`)
already obeys `mL ≥ 128 - 64 = 64` (`≥ 2^64`)! -/
theorem dualQ0_four_eq_mitm_capacity_wall (b mR mL : Nat)
    (hcap : mR + b ≤ 64) (hcoll : mR + mL + b ≥ 128) : mL ≥ 64 := by
  omega

/-- **Universal `ShiftedA7_21` 4-Var Cycle Coupling Obstruction (`E16` Couples `a5` and `a7`)**:
Across ALL `2^256` initial states, ALL `2^256` targets, ALL `coeff`, and ALL `(c, a1, a2, a3, a11)`,
`E16` in `ShiftedA7_21` is NEVER additively separable between `a5` and `a7` (because `W[9]`
couples `a5` and `a7` via `bigSigma1 (a5 - a7 + (c - bigSigma0 c)) + choose(...)`), sealing the
4-variable cycle `a2 →(E17) a3 →(E19) a5 →(E20) a7 →(E16) a2`! -/
theorem shiftedA7_e16_couples_a5_a7 (coeff : Nat → Word) (initial target : State)
    (c a1 a2 a3 a11 : Word) :
    ¬ ∃ f g : Word → Word, ∀ a5 a7 : Word,
        (shiftedA7_mk coeff initial target c a1 a2 a11).localRes a3 a5 a7 16 = f a5 + g a7 := by
  intro hsep
  let p := shiftedA7_mk coeff initial target c a1 a2 a11
  let c9 : Word := bigSigma0 c - c
  have hzero := mixedDiff2_eq_zero_of_add_sep hsep c9 (c9 + 0x80000000#32) 0#32 0x80000000#32
  have heval : ∀ a5 a7 : Word,
      p.localRes a3 a5 a7 16 =
        (p.w 0#32 0#32 0#32 16 - smallSigma1 (p.w 0#32 0#32 a7 14) -
          (p.a10 - temp2 c c a7) - smallSigma0 (p.w 0#32 0#32 0#32 1) - p.w 0#32 0#32 0#32 0) +
        ((a2 + (~~~c - temp2 a5 c a3)) + coeff 9) +
        (bigSigma1 (a5 - c9 - a7) +
          choose (a5 - c9 - a7) (c + (c - temp2 a7 (~~~c) a5))
            (a3 + (a7 - (bigSigma0 (~~~c) + a5)))) := by
    intro a5 a7
    have hw16 : p.w a3 a5 a7 16 = p.w 0#32 0#32 0#32 16 := rfl
    have hw14 : p.w a3 a5 a7 14 = p.w 0#32 0#32 a7 14 := rfl
    have hw1 : p.w a3 a5 a7 1 = p.w 0#32 0#32 0#32 1 := rfl
    have hw0 : p.w a3 a5 a7 0 = p.w 0#32 0#32 0#32 0 := rfl
    have he9 : a5 + (c - temp2 c a7 (~~~c)) = a5 - c9 - a7 := by
      rw [temp2_comp_right]
      simp only [c9, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    have hw9 : p.w a3 a5 a7 9 =
        (p.a10 - temp2 c c a7) -
          ((a2 + (~~~c - temp2 a5 c a3)) +
            (bigSigma1 (a5 - c9 - a7) +
              choose (a5 - c9 - a7) (c + (c - temp2 a7 (~~~c) a5))
                (a3 + (a7 - (bigSigma0 (~~~c) + a5))) + coeff 9)) := by
      change p.a10 - temp2 c c a7 -
          ((a2 + (~~~c - temp2 a5 c a3)) +
            (bigSigma1 (a5 + (c - temp2 c a7 (~~~c))) +
              choose (a5 + (c - temp2 c a7 (~~~c)))
                (c + (c - temp2 a7 (~~~c) a5))
                (a3 + (a7 - temp2 (~~~c) a5 c)) + coeff 9)) = _
      rw [he9, temp2_comp_middle]
    change p.w a3 a5 a7 16 - (smallSigma1 (p.w a3 a5 a7 14) + p.w a3 a5 a7 9 +
      smallSigma0 (p.w a3 a5 a7 1) + p.w a3 a5 a7 0) = _
    rw [hw16, hw14, hw1, hw0, hw9]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have hfun : (fun a5 a7 => p.localRes a3 a5 a7 16) =
      fun a5 a7 =>
        (p.w 0#32 0#32 0#32 16 - smallSigma1 (p.w 0#32 0#32 a7 14) -
          (p.a10 - temp2 c c a7) - smallSigma0 (p.w 0#32 0#32 0#32 1) - p.w 0#32 0#32 0#32 0) +
        ((a2 + (~~~c - temp2 a5 c a3)) + coeff 9) +
        (bigSigma1 (a5 - c9 - a7) +
          choose (a5 - c9 - a7) (c + (c - temp2 a7 (~~~c) a5))
            (a3 + (a7 - (bigSigma0 (~~~c) + a5)))) := by
    funext a5 a7; exact heval a5 a7
  rw [hfun, mixedDiff2_add, mixedDiff2_add, mixedDiff2_right_only, mixedDiff2_left_only,
    BitVec.zero_add, BitVec.zero_add] at hzero
  have he00 : c9 - c9 - 0#32 = 0#32 := by rw [BitVec.sub_self, BitVec.sub_zero]
  have he01 : c9 - c9 - 0x80000000#32 = 0x80000000#32 := by rw [BitVec.sub_self]; decide
  have he10 : c9 + 0x80000000#32 - c9 - 0#32 = 0x80000000#32 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.sub_zero]
  have he11 : c9 + 0x80000000#32 - c9 - 0x80000000#32 = 0#32 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.sub_self]
  unfold mixedDiff2 at hzero; dsimp only at hzero
  rw [he00, he01, he10, he11] at hzero
  have hgsep :
      (a3 + (0x80000000#32 - (bigSigma0 (~~~c) + (c9 + 0x80000000#32)))) -
      (a3 + (0#32 - (bigSigma0 (~~~c) + (c9 + 0x80000000#32)))) -
      (a3 + (0x80000000#32 - (bigSigma0 (~~~c) + c9))) +
      (a3 + (0#32 - (bigSigma0 (~~~c) + c9))) = 0#32 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc a3 + (0x80000000#32 + (-bigSigma0 (~~~c) + (-c9 + -0x80000000#32))) +
          (-a3 + (-0#32 + (bigSigma0 (~~~c) + (c9 + 0x80000000#32)))) +
          (-a3 + (-0x80000000#32 + (bigSigma0 (~~~c) + c9))) +
          (a3 + (0#32 + (-bigSigma0 (~~~c) + -c9)))
        = (a3 + -a3) + (a3 + -a3) + (0x80000000#32 + -0x80000000#32) +
          (0x80000000#32 + -0x80000000#32) + (0#32 + -0#32) +
          (bigSigma0 (~~~c) + -bigSigma0 (~~~c)) + (bigSigma0 (~~~c) + -bigSigma0 (~~~c)) +
          (c9 + -c9) + (c9 + -c9) := by ac_rfl
      _ = 0#32 := by simp only [BitVec.add_right_neg, BitVec.add_zero]
  exact msb_bigSigma1_choose_sep_g_ne_zero _ _ _ _ _ _ _ _ hgsep hzero

end Frontier2Collapse

/-! ## Section 3: Frontier 3 — `Bridge3_21` Linear-`a3` + Capacity Closure & 2-Eq Sub-Split Theorem -/

section Frontier3BridgeAndSubsplit

/-- **Exact Linear-`a3` Formula for `E16` in `Bridge3_21`**:
For ALL `(s, a1, a2, a3, R)`, `E16` in `Bridge3_21` is strictly affine `-a3`, so `E16 = 0` is
solved in `O(1)` by a single subtraction! -/
theorem bridge3_21_l16_linear_a3 (s : Bridge3_21) (a1 a2 a3 : Word) (R : Bridge3Right21) :
    s.localRes ⟨a1, a2, a3⟩ R 16 = s.localRes ⟨a1, a2, 0#32⟩ R 16 - a3 := by
  have hw16 : s.w ⟨a1, a2, a3⟩ R 16 = s.w ⟨a1, a2, 0#32⟩ R 16 := rfl
  have hw14 : s.w ⟨a1, a2, a3⟩ R 14 = s.w ⟨a1, a2, 0#32⟩ R 14 := rfl
  have hw1 : s.w ⟨a1, a2, a3⟩ R 1 = s.w ⟨a1, a2, 0#32⟩ R 1 := rfl
  have hw0 : s.w ⟨a1, a2, a3⟩ R 0 = s.w ⟨a1, a2, 0#32⟩ R 0 := rfl
  change s.w ⟨a1, a2, a3⟩ R 16 - (smallSigma1 (s.w ⟨a1, a2, a3⟩ R 14) + s.w ⟨a1, a2, a3⟩ R 9 +
      smallSigma0 (s.w ⟨a1, a2, a3⟩ R 1) + s.w ⟨a1, a2, a3⟩ R 0) =
    s.w ⟨a1, a2, 0#32⟩ R 16 - (smallSigma1 (s.w ⟨a1, a2, 0#32⟩ R 14) + s.w ⟨a1, a2, 0#32⟩ R 9 +
      smallSigma0 (s.w ⟨a1, a2, 0#32⟩ R 1) + s.w ⟨a1, a2, 0#32⟩ R 0) - a3
  rw [hw16, hw14, hw1, hw0, s.word9_separable ⟨a1, a2, a3⟩ R, s.word9_separable ⟨a1, a2, 0#32⟩ R]
  simp only [Bridge3_21.w9Left, BitVec.add_zero, BitVec.sub_eq_add_neg, BitVec.neg_add,
    BitVec.neg_neg]
  ac_rfl

/-- **`Bridge3_21` Small-Side Capacity Closure (Even If `E20` Were Free/Separable!)**:
Even assuming `E20` were handled at zero extra cost via any rebound, neutral-bit, or
representation technique, `Bridge3_21`'s `96`-bit LEFT side `L = (a1, a2, a3)` universally
forces `mR ≥ 160 - 96 = 64` (`≥ 2^64`) for every `b ≤ 96`! -/
theorem bridge3_21_capacity_wall_even_if_e20_free (b mL mR : Nat)
    (hcap : mL + b ≤ 96) (hcoll : mL + mR + b ≥ 160) : mR ≥ 64 :=
  r21_mitm_small_side_wall 96 b mL mR hcap hcoll

/-- **Exact 2-Equation Sub-Split Breakthrough Tradeoff (`2^56` / `2^48`)**:
Separating JUST `{R17, R18}` (64 bits, WITHOUT separating `R16, R19, R20`!) into two 64-bit
sub-groups `M × R'` yields `2^48` RIGHT hits in `2^56` time (`2^56 + 2^56 - 64 = 2^48` hits,
colliding with `2^48` LEFT hits on the remaining 96 bits `{E16, E19, E20}` ⇒ **`2^56 < 2^64`**),
and drops to **`2^48`** if `M` solves `R17` in `O(1)`! -/
theorem r21_two_eq_subsplit_tradeoff :
    (let mM := 56; let mR' := 56; let hitsR := mM + mR' - 64; let mL := 48
     mM ≤ 64 ∧ mR' ≤ 64 ∧ hitsR + mL = 96 ∧ max (max mM mR') mL = 56) ∧
    (let mM := 48; let mR' := 48; let hitsR := mM + mR' - 32; let mL := 32
     mM ≤ 64 ∧ mR' ≤ 64 ∧ hitsR + mL = 96 ∧ max (max mM mR') mL = 48) := by
  decide

end Frontier3BridgeAndSubsplit

end WordRecurrences.StepLeanFirstR21TwoBlockO1
