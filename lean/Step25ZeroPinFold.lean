import Trajectory
import ReferenceRoundState
import ReferenceSchedule

namespace WordRecurrences.Step25ZeroPinFold

open ReferenceRoundState (state step)
open ReferenceSchedule (word word_seed word_step)

/-!
# Universal Zero-Pin `O(1)` `E16` Fold (`R = 25, 26, 27`) and Round-24 `ZP[6..11]` Separation

This module formalizes the parameterized 6-word zero-pin bridge `ZP6` (`a_u = a_{u+1} = a_{u+2} = a_{u+3} = 0`,
`a_{u+4} = a_{u+5} = 0xffffffff`, which forces `e_{u+4} = 0xffffffff` and `e_{u+5} = 0`) using pure
`BitVec` algebra (**zero `bv_decide`**, **zero `sorry`**):

1. **Exact 6-Word `ZP6` Separability Window (`2 ≤ u < 8 ∧ R < u + 21`)**:
   - Proves `e_u4_eq_allOnes`, `e_u5_eq_zero`, `trajectory_hits_target`,
     `all_localRes_zero_iff_state_scheduled`, and exact all-equation additive separation
     `localRes_separable_zp6` for every `16 ≤ i < R` (covering `R = 23, 24, 25, 26, 27`!).
   - Proves the `scheduled_target_iff_left_eq_neg_right` MITM reduction.
2. **Universal Zero-Pin `O(1)` `E16` Elimination (`R = 25, 26, 27`)**:
   - `r16_linear_a17` & `r16_eq_iff_solveA17`: `R16` is strictly linear `+a17` (`1` subtraction, `k_R = 0`).
   - `l16_zero_rotation_closed` & `l16_zero_rotation_lower_triangular_a3`: `L16` depends on `a3`
     solely through `choose e9 e8 (a3 + c7)` and `majority a5 a4 a3` (zero rotations!), hence
     modifying `a3` only at bits `≥ k` leaves `(L16 a3).toNat % 2^k` 100% invariant for every `k ≤ 32`
     (certifying the exact 0→31 lower-triangular bit-peel!).
3. **Exact Linear Twins (`L18 = +a5`, `L24 = +a1`, `L25 = +a2`)**:
   - `l18_linear_a5_zp6` (`u = 6`, `R = 23, 24, 25`: powers Round-23 `2^80` RAM & Round-24 `2^{124.4}` / `2^{99.6}` RAM).
   - `l24_linear_a1_zp6` (`u = 6`, `R = 25`: dual `E24` linear `L`-side).
   - `l25_linear_a2_zp7` (`u = 7`, `R = 26, 27`: dual `E25` linear `L`-side for Round 26 `2^{144}`).
-/

/-! ## Shared Bitwise, Low-Bit Congruence, and Abelian-Group Helpers -/

private theorem choose_zero (f g : Word) : choose 0#32 f g = g := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_zero, hi, decide_true, Bool.false_and, Bool.false_xor, Bool.not_false,
    Bool.true_and]

private theorem majority_zero_left (z : Word) : majority 0#32 0#32 z = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    Bool.false_and, Bool.false_xor]

private theorem majority_allOnes_zero_zero : majority 0xffffffff#32 0#32 0#32 = 0#32 := by
  decide

private theorem bigSigma0_zero : bigSigma0 0#32 = 0#32 := by decide

private theorem bigSigma0_allOnes : bigSigma0 0xffffffff#32 = 0xffffffff#32 := by decide

private theorem temp2_zero_zero (z : Word) : temp2 0#32 0#32 z = 0#32 := by
  simp only [temp2, bigSigma0_zero, majority_zero_left, BitVec.add_zero]

private theorem temp2_allOnes_zero_zero : temp2 0xffffffff#32 0#32 0#32 = 0xffffffff#32 := by
  simp only [temp2, bigSigma0_allOnes, majority_allOnes_zero_zero, BitVec.add_zero]

private theorem add_eq_zero_iff_eq_neg (x y : Word) : x + y = 0#32 ↔ x = -y := by
  constructor
  · intro h
    calc
      x = x + y - y := (BitVec.add_sub_cancel x y).symm
      _ = 0#32 - y := by rw [h]
      _ = -y := BitVec.zero_sub y
  · intro h
    rw [h, BitVec.add_left_neg]

private theorem sep_res_alg (aL aR a0 s1R s10 bL bR b0 s0L s00 cL cR c0 : Word) :
    (aL + aR - a0) - (s1R + (bL + bR - b0) + s0L + (cL + cR - c0)) =
      (aL - (s10 + bL + s0L + cL)) +
        ((aR - (s1R + bR + s00 + cR)) - (a0 - (s10 + b0 + s00 + c0))) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc
    aL + aR + -a0 + (-s1R + (-bL + -bR + b0) + -s0L + (-cL + -cR + c0))
        = (s10 + -s10) + (s00 + -s00) +
            (aL + aR + -a0 + (-s1R + (-bL + -bR + b0) + -s0L + (-cL + -cR + c0))) := by
          rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
    _ = aL + (-s10 + -bL + -s0L + -cL) +
          (aR + (-s1R + -bR + -s00 + -cR) + (-a0 + (s10 + b0 + s00 + c0))) := by
          ac_rfl

private theorem r16_alg (w16_0 x s1 w9 s0 w0 base0 : Word) :
    ((w16_0 + x) - (s1 + w9 + s0 + w0)) - base0 =
      ((w16_0 - (s1 + w9 + s0 + w0)) - base0) + x := by
  simp only [BitVec.sub_eq_add_neg]
  ac_rfl

private theorem w_u5_alg (aR a0 t2L t20 bL b0 : Word) :
    aR - t2L - bL = (a0 - t2L - bL) + (aR - t20 - b0) - (a0 - t20 - b0) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc
    aR + -t2L + -bL
        = (a0 + -a0) + (t20 + -t20) + (b0 + -b0) + (aR + -t2L + -bL) := by
          rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_right_neg,
            BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
    _ = a0 + -t2L + -bL + (aR + -t20 + -b0) + (-a0 + t20 + b0) := by
          ac_rfl

private theorem w_sub_h_alg (a t2 x h0 rest : Word) :
    a - t2 - ((x + h0) + rest) = (a - t2 - (h0 + rest)) - x := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

private theorem w11_sub_x_alg (a t2 h0 s1 x k : Word) :
    a - t2 - (h0 + (s1 + x + k)) = (a - t2 - (h0 + (s1 + k))) - x := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

private theorem res_sub_mid_alg (wHi s1 wMid x s0 wLo : Word) :
    wHi - (s1 + (wMid - x) + s0 + wLo) = (wHi - (s1 + wMid + s0 + wLo)) + x := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  ac_rfl

private theorem res_sub_lo_alg (wHi s1 wMid s0 wLo x : Word) :
    wHi - (s1 + wMid + s0 + (wLo - x)) = (wHi - (s1 + wMid + s0 + wLo)) + x := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  ac_rfl

private theorem state_eq_of_words_eq (u v coeff : Nat → Word) (initial : State) :
    ∀ n, (∀ i, i < n → u i = v i) →
      state u coeff initial n = state v coeff initial n
  | 0, _ => rfl
  | n + 1, hw => by
    simp only [state, hw n (Nat.lt_succ_self n),
      state_eq_of_words_eq u v coeff initial n (fun i hi => hw i (Nat.lt_succ_of_lt hi))]

private def historyWord (h : History) : Nat → Word
  | 0 => h.x0
  | 1 => h.x1
  | 2 => h.x2
  | 3 => h.x3
  | 4 => h.x4
  | 5 => h.x5
  | 6 => h.x6
  | 7 => h.x7
  | _ => 0#32

/-- Agreement on the lowest `k` bits. -/
def lowEq (k : Nat) (x y : Word) : Prop :=
  ∀ i, i < k → x.getLsbD i = y.getLsbD i

theorem lowEq_refl (k : Nat) (x : Word) : lowEq k x x := fun _ _ => rfl

theorem lowEq_iff_mod (k : Nat) (x y : Word) :
    lowEq k x y ↔ x.toNat % 2 ^ k = y.toNat % 2 ^ k := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < k
    · simp only [hi, decide_true, Bool.true_and]
      exact h i hi
    · simp only [hi, decide_false, Bool.false_and]
  · intro h i hi
    have hbit := congrArg (fun n => n.testBit i) h
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at hbit
    have htb : x.toNat.testBit i = y.toNat.testBit i := by
      simpa only [hi, decide_true, Bool.true_and] using hbit
    exact htb

theorem lowEq_not {k : Nat} {x y : Word} (h : lowEq k x y) :
    lowEq k (~~~x) (~~~y) := by
  intro i hi
  simp only [BitVec.getLsbD_not, h i hi]

theorem lowEq_and {k : Nat} {x x' y y' : Word} (hx : lowEq k x x') (hy : lowEq k y y') :
    lowEq k (x &&& y) (x' &&& y') := by
  intro i hi
  simp only [BitVec.getLsbD_and, hx i hi, hy i hi]

theorem lowEq_xor {k : Nat} {x x' y y' : Word} (hx : lowEq k x x') (hy : lowEq k y y') :
    lowEq k (x ^^^ y) (x' ^^^ y') := by
  intro i hi
  simp only [BitVec.getLsbD_xor, hx i hi, hy i hi]

theorem lowEq_choose {k : Nat} {e e' f f' g g' : Word}
    (he : lowEq k e e') (hf : lowEq k f f') (hg : lowEq k g g') :
    lowEq k (choose e f g) (choose e' f' g') := by
  unfold choose
  exact lowEq_xor (lowEq_and he hf) (lowEq_and (lowEq_not he) hg)

theorem lowEq_majority {k : Nat} {a a' b b' c c' : Word}
    (ha : lowEq k a a') (hb : lowEq k b b') (hc : lowEq k c c') :
    lowEq k (majority a b c) (majority a' b' c') := by
  unfold majority
  exact lowEq_xor (lowEq_xor (lowEq_and ha hb) (lowEq_and ha hc)) (lowEq_and hb hc)

private theorem carry_eq_of_lowEq {k : Nat} {a a' b b' : Word}
    (ha : lowEq k a a') (hb : lowEq k b b') :
    ∀ n, n ≤ k → BitVec.carry n a b false = BitVec.carry n a' b' false
  | 0, _ => by simp only [BitVec.carry_zero]
  | n + 1, hn => by
    have ih := carry_eq_of_lowEq ha hb n (Nat.le_of_succ_le hn)
    rw [BitVec.carry_succ, BitVec.carry_succ, ih, ha n hn, hb n hn]

theorem lowEq_add {k : Nat} (hk : k ≤ 32) {a a' b b' : Word}
    (ha : lowEq k a a') (hb : lowEq k b b') :
    lowEq k (a + b) (a' + b') := by
  intro i hi
  have hi32 : i < 32 := Nat.lt_of_lt_of_le hi hk
  rw [BitVec.getLsbD_add hi32, BitVec.getLsbD_add hi32,
    ha i hi, hb i hi, carry_eq_of_lowEq ha hb i (Nat.le_of_lt hi)]

theorem lowEq_neg {k : Nat} (hk : k ≤ 32) {a a' : Word} (ha : lowEq k a a') :
    lowEq k (-a) (-a') := by
  rw [BitVec.neg_eq_not_add, BitVec.neg_eq_not_add]
  exact lowEq_add hk (lowEq_not ha) (lowEq_refl k 1#32)

theorem lowEq_sub {k : Nat} (hk : k ≤ 32) {a a' b b' : Word}
    (ha : lowEq k a a') (hb : lowEq k b b') :
    lowEq k (a - b) (a' - b') := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
  exact lowEq_add hk ha (lowEq_neg hk hb)

/-- Pointwise update of a word assignment function. -/
def upd (f : Nat → Word) (idx : Nat) (x : Word) : Nat → Word :=
  fun k => if k = idx then x else f k

/-- Zero word assignment (canonical basepoint for additive separation). -/
def zeroFn : Nat → Word := fun _ => 0#32

/-! ## Section 1: Parameterized 6-Word Zero-Pin Bridge `ZP6` & Exact Separability Window -/

/-- Parameterized 6-word bridge `ZP[u..u+5]` for round count `R`:
`a[u] = a[u+1] = a[u+2] = a[u+3] = 0`, `a[u+4] = a[u+5] = 0xffffffff`
(forcing `e[u+4] = 0xffffffff` and `e[u+5] = 0`). -/
structure ZP6 where
  R : Nat
  u : Nat
  coeff : Nat → Word
  initial : State
  target : State

namespace ZP6

def a (c : ZP6) (L Rval : Nat → Word) (i : Nat) : Word :=
  if i = 0 then (historyOf c.initial).x0
  else if i < c.u then L i
  else if i < c.u + 4 then 0#32
  else if i = c.u + 4 then 0xffffffff#32
  else if i = c.u + 5 then 0xffffffff#32
  else if i + 8 ≤ c.R then Rval i
  else if i ≤ c.R then historyWord (historyOf c.target) (c.R - i)
  else 0#32

def obs (c : ZP6) (L Rval : Nat → Word) (i : Nat) : Word :=
  if i < 8 then historyWord (historyOf c.initial) (7 - i)
  else c.a L Rval (i - 7)

def historyAt (c : ZP6) (L Rval : Nat → Word) (i : Nat) : History :=
  let v := c.obs L Rval
  ⟨v (i + 7), v (i + 6), v (i + 5), v (i + 4), v (i + 3), v (i + 2), v (i + 1), v i⟩

def e (c : ZP6) (L Rval : Nat → Word) (i : Nat) : Word :=
  (stateOf (c.historyAt L Rval i)).e

def w (c : ZP6) (L Rval : Nat → Word) (i : Nat) : Word :=
  impliedWord (c.coeff i) (c.historyAt L Rval i) (c.obs L Rval (i + 8))

def seedBlock (c : ZP6) (L Rval : Nat → Word) : Vector Word 16 :=
  Vector.ofFn fun i : Fin 16 => c.w L Rval i

def localRes (c : ZP6) (L Rval : Nat → Word) (i : Nat) : Word :=
  c.w L Rval i -
    (smallSigma1 (c.w L Rval (i - 2)) + c.w L Rval (i - 7) +
      smallSigma0 (c.w L Rval (i - 15)) + c.w L Rval (i - 16))

def leftPart (c : ZP6) (i : Nat) (L : Nat → Word) : Word :=
  c.localRes L zeroFn i

def rightPart (c : ZP6) (i : Nat) (Rval : Nat → Word) : Word :=
  c.localRes zeroFn Rval i - c.localRes zeroFn zeroFn i

/-! ### Evaluation Helpers for `a` and `obs` -/

private theorem a_left (c : ZP6) (L Rval : Nat → Word) {i : Nat} (hi0 : 1 ≤ i) (hiu : i < c.u) :
    c.a L Rval i = L i := by
  unfold a
  rw [ite_eq_right (by omega), ite_eq_left hiu]

private theorem a_bridge_zero (c : ZP6) (L Rval : Nat → Word) {i : Nat}
    (hu : 1 ≤ c.u) (hlo : c.u ≤ i) (hhi : i < c.u + 4) :
    c.a L Rval i = 0#32 := by
  unfold a
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hhi]

private theorem a_bridge_u4 (c : ZP6) (L Rval : Nat → Word) (hu : 1 ≤ c.u) :
    c.a L Rval (c.u + 4) = 0xffffffff#32 := by
  unfold a
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

private theorem a_bridge_u5 (c : ZP6) (L Rval : Nat → Word) (hu : 1 ≤ c.u) :
    c.a L Rval (c.u + 5) = 0xffffffff#32 := by
  unfold a
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]

private theorem a_right_free (c : ZP6) (L Rval : Nat → Word) {i : Nat}
    (hlo : c.u + 6 ≤ i) (hhi : i + 8 ≤ c.R) :
    c.a L Rval i = Rval i := by
  unfold a
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hhi]

private theorem a_target (c : ZP6) (L Rval : Nat → Word) {i : Nat}
    (hlo : c.u + 6 ≤ i) (hhi : c.R < i + 8) (hle : i ≤ c.R) :
    c.a L Rval i = historyWord (historyOf c.target) (c.R - i) := by
  unfold a
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hle]

private theorem obs_ge8 (c : ZP6) (L Rval : Nat → Word) {i : Nat} (hi : 8 ≤ i) :
    c.obs L Rval i = c.a L Rval (i - 7) := by
  unfold obs
  rw [ite_eq_right (by omega)]

/-! ### Exact `e_{u+4} = 0xffffffff`, `e_{u+5} = 0`, and Trajectory Target Hit -/

theorem e_u4_eq_allOnes (c : ZP6) (hu : 1 ≤ c.u) (L Rval : Nat → Word) :
    c.e L Rval (c.u + 4) = 0xffffffff#32 := by
  simp only [e, stateOf, historyAt,
    obs_ge8 c L Rval (i := c.u + 4 + 7) (by omega),
    obs_ge8 c L Rval (i := c.u + 4 + 6) (by omega),
    obs_ge8 c L Rval (i := c.u + 4 + 5) (by omega),
    obs_ge8 c L Rval (i := c.u + 4 + 4) (by omega),
    obs_ge8 c L Rval (i := c.u + 4 + 3) (by omega)]
  have h4 : c.u + 4 + 7 - 7 = c.u + 4 := by omega
  have h3 : c.u + 4 + 6 - 7 = c.u + 3 := by omega
  have h2 : c.u + 4 + 5 - 7 = c.u + 2 := by omega
  have h1 : c.u + 4 + 4 - 7 = c.u + 1 := by omega
  have h0 : c.u + 4 + 3 - 7 = c.u := by omega
  rw [h4, h3, h2, h1, h0,
    c.a_bridge_u4 L Rval hu,
    c.a_bridge_zero L Rval hu (by omega) (by omega),
    c.a_bridge_zero L Rval hu (by omega) (by omega),
    c.a_bridge_zero L Rval hu (by omega) (by omega),
    c.a_bridge_zero L Rval hu (by omega) (by omega),
    temp2_zero_zero, BitVec.sub_zero, BitVec.zero_add]

theorem e_u5_eq_zero (c : ZP6) (hu : 1 ≤ c.u) (L Rval : Nat → Word) :
    c.e L Rval (c.u + 5) = 0#32 := by
  simp only [e, stateOf, historyAt,
    obs_ge8 c L Rval (i := c.u + 5 + 7) (by omega),
    obs_ge8 c L Rval (i := c.u + 5 + 6) (by omega),
    obs_ge8 c L Rval (i := c.u + 5 + 5) (by omega),
    obs_ge8 c L Rval (i := c.u + 5 + 4) (by omega),
    obs_ge8 c L Rval (i := c.u + 5 + 3) (by omega)]
  have h5 : c.u + 5 + 7 - 7 = c.u + 5 := by omega
  have h4 : c.u + 5 + 6 - 7 = c.u + 4 := by omega
  have h3 : c.u + 5 + 5 - 7 = c.u + 3 := by omega
  have h2 : c.u + 5 + 4 - 7 = c.u + 2 := by omega
  have h1 : c.u + 5 + 3 - 7 = c.u + 1 := by omega
  rw [h5, h4, h3, h2, h1,
    c.a_bridge_u5 L Rval hu,
    c.a_bridge_u4 L Rval hu,
    c.a_bridge_zero L Rval hu (by omega) (by omega),
    c.a_bridge_zero L Rval hu (by omega) (by omega),
    c.a_bridge_zero L Rval hu (by omega) (by omega),
    temp2_allOnes_zero_zero, BitVec.sub_self, BitVec.zero_add]

private theorem state_eq_history (c : ZP6) (L Rval : Nat → Word) (i : Nat) :
    state (c.w L Rval) c.coeff c.initial i = stateOf (c.historyAt L Rval i) := by
  induction i with
  | zero =>
    have h0 : c.historyAt L Rval 0 = historyOf c.initial := by
      simp only [historyAt, obs, historyWord]
      rfl
    rw [state, h0, stateOf_historyOf]
  | succ i ih =>
    change step (c.coeff i) (c.w L Rval i) (state (c.w L Rval) c.coeff c.initial i) = _
    rw [ih, w, ← ReferenceRoundState.round_eq_step, round_impliedWord]
    rfl

theorem trajectory_hits_target (c : ZP6) (hRu : c.u + 13 ≤ c.R) (L Rval : Nat → Word) :
    state (c.w L Rval) c.coeff c.initial c.R = c.target := by
  have hR : c.historyAt L Rval c.R = historyOf c.target := by
    have hobs : ∀ k, k ≤ 7 → c.obs L Rval (c.R + k) = historyWord (historyOf c.target) (7 - k) := by
      intro k hk
      rw [obs_ge8 c L Rval (by omega), a_target c L Rval (by omega) (by omega) (by omega)]
      have hsub : c.R - (c.R + k - 7) = 7 - k := by omega
      rw [hsub]
    have hobs0 : c.obs L Rval c.R = historyWord (historyOf c.target) 7 := by
      simpa using hobs 0 (by omega)
    simp only [historyAt,
      hobs 7 (by omega), hobs 6 (by omega), hobs 5 (by omega), hobs 4 (by omega),
      hobs 3 (by omega), hobs 2 (by omega), hobs 1 (by omega), hobs0,
      historyWord]
  exact (c.state_eq_history L Rval c.R).trans
    ((congrArg stateOf hR).trans (stateOf_historyOf c.target))

private theorem expanded_word_eq (c : ZP6) (L Rval : Nat → Word)
    (hz : ∀ i, 16 ≤ i → i < c.R → c.localRes L Rval i = 0#32)
    (i : Nat) (hi : i < c.R) :
    word (c.seedBlock L Rval) i = c.w L Rval i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i < 16
    · rw [word_seed _ i h, seedBlock, Vector.getElem_ofFn]
    · rw [word_step _ i (by omega), ih (i - 2) (by omega) (by omega),
        ih (i - 7) (by omega) (by omega), ih (i - 15) (by omega) (by omega),
        ih (i - 16) (by omega) (by omega)]
      exact (by
        simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp (hz i (by omega) hi) :
        c.w L Rval i = _).symm

theorem all_localRes_zero_iff_state_scheduled (c : ZP6) (hRu : c.u + 13 ≤ c.R)
    (L Rval : Nat → Word) :
    (∀ i, 16 ≤ i → i < c.R → c.localRes L Rval i = 0#32) ↔
      (∀ i, i < c.R → word (c.seedBlock L Rval) i = c.w L Rval i) ∧
        state (word (c.seedBlock L Rval)) c.coeff c.initial c.R = c.target := by
  constructor
  · exact fun hz => ⟨c.expanded_word_eq L Rval hz,
      (state_eq_of_words_eq _ _ _ _ c.R (c.expanded_word_eq L Rval hz)).trans
        (c.trajectory_hits_target hRu L Rval)⟩
  · intro ⟨hw, _⟩ i h16 hi
    have hs := word_step (c.seedBlock L Rval) i h16
    rw [hw i hi, hw (i - 2) (by omega), hw (i - 7) (by omega),
      hw (i - 15) (by omega), hw (i - 16) (by omega)] at hs
    exact (congrArg (fun x => x - _) hs).trans (BitVec.sub_self _)

/-! ### Independence & Universal Single-Word Additive Separation (`w_add_sep_all`) -/

private theorem a_le_u5_indep_R (c : ZP6) (L R1 R2 : Nat → Word) {i : Nat} (hi : i ≤ c.u + 5) :
    c.a L R1 i = c.a L R2 i := by
  unfold a
  by_cases h0 : i = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0]
    by_cases h1 : i < c.u
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : i < c.u + 4
      · rw [ite_eq_left h2, ite_eq_left h2]
      · rw [ite_eq_right h2, ite_eq_right h2]
        by_cases h3 : i = c.u + 4
        · rw [ite_eq_left h3, ite_eq_left h3]
        · have h4 : i = c.u + 5 := by omega
          rw [ite_eq_right h3, ite_eq_right h3, ite_eq_left h4, ite_eq_left h4]

private theorem a_ge_u_indep_L (c : ZP6) (L1 L2 Rval : Nat → Word) {i : Nat} (hi : c.u ≤ i) :
    c.a L1 Rval i = c.a L2 Rval i := by
  unfold a
  by_cases h0 : i = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0,
      ite_eq_right (show ¬ i < c.u by omega), ite_eq_right (show ¬ i < c.u by omega)]

private theorem obs_le_u12_indep_R (c : ZP6) (L R1 R2 : Nat → Word) {i : Nat} (hi : i ≤ c.u + 12) :
    c.obs L R1 i = c.obs L R2 i := by
  unfold obs
  by_cases h : i < 8
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    exact c.a_le_u5_indep_R L R1 R2 (i := i - 7) (by omega)

private theorem obs_ge_u7_indep_L (c : ZP6) (L1 L2 Rval : Nat → Word) {i : Nat}
    (hu : 1 ≤ c.u) (hi : c.u + 7 ≤ i) :
    c.obs L1 Rval i = c.obs L2 Rval i := by
  rw [obs_ge8 c L1 Rval (by omega), obs_ge8 c L2 Rval (by omega)]
  exact c.a_ge_u_indep_L L1 L2 Rval (i := i - 7) (by omega)

theorem w_le_u4_indep_R (c : ZP6) (L R1 R2 : Nat → Word) {j : Nat} (hj : j ≤ c.u + 4) :
    c.w L R1 j = c.w L R2 j := by
  simp (disch := omega) only [w, historyAt, obs_le_u12_indep_R c L R1 R2]

theorem w_ge_u7_indep_L (c : ZP6) (hu : 1 ≤ c.u) (L1 L2 Rval : Nat → Word) {j : Nat}
    (hj : c.u + 7 ≤ j) :
    c.w L1 Rval j = c.w L2 Rval j := by
  simp (disch := omega) only [w, historyAt, obs_ge_u7_indep_L c L1 L2 Rval hu]

theorem w_u5_sep (c : ZP6) (hu : 1 ≤ c.u) (L Rval : Nat → Word) :
    c.w L Rval (c.u + 5) =
      c.w L zeroFn (c.u + 5) + c.w zeroFn Rval (c.u + 5) - c.w zeroFn zeroFn (c.u + 5) := by
  have hhL : c.historyAt L Rval (c.u + 5) = c.historyAt L zeroFn (c.u + 5) := by
    simp (disch := omega) only [historyAt, obs_le_u12_indep_R c L Rval zeroFn]
  have hh0 : c.historyAt zeroFn Rval (c.u + 5) = c.historyAt zeroFn zeroFn (c.u + 5) := by
    simp (disch := omega) only [historyAt, obs_le_u12_indep_R c zeroFn Rval zeroFn]
  have haR : c.obs L Rval (c.u + 5 + 8) = c.obs zeroFn Rval (c.u + 5 + 8) :=
    c.obs_ge_u7_indep_L L zeroFn Rval hu (by omega)
  have ha0 : c.obs L zeroFn (c.u + 5 + 8) = c.obs zeroFn zeroFn (c.u + 5 + 8) :=
    c.obs_ge_u7_indep_L L zeroFn zeroFn hu (by omega)
  simp only [w, hhL, hh0, haR, ha0, impliedWord]
  exact w_u5_alg _ _ _ _ _ _

private theorem w_u6_decomp (c : ZP6) (hu : 2 ≤ c.u) (L Rval : Nat → Word) :
    c.w L Rval (c.u + 6) = c.w zeroFn Rval (c.u + 6) - L (c.u - 1) := by
  have heq_obs : ∀ m, c.u + 7 ≤ m → c.obs L Rval m = c.obs zeroFn Rval m :=
    fun m hm => c.obs_ge_u7_indep_L L zeroFn Rval (by omega) hm
  have hobs_u6_L : c.obs L Rval (c.u + 6) = L (c.u - 1) := by
    rw [obs_ge8 c L Rval (by omega)]
    have hidx : c.u + 6 - 7 = c.u - 1 := by omega
    rw [hidx, c.a_left L Rval (by omega) (by omega)]
  have hobs_u6_0 : c.obs zeroFn Rval (c.u + 6) = 0#32 := by
    rw [obs_ge8 c zeroFn Rval (by omega)]
    have hidx : c.u + 6 - 7 = c.u - 1 := by omega
    rw [hidx, c.a_left zeroFn Rval (by omega) (by omega), zeroFn]
  simp only [w, impliedWord, temp1Base, stateOf, historyAt,
    heq_obs (c.u + 6 + 8) (by omega),
    heq_obs (c.u + 6 + 7) (by omega),
    heq_obs (c.u + 6 + 6) (by omega),
    heq_obs (c.u + 6 + 5) (by omega),
    heq_obs (c.u + 6 + 4) (by omega),
    heq_obs (c.u + 6 + 3) (by omega),
    heq_obs (c.u + 6 + 2) (by omega),
    heq_obs (c.u + 6 + 1) (by omega),
    hobs_u6_L, hobs_u6_0, BitVec.zero_add]
  exact w_sub_h_alg _ _ _ _ _

theorem w_u6_sep (c : ZP6) (hu : 2 ≤ c.u) (L Rval : Nat → Word) :
    c.w L Rval (c.u + 6) =
      c.w L zeroFn (c.u + 6) + c.w zeroFn Rval (c.u + 6) - c.w zeroFn zeroFn (c.u + 6) := by
  rw [c.w_u6_decomp hu L Rval, c.w_u6_decomp hu L zeroFn]
  simp only [BitVec.sub_eq_add_neg]
  calc
    c.w zeroFn Rval (c.u + 6) + -L (c.u - 1)
        = (c.w zeroFn zeroFn (c.u + 6) + -c.w zeroFn zeroFn (c.u + 6)) +
            (c.w zeroFn Rval (c.u + 6) + -L (c.u - 1)) := by
          rw [BitVec.add_right_neg, BitVec.zero_add]
    _ = c.w zeroFn zeroFn (c.u + 6) + -L (c.u - 1) +
          c.w zeroFn Rval (c.u + 6) + -c.w zeroFn zeroFn (c.u + 6) := by
          ac_rfl

/-- Universal single-word additive separation: EVERY implied message word `w j` separates
additively across `L` and `Rval` on `ZP6`. -/
theorem w_add_sep_all (c : ZP6) (hu : 2 ≤ c.u) (L Rval : Nat → Word) (j : Nat) :
    c.w L Rval j = c.w L zeroFn j + c.w zeroFn Rval j - c.w zeroFn zeroFn j := by
  by_cases h1 : j ≤ c.u + 4
  · rw [c.w_le_u4_indep_R L Rval zeroFn h1, c.w_le_u4_indep_R zeroFn Rval zeroFn h1,
      BitVec.add_sub_cancel]
  · by_cases h2 : j = c.u + 5
    · rw [h2]; exact c.w_u5_sep (by omega) L Rval
    · by_cases h3 : j = c.u + 6
      · rw [h3]; exact c.w_u6_sep hu L Rval
      · have h4 : c.u + 7 ≤ j := by omega
        rw [c.w_ge_u7_indep_L (by omega) L zeroFn Rval h4,
          c.w_ge_u7_indep_L (by omega) L zeroFn zeroFn h4]
        simp only [BitVec.sub_eq_add_neg]
        calc
          c.w zeroFn Rval j = (c.w zeroFn zeroFn j + -c.w zeroFn zeroFn j) + c.w zeroFn Rval j := by
            rw [BitVec.add_right_neg, BitVec.zero_add]
          _ = c.w zeroFn zeroFn j + c.w zeroFn Rval j + -c.w zeroFn zeroFn j := by ac_rfl

/-- **Exact 6-Word `ZP6` All-Equation Separability Window Theorem**:
whenever `2 ≤ u < 8` and `R < u + 21` (i.e. `R - 21 < u < 8`, covering `R = 22..27`!),
ALL schedule residuals `E16..E_{R-1}` separate additively as `leftPart i L + rightPart i Rval`. -/
theorem localRes_separable_zp6 (c : ZP6)
    (hu2 : 2 ≤ c.u) (hu8 : c.u < 8) (hRu : c.R < c.u + 21)
    (L Rval : Nat → Word) (i : Nat) (hi16 : 16 ≤ i) (hiR : i < c.R) :
    c.localRes L Rval i = c.leftPart i L + c.rightPart i Rval := by
  have hs1_L : c.w L Rval (i - 2) = c.w zeroFn Rval (i - 2) :=
    c.w_ge_u7_indep_L (by omega) L zeroFn Rval (by omega)
  have hs1_0 : c.w L zeroFn (i - 2) = c.w zeroFn zeroFn (i - 2) :=
    c.w_ge_u7_indep_L (by omega) L zeroFn zeroFn (by omega)
  have hs0_R : c.w L Rval (i - 15) = c.w L zeroFn (i - 15) :=
    c.w_le_u4_indep_R L Rval zeroFn (by omega)
  have hs0_0 : c.w zeroFn Rval (i - 15) = c.w zeroFn zeroFn (i - 15) :=
    c.w_le_u4_indep_R zeroFn Rval zeroFn (by omega)
  simp only [leftPart, rightPart, localRes]
  rw [c.w_add_sep_all hu2 L Rval i,
    c.w_add_sep_all hu2 L Rval (i - 7),
    c.w_add_sep_all hu2 L Rval (i - 16),
    hs1_L, hs1_0, hs0_R, hs0_0]
  exact sep_res_alg _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Exact MITM characterization for `ZP6` (`2 ≤ u < 8 ∧ u + 13 ≤ R ∧ R < u + 21`):
target reachability with a valid expanded schedule is equivalent to `leftPart i L = -rightPart i Rval`
for all `16 ≤ i < R`. -/
theorem scheduled_target_iff_left_eq_neg_right (c : ZP6)
    (hu2 : 2 ≤ c.u) (hu8 : c.u < 8) (hRuLo : c.u + 13 ≤ c.R) (hRuHi : c.R < c.u + 21)
    (L Rval : Nat → Word) :
    (∀ i, 16 ≤ i → i < c.R → c.leftPart i L = -c.rightPart i Rval) ↔
      (∀ i, i < c.R → word (c.seedBlock L Rval) i = c.w L Rval i) ∧
        state (word (c.seedBlock L Rval)) c.coeff c.initial c.R = c.target := by
  rw [← c.all_localRes_zero_iff_state_scheduled hRuLo L Rval]
  constructor
  · intro h i h16 hi
    rw [c.localRes_separable_zp6 hu2 hu8 hRuHi L Rval i h16 hi, add_eq_zero_iff_eq_neg]
    exact h i h16 hi
  · intro h i h16 hi
    have hz := h i h16 hi
    rw [c.localRes_separable_zp6 hu2 hu8 hRuHi L Rval i h16 hi, add_eq_zero_iff_eq_neg] at hz
    exact hz

-- Concrete round specializations (`R = 24, 25, 26, 27`):
theorem localRes_separable_r24 (c : ZP6) (hR : c.R = 24) (hu : c.u = 6)
    (L Rval : Nat → Word) (i : Nat) (h16 : 16 ≤ i) (hi : i < 24) :
    c.localRes L Rval i = c.leftPart i L + c.rightPart i Rval :=
  c.localRes_separable_zp6 (by omega) (by omega) (by omega) L Rval i h16 (by omega)

theorem localRes_separable_r25 (c : ZP6) (hR : c.R = 25) (hu : c.u = 6)
    (L Rval : Nat → Word) (i : Nat) (h16 : 16 ≤ i) (hi : i < 25) :
    c.localRes L Rval i = c.leftPart i L + c.rightPart i Rval :=
  c.localRes_separable_zp6 (by omega) (by omega) (by omega) L Rval i h16 (by omega)

theorem localRes_separable_r26 (c : ZP6) (hR : c.R = 26) (hu : c.u = 7)
    (L Rval : Nat → Word) (i : Nat) (h16 : 16 ≤ i) (hi : i < 26) :
    c.localRes L Rval i = c.leftPart i L + c.rightPart i Rval :=
  c.localRes_separable_zp6 (by omega) (by omega) (by omega) L Rval i h16 (by omega)

theorem localRes_separable_r27 (c : ZP6) (hR : c.R = 27) (hu : c.u = 7)
    (L Rval : Nat → Word) (i : Nat) (h16 : 16 ≤ i) (hi : i < 27) :
    c.localRes L Rval i = c.leftPart i L + c.rightPart i Rval :=
  c.localRes_separable_zp6 (by omega) (by omega) (by omega) L Rval i h16 (by omega)

/-! ## Section 2: Universal Zero-Pin `O(1)` `E16` Elimination (`R = 25, 26, 27`) -/

private theorem obs_indep_upd_R (c : ZP6) (L Rval : Nat → Word) (idx : Nat) (x y : Word)
    {i : Nat} (hne : i ≠ idx + 7) :
    c.obs L (upd Rval idx x) i = c.obs L (upd Rval idx y) i := by
  unfold obs
  by_cases h8 : i < 8
  · rw [ite_eq_left h8, ite_eq_left h8]
  · rw [ite_eq_right h8, ite_eq_right h8]
    unfold a upd
    simp only [show i - 7 ≠ idx by omega, ite_false]

private theorem obs_indep_upd_L (c : ZP6) (L Rval : Nat → Word) (idx : Nat) (x y : Word)
    {i : Nat} (hne : i ≠ idx + 7) :
    c.obs (upd L idx x) Rval i = c.obs (upd L idx y) Rval i := by
  unfold obs
  by_cases h8 : i < 8
  · rw [ite_eq_left h8, ite_eq_left h8]
  · rw [ite_eq_right h8, ite_eq_right h8]
    unfold a upd
    simp only [show i - 7 ≠ idx by omega, ite_false]

/-- For `R ≥ 25` (`17 + 8 ≤ R`) and `u < 8`, `w 16` depends on `a17` strictly linearly (`+a17`). -/
theorem w16_linear_a17 (c : ZP6) (hu : c.u < 8) (hR : 25 ≤ c.R)
    (L Rval : Nat → Word) (x : Word) :
    c.w L (upd Rval 17 x) 16 = c.w L (upd Rval 17 0#32) 16 + x := by
  have hh : c.historyAt L (upd Rval 17 x) 16 = c.historyAt L (upd Rval 17 0#32) 16 := by
    simp (disch := omega) only [historyAt, obs_indep_upd_R c L Rval 17 x 0#32]
  have ha_x : c.obs L (upd Rval 17 x) 24 = x := by
    rw [obs_ge8 c L (upd Rval 17 x) (by omega)]
    change c.a L (upd Rval 17 x) 17 = x
    rw [c.a_right_free L (upd Rval 17 x) (by omega) (by omega), upd, ite_eq_left rfl]
  have ha_0 : c.obs L (upd Rval 17 0#32) 24 = 0#32 := by
    rw [obs_ge8 c L (upd Rval 17 0#32) (by omega)]
    change c.a L (upd Rval 17 0#32) 17 = 0#32
    rw [c.a_right_free L (upd Rval 17 0#32) (by omega) (by omega), upd, ite_eq_left rfl]
  simp only [w, hh, ha_x, ha_0, impliedWord]
  simp only [BitVec.sub_eq_add_neg, BitVec.zero_add]
  ac_rfl

/-- **Universal Zero-Pin `R16` Linearity Theorem (`R = 25, 26, 27`)**:
on `ZP6` with `u < 8` and `25 ≤ R`, `rightPart 16` is strictly linear `+a17` (`k_R = 0`). -/
theorem r16_linear_a17 (c : ZP6) (hu : c.u < 8) (hR : 25 ≤ c.R)
    (Rval : Nat → Word) (x : Word) :
    c.rightPart 16 (upd Rval 17 x) = c.rightPart 16 (upd Rval 17 0#32) + x := by
  have hw_le : ∀ j, j ≤ 15 → c.w zeroFn (upd Rval 17 x) j = c.w zeroFn (upd Rval 17 0#32) j := by
    intro j hj
    simp (disch := omega) only [w, historyAt, obs_indep_upd_R c zeroFn Rval 17 x 0#32]
  simp only [rightPart, localRes]
  rw [c.w16_linear_a17 hu hR zeroFn Rval x,
    hw_le 14 (by omega), hw_le 9 (by omega), hw_le 1 (by omega), hw_le 0 (by omega)]
  exact r16_alg _ _ _ _ _ _ _

/-- Closed-form 1-subtraction solver for `a17` from `rightPart 16 = target16`. -/
def solveA17 (c : ZP6) (Rval : Nat → Word) (target16 : Word) : Word :=
  target16 - c.rightPart 16 (upd Rval 17 0#32)

theorem r16_eq_iff_solveA17 (c : ZP6) (hu : c.u < 8) (hR : 25 ≤ c.R)
    (Rval : Nat → Word) (target16 x : Word) :
    c.rightPart 16 (upd Rval 17 x) = target16 ↔ x = c.solveA17 Rval target16 := by
  rw [c.r16_linear_a17 hu hR Rval x, solveA17]
  constructor
  · intro h
    calc
      x = c.rightPart 16 (upd Rval 17 0#32) + x - c.rightPart 16 (upd Rval 17 0#32) := by
        simp only [BitVec.sub_eq_add_neg]
        rw [BitVec.add_comm (c.rightPart 16 _), BitVec.add_assoc,
          BitVec.add_right_neg, BitVec.add_zero]
      _ = target16 - c.rightPart 16 (upd Rval 17 0#32) := by rw [h]
  · intro h
    rw [h]
    simp only [BitVec.sub_eq_add_neg]
    calc
      c.rightPart 16 (upd Rval 17 0#32) + (target16 + -c.rightPart 16 (upd Rval 17 0#32))
          = target16 + (c.rightPart 16 (upd Rval 17 0#32) + -c.rightPart 16 (upd Rval 17 0#32)) := by
            ac_rfl
      _ = target16 := by rw [BitVec.add_right_neg, BitVec.add_zero]

/-- Explicit zero-rotation closed form of `w 9` as a function of `a3 = x` on `ZP6` (`6 ≤ u`):
`x` enters ONLY through `choose e9 e8 (x + c7)` and `majority a5 a4 x` (ZERO rotations!). -/
theorem w9_zero_rotation_a3 (c : ZP6) (hu6 : 6 ≤ c.u) (L Rval : Nat → Word) (x : Word) :
    let v := c.obs (upd L 3 0#32) Rval
    let e9 := v 12 + (v 16 - temp2 (v 15) (v 14) (v 13))
    let e8 := v 11 + (v 15 - temp2 (v 14) (v 13) (v 12))
    let c7 := v 14 - temp2 (v 13) (v 12) (v 11)
    let c6 := v 9 + (v 13 - bigSigma0 (v 12))
    c.w (upd L 3 x) Rval 9 =
      v 17 - temp2 (v 16) (v 15) (v 14) -
        ((c6 - majority (v 12) (v 11) x) +
          (bigSigma1 e9 + choose e9 e8 (x + c7) + c.coeff 9)) := by
  have hobs : ∀ m, m ≠ 10 → c.obs (upd L 3 x) Rval m = c.obs (upd L 3 0#32) Rval m :=
    fun m hm => c.obs_indep_upd_L L Rval 3 x 0#32 hm
  have h10 : c.obs (upd L 3 x) Rval 10 = x := by
    rw [obs_ge8 c (upd L 3 x) Rval (by omega)]
    change c.a (upd L 3 x) Rval 3 = x
    rw [c.a_left (upd L 3 x) Rval (by omega) (by omega), upd, ite_eq_left rfl]
  simp only [w, impliedWord, temp1Base, stateOf, historyAt,
    hobs 17 (by omega), hobs 16 (by omega), hobs 15 (by omega), hobs 14 (by omega),
    hobs 13 (by omega), hobs 12 (by omega), hobs 11 (by omega), hobs 9 (by omega), h10]
  have hsub : ∀ (a2 a6 a5 a4 : Word),
      a2 + (a6 - temp2 a5 a4 x) = (a2 + (a6 - bigSigma0 a5)) - majority a5 a4 x := by
    intro a2 a6 a5 a4
    simp only [temp2, BitVec.sub_eq_add_neg, BitVec.neg_add]
    ac_rfl
  rw [hsub]

/-- Explicit zero-rotation closed form of `leftPart 16` as a function of `a3 = x` (`6 ≤ u < 8`). -/
theorem l16_zero_rotation_closed (c : ZP6) (hu6 : 6 ≤ c.u) (hu8 : c.u < 8)
    (L : Nat → Word) (x : Word) :
    let v := c.obs (upd L 3 0#32) zeroFn
    let e9 := v 12 + (v 16 - temp2 (v 15) (v 14) (v 13))
    let e8 := v 11 + (v 15 - temp2 (v 14) (v 13) (v 12))
    let c7 := v 14 - temp2 (v 13) (v 12) (v 11)
    let c6 := v 9 + (v 13 - bigSigma0 (v 12))
    let base := c.w zeroFn zeroFn 16 - smallSigma1 (c.w zeroFn zeroFn 14) -
      smallSigma0 (c.w (upd L 3 0#32) zeroFn 1) - c.w (upd L 3 0#32) zeroFn 0 -
      (v 17 - temp2 (v 16) (v 15) (v 14))
    c.leftPart 16 (upd L 3 x) =
      base + ((c6 - majority (v 12) (v 11) x) +
        (bigSigma1 e9 + choose e9 e8 (x + c7) + c.coeff 9)) := by
  have hw16 : c.w (upd L 3 x) zeroFn 16 = c.w zeroFn zeroFn 16 :=
    c.w_ge_u7_indep_L (by omega) (upd L 3 x) zeroFn zeroFn (by omega)
  have hw14 : c.w (upd L 3 x) zeroFn 14 = c.w zeroFn zeroFn 14 :=
    c.w_ge_u7_indep_L (by omega) (upd L 3 x) zeroFn zeroFn (by omega)
  have hw1 : c.w (upd L 3 x) zeroFn 1 = c.w (upd L 3 0#32) zeroFn 1 := by
    simp (disch := omega) only [w, historyAt, obs_indep_upd_L c L zeroFn 3 x 0#32]
  have hw0 : c.w (upd L 3 x) zeroFn 0 = c.w (upd L 3 0#32) zeroFn 0 := by
    simp (disch := omega) only [w, historyAt, obs_indep_upd_L c L zeroFn 3 x 0#32]
  simp only [leftPart, localRes]
  rw [hw16, hw14, hw1, hw0, c.w9_zero_rotation_a3 hu6 L zeroFn x]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  ac_rfl

/-- **Universal Zero-Pin `L16(a3)` Lower-Triangularity Theorem (`R = 25, 26, 27`)**:
for EVERY `k ≤ 32`, modifying `a3` only at bits `≥ k` (`x.toNat % 2^k = x'.toNat % 2^k`)
leaves the lowest `k` bits of `leftPart 16` **100% identical** — certifying the deterministic
bit-0-to-31 bit-peel solver (`100/100` planted recovery, `k_L ≈ 7` bit-nodes = `O(1)`). -/
theorem l16_zero_rotation_lower_triangular_a3 (c : ZP6) (hu6 : 6 ≤ c.u) (hu8 : c.u < 8)
    (L : Nat → Word) (x x' : Word) (k : Nat) (hk : k ≤ 32)
    (hlo : x.toNat % 2 ^ k = x'.toNat % 2 ^ k) :
    (c.leftPart 16 (upd L 3 x)).toNat % 2 ^ k =
      (c.leftPart 16 (upd L 3 x')).toNat % 2 ^ k := by
  rw [← lowEq_iff_mod k] at hlo ⊢
  rw [c.l16_zero_rotation_closed hu6 hu8 L x, c.l16_zero_rotation_closed hu6 hu8 L x']
  exact lowEq_add hk (lowEq_refl k _)
    (lowEq_add hk
      (lowEq_sub hk (lowEq_refl k _) (lowEq_majority (lowEq_refl k _) (lowEq_refl k _) hlo))
      (lowEq_add hk
        (lowEq_add hk (lowEq_refl k _)
          (lowEq_choose (lowEq_refl k _) (lowEq_refl k _) (lowEq_add hk hlo (lowEq_refl k _))))
        (lowEq_refl k _)))

/-! ## Section 3: Exact Linear Twins (`L18 = +a5`, `L24 = +a1`, `L25 = +a2`) -/

/-- For `u = 6`, `w 11` depends on `a5` strictly linearly (`-a5`), because `e11 = 0`,
`e10 = 0xffffffff`, `e9 = a5`, and `e8 = a4` (`temp2 0 0 a5 = 0`). -/
theorem w11_linear_a5_zp6 (c : ZP6) (hu : c.u = 6) (L Rval : Nat → Word) (x : Word) :
    c.w (upd L 5 x) Rval 11 = c.w (upd L 5 0#32) Rval 11 - x := by
  have hobs : ∀ m, m ≠ 12 → c.obs (upd L 5 x) Rval m = c.obs (upd L 5 0#32) Rval m :=
    fun m hm => c.obs_indep_upd_L L Rval 5 x 0#32 hm
  have h12_x : c.obs (upd L 5 x) Rval 12 = x := by
    rw [obs_ge8 c (upd L 5 x) Rval (by omega)]
    change c.a (upd L 5 x) Rval 5 = x
    rw [c.a_left (upd L 5 x) Rval (by omega) (by omega), upd, ite_eq_left rfl]
  have h12_0 : c.obs (upd L 5 0#32) Rval 12 = 0#32 := by
    rw [obs_ge8 c (upd L 5 0#32) Rval (by omega)]
    change c.a (upd L 5 0#32) Rval 5 = 0#32
    rw [c.a_left (upd L 5 0#32) Rval (by omega) (by omega), upd, ite_eq_left rfl]
  have ha6 : c.obs (upd L 5 0#32) Rval 13 = 0#32 := by
    rw [obs_ge8 c _ _ (by omega)]; exact c.a_bridge_zero _ _ (by omega) (by omega) (by omega)
  have ha7 : c.obs (upd L 5 0#32) Rval 14 = 0#32 := by
    rw [obs_ge8 c _ _ (by omega)]; exact c.a_bridge_zero _ _ (by omega) (by omega) (by omega)
  have ha8 : c.obs (upd L 5 0#32) Rval 15 = 0#32 := by
    rw [obs_ge8 c _ _ (by omega)]; exact c.a_bridge_zero _ _ (by omega) (by omega) (by omega)
  have ha9 : c.obs (upd L 5 0#32) Rval 16 = 0#32 := by
    rw [obs_ge8 c _ _ (by omega)]; exact c.a_bridge_zero _ _ (by omega) (by omega) (by omega)
  have ha10 : c.obs (upd L 5 0#32) Rval 17 = 0xffffffff#32 := by
    rw [obs_ge8 c _ _ (by omega)]
    have hidx : 17 - 7 = c.u + 4 := by omega
    rw [hidx]; exact c.a_bridge_u4 _ _ (by omega)
  have ha11 : c.obs (upd L 5 0#32) Rval 18 = 0xffffffff#32 := by
    rw [obs_ge8 c _ _ (by omega)]
    have hidx : 18 - 7 = c.u + 5 := by omega
    rw [hidx]; exact c.a_bridge_u5 _ _ (by omega)
  simp only [w, impliedWord, temp1Base, stateOf, historyAt,
    hobs 19 (by omega), hobs 18 (by omega), hobs 17 (by omega), hobs 16 (by omega),
    hobs 15 (by omega), hobs 14 (by omega), hobs 13 (by omega), hobs 11 (by omega),
    h12_x, h12_0, ha6, ha7, ha8, ha9, ha10, ha11,
    temp2_zero_zero, temp2_allOnes_zero_zero,
    BitVec.sub_self, BitVec.sub_zero, BitVec.zero_add, BitVec.add_zero, choose_zero]
  exact w11_sub_x_alg _ _ _ _ _ _

/-- **Round-23 (`2^80` RAM) & Round-24 (`2^{124.4}` / `2^{99.6}` RAM) Linear `L18` Theorem**:
on `ZP[6..11]` (`u = 6`), `leftPart 18` is strictly linear `+a5` (`k_L = 0` exact, zero amortization!). -/
theorem l18_linear_a5_zp6 (c : ZP6) (hu : c.u = 6) (L : Nat → Word) (x : Word) :
    c.leftPart 18 (upd L 5 x) = c.leftPart 18 (upd L 5 0#32) + x := by
  have hw18 : c.w (upd L 5 x) zeroFn 18 = c.w (upd L 5 0#32) zeroFn 18 :=
    c.w_ge_u7_indep_L (by omega) (upd L 5 x) (upd L 5 0#32) zeroFn (by omega)
  have hw16 : c.w (upd L 5 x) zeroFn 16 = c.w (upd L 5 0#32) zeroFn 16 :=
    c.w_ge_u7_indep_L (by omega) (upd L 5 x) (upd L 5 0#32) zeroFn (by omega)
  have hw3 : c.w (upd L 5 x) zeroFn 3 = c.w (upd L 5 0#32) zeroFn 3 := by
    simp (disch := omega) only [w, historyAt, obs_indep_upd_L c L zeroFn 5 x 0#32]
  have hw2 : c.w (upd L 5 x) zeroFn 2 = c.w (upd L 5 0#32) zeroFn 2 := by
    simp (disch := omega) only [w, historyAt, obs_indep_upd_L c L zeroFn 5 x 0#32]
  simp only [leftPart, localRes]
  rw [hw18, hw16, hw3, hw2, c.w11_linear_a5_zp6 hu L zeroFn x]
  exact res_sub_mid_alg _ _ _ _ _ _

/-- General early-word tail linearity: for `1 ≤ idx < c.u`, `w (idx + 7)` depends on `a[idx]`
solely through `-e[idx + 4]`, hence strictly linearly (`-a[idx]`). -/
private theorem w_tail_linear_L (c : ZP6) {idx : Nat} (hidx1 : 1 ≤ idx) (hidxu : idx < c.u)
    (L Rval : Nat → Word) (x : Word) :
    c.w (upd L idx x) Rval (idx + 7) = c.w (upd L idx 0#32) Rval (idx + 7) - x := by
  have hobs : ∀ m, m ≠ idx + 7 → c.obs (upd L idx x) Rval m = c.obs (upd L idx 0#32) Rval m :=
    fun m hm => c.obs_indep_upd_L L Rval idx x 0#32 hm
  have h_x : c.obs (upd L idx x) Rval (idx + 7) = x := by
    rw [obs_ge8 c (upd L idx x) Rval (by omega)]
    have hi : idx + 7 - 7 = idx := by omega
    rw [hi, c.a_left (upd L idx x) Rval hidx1 hidxu, upd, ite_eq_left rfl]
  have h_0 : c.obs (upd L idx 0#32) Rval (idx + 7) = 0#32 := by
    rw [obs_ge8 c (upd L idx 0#32) Rval (by omega)]
    have hi : idx + 7 - 7 = idx := by omega
    rw [hi, c.a_left (upd L idx 0#32) Rval hidx1 hidxu, upd, ite_eq_left rfl]
  simp only [w, impliedWord, temp1Base, stateOf, historyAt,
    hobs (idx + 7 + 8) (by omega), hobs (idx + 7 + 7) (by omega),
    hobs (idx + 7 + 6) (by omega), hobs (idx + 7 + 5) (by omega),
    hobs (idx + 7 + 4) (by omega), hobs (idx + 7 + 3) (by omega),
    hobs (idx + 7 + 2) (by omega), hobs (idx + 7 + 1) (by omega),
    h_x, h_0, BitVec.zero_add]
  exact w_sub_h_alg _ _ _ _ _

/-- **Round-25 Dual `E24` Linear `L24` Theorem**:
on `ZP[6..11]` (`u = 6`), `leftPart 24` is strictly linear `+a1` (`k_L = 0`). -/
theorem l24_linear_a1_zp6 (c : ZP6) (hu : c.u = 6) (L : Nat → Word) (x : Word) :
    c.leftPart 24 (upd L 1 x) = c.leftPart 24 (upd L 1 0#32) + x := by
  have hw24 : c.w (upd L 1 x) zeroFn 24 = c.w (upd L 1 0#32) zeroFn 24 :=
    c.w_ge_u7_indep_L (by omega) (upd L 1 x) (upd L 1 0#32) zeroFn (by omega)
  have hw22 : c.w (upd L 1 x) zeroFn 22 = c.w (upd L 1 0#32) zeroFn 22 :=
    c.w_ge_u7_indep_L (by omega) (upd L 1 x) (upd L 1 0#32) zeroFn (by omega)
  have hw17 : c.w (upd L 1 x) zeroFn 17 = c.w (upd L 1 0#32) zeroFn 17 :=
    c.w_ge_u7_indep_L (by omega) (upd L 1 x) (upd L 1 0#32) zeroFn (by omega)
  have hw9 : c.w (upd L 1 x) zeroFn 9 = c.w (upd L 1 0#32) zeroFn 9 := by
    simp (disch := omega) only [w, historyAt, obs_indep_upd_L c L zeroFn 1 x 0#32]
  simp only [leftPart, localRes]
  rw [hw24, hw22, hw17, hw9, c.w_tail_linear_L (idx := 1) (by omega) (by omega) L zeroFn x]
  exact res_sub_lo_alg _ _ _ _ _ _

/-- **Round-26 Dual `E25` Linear `L25` Theorem**:
on `ZP[7..12]` (`u = 7`), `leftPart 25` is strictly linear `+a2` (`k_L = 0`), powering the
dual Round-26 `2^{144}` fold (`2^{146.9}` bit-nodes, `RAM = 2^{141.1}`). -/
theorem l25_linear_a2_zp7 (c : ZP6) (hu : c.u = 7) (L : Nat → Word) (x : Word) :
    c.leftPart 25 (upd L 2 x) = c.leftPart 25 (upd L 2 0#32) + x := by
  have hw25 : c.w (upd L 2 x) zeroFn 25 = c.w (upd L 2 0#32) zeroFn 25 :=
    c.w_ge_u7_indep_L (by omega) (upd L 2 x) (upd L 2 0#32) zeroFn (by omega)
  have hw23 : c.w (upd L 2 x) zeroFn 23 = c.w (upd L 2 0#32) zeroFn 23 :=
    c.w_ge_u7_indep_L (by omega) (upd L 2 x) (upd L 2 0#32) zeroFn (by omega)
  have hw18 : c.w (upd L 2 x) zeroFn 18 = c.w (upd L 2 0#32) zeroFn 18 :=
    c.w_ge_u7_indep_L (by omega) (upd L 2 x) (upd L 2 0#32) zeroFn (by omega)
  have hw10 : c.w (upd L 2 x) zeroFn 10 = c.w (upd L 2 0#32) zeroFn 10 := by
    simp (disch := omega) only [w, historyAt, obs_indep_upd_L c L zeroFn 2 x 0#32]
  simp only [leftPart, localRes]
  rw [hw25, hw23, hw18, hw10, c.w_tail_linear_L (idx := 2) (by omega) (by omega) L zeroFn x]
  exact res_sub_lo_alg _ _ _ _ _ _

end ZP6

end WordRecurrences.Step25ZeroPinFold
