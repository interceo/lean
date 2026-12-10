import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import Step20CrossSigmaAndLinearA6
import Step25ZeroPinFold

namespace WordRecurrences.StepLeanFirstCompKillKnot

open WordRecurrences.Step20CrossSigmaAndLinearA6 (LinearA6_20 a9Free a11Free a12LinearA6)
open WordRecurrences.Step25ZeroPinFold
  (lowEq lowEq_refl lowEq_iff_mod lowEq_add lowEq_sub lowEq_choose lowEq_majority)

/-!
# Lean-First Audit of the `{s0(W[1]), s0(W[3])}` Knot in `CompKill20` and Its Unfrozen Neighborhood

Pure `BitVec` algebra (**zero `sorry`**, **zero `bv_decide`**, **zero `Lean.ofReduceBool`**,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`).

1. **Universal Unfrozen `q0`-Lock Theorems (Zero Pins)**:
   - On ANY arbitrary observation stream (`universal_stream_q0_lock`) and ANY completely unfrozen
     20-round trajectory `Unfrozen20` (all 12 middle words `a1..a12`, `initial`, `target`, `coeff`
     arbitrary, zero pins), `E_i` (`i ≥ 16`) ALWAYS depends on `a_{i-14}` exclusively via
     `-sigma0Difference (a_{i-14} + b_{i-15})`.
2. **Universal Non-Degeneracy of `q0` and `u ↦ C - q0(u + b)`**:
   - Proves `q0` and `u ↦ C - q0(u + b)` are never constant, never modularly affine, never
     GF(2)-affine, and never lower-triangular (`lowEq k` fails for every `1 ≤ k ≤ 31`),
     directly certifying `unfrozen20_e16_a2_no_escape` and `unfrozen20_e18_a4_no_escape`.
3. **Escape-Hatch Audit — Angle A (`a10` Additive Separation & `W[10]` Coupling in `LinearA6_20`)**:
   - Proves exact additive separation of `a10` (and `c` in `E16`) from `(a1, a2, a4)` across ALL
     THREE equations `(E16, E18, E19)` (`linearA6_core3_mitm_a10_iff`), exact simplification of
     `W[10]` (`linearA6_w10_exact_e10_coupling`), and exact 4-equation separation on the
     codimension-2 slice `a4 = c, e10 = 0xffffffff`.
4. **Escape-Hatch Audit — Angles B & C (`w1 = a2 + b1(a1)` Reparameterization & Curve Audit)**:
   - Proves exact 3-way additive separation `E16(a1, w1 - b1(a1)) = g16(c, a10) - q0(w1) - f01(a1)`,
     expands `f01(a1) = W[0](a1) + b1(a1)`, and proves universal non-degeneracy of `f01` (never
     constant, never mod-affine, never GF(2)-affine, never lower-triangular for `1 ≤ k ≤ 31`)
     across ALL initial states `initial` and ALL `coeff`.
-/

/-! ## Local BitVec & Low-Bit Helpers -/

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

private theorem sub_eq_zero_iff (x y : Word) : x - y = 0#32 ↔ x = y := by
  constructor
  · intro h
    simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp h
  · intro h
    rw [h, BitVec.sub_self]

private theorem lowEq_symm {k : Nat} {x y : Word} (h : lowEq k x y) : lowEq k y x :=
  fun i hi => (h i hi).symm

private theorem lowEq_trans {k : Nat} {x y z : Word}
    (hxy : lowEq k x y) (hyz : lowEq k y z) : lowEq k x z :=
  fun i hi => (hxy i hi).trans (hyz i hi)

private theorem lowEq_mono {k m : Nat} (hkm : k ≤ m) {x y : Word} (h : lowEq m x y) :
    lowEq k x y :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi hkm)

private theorem lowEq_sub_left_iff {k : Nat} (hk : k ≤ 32) (C x y : Word) :
    lowEq k (C - x) (C - y) ↔ lowEq k x y := by
  constructor
  · intro h
    have h' := lowEq_sub hk (lowEq_refl k C) h
    have hx : C - (C - x) = x := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc
        C + (-C + x) = (C + -C) + x := by ac_rfl
        _ = x := by rw [BitVec.add_right_neg, BitVec.zero_add]
    have hy : C - (C - y) = y := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc
        C + (-C + y) = (C + -C) + y := by ac_rfl
        _ = y := by rw [BitVec.add_right_neg, BitVec.zero_add]
    simpa only [hx, hy] using h'
  · intro h
    exact lowEq_sub hk (lowEq_refl k C) h

private theorem lowEq_neg_iff {k : Nat} (hk : k ≤ 32) (x y : Word) :
    lowEq k (-x) (-y) ↔ lowEq k x y := by
  have h := lowEq_sub_left_iff hk 0#32 x y
  simpa only [BitVec.zero_sub] using h

private theorem lowEq_of_sub_zero {k : Nat} (hk : k ≤ 32) {x y : Word}
    (h : lowEq k (x - y) 0#32) : lowEq k x y := by
  have h' := lowEq_add hk h (lowEq_refl k y)
  simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using h'

private theorem impliedWord_next_add (k : Word) (h : History) (nxt : Word) :
    impliedWord k h nxt = nxt + impliedWord k h 0#32 := by
  simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]

private theorem q0_lock_alg (wHi s1 wMid u b wLo : Word) :
    wHi - (s1 + (wMid - u) + smallSigma0 (u + b) + wLo) =
      (wHi - s1 - wMid - wLo - b) - sigma0Difference (u + b) := by
  simp only [sigma0Difference, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc
    wHi + (-s1 + (-wMid + u) + -smallSigma0 (u + b) + -wLo)
        = (b + -b) + (wHi + (-s1 + (-wMid + u) + -smallSigma0 (u + b) + -wLo)) := by
            rw [BitVec.add_right_neg, BitVec.zero_add]
    _ = wHi + -s1 + -wMid + -wLo + -b + (-smallSigma0 (u + b) + (u + b)) := by ac_rfl

private theorem gf2_affine_four_point {f : Word → Word}
    (h : ∀ u v : Word, f (u ^^^ v) ^^^ f u ^^^ f v ^^^ f 0#32 = 0#32)
    (x d1 d2 : Word) :
    f (x ^^^ d1 ^^^ d2) ^^^ f (x ^^^ d1) ^^^ f (x ^^^ d2) ^^^ f x = 0#32 := by
  have hpair : ∀ a b : Word, f (a ^^^ b) = f a ^^^ f b ^^^ f 0#32 := by
    intro a b
    have hab := h a b
    calc
      f (a ^^^ b) = (f (a ^^^ b) ^^^ f a ^^^ f b ^^^ f 0#32) ^^^ (f a ^^^ f b ^^^ f 0#32) := by
        simp only [BitVec.xor_assoc]
        have hx1 : f 0#32 ^^^ (f a ^^^ (f b ^^^ f 0#32)) = f a ^^^ f b := by
          calc
            f 0#32 ^^^ (f a ^^^ (f b ^^^ f 0#32)) = (f 0#32 ^^^ f 0#32) ^^^ (f a ^^^ f b) := by
              ac_rfl
            _ = f a ^^^ f b := by rw [BitVec.xor_self, BitVec.zero_xor]
        have hx2 : f b ^^^ (f a ^^^ f b) = f a := by
          calc
            f b ^^^ (f a ^^^ f b) = (f b ^^^ f b) ^^^ f a := by ac_rfl
            _ = f a := by rw [BitVec.xor_self, BitVec.zero_xor]
        rw [hx1, hx2, ← BitVec.xor_assoc, BitVec.xor_assoc (f (a ^^^ b)), BitVec.xor_self,
          BitVec.xor_zero]
      _ = 0#32 ^^^ (f a ^^^ f b ^^^ f 0#32) := by rw [hab]
      _ = f a ^^^ f b ^^^ f 0#32 := BitVec.zero_xor
  have h12 : f (x ^^^ d1 ^^^ d2) = f x ^^^ f d1 ^^^ f d2 := by
    rw [hpair (x ^^^ d1) d2, hpair x d1]
    calc
      f x ^^^ f d1 ^^^ f 0#32 ^^^ f d2 ^^^ f 0#32
          = (f 0#32 ^^^ f 0#32) ^^^ (f x ^^^ f d1 ^^^ f d2) := by ac_rfl
      _ = f x ^^^ f d1 ^^^ f d2 := by rw [BitVec.xor_self, BitVec.zero_xor]
  rw [h12, hpair x d1, hpair x d2]
  calc
    (f x ^^^ f d1 ^^^ f d2) ^^^ (f x ^^^ f d1 ^^^ f 0#32) ^^^ (f x ^^^ f d2 ^^^ f 0#32) ^^^ f x
        = ((f x ^^^ f x) ^^^ (f x ^^^ f x)) ^^^
            ((f d1 ^^^ f d1) ^^^ (f d2 ^^^ f d2) ^^^ (f 0#32 ^^^ f 0#32)) := by ac_rfl
    _ = 0#32 := by simp only [BitVec.xor_self]

/-! ## Section 1: Universal Unfrozen `q0`-Lock Theorems (Zero Pins) -/

/-- History window at round `i` for an arbitrary observation stream `obs : Nat → Word`. -/
def streamHistory (obs : Nat → Word) (i : Nat) : History :=
  ⟨obs (i + 7), obs (i + 6), obs (i + 5), obs (i + 4),
    obs (i + 3), obs (i + 2), obs (i + 1), obs i⟩

/-- Implied message word at round `i` for an arbitrary observation stream `obs`. -/
def streamW (coeff obs : Nat → Word) (i : Nat) : Word :=
  impliedWord (coeff i) (streamHistory obs i) (obs (i + 8))

/-- Schedule residual `E_i` for an arbitrary observation stream `obs`. -/
def streamLocalRes (coeff obs : Nat → Word) (i : Nat) : Word :=
  streamW coeff obs i -
    (smallSigma1 (streamW coeff obs (i - 2)) + streamW coeff obs (i - 7) +
      smallSigma0 (streamW coeff obs (i - 15)) + streamW coeff obs (i - 16))

/-- Point update of an observation stream at index `idx`. -/
def updateObs (obs : Nat → Word) (idx : Nat) (val : Word) (j : Nat) : Word :=
  if j = idx then val else obs j

/-- The `obs (i - 7)`-free additive constant `C_i` inside `streamLocalRes coeff obs i`. -/
def streamConst (coeff obs : Nat → Word) (i : Nat) : Word :=
  let v0 := updateObs obs (i - 7) 0#32
  streamW coeff v0 i - smallSigma1 (streamW coeff v0 (i - 2)) - streamW coeff v0 (i - 7) -
    streamW coeff v0 (i - 16) - streamW coeff v0 (i - 15)

/-- The `obs (i - 7)`-free shift `b_{i-15}` inside `streamLocalRes coeff obs i`. -/
def streamShift (coeff obs : Nat → Word) (i : Nat) : Word :=
  streamW coeff (updateObs obs (i - 7) 0#32) (i - 15)

private theorem updateObs_eq_of_ne {obs : Nat → Word} {idx j : Nat} {val : Word}
    (hne : j ≠ idx) : updateObs obs idx val j = obs j := by
  unfold updateObs
  exact ite_eq_right hne

private theorem updateObs_self (obs : Nat → Word) (idx : Nat) (val : Word) :
    updateObs obs idx val idx = val := by
  unfold updateObs
  exact ite_eq_left rfl

private theorem streamW_update_outside (coeff obs : Nat → Word) (idx j : Nat) (u v : Word)
    (hout : idx < j ∨ j + 8 < idx) :
    streamW coeff (updateObs obs idx u) j = streamW coeff (updateObs obs idx v) j := by
  unfold streamW streamHistory
  have hne0 : j ≠ idx := by omega
  have hne : ∀ t, 1 ≤ t → t ≤ 8 → j + t ≠ idx := fun t _ _ => by omega
  simp only [updateObs_eq_of_ne hne0,
    updateObs_eq_of_ne (hne 1 (by omega) (by omega)),
    updateObs_eq_of_ne (hne 2 (by omega) (by omega)),
    updateObs_eq_of_ne (hne 3 (by omega) (by omega)),
    updateObs_eq_of_ne (hne 4 (by omega) (by omega)),
    updateObs_eq_of_ne (hne 5 (by omega) (by omega)),
    updateObs_eq_of_ne (hne 6 (by omega) (by omega)),
    updateObs_eq_of_ne (hne 7 (by omega) (by omega)),
    updateObs_eq_of_ne (hne 8 (by omega) (by omega))]

private theorem streamW_update_oldest (coeff obs : Nat → Word) (j : Nat) (u : Word) :
    streamW coeff (updateObs obs j u) j = streamW coeff (updateObs obs j 0#32) j - u := by
  unfold streamW streamHistory
  have hne : ∀ t, 1 ≤ t → j + t ≠ j := fun t ht => by omega
  simp only [updateObs_self,
    updateObs_eq_of_ne (hne 1 (by omega)), updateObs_eq_of_ne (hne 2 (by omega)),
    updateObs_eq_of_ne (hne 3 (by omega)), updateObs_eq_of_ne (hne 4 (by omega)),
    updateObs_eq_of_ne (hne 5 (by omega)), updateObs_eq_of_ne (hne 6 (by omega)),
    updateObs_eq_of_ne (hne 7 (by omega)), updateObs_eq_of_ne (hne 8 (by omega))]
  exact impliedWord_oldest (coeff j)
    ⟨obs (j + 7), obs (j + 6), obs (j + 5), obs (j + 4),
      obs (j + 3), obs (j + 2), obs (j + 1), 0#32⟩ (obs (j + 8)) u

private theorem streamW_update_next (coeff obs : Nat → Word) (j : Nat) (u : Word) :
    streamW coeff (updateObs obs (j + 8) u) j =
      u + streamW coeff (updateObs obs (j + 8) 0#32) j := by
  unfold streamW streamHistory
  have hne0 : j ≠ j + 8 := by omega
  have hne : ∀ t, 1 ≤ t → t ≤ 7 → j + t ≠ j + 8 := fun t _ _ => by omega
  simp only [updateObs_self, updateObs_eq_of_ne hne0,
    updateObs_eq_of_ne (hne 1 (by omega) (by omega)),
    updateObs_eq_of_ne (hne 2 (by omega) (by omega)),
    updateObs_eq_of_ne (hne 3 (by omega) (by omega)),
    updateObs_eq_of_ne (hne 4 (by omega) (by omega)),
    updateObs_eq_of_ne (hne 5 (by omega) (by omega)),
    updateObs_eq_of_ne (hne 6 (by omega) (by omega)),
    updateObs_eq_of_ne (hne 7 (by omega) (by omega))]
  exact impliedWord_next_add (coeff j)
    ⟨obs (j + 7), obs (j + 6), obs (j + 5), obs (j + 4),
      obs (j + 3), obs (j + 2), obs (j + 1), obs j⟩ u

/-- **Universal Arbitrary-Stream `q0`-Lock Theorem (Zero Pins)**:
for ANY round-constant sequence `coeff`, ANY observation stream `obs`, and ANY `i ≥ 16`,
`E_i` depends on `obs (i - 7)` (i.e. `a_{i-14}`) EXCLUSIVELY through
`-sigma0Difference (u + b_{i-15})`, with ZERO pins anywhere in the trajectory! -/
theorem universal_stream_q0_lock (coeff obs : Nat → Word) (i : Nat) (hi : 16 ≤ i) (u : Word) :
    streamLocalRes coeff (updateObs obs (i - 7) u) i =
      streamConst coeff obs i - sigma0Difference (u + streamShift coeff obs i) := by
  unfold streamLocalRes streamConst streamShift
  have hwi : streamW coeff (updateObs obs (i - 7) u) i =
      streamW coeff (updateObs obs (i - 7) 0#32) i :=
    streamW_update_outside coeff obs (i - 7) i u 0#32 (Or.inl (by omega))
  have hwm2 : streamW coeff (updateObs obs (i - 7) u) (i - 2) =
      streamW coeff (updateObs obs (i - 7) 0#32) (i - 2) :=
    streamW_update_outside coeff obs (i - 7) (i - 2) u 0#32 (Or.inl (by omega))
  have hwm7 : streamW coeff (updateObs obs (i - 7) u) (i - 7) =
      streamW coeff (updateObs obs (i - 7) 0#32) (i - 7) - u :=
    streamW_update_oldest coeff obs (i - 7) u
  have hwm15 : streamW coeff (updateObs obs (i - 7) u) (i - 15) =
      u + streamW coeff (updateObs obs (i - 7) 0#32) (i - 15) := by
    have hidx : i - 15 + 8 = i - 7 := by omega
    simpa only [hidx] using streamW_update_next coeff obs (i - 15) u
  have hwm16 : streamW coeff (updateObs obs (i - 7) u) (i - 16) =
      streamW coeff (updateObs obs (i - 7) 0#32) (i - 16) :=
    streamW_update_outside coeff obs (i - 7) (i - 16) u 0#32 (Or.inr (by omega))
  rw [hwi, hwm2, hwm7, hwm15, hwm16]
  exact q0_lock_alg _ _ _ _ _ _

theorem universal_stream_q0_lock_iff (coeff obs : Nat → Word) (i : Nat) (hi : 16 ≤ i) (u : Word) :
    streamLocalRes coeff (updateObs obs (i - 7) u) i = 0#32 ↔
      sigma0Difference (u + streamShift coeff obs i) = streamConst coeff obs i := by
  rw [universal_stream_q0_lock coeff obs i hi u, sub_eq_zero_iff, eq_comm]

/-- Completely unfrozen 20-round trajectory with ZERO pins: `coeff`, `initial`, `target`, and all
12 interior `a`-register words `a1..a12` are completely arbitrary. -/
structure Unfrozen20 where
  coeff : Nat → Word
  initial : State
  target : State
  a1 : Word
  a2 : Word
  a3 : Word
  a4 : Word
  a5 : Word
  a6 : Word
  a7 : Word
  a8 : Word
  a9 : Word
  a10 : Word
  a11 : Word
  a12 : Word

namespace Unfrozen20

def aSeq (u : Unfrozen20) : Nat → Word
  | 0 => (historyOf u.initial).x0
  | 1 => u.a1
  | 2 => u.a2
  | 3 => u.a3
  | 4 => u.a4
  | 5 => u.a5
  | 6 => u.a6
  | 7 => u.a7
  | 8 => u.a8
  | 9 => u.a9
  | 10 => u.a10
  | 11 => u.a11
  | 12 => u.a12
  | i + 13 => historyWord (historyOf u.target) (20 - (i + 13))

def obs (u : Unfrozen20) (i : Nat) : Word :=
  if i < 8 then historyWord (historyOf u.initial) (7 - i)
  else u.aSeq (i - 7)

def w (u : Unfrozen20) (i : Nat) : Word :=
  streamW u.coeff u.obs i

def localRes (u : Unfrozen20) (i : Nat) : Word :=
  streamLocalRes u.coeff u.obs i

def withA2 (u : Unfrozen20) (x : Word) : Unfrozen20 := { u with a2 := x }
def withA3 (u : Unfrozen20) (x : Word) : Unfrozen20 := { u with a3 := x }
def withA4 (u : Unfrozen20) (x : Word) : Unfrozen20 := { u with a4 := x }
def withA5 (u : Unfrozen20) (x : Word) : Unfrozen20 := { u with a5 := x }

private theorem obs_withA2 (u : Unfrozen20) (x : Word) :
    (u.withA2 x).obs = updateObs u.obs 9 x := by
  funext j
  unfold obs updateObs withA2
  by_cases h9 : j = 9
  · subst h9; rfl
  · rw [ite_eq_right h9]
    dsimp only
    by_cases h8 : j < 8
    · rw [ite_eq_left h8, ite_eq_left h8]
    · rw [ite_eq_right h8, ite_eq_right h8]
      have hne2 : j - 7 ≠ 2 := by omega
      generalize j - 7 = m at hne2
      match m with
      | 0 | 1 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | _ + 13 => rfl
      | 2 => exact absurd rfl hne2

private theorem obs_withA3 (u : Unfrozen20) (x : Word) :
    (u.withA3 x).obs = updateObs u.obs 10 x := by
  funext j
  unfold obs updateObs withA3
  by_cases h10 : j = 10
  · subst h10; rfl
  · rw [ite_eq_right h10]
    dsimp only
    by_cases h8 : j < 8
    · rw [ite_eq_left h8, ite_eq_left h8]
    · rw [ite_eq_right h8, ite_eq_right h8]
      have hne3 : j - 7 ≠ 3 := by omega
      generalize j - 7 = m at hne3
      match m with
      | 0 | 1 | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | _ + 13 => rfl
      | 3 => exact absurd rfl hne3

private theorem obs_withA4 (u : Unfrozen20) (x : Word) :
    (u.withA4 x).obs = updateObs u.obs 11 x := by
  funext j
  unfold obs updateObs withA4
  by_cases h11 : j = 11
  · subst h11; rfl
  · rw [ite_eq_right h11]
    dsimp only
    by_cases h8 : j < 8
    · rw [ite_eq_left h8, ite_eq_left h8]
    · rw [ite_eq_right h8, ite_eq_right h8]
      have hne4 : j - 7 ≠ 4 := by omega
      generalize j - 7 = m at hne4
      match m with
      | 0 | 1 | 2 | 3 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | _ + 13 => rfl
      | 4 => exact absurd rfl hne4

private theorem obs_withA5 (u : Unfrozen20) (x : Word) :
    (u.withA5 x).obs = updateObs u.obs 12 x := by
  funext j
  unfold obs updateObs withA5
  by_cases h12 : j = 12
  · subst h12; rfl
  · rw [ite_eq_right h12]
    dsimp only
    by_cases h8 : j < 8
    · rw [ite_eq_left h8, ite_eq_left h8]
    · rw [ite_eq_right h8, ite_eq_right h8]
      have hne5 : j - 7 ≠ 5 := by omega
      generalize j - 7 = m at hne5
      match m with
      | 0 | 1 | 2 | 3 | 4 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | _ + 13 => rfl
      | 5 => exact absurd rfl hne5

private theorem state_eq_history (u : Unfrozen20) (i : Nat) :
    ReferenceRoundState.state u.w u.coeff u.initial i = stateOf (streamHistory u.obs i) := by
  induction i with
  | zero => exact (stateOf_historyOf u.initial).symm
  | succ i ih =>
    change ReferenceRoundState.step (u.coeff i) (u.w i)
      (ReferenceRoundState.state u.w u.coeff u.initial i) = _
    rw [ih, w, streamW, ← ReferenceRoundState.round_eq_step, round_impliedWord]
    rfl

theorem hits_target (u : Unfrozen20) :
    ReferenceRoundState.state u.w u.coeff u.initial 20 = u.target :=
  (u.state_eq_history 20).trans (stateOf_historyOf u.target)

end Unfrozen20

/-- **Universal Unfrozen `E16` `q0`-Lock Theorem (Zero Pins)**:
for ANY completely arbitrary 20-round trajectory `u : Unfrozen20`, `E16` ALWAYS equals
`C16(other words) - q0(a2 + b1(other words))`! -/
theorem unfrozen20_e16_q0_lock (u : Unfrozen20) (a2 : Word) :
    (u.withA2 a2).localRes 16 =
      streamConst u.coeff u.obs 16 - sigma0Difference (a2 + streamShift u.coeff u.obs 16) := by
  unfold Unfrozen20.localRes
  rw [u.obs_withA2 a2]
  exact universal_stream_q0_lock u.coeff u.obs 16 (by omega) a2

/-- **Universal Unfrozen `E17` `q0`-Lock Theorem (Zero Pins)**:
`E17` ALWAYS equals `C17(other words) - q0(a3 + b2(other words))`! -/
theorem unfrozen20_e17_q0_lock (u : Unfrozen20) (a3 : Word) :
    (u.withA3 a3).localRes 17 =
      streamConst u.coeff u.obs 17 - sigma0Difference (a3 + streamShift u.coeff u.obs 17) := by
  unfold Unfrozen20.localRes
  rw [u.obs_withA3 a3]
  exact universal_stream_q0_lock u.coeff u.obs 17 (by omega) a3

/-- **Universal Unfrozen `E18` `q0`-Lock Theorem (Zero Pins)**:
`E18` ALWAYS equals `C18(other words) - q0(a4 + b3(other words))`! -/
theorem unfrozen20_e18_q0_lock (u : Unfrozen20) (a4 : Word) :
    (u.withA4 a4).localRes 18 =
      streamConst u.coeff u.obs 18 - sigma0Difference (a4 + streamShift u.coeff u.obs 18) := by
  unfold Unfrozen20.localRes
  rw [u.obs_withA4 a4]
  exact universal_stream_q0_lock u.coeff u.obs 18 (by omega) a4

/-- **Universal Unfrozen `E19` `q0`-Lock Theorem (Zero Pins)**:
`E19` ALWAYS equals `C19(other words) - q0(a5 + b4(other words))`! -/
theorem unfrozen20_e19_q0_lock (u : Unfrozen20) (a5 : Word) :
    (u.withA5 a5).localRes 19 =
      streamConst u.coeff u.obs 19 - sigma0Difference (a5 + streamShift u.coeff u.obs 19) := by
  unfold Unfrozen20.localRes
  rw [u.obs_withA5 a5]
  exact universal_stream_q0_lock u.coeff u.obs 19 (by omega) a5

/-! ## Section 2: Universal Non-Degeneracy of `q0` and `u ↦ C - q0(u + b)` -/

private theorem q0_zero_ne_one : sigma0Difference 0#32 ≠ sigma0Difference 1#32 := by decide

private theorem q0_eight_ne_mul_one :
    sigma0Difference 8#32 - sigma0Difference 0#32 ≠ sigma0Difference 1#32 * 8#32 := by decide

private theorem q0_xor_witness :
    sigma0Difference (1#32 ^^^ 2#32) ^^^ sigma0Difference 1#32 ^^^
      sigma0Difference 2#32 ^^^ sigma0Difference 0#32 ≠ 0#32 := by decide

/-- `u ↦ q0(u + b)` is NEVER constant for any shift `b : Word`. -/
theorem q0_shifted_not_const (b : Word) :
    ∃ u v : Word, sigma0Difference (u + b) ≠ sigma0Difference (v + b) := by
  refine ⟨-b, 1#32 - b, ?_⟩
  rw [BitVec.add_left_neg, BitVec.sub_add_cancel]
  exact q0_zero_ne_one

/-- `q0` is not constant. -/
theorem q0_not_const : ∃ u v : Word, sigma0Difference u ≠ sigma0Difference v :=
  ⟨0#32, 1#32, q0_zero_ne_one⟩

/-- `u ↦ q0(u + b)` is NEVER modularly affine for any slope `α` and shift `b`. -/
theorem q0_shifted_not_mod_affine (α b : Word) :
    ∃ u v : Word, sigma0Difference (u + b) - sigma0Difference (v + b) ≠ α * (u - v) := by
  by_cases hα : α = sigma0Difference 1#32
  · subst hα
    refine ⟨8#32 - b, -b, ?_⟩
    have hdiff : (8#32 - b) - (-b) = 8#32 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_neg]
      calc
        8#32 + -b + b = 8#32 + (-b + b) := by ac_rfl
        _ = 8#32 := by rw [BitVec.add_left_neg, BitVec.add_zero]
    rw [BitVec.sub_add_cancel, BitVec.add_left_neg, hdiff]
    exact q0_eight_ne_mul_one
  · refine ⟨1#32 - b, -b, ?_⟩
    have hdiff : (1#32 - b) - (-b) = 1#32 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_neg]
      calc
        1#32 + -b + b = 1#32 + (-b + b) := by ac_rfl
        _ = 1#32 := by rw [BitVec.add_left_neg, BitVec.add_zero]
    have hq0 : sigma0Difference 0#32 = 0#32 := by decide
    rw [BitVec.sub_add_cancel, BitVec.add_left_neg, hdiff, hq0, BitVec.sub_zero, BitVec.mul_one]
    exact fun h => hα h.symm

/-- `q0` is NEVER GF(2)-affine. -/
theorem q0_not_gf2_affine :
    ∃ u v : Word,
      sigma0Difference (u ^^^ v) ^^^ sigma0Difference u ^^^
        sigma0Difference v ^^^ sigma0Difference 0#32 ≠ 0#32 :=
  ⟨1#32, 2#32, q0_xor_witness⟩

private theorem lowEq_zero_bit18 (k : Nat) (hk : k ≤ 18) :
    lowEq k 0#32 0x00040000#32 := by
  apply lowEq_mono hk
  rw [lowEq_iff_mod]
  decide

private theorem lowEq_zero_bit31 (k : Nat) (hk : k ≤ 31) :
    lowEq k 0#32 0x80000000#32 := by
  apply lowEq_mono hk
  rw [lowEq_iff_mod]
  decide

private theorem q0_bit18_bit0_diff :
    (sigma0Difference 0#32).getLsbD 0 ≠ (sigma0Difference 0x00040000#32).getLsbD 0 := by decide

private theorem q0_bit31_bit13_diff :
    (sigma0Difference 0#32).getLsbD 13 ≠ (sigma0Difference 0x80000000#32).getLsbD 13 := by decide

/-- `q0` is NEVER lower-triangular / LSB-peelable for ANY `1 ≤ k ≤ 31`, directly contrasting
with `Step20AblationXRay.compKill20_0tap_lower_triangular`. -/
theorem q0_not_lower_triangular (k : Nat) (hk1 : 1 ≤ k) (hk31 : k ≤ 31) :
    ∃ u u' : Word, lowEq k u u' ∧ ¬ lowEq k (sigma0Difference u) (sigma0Difference u') := by
  by_cases hk18 : k ≤ 18
  · refine ⟨0#32, 0x00040000#32, lowEq_zero_bit18 k hk18, ?_⟩
    intro h
    exact q0_bit18_bit0_diff (h 0 (by omega))
  · refine ⟨0#32, 0x80000000#32, lowEq_zero_bit31 k hk31, ?_⟩
    intro h
    exact q0_bit31_bit13_diff (h 13 (by omega))

/-- Shifted `u ↦ q0(u + b)` is NEVER lower-triangular for ANY `b : Word` and ANY `1 ≤ k ≤ 31`. -/
theorem q0_shifted_not_lower_triangular (b : Word) (k : Nat) (hk1 : 1 ≤ k) (hk31 : k ≤ 31) :
    ∃ u u' : Word, lowEq k u u' ∧
      ¬ lowEq k (sigma0Difference (u + b)) (sigma0Difference (u' + b)) := by
  obtain ⟨x, x', hlow, hneq⟩ := q0_not_lower_triangular k hk1 hk31
  refine ⟨x - b, x' - b, lowEq_sub (by omega) hlow (lowEq_refl k b), ?_⟩
  simpa only [BitVec.sub_add_cancel] using hneq

/-! ### Universal Non-Degeneracy of `u ↦ C - q0(u + b)` (Including GF(2) Non-Affineness) -/

private theorem toNat_one_shl {n : Nat} (hn : n < 32) :
    (1#32 <<< n).toNat = 2 ^ n := by
  rw [BitVec.toNat_shiftLeft]
  simp only [BitVec.toNat_ofNat, Nat.one_mod, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega : 1 < 2) hn)

private theorem xor_bit_of_false {x : Word} {n : Nat} (hn : n < 32)
    (hx : x.getLsbD n = false) :
    x ^^^ (1#32 <<< n) = x + (1#32 <<< n) := by
  apply BitVec.eq_of_toNat_eq
  have hpow : (1#32 <<< n).toNat = 2 ^ n := toNat_one_shl hn
  have hdiv : (x.toNat / 2 ^ n) % 2 = 0 := by
    have hbit : x.toNat.testBit n = false := hx
    rw [Nat.testBit_eq_decide_div_mod_eq] at hbit
    have hne1 : (x.toNat / 2 ^ n) % 2 ≠ 1 := by
      intro h1; simp [h1] at hbit
    omega
  have hlt : x.toNat + 2 ^ n < 2 ^ 32 := by
    have hq : x.toNat / 2 ^ n < 2 ^ (32 - n) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n), ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      exact x.isLt
    have heven : 2 ∣ 2 ^ (32 - n) := by
      have hpos : 32 - n = (31 - n) + 1 := by omega
      rw [hpos, Nat.pow_succ]
      exact Nat.dvd_mul_left 2 _
    have h2 : x.toNat / 2 ^ n + 2 ≤ 2 ^ (32 - n) := by omega
    have h3 : (x.toNat / 2 ^ n + 2) * 2 ^ n ≤ 2 ^ 32 := by
      calc
        (x.toNat / 2 ^ n + 2) * 2 ^ n ≤ 2 ^ (32 - n) * 2 ^ n := Nat.mul_le_mul_right _ h2
        _ = 2 ^ 32 := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdivmod : x.toNat = (x.toNat / 2 ^ n) * 2 ^ n + x.toNat % 2 ^ n := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod x.toNat (2 ^ n)).symm
    have hmodlt : x.toNat % 2 ^ n < 2 ^ n := Nat.mod_lt x.toNat (Nat.two_pow_pos n)
    have hmul_expand : (x.toNat / 2 ^ n + 2) * 2 ^ n =
        (x.toNat / 2 ^ n) * 2 ^ n + 2 ^ n + 2 ^ n := by
      rw [Nat.add_mul, Nat.two_mul, Nat.add_assoc]
    omega
  rw [BitVec.toNat_add, hpow, Nat.mod_eq_of_lt hlt, BitVec.toNat_xor, hpow]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hi : i = n
  · subst hi
    have hbit : x.toNat.testBit i = false := hx
    rw [hbit, decide_eq_true rfl, Bool.false_xor]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_right _ (Nat.two_pow_pos i),
      Nat.add_mod, hdiv]
    decide
  · have hneq : decide (n = i) = false := decide_eq_false (Ne.symm hi)
    rw [hneq, Bool.xor_false]
    by_cases hlt_i : i < n
    · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv2 : 2 ∣ 2 ^ (n - i) := by
        have hp : n - i = (n - i - 1) + 1 := by omega
        rw [hp, Nat.pow_succ]
        exact Nat.dvd_mul_left 2 _
      have hpow_split : 2 ^ n = 2 ^ (n - i) * 2 ^ i := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      rw [hpow_split, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
      obtain ⟨q, hq⟩ := hdiv2
      rw [hq, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
    · have hgt : n < i := by omega
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpow_split : 2 ^ i = 2 ^ n * 2 ^ (i - n) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hpow_split, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        Nat.add_div_right _ (Nat.two_pow_pos n)]
      have hdiv_eq : (x.toNat / 2 ^ n + 1) / 2 ^ (i - n) = (x.toNat / 2 ^ n) / 2 ^ (i - n) := by
        have hp : 2 ^ (i - n) = 2 * 2 ^ (i - n - 1) := by
          have hs : i - n = (i - n - 1) + 1 := by omega
          conv => lhs; rw [hs]
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        have hhalf : (x.toNat / 2 ^ n + 1) / 2 = (x.toNat / 2 ^ n) / 2 := by omega
        rw [hhalf]
      rw [hdiv_eq]

private theorem add_bit_flips_true {x : Word} {n : Nat} (hn : n < 32)
    (hx : x.getLsbD n = true) :
    (x + (1#32 <<< n)).getLsbD n = false := by
  have hpow : (1#32 <<< n).toNat = 2 ^ n := toNat_one_shl hn
  change ((x + (1#32 <<< n)).toNat).testBit n = false
  rw [BitVec.toNat_add, hpow, Nat.testBit_mod_two_pow]
  simp only [hn, decide_true, Bool.true_and]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_right _ (Nat.two_pow_pos n)]
  have hbit : x.toNat.testBit n = true := hx
  rw [Nat.testBit_eq_decide_div_mod_eq] at hbit
  have hmod : (x.toNat / 2 ^ n) % 2 = 1 := of_decide_eq_true hbit
  rw [Nat.add_mod, hmod]
  decide

private theorem add_bit_preserves_lower {x : Word} {m n : Nat} (hmn : m < n) (hn : n < 32) :
    (x + (1#32 <<< n)).getLsbD m = x.getLsbD m := by
  have hpow : (1#32 <<< n).toNat = 2 ^ n := toNat_one_shl hn
  have hlow : lowEq n (1#32 <<< n) 0#32 := by
    rw [lowEq_iff_mod, hpow]
    simp only [Nat.mod_self, BitVec.toNat_zero, Nat.zero_mod]
  have hadd := lowEq_add (by omega : n ≤ 32) (lowEq_refl n x) hlow
  simpa only [BitVec.add_zero] using hadd m hmn

private theorem sub_q0_four_mod4_bit1 (C a : Word)
    (ha : a = 0#32 ∨ a = 1#32 ∨ a = 0x00040000#32 ∨ a = 0x00040001#32) :
    ((C - sigma0Difference (a + 0x00040001#32)) ^^^
      (C - sigma0Difference (a + 1#32)) ^^^
      (C - sigma0Difference (a + 0x00040000#32)) ^^^
      (C - sigma0Difference a)).getLsbD 1 = true := by
  have hC : C.toNat % 4 < 4 := Nat.mod_lt _ (by omega)
  have hlow : ∀ y : Word, (C - y).getLsbD 1 = ((BitVec.ofNat 32 (C.toNat % 4)) - y).getLsbD 1 := by
    intro y
    have hCc : lowEq 2 C (BitVec.ofNat 32 (C.toNat % 4)) := by
      rw [lowEq_iff_mod, BitVec.toNat_ofNat]
      have hlt : C.toNat % 4 < 2 ^ 32 := by omega
      rw [Nat.mod_eq_of_lt hlt]
      simp only [Nat.mod_mod]
    exact lowEq_sub (by omega : 2 ≤ 32) hCc (lowEq_refl 2 y) 1 (by omega)
  simp only [BitVec.getLsbD_xor, hlow]
  generalize C.toNat % 4 = r at hC
  rcases ha with rfl | rfl | rfl | rfl
  all_goals
    match r with
    | 0 | 1 | 2 | 3 => decide
    | _ + 4 => omega

/-- `u ↦ C - q0(u + b)` is NEVER constant for any `C, b : Word`. -/
theorem sub_q0_shifted_not_const (C b : Word) :
    ∃ u v : Word, C - sigma0Difference (u + b) ≠ C - sigma0Difference (v + b) := by
  obtain ⟨u, v, hne⟩ := q0_shifted_not_const b
  refine ⟨u, v, fun h => hne ?_⟩
  have h' := congrArg (fun z => C - z) h
  have hcancel : ∀ x : Word, C - (C - x) = x := fun x => by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc
      C + (-C + x) = (C + -C) + x := by ac_rfl
      _ = x := by rw [BitVec.add_right_neg, BitVec.zero_add]
  simpa only [hcancel] using h'

/-- `u ↦ C - q0(u + b)` is NEVER modularly affine for any `C, α, b : Word`. -/
theorem sub_q0_shifted_not_mod_affine (C α b : Word) :
    ∃ u v : Word,
      (C - sigma0Difference (u + b)) - (C - sigma0Difference (v + b)) ≠ α * (u - v) := by
  obtain ⟨u, v, hne⟩ := q0_shifted_not_mod_affine (-α) b
  refine ⟨u, v, fun h => hne ?_⟩
  have hsub : (C - sigma0Difference (u + b)) - (C - sigma0Difference (v + b)) =
      -(sigma0Difference (u + b) - sigma0Difference (v + b)) := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc
      C + -sigma0Difference (u + b) + (-C + sigma0Difference (v + b))
          = (C + -C) + (-sigma0Difference (u + b) + sigma0Difference (v + b)) := by ac_rfl
      _ = -sigma0Difference (u + b) + sigma0Difference (v + b) := by
            rw [BitVec.add_right_neg, BitVec.zero_add]
  rw [hsub] at h
  have hneg := congrArg (fun z => -z) h
  simpa only [BitVec.neg_neg, BitVec.neg_mul] using hneg

/-- `u ↦ C - q0(u + b)` is NEVER GF(2)-affine for ANY additive constant `C` and ANY shift `b`. -/
theorem sub_q0_shifted_not_gf2_affine (C b : Word) :
    ¬ (∀ u v : Word,
        (C - sigma0Difference ((u ^^^ v) + b)) ^^^
        (C - sigma0Difference (u + b)) ^^^
        (C - sigma0Difference (v + b)) ^^^
        (C - sigma0Difference (0#32 + b)) = 0#32) := by
  intro haff
  let m : Word := -b
  let d0 : Word := if m.getLsbD 0 then 1#32 else 0#32
  have hm0 : (m + d0).getLsbD 0 = false := by
    cases h0 : m.getLsbD 0
    · simp only [d0, h0, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    · simp only [d0, h0, ↓reduceIte]
      exact add_bit_flips_true (n := 0) (by omega) h0
  let m1 : Word := m + d0
  let d18 : Word := if m1.getLsbD 18 then 0x00040000#32 else 0#32
  let x : Word := m1 + d18
  have hx0 : x.getLsbD 0 = false := by
    cases h18 : m1.getLsbD 18
    · simp only [x, d18, h18, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
      exact hm0
    · simp only [x, d18, h18, ↓reduceIte]
      have hsh : (0x00040000#32 : Word) = 1#32 <<< 18 := by decide
      rw [hsh, add_bit_preserves_lower (by omega) (by omega)]
      exact hm0
  have hx18 : x.getLsbD 18 = false := by
    cases h18 : m1.getLsbD 18
    · simp only [x, d18, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, h18]
    · simp only [x, d18, h18, ↓reduceIte]
      have hsh : (0x00040000#32 : Word) = 1#32 <<< 18 := by decide
      rw [hsh]
      exact add_bit_flips_true (n := 18) (by omega) h18
  have h1 : x ^^^ 1#32 = x + 1#32 := by
    have hsh : (1#32 : Word) = 1#32 <<< 0 := by decide
    rw [hsh]
    exact xor_bit_of_false (n := 0) (by omega) hx0
  have h18 : x ^^^ 0x00040000#32 = x + 0x00040000#32 := by
    have hsh : (0x00040000#32 : Word) = 1#32 <<< 18 := by decide
    rw [hsh]
    exact xor_bit_of_false (n := 18) (by omega) hx18
  have hx1_18 : (x + 1#32).getLsbD 18 = false := by
    rw [← h1, BitVec.getLsbD_xor, hx18]
    decide
  have h19 : x ^^^ 1#32 ^^^ 0x00040000#32 = x + 0x00040001#32 := by
    rw [h1]
    have hsh : (0x00040000#32 : Word) = 1#32 <<< 18 := by decide
    rw [hsh, xor_bit_of_false (n := 18) (by omega) hx1_18, BitVec.add_assoc]
    rfl
  have hfour := gf2_affine_four_point (f := fun u => C - sigma0Difference (u + b)) haff
    x 1#32 0x00040000#32
  rw [h19, h1, h18] at hfour
  let a : Word := d0 + d18
  have hxb : x + b = a := by
    simp only [x, m1, m, a]
    calc
      -b + d0 + d18 + b = (-b + b) + (d0 + d18) := by ac_rfl
      _ = d0 + d18 := by rw [BitVec.add_left_neg, BitVec.zero_add]
  have hxb1 : (x + 1#32) + b = a + 1#32 := by
    rw [← hxb]; ac_rfl
  have hxb18 : (x + 0x00040000#32) + b = a + 0x00040000#32 := by
    rw [← hxb]; ac_rfl
  have hxb19 : (x + 0x00040001#32) + b = a + 0x00040001#32 := by
    rw [← hxb]; ac_rfl
  rw [hxb, hxb1, hxb18, hxb19] at hfour
  have ha : a = 0#32 ∨ a = 1#32 ∨ a = 0x00040000#32 ∨ a = 0x00040001#32 := by
    simp only [a, d0, d18]
    cases m.getLsbD 0 <;> cases m1.getLsbD 18 <;> simp
  have hbit1 := sub_q0_four_mod4_bit1 C a ha
  have hzero : ((C - sigma0Difference (a + 0x00040001#32)) ^^^
      (C - sigma0Difference (a + 1#32)) ^^^
      (C - sigma0Difference (a + 0x00040000#32)) ^^^
      (C - sigma0Difference a)).getLsbD 1 = false := by
    rw [hfour]; rfl
  rw [hzero] at hbit1
  exact Bool.false_ne_true hbit1

private theorem q0_four_mod4_bit1 (a : Word)
    (ha : a = 0#32 ∨ a = 1#32 ∨ a = 0x00040000#32 ∨ a = 0x00040001#32) :
    (sigma0Difference (a + 0x00040001#32) ^^^
      sigma0Difference (a + 1#32) ^^^
      sigma0Difference (a + 0x00040000#32) ^^^
      sigma0Difference a).getLsbD 1 = true := by
  rcases ha with rfl | rfl | rfl | rfl <;> decide

/-- Shifted `u ↦ q0(u + b)` is NEVER GF(2)-affine for ANY shift `b : Word`. -/
theorem q0_shifted_not_gf2_affine (b : Word) :
    ¬ (∀ u v : Word,
        sigma0Difference ((u ^^^ v) + b) ^^^
        sigma0Difference (u + b) ^^^
        sigma0Difference (v + b) ^^^
        sigma0Difference (0#32 + b) = 0#32) := by
  intro haff
  let m : Word := -b
  let d0 : Word := if m.getLsbD 0 then 1#32 else 0#32
  have hm0 : (m + d0).getLsbD 0 = false := by
    cases h0 : m.getLsbD 0
    · simp only [d0, h0, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    · simp only [d0, h0, ↓reduceIte]
      exact add_bit_flips_true (n := 0) (by omega) h0
  let m1 : Word := m + d0
  let d18 : Word := if m1.getLsbD 18 then 0x00040000#32 else 0#32
  let x : Word := m1 + d18
  have hx0 : x.getLsbD 0 = false := by
    cases h18 : m1.getLsbD 18
    · simp only [x, d18, h18, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
      exact hm0
    · simp only [x, d18, h18, ↓reduceIte]
      have hsh : (0x00040000#32 : Word) = 1#32 <<< 18 := by decide
      rw [hsh, add_bit_preserves_lower (by omega) (by omega)]
      exact hm0
  have hx18 : x.getLsbD 18 = false := by
    cases h18 : m1.getLsbD 18
    · simp only [x, d18, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, h18]
    · simp only [x, d18, h18, ↓reduceIte]
      have hsh : (0x00040000#32 : Word) = 1#32 <<< 18 := by decide
      rw [hsh]
      exact add_bit_flips_true (n := 18) (by omega) h18
  have h1 : x ^^^ 1#32 = x + 1#32 := by
    have hsh : (1#32 : Word) = 1#32 <<< 0 := by decide
    rw [hsh]
    exact xor_bit_of_false (n := 0) (by omega) hx0
  have h18 : x ^^^ 0x00040000#32 = x + 0x00040000#32 := by
    have hsh : (0x00040000#32 : Word) = 1#32 <<< 18 := by decide
    rw [hsh]
    exact xor_bit_of_false (n := 18) (by omega) hx18
  have hx1_18 : (x + 1#32).getLsbD 18 = false := by
    rw [← h1, BitVec.getLsbD_xor, hx18]
    decide
  have h19 : x ^^^ 1#32 ^^^ 0x00040000#32 = x + 0x00040001#32 := by
    rw [h1]
    have hsh : (0x00040000#32 : Word) = 1#32 <<< 18 := by decide
    rw [hsh, xor_bit_of_false (n := 18) (by omega) hx1_18, BitVec.add_assoc]
    rfl
  have hfour := gf2_affine_four_point (f := fun u => sigma0Difference (u + b)) haff
    x 1#32 0x00040000#32
  rw [h19, h1, h18] at hfour
  let a : Word := d0 + d18
  have hxb : x + b = a := by
    simp only [x, m1, m, a]
    calc
      -b + d0 + d18 + b = (-b + b) + (d0 + d18) := by ac_rfl
      _ = d0 + d18 := by rw [BitVec.add_left_neg, BitVec.zero_add]
  have hxb1 : (x + 1#32) + b = a + 1#32 := by rw [← hxb]; ac_rfl
  have hxb18 : (x + 0x00040000#32) + b = a + 0x00040000#32 := by rw [← hxb]; ac_rfl
  have hxb19 : (x + 0x00040001#32) + b = a + 0x00040001#32 := by rw [← hxb]; ac_rfl
  rw [hxb, hxb1, hxb18, hxb19] at hfour
  have ha : a = 0#32 ∨ a = 1#32 ∨ a = 0x00040000#32 ∨ a = 0x00040001#32 := by
    simp only [a, d0, d18]
    cases m.getLsbD 0 <;> cases m1.getLsbD 18 <;> simp
  have hbit1 := q0_four_mod4_bit1 a ha
  have hzero : (sigma0Difference (a + 0x00040001#32) ^^^
      sigma0Difference (a + 1#32) ^^^
      sigma0Difference (a + 0x00040000#32) ^^^
      sigma0Difference a).getLsbD 1 = false := by
    rw [hfour]; rfl
  rw [hzero] at hbit1
  exact Bool.false_ne_true hbit1

/-- `u ↦ C - q0(u + b)` is NEVER lower-triangular for ANY `C, b : Word` and ANY `1 ≤ k ≤ 31`. -/
theorem sub_q0_shifted_not_lower_triangular (C b : Word) (k : Nat) (hk1 : 1 ≤ k) (hk31 : k ≤ 31) :
    ∃ u u' : Word, lowEq k u u' ∧
      ¬ lowEq k (C - sigma0Difference (u + b)) (C - sigma0Difference (u' + b)) := by
  obtain ⟨u, u', hlow, hneq⟩ := q0_shifted_not_lower_triangular b k hk1 hk31
  refine ⟨u, u', hlow, ?_⟩
  rw [lowEq_sub_left_iff (by omega)]
  exact hneq

/-- **Universal Unfrozen `E16` No-Decoupling / No-Linearization Theorem (Zero Pins)**:
for ANY completely arbitrary background trajectory `u : Unfrozen20` (zero pins!),
`a2 ↦ (u.withA2 a2).localRes 16` is simultaneously never constant, never modularly affine,
never GF(2)-affine, and never lower-triangular for any `1 ≤ k ≤ 31`. -/
theorem unfrozen20_e16_a2_no_escape (u : Unfrozen20) :
    (∃ x y : Word, (u.withA2 x).localRes 16 ≠ (u.withA2 y).localRes 16) ∧
    (∀ α : Word, ∃ x y : Word,
      (u.withA2 x).localRes 16 - (u.withA2 y).localRes 16 ≠ α * (x - y)) ∧
    ¬ (∀ x y : Word,
      (u.withA2 (x ^^^ y)).localRes 16 ^^^ (u.withA2 x).localRes 16 ^^^
        (u.withA2 y).localRes 16 ^^^ (u.withA2 0#32).localRes 16 = 0#32) ∧
    (∀ k : Nat, 1 ≤ k → k ≤ 31 →
      ∃ x x' : Word, lowEq k x x' ∧
        ¬ lowEq k ((u.withA2 x).localRes 16) ((u.withA2 x').localRes 16)) := by
  have hlock : ∀ x : Word, (u.withA2 x).localRes 16 =
      streamConst u.coeff u.obs 16 - sigma0Difference (x + streamShift u.coeff u.obs 16) :=
    unfrozen20_e16_q0_lock u
  simp only [hlock]
  exact ⟨sub_q0_shifted_not_const _ _,
    fun α => sub_q0_shifted_not_mod_affine _ α _,
    sub_q0_shifted_not_gf2_affine _ _,
    fun k hk1 hk31 => sub_q0_shifted_not_lower_triangular _ _ k hk1 hk31⟩

/-- **Universal Unfrozen `E18` No-Decoupling / No-Linearization Theorem (Zero Pins)**:
for ANY completely arbitrary background trajectory `u : Unfrozen20` (zero pins!),
`a4 ↦ (u.withA4 a4).localRes 18` is simultaneously never constant, never modularly affine,
never GF(2)-affine, and never lower-triangular for any `1 ≤ k ≤ 31`. -/
theorem unfrozen20_e18_a4_no_escape (u : Unfrozen20) :
    (∃ x y : Word, (u.withA4 x).localRes 18 ≠ (u.withA4 y).localRes 18) ∧
    (∀ α : Word, ∃ x y : Word,
      (u.withA4 x).localRes 18 - (u.withA4 y).localRes 18 ≠ α * (x - y)) ∧
    ¬ (∀ x y : Word,
      (u.withA4 (x ^^^ y)).localRes 18 ^^^ (u.withA4 x).localRes 18 ^^^
        (u.withA4 y).localRes 18 ^^^ (u.withA4 0#32).localRes 18 = 0#32) ∧
    (∀ k : Nat, 1 ≤ k → k ≤ 31 →
      ∃ x x' : Word, lowEq k x x' ∧
        ¬ lowEq k ((u.withA4 x).localRes 18) ((u.withA4 x').localRes 18)) := by
  have hlock : ∀ x : Word, (u.withA4 x).localRes 18 =
      streamConst u.coeff u.obs 18 - sigma0Difference (x + streamShift u.coeff u.obs 18) :=
    unfrozen20_e18_q0_lock u
  simp only [hlock]
  exact ⟨sub_q0_shifted_not_const _ _,
    fun α => sub_q0_shifted_not_mod_affine _ α _,
    sub_q0_shifted_not_gf2_affine _ _,
    fun k hk1 hk31 => sub_q0_shifted_not_lower_triangular _ _ k hk1 hk31⟩

/-! ## Section 3: Escape-Hatch Audit — Angle A (`a10` Additive Separation & `W[10]` Coupling in `LinearA6_20`) -/

private theorem choose_zero_l (y z : Word) : choose 0#32 y z = z := by
  simp only [choose, BitVec.zero_and, BitVec.zero_xor, BitVec.not_zero, BitVec.allOnes_and]

private theorem choose_allOnes_l (y z : Word) : choose 0xffffffff#32 y z = y := by
  change choose (BitVec.allOnes 32) y z = y
  simp only [choose, BitVec.allOnes_and, BitVec.not_allOnes, BitVec.zero_and, BitVec.xor_zero]

private theorem choose_allOnes_mid (e z : Word) : choose e 0xffffffff#32 z = e ||| z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_or, hi, decide_true, Bool.true_and]
  have h1 : (0xffffffff#32 : Word).getLsbD i = true := by
    change (BitVec.allOnes 32).getLsbD i = true
    simp only [BitVec.getLsbD_allOnes, hi, decide_true]
  rw [h1, Bool.and_true]
  cases e.getLsbD i <;> cases z.getLsbD i <;> rfl

private theorem majority_comp_outer_left_l (c y : Word) : majority (~~~c) y c = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases c.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_comp_outer_right_l (c y : Word) : majority c y (~~~c) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases c.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_comp_inner_right_l (x c : Word) : majority x (~~~c) c = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases c.getLsbD i <;> rfl

private theorem temp2_comp_outer_left_l (c y : Word) :
    temp2 (~~~c) y c = bigSigma0 (~~~c) + y := by
  simp only [temp2, majority_comp_outer_left_l]

private theorem temp2_comp_outer_right_l (c y : Word) :
    temp2 c y (~~~c) = bigSigma0 c + y := by
  simp only [temp2, majority_comp_outer_right_l]

private theorem temp2_comp_inner_right_l (x c : Word) :
    temp2 x (~~~c) c = bigSigma0 x + x := by
  simp only [temp2, majority_comp_inner_right_l]

private theorem w9_cancel_alg_l (T D B C E K a2 a4 a6 : Word) :
    T - (a2 + (a6 - (D + a4)) + (B + (a4 + (C - (E + a6))) + K)) =
      T - (0#32 + (0#32 - (D + 0#32)) + (B + (0#32 + (C - (E + 0#32))) + K)) - a2 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg,
    BitVec.zero_add, BitVec.add_zero]
  calc
    T + (-a2 + (-a6 + (D + a4)) + (-B + (-a4 + (-C + (E + a6))) + -K))
        = (a4 + -a4) + (a6 + -a6) + (T + (D + (-B + (-C + E) + -K)) + -a2) := by ac_rfl
    _ = T + (D + (-B + (-C + E) + -K)) + -a2 := by
        rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]

private theorem w11_cancel_alg_l (T B C D E K a4 a6 : Word) :
    T - (a4 + (C - (D + a6)) + (B + (a6 + E) + K)) =
      T - (0#32 + (C - (D + 0#32)) + (B + (0#32 + E) + K)) - a4 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg,
    BitVec.zero_add, BitVec.add_zero]
  calc
    T + (-a4 + (-C + (D + a6)) + (-B + (-a6 + -E) + -K))
        = (a6 + -a6) + (T + ((-C + D) + (-B + -E + -K)) + -a4) := by ac_rfl
    _ = T + ((-C + D) + (-B + -E + -K)) + -a4 := by
        rw [BitVec.add_right_neg, BitVec.zero_add]

private theorem w12_cancel_alg_l (T H B E K a6 : Word) :
    T - (H + (B + (a6 + E) + K)) = T - (H + (B + (0#32 + E) + K)) - a6 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.zero_add]
  ac_rfl

/-- Neutral dummy state used purely to exhibit manifest decoupling between the right
`(target, c, a10)` side and the left `(initial, a1, a2, a4)` side of `LinearA6_20`. -/
def zeroState : State := ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩

/-- Pure right-side `LinearA6_20` projection depending ONLY on `(coeff, target, c, a10)`. -/
def rightCfg (coeff : Nat → Word) (target : State) (c a10 : Word) : LinearA6_20 :=
  ⟨coeff, zeroState, target, c, a10⟩

/-- Pure left-side `LinearA6_20` projection depending ONLY on `(coeff, initial, c)` (zero `a10`, zero `target`). -/
def leftCfg (coeff : Nat → Word) (initial : State) (c : Word) : LinearA6_20 :=
  ⟨coeff, initial, zeroState, c, 0#32⟩

/-- Constant part of `W[9]` in `LinearA6_20`, depending ONLY on `(coeff 9, c)`. -/
def w9Const (k9 c : Word) : Word :=
  impliedWord k9 ⟨a9Free c, c, c, 0#32, ~~~c, 0#32, c, 0#32⟩ 0#32

/-- Right-side `(coeff, target, c, a10)`-only additive shift in `E16` (independent of `initial, a1, a2, a4, a6`). -/
def g16 (coeff : Nat → Word) (target : State) (c a10 : Word) : Word :=
  let r := rightCfg coeff target c a10
  r.w 0#32 0#32 0#32 0#32 16 - smallSigma1 (r.w 0#32 0#32 0#32 0#32 14) -
    (a10 + w9Const (coeff 9) c)

/-- Right-side `(coeff, target, c, a10)`-only additive shift in `E18` (independent of `initial, a1, a2, a4, a6`). -/
def g18 (coeff : Nat → Word) (target : State) (c a10 : Word) : Word :=
  let r := rightCfg coeff target c a10
  r.w 0#32 0#32 0#32 0#32 18 - smallSigma1 (r.w 0#32 0#32 0#32 0#32 16) -
    r.w 0#32 0#32 0#32 0#32 11

/-- Right-side `(coeff, target, c, a10)`-only additive shift in `E19` (independent of `initial, a1, a2, a4, a6`). -/
def g19 (coeff : Nat → Word) (target : State) (c a10 : Word) : Word :=
  let r := rightCfg coeff target c a10
  r.w 0#32 0#32 0#32 0#32 19 - smallSigma1 (r.w 0#32 0#32 0#32 0#32 17) -
    r.w 0#32 0#32 0#32 0#32 12

/-- Pure `(coeff, initial, a1)`-only sum `W[0](a1) + b1(a1)` (independent of `target, c, a10, a2, a4, a6`). -/
def f01 (coeff : Nat → Word) (initial : State) (a1 : Word) : Word :=
  let l := leftCfg coeff initial 0#32
  l.w a1 0#32 0#32 0#32 0 + l.b1 a1

/-- Left-side `(coeff, initial, a1, a2)`-only term in `E16` (independent of `target, c, a10, a4, a6`). -/
def l16 (coeff : Nat → Word) (initial : State) (a1 a2 : Word) : Word :=
  let l := leftCfg coeff initial 0#32
  f01 coeff initial a1 + sigma0Difference (a2 + l.b1 a1)

/-- Left-side `(coeff, initial, c, a1, a2, a4)`-only term in `E18` (independent of `target, a10, a6`). -/
def l18 (coeff : Nat → Word) (initial : State) (c a1 a2 a4 : Word) : Word :=
  let l := leftCfg coeff initial c
  l.w a1 a2 0#32 0#32 2 + l.b3 a1 a2 + sigma0Difference (a4 + l.b3 a1 a2)

/-- Left-side `(coeff, initial, c, a1, a2, a4)`-only term in `E19` (independent of `target, a10, a6`). -/
def l19 (coeff : Nat → Word) (initial : State) (c a1 a2 a4 : Word) : Word :=
  let l := leftCfg coeff initial c
  smallSigma0 (l.w a1 a2 a4 0#32 4) + l.w a1 a2 a4 0#32 3

/-- Exact affine formula for `W[9]` in `LinearA6_20`: `W[9] = a10 - a2 + w9Const(k9, c)`,
completely independent of `a1, a4, a6, initial, target`. -/
theorem linearA6_w9_exact_a10_a2 (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.w a1 a2 a4 a6 9 = s.a10 - a2 + w9Const (s.coeff 9) s.c := by
  have he9 : (~~~s.c) + (s.a9 - temp2 s.c s.c a6) = 0xffffffff#32 :=
    Step20CrossSigmaAndLinearA6.e9_eq_allOnes s a1 a2 a4 a6
  have he9_0 : (~~~s.c) + (s.a9 - temp2 s.c s.c 0#32) = 0xffffffff#32 :=
    Step20CrossSigmaAndLinearA6.e9_eq_allOnes s a1 0#32 0#32 0#32
  have hw9_aff : s.w a1 a2 a4 a6 9 =
      impliedWord (s.coeff 9) ⟨s.a9, s.c, s.c, 0#32, ~~~s.c, 0#32, s.c, 0#32⟩ s.a10 - a2 := by
    change impliedWord (s.coeff 9) ⟨s.a9, s.c, s.c, a6, ~~~s.c, a4, s.c, a2⟩ s.a10 =
      impliedWord (s.coeff 9) ⟨s.a9, s.c, s.c, 0#32, ~~~s.c, 0#32, s.c, 0#32⟩ s.a10 - a2
    simp only [impliedWord, temp1Base, stateOf]
    rw [he9, he9_0, choose_allOnes_l, choose_allOnes_l,
      temp2_comp_outer_left_l, temp2_comp_outer_left_l,
      temp2_comp_outer_right_l, temp2_comp_outer_right_l]
    exact w9_cancel_alg_l (s.a10 - temp2 s.a9 s.c s.c) (bigSigma0 (~~~s.c))
      (bigSigma1 0xffffffff#32) s.c (bigSigma0 s.c) (s.coeff 9) a2 a4 a6
  rw [hw9_aff, impliedWord_next_add]
  change s.a10 + w9Const (s.coeff 9) s.c - a2 = s.a10 - a2 + w9Const (s.coeff 9) s.c
  simp only [BitVec.sub_eq_add_neg]
  ac_rfl

private theorem linearA6_w11_exact_a4 (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.w a1 a2 a4 a6 11 = (rightCfg s.coeff s.target s.c s.a10).w 0#32 0#32 0#32 0#32 11 - a4 := by
  have he11 : s.c + (s.a11 - temp2 s.a10 s.a9 s.c) = 0xffffffff#32 :=
    Step20CrossSigmaAndLinearA6.e11_eq_allOnes s a1 a2 a4 a6
  change impliedWord (s.coeff 11) ⟨s.a11, s.a10, s.a9, s.c, s.c, a6, ~~~s.c, a4⟩ s.a12 =
    impliedWord (s.coeff 11) ⟨s.a11, s.a10, s.a9, s.c, s.c, 0#32, ~~~s.c, 0#32⟩ s.a12 - a4
  simp only [impliedWord, temp1Base, stateOf]
  rw [he11, choose_allOnes_l, choose_allOnes_l,
    temp2_comp_outer_right_l, temp2_comp_outer_right_l]
  exact w11_cancel_alg_l (s.a12 - temp2 s.a11 s.a10 s.a9)
    (bigSigma1 0xffffffff#32) s.c (bigSigma0 s.c) (s.a10 - temp2 s.a9 s.c s.c)
    (s.coeff 11) a4 a6

private theorem linearA6_w12_exact_a6 (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.w a1 a2 a4 a6 12 = (rightCfg s.coeff s.target s.c s.a10).w 0#32 0#32 0#32 0#32 12 - a6 := by
  have he12 : s.c + (s.a12 - temp2 s.a11 s.a10 s.a9) = 0#32 :=
    Step20CrossSigmaAndLinearA6.e12_eq_zero s a1 a2 a4 a6
  have he9 : (~~~s.c) + (s.a9 - temp2 s.c s.c a6) = 0xffffffff#32 :=
    Step20CrossSigmaAndLinearA6.e9_eq_allOnes s a1 a2 a4 a6
  have he9_0 : (~~~s.c) + (s.a9 - temp2 s.c s.c 0#32) = 0xffffffff#32 :=
    Step20CrossSigmaAndLinearA6.e9_eq_allOnes s a1 0#32 0#32 0#32
  change impliedWord (s.coeff 12) ⟨s.a12, s.a11, s.a10, s.a9, s.c, s.c, a6, ~~~s.c⟩
      (historyWord (historyOf s.target) 7) =
    impliedWord (s.coeff 12) ⟨s.a12, s.a11, s.a10, s.a9, s.c, s.c, 0#32, ~~~s.c⟩
      (historyWord (historyOf s.target) 7) - a6
  simp only [impliedWord, temp1Base, stateOf]
  rw [he12, he9, he9_0, choose_zero_l, choose_zero_l]
  exact w12_cancel_alg_l (historyWord (historyOf s.target) 7 - temp2 s.a12 s.a11 s.a10)
    0xffffffff#32 (bigSigma1 0#32) (s.a10 - temp2 s.a9 s.c s.c) (s.coeff 12) a6

private theorem linearA6_w1_eq (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.w a1 a2 a4 a6 1 = a2 + (leftCfg s.coeff s.initial 0#32).b1 a1 := by
  change impliedWord (s.coeff 1) ((leftCfg s.coeff s.initial 0#32).historyAt a1 0#32 0#32 0#32 1) a2 =
    a2 + impliedWord (s.coeff 1) ((leftCfg s.coeff s.initial 0#32).historyAt a1 0#32 0#32 0#32 1) 0#32
  exact impliedWord_next_add _ _ _

private theorem linearA6_w3_eq (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.w a1 a2 a4 a6 3 = a4 + (leftCfg s.coeff s.initial s.c).b3 a1 a2 := by
  change impliedWord (s.coeff 3) ((leftCfg s.coeff s.initial s.c).historyAt a1 a2 0#32 0#32 3) a4 =
    a4 + impliedWord (s.coeff 3) ((leftCfg s.coeff s.initial s.c).historyAt a1 a2 0#32 0#32 3) 0#32
  exact impliedWord_next_add _ _ _

private theorem sep_q0_alg (wHi s1 wMid x b wLo : Word) :
    wHi - (s1 + (wMid - x) + smallSigma0 (x + b) + wLo) =
      (wHi - s1 - wMid) - ((wLo + b) + sigma0Difference (x + b)) := by
  simp only [sigma0Difference, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc
    wHi + (-s1 + (-wMid + x) + -smallSigma0 (x + b) + -wLo)
        = (b + -b) + (wHi + (-s1 + (-wMid + x) + -smallSigma0 (x + b) + -wLo)) := by
          rw [BitVec.add_right_neg, BitVec.zero_add]
    _ = wHi + -s1 + -wMid + (-wLo + -b + (-smallSigma0 (x + b) + (x + b))) := by ac_rfl

private theorem sep_e16_alg (w16 s1_14 a10 c9 a2 b w0 : Word) :
    w16 - (s1_14 + (a10 - a2 + c9) + smallSigma0 (a2 + b) + w0) =
      (w16 - s1_14 - (a10 + c9)) - ((w0 + b) + sigma0Difference (a2 + b)) := by
  have hrew : a10 - a2 + c9 = (a10 + c9) - a2 := by
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  rw [hrew]
  exact sep_q0_alg w16 s1_14 (a10 + c9) a2 b w0

private theorem sep_e19_alg (w19 s1_17 w12 a6 s0_4 w3 : Word) :
    w19 - (s1_17 + (w12 - a6) + s0_4 + w3) =
      (w19 - s1_17 - w12) - (s0_4 + w3) + a6 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  ac_rfl

private theorem sep_e17_alg (w17 s1_15 w10 s0_2 w1 : Word) :
    w17 - (s1_15 + w10 + s0_2 + w1) = (w17 - s1_15 - w10) - (s0_2 + w1) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

/-- **Exact Additive Separation of `(c, a10)` from `(a1, a2)` in `E16`**:
`E16(a1, a2, a4, a6; c, a10) = g16(coeff, target, c, a10) - l16(coeff, initial, a1, a2)`. -/
private theorem rightCfg_a9 (s : LinearA6_20) :
    s.a9 = (rightCfg s.coeff s.target s.c s.a10).a9 := rfl

private theorem rightCfg_a11 (s : LinearA6_20) :
    s.a11 = (rightCfg s.coeff s.target s.c s.a10).a11 := rfl

private theorem rightCfg_a12 (s : LinearA6_20) :
    s.a12 = (rightCfg s.coeff s.target s.c s.a10).a12 := rfl

private theorem rightCfg_w14 (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.w a1 a2 a4 a6 14 = (rightCfg s.coeff s.target s.c s.a10).w 0#32 0#32 0#32 0#32 14 := by
  let ht := historyOf s.target
  change impliedWord (s.coeff 14) ⟨ht.x6, ht.x7, s.a12, s.a11, s.a10, s.a9, s.c, s.c⟩ ht.x5 =
    impliedWord (s.coeff 14)
      ⟨ht.x6, ht.x7, (rightCfg s.coeff s.target s.c s.a10).a12,
        (rightCfg s.coeff s.target s.c s.a10).a11, s.a10,
        (rightCfg s.coeff s.target s.c s.a10).a9, s.c, s.c⟩ ht.x5
  rw [rightCfg_a9, rightCfg_a11, rightCfg_a12]

private theorem rightCfg_w15 (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.w a1 a2 a4 a6 15 = (rightCfg s.coeff s.target s.c s.a10).w 0#32 0#32 0#32 0#32 15 := by
  let ht := historyOf s.target
  change impliedWord (s.coeff 15) ⟨ht.x5, ht.x6, ht.x7, s.a12, s.a11, s.a10, s.a9, s.c⟩ ht.x4 =
    impliedWord (s.coeff 15)
      ⟨ht.x5, ht.x6, ht.x7, (rightCfg s.coeff s.target s.c s.a10).a12,
        (rightCfg s.coeff s.target s.c s.a10).a11, s.a10,
        (rightCfg s.coeff s.target s.c s.a10).a9, s.c⟩ ht.x4
  rw [rightCfg_a9, rightCfg_a11, rightCfg_a12]

private theorem rightCfg_w16 (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.w a1 a2 a4 a6 16 = (rightCfg s.coeff s.target s.c s.a10).w 0#32 0#32 0#32 0#32 16 := by
  let ht := historyOf s.target
  change impliedWord (s.coeff 16) ⟨ht.x4, ht.x5, ht.x6, ht.x7, s.a12, s.a11, s.a10, s.a9⟩ ht.x3 =
    impliedWord (s.coeff 16)
      ⟨ht.x4, ht.x5, ht.x6, ht.x7, (rightCfg s.coeff s.target s.c s.a10).a12,
        (rightCfg s.coeff s.target s.c s.a10).a11, s.a10,
        (rightCfg s.coeff s.target s.c s.a10).a9⟩ ht.x3
  rw [rightCfg_a9, rightCfg_a11, rightCfg_a12]

private theorem rightCfg_w17 (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.w a1 a2 a4 a6 17 = (rightCfg s.coeff s.target s.c s.a10).w 0#32 0#32 0#32 0#32 17 := by
  let ht := historyOf s.target
  change impliedWord (s.coeff 17) ⟨ht.x3, ht.x4, ht.x5, ht.x6, ht.x7, s.a12, s.a11, s.a10⟩ ht.x2 =
    impliedWord (s.coeff 17)
      ⟨ht.x3, ht.x4, ht.x5, ht.x6, ht.x7, (rightCfg s.coeff s.target s.c s.a10).a12,
        (rightCfg s.coeff s.target s.c s.a10).a11, s.a10⟩ ht.x2
  rw [rightCfg_a11, rightCfg_a12]

private theorem rightCfg_w18 (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.w a1 a2 a4 a6 18 = (rightCfg s.coeff s.target s.c s.a10).w 0#32 0#32 0#32 0#32 18 := by
  let ht := historyOf s.target
  change impliedWord (s.coeff 18) ⟨ht.x2, ht.x3, ht.x4, ht.x5, ht.x6, ht.x7, s.a12, s.a11⟩ ht.x1 =
    impliedWord (s.coeff 18)
      ⟨ht.x2, ht.x3, ht.x4, ht.x5, ht.x6, ht.x7, (rightCfg s.coeff s.target s.c s.a10).a12,
        (rightCfg s.coeff s.target s.c s.a10).a11⟩ ht.x1
  rw [rightCfg_a11, rightCfg_a12]

private theorem rightCfg_w19 (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.w a1 a2 a4 a6 19 = (rightCfg s.coeff s.target s.c s.a10).w 0#32 0#32 0#32 0#32 19 := by
  let ht := historyOf s.target
  change impliedWord (s.coeff 19) ⟨ht.x1, ht.x2, ht.x3, ht.x4, ht.x5, ht.x6, ht.x7, s.a12⟩ ht.x0 =
    impliedWord (s.coeff 19)
      ⟨ht.x1, ht.x2, ht.x3, ht.x4, ht.x5, ht.x6, ht.x7,
        (rightCfg s.coeff s.target s.c s.a10).a12⟩ ht.x0
  rw [rightCfg_a12]

private theorem leftCfg_w0 (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.w a1 a2 a4 a6 0 = (leftCfg s.coeff s.initial 0#32).w a1 0#32 0#32 0#32 0 := by
  let hi := historyOf s.initial
  change impliedWord (s.coeff 0) hi a1 = impliedWord (s.coeff 0) hi a1
  rfl

private theorem leftCfg_w1 (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.w a1 a2 a4 a6 1 = (leftCfg s.coeff s.initial s.c).w a1 a2 0#32 0#32 1 := by
  let hi := historyOf s.initial
  change impliedWord (s.coeff 1) ⟨a1, hi.x0, hi.x1, hi.x2, hi.x3, hi.x4, hi.x5, hi.x6⟩ a2 =
    impliedWord (s.coeff 1) ⟨a1, hi.x0, hi.x1, hi.x2, hi.x3, hi.x4, hi.x5, hi.x6⟩ a2
  rfl

private theorem leftCfg_w2 (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.w a1 a2 a4 a6 2 = (leftCfg s.coeff s.initial s.c).w a1 a2 0#32 0#32 2 := by
  let hi := historyOf s.initial
  change impliedWord (s.coeff 2) ⟨a2, a1, hi.x0, hi.x1, hi.x2, hi.x3, hi.x4, hi.x5⟩ s.c =
    impliedWord (s.coeff 2) ⟨a2, a1, hi.x0, hi.x1, hi.x2, hi.x3, hi.x4, hi.x5⟩ s.c
  rfl

private theorem leftCfg_w3 (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.w a1 a2 a4 a6 3 = (leftCfg s.coeff s.initial s.c).w a1 a2 a4 0#32 3 := by
  let hi := historyOf s.initial
  change impliedWord (s.coeff 3) ⟨s.c, a2, a1, hi.x0, hi.x1, hi.x2, hi.x3, hi.x4⟩ a4 =
    impliedWord (s.coeff 3) ⟨s.c, a2, a1, hi.x0, hi.x1, hi.x2, hi.x3, hi.x4⟩ a4
  rfl

private theorem leftCfg_w4 (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.w a1 a2 a4 a6 4 = (leftCfg s.coeff s.initial s.c).w a1 a2 a4 0#32 4 := by
  let hi := historyOf s.initial
  change impliedWord (s.coeff 4) ⟨a4, s.c, a2, a1, hi.x0, hi.x1, hi.x2, hi.x3⟩ (~~~s.c) =
    impliedWord (s.coeff 4) ⟨a4, s.c, a2, a1, hi.x0, hi.x1, hi.x2, hi.x3⟩ (~~~s.c)
  rfl

theorem linearA6_e16_additive_sep_a10_c (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.localRes a1 a2 a4 a6 16 =
      g16 s.coeff s.target s.c s.a10 - l16 s.coeff s.initial a1 a2 := by
  unfold LinearA6_20.localRes g16 l16 f01
  dsimp only
  change s.w a1 a2 a4 a6 16 - (smallSigma1 (s.w a1 a2 a4 a6 14) + s.w a1 a2 a4 a6 9 +
      smallSigma0 (s.w a1 a2 a4 a6 1) + s.w a1 a2 a4 a6 0) = _
  rw [rightCfg_w16, rightCfg_w14, leftCfg_w0, linearA6_w9_exact_a10_a2, linearA6_w1_eq]
  exact sep_e16_alg _ _ _ _ _ _ _

/-- **Exact Additive Separation of `a10` from `(a1, a2, a4)` in `E18`**:
`E18(a1, a2, a4, a6; c, a10) = g18(coeff, target, c, a10) - l18(coeff, initial, c, a1, a2, a4)`. -/
theorem linearA6_e18_additive_sep_a10 (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.localRes a1 a2 a4 a6 18 =
      g18 s.coeff s.target s.c s.a10 - l18 s.coeff s.initial s.c a1 a2 a4 := by
  unfold LinearA6_20.localRes g18 l18
  dsimp only
  change s.w a1 a2 a4 a6 18 - (smallSigma1 (s.w a1 a2 a4 a6 16) + s.w a1 a2 a4 a6 11 +
      smallSigma0 (s.w a1 a2 a4 a6 3) + s.w a1 a2 a4 a6 2) = _
  rw [rightCfg_w18, rightCfg_w16, leftCfg_w2, linearA6_w11_exact_a4, linearA6_w3_eq]
  exact sep_q0_alg _ _ _ _ _ _

/-- **Exact Additive Separation of `a10` from `(a1, a2, a4)` in `E19`**:
`E19(a1, a2, a4, a6; c, a10) = g19(coeff, target, c, a10) - l19(coeff, initial, c, a1, a2, a4) + a6`. -/
theorem linearA6_e19_additive_sep_a10 (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.localRes a1 a2 a4 a6 19 =
      g19 s.coeff s.target s.c s.a10 - l19 s.coeff s.initial s.c a1 a2 a4 + a6 := by
  unfold LinearA6_20.localRes g19 l19
  dsimp only
  change s.w a1 a2 a4 a6 19 - (smallSigma1 (s.w a1 a2 a4 a6 17) + s.w a1 a2 a4 a6 12 +
      smallSigma0 (s.w a1 a2 a4 a6 4) + s.w a1 a2 a4 a6 3) = _
  rw [rightCfg_w19, rightCfg_w17, leftCfg_w4, leftCfg_w3, linearA6_w12_exact_a6]
  exact sep_e19_alg _ _ _ _ _ _

/-- `solveA6` splits additively into `l19(initial, c, a1, a2, a4) - g19(target, c, a10)`. -/
theorem linearA6_solveA6_additive_sep_a10 (s : LinearA6_20) (a1 a2 a4 : Word) :
    s.solveA6 a1 a2 a4 =
      l19 s.coeff s.initial s.c a1 a2 a4 - g19 s.coeff s.target s.c s.a10 := by
  unfold LinearA6_20.solveA6
  have hz : (0 : Word) = 0#32 := rfl
  rw [hz, linearA6_e19_additive_sep_a10 s a1 a2 a4 0#32, BitVec.add_zero]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  ac_rfl

/-- **Exact 3-Equation MITM Separation Theorem (`a10` vs `(a1, a2, a4)`)**:
Across ALL THREE equations `(E16, E18, E19)` simultaneously, `a10` separates completely additively
from `(a1, a2, a4)` with ZERO cross-terms, allowing `E16 = 0` (and even `(E16, E18) = (0, 0)`)
to be matched via `a10` lookup without inverting `q0(W[1])` or `q0(W[3])`! -/
theorem linearA6_core3_mitm_a10_iff (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    (s.localRes a1 a2 a4 a6 16 = 0#32 ∧
      s.localRes a1 a2 a4 a6 18 = 0#32 ∧
      s.localRes a1 a2 a4 a6 19 = 0#32) ↔
    (g16 s.coeff s.target s.c s.a10 = l16 s.coeff s.initial a1 a2 ∧
      g18 s.coeff s.target s.c s.a10 = l18 s.coeff s.initial s.c a1 a2 a4 ∧
      a6 = l19 s.coeff s.initial s.c a1 a2 a4 - g19 s.coeff s.target s.c s.a10) := by
  rw [linearA6_e16_additive_sep_a10_c, linearA6_e18_additive_sep_a10,
    Step20CrossSigmaAndLinearA6.e19_iff_solveA6, linearA6_solveA6_additive_sep_a10,
    sub_eq_zero_iff, sub_eq_zero_iff]

/-- **Exact `W[10]` Simplification & Single-Word `e10` Coupling Theorem**:
In `LinearA6_20`, `a11 - temp2 a10 a9 c` cancels `a10` identically to `0xffffffff - c`,
`f10 = e9 = 0xffffffff`, and `a10` couples with `(a4, a6)` inside `W[10]` (the ONLY coupling
in `E17`) exclusively through the single word `e10 = a6 + a10 - temp2 a9 c c`! -/
theorem linearA6_w10_exact_e10_coupling (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.w a1 a2 a4 a6 10 =
      (0xffffffff#32 - s.c) -
        ((s.c + (s.c - temp2 a6 (~~~s.c) a4)) +
          (bigSigma1 (a6 + (s.a10 - temp2 s.a9 s.c s.c)) +
            ((a6 + (s.a10 - temp2 s.a9 s.c s.c)) ||| (a4 + (s.c - (bigSigma0 s.c + a6)))) +
            s.coeff 10)) := by
  have he9 : (~~~s.c) + (s.a9 - temp2 s.c s.c a6) = 0xffffffff#32 :=
    Step20CrossSigmaAndLinearA6.e9_eq_allOnes s a1 a2 a4 a6
  have ha11_cancel : s.a11 - temp2 s.a10 s.a9 s.c = 0xffffffff#32 - s.c := by
    change (0xffffffff#32 + temp2 s.a10 (a9Free s.c) s.c - s.c) -
      temp2 s.a10 (a9Free s.c) s.c = 0xffffffff#32 - s.c
    simp only [BitVec.sub_eq_add_neg]
    calc
      0xffffffff#32 + temp2 s.a10 (a9Free s.c) s.c + -s.c + -temp2 s.a10 (a9Free s.c) s.c
          = 0xffffffff#32 + -s.c +
              (temp2 s.a10 (a9Free s.c) s.c + -temp2 s.a10 (a9Free s.c) s.c) := by ac_rfl
      _ = 0xffffffff#32 + -s.c := by rw [BitVec.add_right_neg, BitVec.add_zero]
  change impliedWord (s.coeff 10) ⟨s.a10, s.a9, s.c, s.c, a6, ~~~s.c, a4, s.c⟩ s.a11 = _
  simp only [impliedWord, temp1Base, stateOf]
  rw [ha11_cancel, he9, choose_allOnes_mid, temp2_comp_outer_right_l]

/-- Codimension-2 slice value `a6Kill c a10` forcing `e10 = 0xffffffff#32`. -/
def a6Kill (c a10 : Word) : Word :=
  0xffffffff#32 + temp2 (a9Free c) c c - a10

/-- Right-side `(coeff, target, c, a10)`-only `E17` term on the slice `a4 = c, a6 = a6Kill c a10`. -/
def g17Slice (coeff : Nat → Word) (target : State) (c a10 : Word) : Word :=
  let r := rightCfg coeff target c a10
  let a6 := a6Kill c a10
  r.w 0#32 0#32 0#32 0#32 17 - smallSigma1 (r.w 0#32 0#32 0#32 0#32 15) -
    ((0xffffffff#32 - c) -
      ((c + (c - (bigSigma0 a6 + a6))) + (bigSigma1 0xffffffff#32 + 0xffffffff#32 + coeff 10)))

/-- Left-side `(coeff, initial, c, a1, a2)`-only `E17` term (independent of `target, a10, a4, a6`). -/
def l17Slice (coeff : Nat → Word) (initial : State) (c a1 a2 : Word) : Word :=
  let l := leftCfg coeff initial c
  smallSigma0 (l.w a1 a2 0#32 0#32 2) + l.w a1 a2 0#32 0#32 1

/-- **4-Equation Simultaneous Additive Separation on the Codimension-2 Slice (`a4 = c, e10 = 0xffffffff`)**:
Pinning `a4 = c` and `a6 = a6Kill c a10` breaks the `W[10]` coupling so `E17` ALSO separates
additively between `a10` and `(a1, a2)` (at the cost of reducing DOF to `64 + 32 = 96 < 128` per `c`). -/
theorem linearA6_e17_4eq_full_sep_on_slice (s : LinearA6_20) (a1 a2 : Word) :
    s.localRes a1 a2 s.c (a6Kill s.c s.a10) 17 =
      g17Slice s.coeff s.target s.c s.a10 - l17Slice s.coeff s.initial s.c a1 a2 := by
  have he10 : a6Kill s.c s.a10 + (s.a10 - temp2 s.a9 s.c s.c) = 0xffffffff#32 := by
    change (0xffffffff#32 + temp2 (a9Free s.c) s.c s.c - s.a10) +
      (s.a10 - temp2 (a9Free s.c) s.c s.c) = 0xffffffff#32
    simp only [BitVec.sub_eq_add_neg]
    calc
      0xffffffff#32 + temp2 (a9Free s.c) s.c s.c + -s.a10 +
          (s.a10 + -temp2 (a9Free s.c) s.c s.c)
          = 0xffffffff#32 + (-s.a10 + s.a10) +
              (temp2 (a9Free s.c) s.c s.c + -temp2 (a9Free s.c) s.c s.c) := by ac_rfl
      _ = 0xffffffff#32 := by
          rw [BitVec.add_left_neg, BitVec.add_right_neg, BitVec.add_zero, BitVec.add_zero]
  have hor : ∀ z : Word, (0xffffffff#32 : Word) ||| z = 0xffffffff#32 := fun z => by
    change BitVec.allOnes 32 ||| z = BitVec.allOnes 32
    exact BitVec.allOnes_or
  unfold LinearA6_20.localRes g17Slice l17Slice
  dsimp only
  change s.w a1 a2 s.c (a6Kill s.c s.a10) 17 -
      (smallSigma1 (s.w a1 a2 s.c (a6Kill s.c s.a10) 15) +
        s.w a1 a2 s.c (a6Kill s.c s.a10) 10 +
        smallSigma0 (s.w a1 a2 s.c (a6Kill s.c s.a10) 2) +
        s.w a1 a2 s.c (a6Kill s.c s.a10) 1) = _
  rw [rightCfg_w17, rightCfg_w15, leftCfg_w2, leftCfg_w1,
    linearA6_w10_exact_e10_coupling, he10, hor, temp2_comp_inner_right_l]
  exact sep_e17_alg _ _ _ _ _

/-! ## Section 4: Escape-Hatch Audit — Angles B & C (`w1 = a2 + b1(a1)` Reparameterization & Universal Non-Degeneracy of `W[0] + b1`) -/

/-- State-dependent shift `δ(initial) = d - temp2 a b c` inside `e1 = a1 + δ(initial)`. -/
def f01Delta (initial : State) : Word :=
  initial.d - temp2 initial.a initial.b initial.c

/-- `a1`-independent constant part of `W[0](a1) + b1(a1)`. -/
def f01Const (coeff : Nat → Word) (initial : State) : Word :=
  -temp2 initial.a initial.b initial.c - temp1Base (coeff 0) initial - initial.g - coeff 1

/-- **Exact Closed-Form Expansion of `f01(a1) = W[0](a1) + b1(a1)`** directly in terms of `initial`
and `coeff 0, coeff 1`. -/
theorem f01_exact_expansion (coeff : Nat → Word) (initial : State) (a1 : Word) :
    f01 coeff initial a1 =
      f01Const coeff initial + a1 - bigSigma0 a1 - majority a1 initial.a initial.b -
        bigSigma1 (a1 + f01Delta initial) - choose (a1 + f01Delta initial) initial.e initial.f := by
  have hst0 : stateOf (historyOf initial) = initial := stateOf_historyOf initial
  have hst1 : stateOf (push (historyOf initial) a1) =
      ⟨a1, initial.a, initial.b, initial.c, a1 + f01Delta initial,
        initial.e, initial.f, initial.g⟩ := by
    have hround := round_impliedWord (coeff 0) (historyOf initial) a1
    rw [hst0] at hround
    rw [← hround]
    have ht1 : impliedWord (coeff 0) (historyOf initial) a1 + temp1Base (coeff 0) initial =
        a1 - temp2 initial.a initial.b initial.c := by
      unfold impliedWord
      rw [hst0]
      change a1 - temp2 initial.a initial.b initial.c - temp1Base (coeff 0) initial +
        temp1Base (coeff 0) initial = a1 - temp2 initial.a initial.b initial.c
      exact BitVec.sub_add_cancel _ _
    unfold round
    dsimp only
    rw [ht1]
    have ha : a1 - temp2 initial.a initial.b initial.c + temp2 initial.a initial.b initial.c = a1 :=
      BitVec.sub_add_cancel _ _
    have he : initial.d + (a1 - temp2 initial.a initial.b initial.c) = a1 + f01Delta initial := by
      unfold f01Delta
      simp only [BitVec.sub_eq_add_neg]
      ac_rfl
    rw [ha, he]
  have hw0 : (leftCfg coeff initial 0#32).w a1 0#32 0#32 0#32 0 =
      a1 - temp2 initial.a initial.b initial.c - temp1Base (coeff 0) initial := by
    change impliedWord (coeff 0) (historyOf initial) a1 = _
    unfold impliedWord
    rw [hst0]
    rfl
  have hb1 : (leftCfg coeff initial 0#32).b1 a1 =
      0#32 - temp2 a1 initial.a initial.b -
        (initial.g + (bigSigma1 (a1 + f01Delta initial) +
          choose (a1 + f01Delta initial) initial.e initial.f + coeff 1)) := by
    change impliedWord (coeff 1) (push (historyOf initial) a1) 0#32 = _
    unfold impliedWord
    rw [hst1]
    rfl
  unfold f01 f01Const
  dsimp only
  rw [hw0, hb1]
  unfold temp2
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.zero_add]
  ac_rfl

/-- Special-initial-state cancellation check: setting `initial.b = ~~~initial.a` and
`initial.e = initial.f` cancels `+a1` against `majority` and collapses `choose` to constant,
leaving `const - bigSigma0 a1 - bigSigma1 (a1 + δ)` (still universally non-degenerate!). -/
theorem f01_special_initial_cancel (coeff : Nat → Word) (initial : State) (a1 : Word)
    (hb : initial.b = ~~~initial.a) (hf : initial.f = initial.e) :
    f01 coeff initial a1 =
      (f01Const coeff initial - initial.e) - bigSigma0 a1 - bigSigma1 (a1 + f01Delta initial) := by
  have hmaj : majority a1 initial.a (~~~initial.a) = a1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      hi, decide_true, Bool.true_and]
    cases a1.getLsbD i <;> cases initial.a.getLsbD i <;> rfl
  have hch : choose (a1 + f01Delta initial) initial.e initial.e = initial.e := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      hi, decide_true, Bool.true_and]
    cases (a1 + f01Delta initial).getLsbD i <;> cases initial.e.getLsbD i <;> rfl
  rw [f01_exact_expansion, hb, hf, hmaj, hch]
  simp only [BitVec.sub_eq_add_neg]
  calc
    f01Const coeff initial + a1 + -bigSigma0 a1 + -a1 +
        -bigSigma1 (a1 + f01Delta initial) + -initial.e
        = (a1 + -a1) + (f01Const coeff initial + -initial.e +
            -bigSigma0 a1 + -bigSigma1 (a1 + f01Delta initial)) := by ac_rfl
    _ = f01Const coeff initial + -initial.e +
          -bigSigma0 a1 + -bigSigma1 (a1 + f01Delta initial) := by
        rw [BitVec.add_right_neg, BitVec.zero_add]

/-- **Angle B — `w1 = a2 + b1(a1)` Reparameterization & 3-Way Additive Separation of `E16`**:
Fixing `a2 := w1 - s.b1 a1` freezes `W[1] = w1` (and `smallSigma0 (W[1]) = smallSigma0 w1`)
constant, separating `E16` into three completely decoupled 1-block terms:
`g16(c, a10) - q0(w1) - f01(a1)`! -/
theorem e16_reparam_w1_3way_sep (s : LinearA6_20) (a1 w1 a4 a6 : Word) :
    s.w a1 (w1 - s.b1 a1) a4 a6 1 = w1 ∧
    s.localRes a1 (w1 - s.b1 a1) a4 a6 16 =
      g16 s.coeff s.target s.c s.a10 - sigma0Difference w1 - f01 s.coeff s.initial a1 ∧
    (s.localRes a1 (w1 - s.b1 a1) a4 a6 16 = 0#32 ↔
      f01 s.coeff s.initial a1 + sigma0Difference w1 = g16 s.coeff s.target s.c s.a10) := by
  have hb1eq : s.b1 a1 = (leftCfg s.coeff s.initial 0#32).b1 a1 := rfl
  have hw1 : s.w a1 (w1 - s.b1 a1) a4 a6 1 = w1 := by
    rw [linearA6_w1_eq, ← hb1eq, BitVec.sub_add_cancel]
  have hres : s.localRes a1 (w1 - s.b1 a1) a4 a6 16 =
      g16 s.coeff s.target s.c s.a10 - sigma0Difference w1 - f01 s.coeff s.initial a1 := by
    rw [linearA6_e16_additive_sep_a10_c, l16, ← hb1eq, BitVec.sub_add_cancel]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    ac_rfl
  refine ⟨hw1, hres, ?_⟩
  rw [hres]
  have hrew : g16 s.coeff s.target s.c s.a10 - sigma0Difference w1 - f01 s.coeff s.initial a1 =
      g16 s.coeff s.target s.c s.a10 - (f01 s.coeff s.initial a1 + sigma0Difference w1) := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    ac_rfl
  rw [hrew, sub_eq_zero_iff, eq_comm]

/-- **Angle C — Exact Coordinate-Change Bijection & Curve Characterization in `E16`**:
1. `(a1, a2) ↦ (a1, a2 + s.b1 a1)` is an exact bijection with inverse `(a1, w1) ↦ (a1, w1 - s.b1 a1)`.
2. Along ANY curve `a2 = φ(a1)`, `E16 = 0 ↔ q0(φ(a1) + b1(a1)) = g16(c, a10) - f01(a1)`.
3. Coupling `(a2, c)` separates additively in `E16`: `c` enters ONLY via `g16(c, a10)`,
   completely decoupled from `(a1, a2)`! -/
theorem e16_coord_bijection_and_curve (s : LinearA6_20) (a1 a2 w1 a4 a6 : Word) (φ : Word → Word) :
    ((a2 + s.b1 a1) - s.b1 a1 = a2 ∧ (w1 - s.b1 a1) + s.b1 a1 = w1) ∧
    (s.localRes a1 (φ a1) a4 a6 16 = 0#32 ↔
      sigma0Difference (φ a1 + s.b1 a1) =
        g16 s.coeff s.target s.c s.a10 - f01 s.coeff s.initial a1) := by
  refine ⟨⟨BitVec.add_sub_cancel a2 (s.b1 a1), BitVec.sub_add_cancel w1 (s.b1 a1)⟩, ?_⟩
  have hb1eq : s.b1 a1 = (leftCfg s.coeff s.initial 0#32).b1 a1 := rfl
  rw [linearA6_e16_additive_sep_a10_c, l16, ← hb1eq]
  have hrew : g16 s.coeff s.target s.c s.a10 -
        (f01 s.coeff s.initial a1 + sigma0Difference (φ a1 + s.b1 a1)) =
      (g16 s.coeff s.target s.c s.a10 - f01 s.coeff s.initial a1) -
        sigma0Difference (φ a1 + s.b1 a1) := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    ac_rfl
  rw [hrew, sub_eq_zero_iff, eq_comm]

/-! ### Universal Non-Degeneracy of `f01(a1) = W[0](a1) + b1(a1)` over ALL Initial States -/

private theorem add_bit_flips (x : Word) {n : Nat} (hn : n < 32) :
    (x + (1#32 <<< n)).getLsbD n = !(x.getLsbD n) := by
  cases hx : x.getLsbD n
  · rw [← xor_bit_of_false hn hx, BitVec.getLsbD_xor, hx, Bool.false_xor]
    have hpow : (1#32 <<< n).toNat = 2 ^ n := toNat_one_shl hn
    change ((1#32 <<< n).toNat).testBit n = true
    rw [hpow, Nat.testBit_two_pow, decide_eq_true rfl]
  · exact add_bit_flips_true hn hx

private theorem add_msb_eq_xor (x : Word) : x + 0x80000000#32 = x ^^^ 0x80000000#32 := by
  have hsh : (0x80000000#32 : Word) = 1#32 <<< 31 := by decide
  cases hx : x.getLsbD 31
  · rw [hsh]; exact (xor_bit_of_false (n := 31) (by omega) hx).symm
  · let y : Word := x ^^^ 0x80000000#32
    have hy31 : y.getLsbD 31 = false := by
      simp only [y, BitVec.getLsbD_xor, hx]
      decide
    have hyadd : y + 0x80000000#32 = x := by
      rw [hsh, ← xor_bit_of_false (n := 31) (by omega) hy31, ← hsh]
      simp only [y, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    have h2 : (0x80000000#32 : Word) + 0x80000000#32 = 0#32 := by decide
    calc
      x + 0x80000000#32 = (y + 0x80000000#32) + 0x80000000#32 := by rw [hyadd]
      _ = y + (0x80000000#32 + 0x80000000#32) := BitVec.add_assoc _ _ _
      _ = y + 0#32 := by rw [h2]
      _ = y := BitVec.add_zero y

private theorem rotateRight_xor (x y : Word) (n : Nat) :
    (x ^^^ y).rotateRight n = x.rotateRight n ^^^ y.rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
  split <;> rfl

private theorem bigSigma0_xor (x y : Word) : bigSigma0 (x ^^^ y) = bigSigma0 x ^^^ bigSigma0 y := by
  unfold bigSigma0
  simp only [rotateRight_xor]
  ac_rfl

private theorem bigSigma1_xor (x y : Word) : bigSigma1 (x ^^^ y) = bigSigma1 x ^^^ bigSigma1 y := by
  unfold bigSigma1
  simp only [rotateRight_xor]
  ac_rfl

private theorem lowEq_xor_const {k : Nat} {x y c : Word}
    (hxy : lowEq k x y) (hc : lowEq k c 0#32) : lowEq k (x ^^^ c) y := by
  intro i hi
  rw [BitVec.getLsbD_xor, hc i hi, BitVec.getLsbD_zero, Bool.xor_false, hxy i hi]

private theorem lowEq_bigSigma0_msb : lowEq 8 (bigSigma0 0x80000000#32) 0#32 := by
  rw [lowEq_iff_mod]; decide

private theorem lowEq_bigSigma0_bit19 : lowEq 8 (bigSigma0 0x00080000#32) 0x40#32 := by
  rw [lowEq_iff_mod]; decide

private theorem lowEq_bigSigma1_msb : lowEq 8 (bigSigma1 0x80000000#32) 0x40#32 := by
  rw [lowEq_iff_mod]; decide

private theorem lowEq_bigSigma1_bit19 : lowEq 8 (bigSigma1 0x00080000#32) 0#32 := by
  rw [lowEq_iff_mod]; decide

private theorem lowEq_bigSigma1_bit20 : lowEq 8 (bigSigma1 0x00100000#32) 0#32 := by
  rw [lowEq_iff_mod]; decide

private theorem lowEq_bigSigma1_bit19_msb :
    lowEq 8 (bigSigma1 (0x00080000#32 + 0x80000000#32)) 0x40#32 := by
  rw [lowEq_iff_mod]; decide

private theorem lowEq_bigSigma1_bit20_msb :
    lowEq 8 (bigSigma1 (0x00100000#32 + 0x80000000#32)) 0x40#32 := by
  rw [lowEq_iff_mod]; decide

private theorem f01_msb_step_low7 (coeff : Nat → Word) (initial : State) :
    let u : Word := -(f01Delta initial)
    let u' : Word := u + 0x80000000#32
    lowEq 31 u u' ∧
    lowEq 7 (f01 coeff initial u') (f01 coeff initial u - 0x40#32) ∧
    ¬ lowEq 7 (f01 coeff initial u) (f01 coeff initial u') := by
  dsimp only
  let δ := f01Delta initial
  let u := -δ
  let u' := u + 0x80000000#32
  have hu31 : lowEq 31 u u' := by
    have hlow : lowEq 31 (0x80000000#32 : Word) 0#32 := lowEq_zero_bit31 31 (by omega) |> lowEq_symm
    have hadd := lowEq_add (by omega : 31 ≤ 32) (lowEq_refl 31 u) hlow
    simpa only [BitVec.add_zero] using lowEq_symm hadd
  have hu7 : lowEq 7 u u' := lowEq_mono (by omega) hu31
  have hu_delta : u + δ = 0#32 := BitVec.add_left_neg δ
  have hu'_delta : u' + δ = 0x80000000#32 := by
    simp only [u', u]
    calc
      -δ + 0x80000000#32 + δ = (-δ + δ) + 0x80000000#32 := by ac_rfl
      _ = 0x80000000#32 := by rw [BitVec.add_left_neg, BitVec.zero_add]
  have hd7 : lowEq 7 (u + δ) (u' + δ) := lowEq_add (by omega) hu7 (lowEq_refl 7 δ)
  have hs0 : lowEq 7 (bigSigma0 u') (bigSigma0 u) := by
    rw [show u' = u ^^^ 0x80000000#32 from add_msb_eq_xor u, bigSigma0_xor]
    exact lowEq_xor_const (lowEq_refl 7 _) (lowEq_mono (by omega) lowEq_bigSigma0_msb)
  have hs1_u : bigSigma1 (u + δ) = 0#32 := by rw [hu_delta]; decide
  have hs1_u' : lowEq 7 (bigSigma1 (u' + δ)) 0x40#32 := by
    rw [hu'_delta]; exact lowEq_mono (by omega) lowEq_bigSigma1_msb
  have hmaj : lowEq 7 (majority u' initial.a initial.b) (majority u initial.a initial.b) :=
    lowEq_majority (lowEq_symm hu7) (lowEq_refl 7 _) (lowEq_refl 7 _)
  have hch : lowEq 7 (choose (u' + δ) initial.e initial.f) (choose (u + δ) initial.e initial.f) :=
    lowEq_choose (lowEq_symm hd7) (lowEq_refl 7 _) (lowEq_refl 7 _)
  have hf7 : lowEq 7 (f01 coeff initial u') (f01 coeff initial u - 0x40#32) := by
    rw [f01_exact_expansion, f01_exact_expansion]
    change lowEq 7
      (f01Const coeff initial + u' - bigSigma0 u' - majority u' initial.a initial.b -
        bigSigma1 (u' + δ) - choose (u' + δ) initial.e initial.f)
      (f01Const coeff initial + u - bigSigma0 u - majority u initial.a initial.b -
        bigSigma1 (u + δ) - choose (u + δ) initial.e initial.f - 0x40#32)
    rw [hs1_u]
    have hrearr : f01Const coeff initial + u - bigSigma0 u - majority u initial.a initial.b -
        0#32 - choose (u + δ) initial.e initial.f - 0x40#32 =
        f01Const coeff initial + u - bigSigma0 u - majority u initial.a initial.b -
        0x40#32 - choose (u + δ) initial.e initial.f := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_zero, BitVec.add_zero]
      ac_rfl
    rw [hrearr]
    exact lowEq_sub (by omega)
      (lowEq_sub (by omega)
        (lowEq_sub (by omega)
          (lowEq_sub (by omega)
            (lowEq_add (by omega) (lowEq_refl 7 _) (lowEq_symm hu7))
            hs0)
          hmaj)
        hs1_u')
      hch
  refine ⟨hu31, hf7, ?_⟩
  intro heq
  have hbit6_eq : (f01 coeff initial u).getLsbD 6 = (f01 coeff initial u - 0x40#32).getLsbD 6 :=
    (lowEq_trans heq hf7) 6 (by omega)
  have hflip : (f01 coeff initial u).getLsbD 6 = !((f01 coeff initial u - 0x40#32).getLsbD 6) := by
    have hsh : (0x40#32 : Word) = 1#32 <<< 6 := by decide
    have hadd : (f01 coeff initial u - 0x40#32) + (1#32 <<< 6) = f01 coeff initial u := by
      rw [← hsh, BitVec.sub_add_cancel]
    conv => lhs; rw [← hadd]
    exact add_bit_flips (f01 coeff initial u - 0x40#32) (n := 6) (by omega)
  rw [hflip] at hbit6_eq
  cases ((f01 coeff initial u - 0x40#32).getLsbD 6) <;> simp at hbit6_eq

private theorem f01_bit25_step_low1 (coeff : Nat → Word) (initial : State) :
    ∃ u u' : Word, lowEq 25 u u' ∧ ¬ lowEq 1 (f01 coeff initial u) (f01 coeff initial u') := by
  let δ := f01Delta initial
  have hsh25 : (0x02000000#32 : Word) = 1#32 <<< 25 := by decide
  have hs0_25 : lowEq 1 (bigSigma0 0x02000000#32) 0#32 := by rw [lowEq_iff_mod]; decide
  have hs1_25 : lowEq 1 (bigSigma1 0x02000000#32) 1#32 := by rw [lowEq_iff_mod]; decide
  have hs1_neg25 : lowEq 1 (bigSigma1 (-0x02000000#32)) 1#32 := by rw [lowEq_iff_mod]; decide
  have hlow25 : lowEq 25 (0x02000000#32 : Word) 0#32 := by rw [lowEq_iff_mod]; decide
  cases hbit : (-δ).getLsbD 25
  · let u : Word := -δ
    let u' : Word := u + 0x02000000#32
    have huxor : u' = u ^^^ 0x02000000#32 := by
      simp only [u', hsh25]; exact (xor_bit_of_false (n := 25) (by omega) hbit).symm
    have hu25 : lowEq 25 u u' := by
      have hadd := lowEq_add (by omega : 25 ≤ 32) (lowEq_refl 25 u) hlow25
      simpa only [BitVec.add_zero] using lowEq_symm hadd
    have hu1 : lowEq 1 u u' := lowEq_mono (by omega) hu25
    have hu_d : u + δ = 0#32 := BitVec.add_left_neg δ
    have hu'_d : u' + δ = 0x02000000#32 := by
      simp only [u', u]
      calc
        -δ + 0x02000000#32 + δ = (-δ + δ) + 0x02000000#32 := by ac_rfl
        _ = 0x02000000#32 := by rw [BitVec.add_left_neg, BitVec.zero_add]
    have hd1 : lowEq 1 (u' + δ) (u + δ) := lowEq_add (by omega) (lowEq_symm hu1) (lowEq_refl 1 δ)
    have hs0 : lowEq 1 (bigSigma0 u') (bigSigma0 u) := by
      rw [huxor, bigSigma0_xor]; exact lowEq_xor_const (lowEq_refl 1 _) hs0_25
    have hs1_u : bigSigma1 (u + δ) = 0#32 := by rw [hu_d]; decide
    have hs1_u' : lowEq 1 (bigSigma1 (u' + δ)) 1#32 := by rw [hu'_d]; exact hs1_25
    have hf1 : lowEq 1 (f01 coeff initial u') (f01 coeff initial u - 1#32) := by
      rw [f01_exact_expansion, f01_exact_expansion]
      change lowEq 1
        (f01Const coeff initial + u' - bigSigma0 u' - majority u' initial.a initial.b -
          bigSigma1 (u' + δ) - choose (u' + δ) initial.e initial.f)
        (f01Const coeff initial + u - bigSigma0 u - majority u initial.a initial.b -
          bigSigma1 (u + δ) - choose (u + δ) initial.e initial.f - 1#32)
      rw [hs1_u]
      have hrearr : f01Const coeff initial + u - bigSigma0 u - majority u initial.a initial.b -
          0#32 - choose (u + δ) initial.e initial.f - 1#32 =
          f01Const coeff initial + u - bigSigma0 u - majority u initial.a initial.b -
          1#32 - choose (u + δ) initial.e initial.f := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_zero, BitVec.add_zero]; ac_rfl
      rw [hrearr]
      exact lowEq_sub (by omega)
        (lowEq_sub (by omega)
          (lowEq_sub (by omega)
            (lowEq_sub (by omega)
              (lowEq_add (by omega) (lowEq_refl 1 _) (lowEq_symm hu1)) hs0)
            (lowEq_majority (lowEq_symm hu1) (lowEq_refl 1 _) (lowEq_refl 1 _)))
          hs1_u')
        (lowEq_choose hd1 (lowEq_refl 1 _) (lowEq_refl 1 _))
    refine ⟨u, u', hu25, ?_⟩
    intro heq
    have hbit0 := (lowEq_trans heq hf1) 0 (by omega)
    have hflip : (f01 coeff initial u).getLsbD 0 = !((f01 coeff initial u - 1#32).getLsbD 0) := by
      have hsh0 : (1#32 : Word) = 1#32 <<< 0 := by decide
      have hadd : (f01 coeff initial u - 1#32) + (1#32 <<< 0) = f01 coeff initial u := by
        rw [← hsh0, BitVec.sub_add_cancel]
      conv => lhs; rw [← hadd]
      exact add_bit_flips (f01 coeff initial u - 1#32) (n := 0) (by omega)
    rw [hflip] at hbit0
    cases ((f01 coeff initial u - 1#32).getLsbD 0) <;> simp at hbit0
  · let u' : Word := -δ
    let u : Word := u' ^^^ 0x02000000#32
    have hu_bit25 : u.getLsbD 25 = false := by
      simp only [u, u', BitVec.getLsbD_xor, hbit]; decide
    have hu'_eq : u' = u + 0x02000000#32 := by
      rw [hsh25, ← xor_bit_of_false (n := 25) (by omega) hu_bit25, ← hsh25]
      simp only [u, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    have hu25 : lowEq 25 u u' := by
      rw [hu'_eq]
      have hadd := lowEq_add (by omega : 25 ≤ 32) (lowEq_refl 25 u) hlow25
      simpa only [BitVec.add_zero] using lowEq_symm hadd
    have hu1 : lowEq 1 u u' := lowEq_mono (by omega) hu25
    have hu'_d : u' + δ = 0#32 := BitVec.add_left_neg δ
    have hu_d : u + δ = -0x02000000#32 := by
      have hsub : u = u' - 0x02000000#32 := by
        rw [hu'_eq, BitVec.add_sub_cancel]
      rw [hsub]
      simp only [u', BitVec.sub_eq_add_neg]
      calc
        -δ + -0x02000000#32 + δ = (-δ + δ) + -0x02000000#32 := by ac_rfl
        _ = -0x02000000#32 := by rw [BitVec.add_left_neg, BitVec.zero_add]
    have hd1 : lowEq 1 (u + δ) (u' + δ) := lowEq_add (by omega) hu1 (lowEq_refl 1 δ)
    have hs0 : lowEq 1 (bigSigma0 u) (bigSigma0 u') := by
      simp only [u, bigSigma0_xor]; exact lowEq_xor_const (lowEq_refl 1 _) hs0_25
    have hs1_u' : bigSigma1 (u' + δ) = 0#32 := by rw [hu'_d]; decide
    have hs1_u : lowEq 1 (bigSigma1 (u + δ)) 1#32 := by rw [hu_d]; exact hs1_neg25
    have hf1 : lowEq 1 (f01 coeff initial u) (f01 coeff initial u' - 1#32) := by
      rw [f01_exact_expansion, f01_exact_expansion]
      change lowEq 1
        (f01Const coeff initial + u - bigSigma0 u - majority u initial.a initial.b -
          bigSigma1 (u + δ) - choose (u + δ) initial.e initial.f)
        (f01Const coeff initial + u' - bigSigma0 u' - majority u' initial.a initial.b -
          bigSigma1 (u' + δ) - choose (u' + δ) initial.e initial.f - 1#32)
      rw [hs1_u']
      have hrearr : f01Const coeff initial + u' - bigSigma0 u' - majority u' initial.a initial.b -
          0#32 - choose (u' + δ) initial.e initial.f - 1#32 =
          f01Const coeff initial + u' - bigSigma0 u' - majority u' initial.a initial.b -
          1#32 - choose (u' + δ) initial.e initial.f := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_zero, BitVec.add_zero]; ac_rfl
      rw [hrearr]
      exact lowEq_sub (by omega)
        (lowEq_sub (by omega)
          (lowEq_sub (by omega)
            (lowEq_sub (by omega)
              (lowEq_add (by omega) (lowEq_refl 1 _) hu1) hs0)
            (lowEq_majority hu1 (lowEq_refl 1 _) (lowEq_refl 1 _)))
          hs1_u)
        (lowEq_choose hd1 (lowEq_refl 1 _) (lowEq_refl 1 _))
    refine ⟨u, u', hu25, ?_⟩
    intro heq
    have hbit0 := (lowEq_trans (lowEq_symm heq) hf1) 0 (by omega)
    have hflip : (f01 coeff initial u').getLsbD 0 = !((f01 coeff initial u' - 1#32).getLsbD 0) := by
      have hsh0 : (1#32 : Word) = 1#32 <<< 0 := by decide
      have hadd : (f01 coeff initial u' - 1#32) + (1#32 <<< 0) = f01 coeff initial u' := by
        rw [← hsh0, BitVec.sub_add_cancel]
      conv => lhs; rw [← hadd]
      exact add_bit_flips (f01 coeff initial u' - 1#32) (n := 0) (by omega)
    rw [hflip] at hbit0
    cases ((f01 coeff initial u' - 1#32).getLsbD 0) <;> simp at hbit0

/-- **Universal Non-Lower-Triangularity of `f01(a1) = W[0](a1) + b1(a1)`**:
for EVERY `coeff`, EVERY `initial : State`, and EVERY `1 ≤ k ≤ 31`, `a1 ↦ W[0](a1) + b1(a1)`
is NEVER lower-triangular! -/
theorem f01_not_lower_triangular (coeff : Nat → Word) (initial : State)
    (k : Nat) (hk1 : 1 ≤ k) (hk31 : k ≤ 31) :
    ∃ u u' : Word, lowEq k u u' ∧ ¬ lowEq k (f01 coeff initial u) (f01 coeff initial u') := by
  by_cases hk7 : 7 ≤ k
  · obtain ⟨h31, _, hneq7⟩ := f01_msb_step_low7 coeff initial
    exact ⟨-(f01Delta initial), -(f01Delta initial) + 0x80000000#32,
      lowEq_mono hk31 h31, fun h => hneq7 (lowEq_mono hk7 h)⟩
  · obtain ⟨u, u', h25, hneq1⟩ := f01_bit25_step_low1 coeff initial
    exact ⟨u, u', lowEq_mono (by omega) h25, fun h => hneq1 (lowEq_mono hk1 h)⟩

/-- `a1 ↦ W[0](a1) + b1(a1)` is NEVER constant for ANY `coeff` and ANY `initial : State`. -/
theorem f01_not_const (coeff : Nat → Word) (initial : State) :
    ∃ u v : Word, f01 coeff initial u ≠ f01 coeff initial v := by
  obtain ⟨_, _, hneq7⟩ := f01_msb_step_low7 coeff initial
  exact ⟨-(f01Delta initial), -(f01Delta initial) + 0x80000000#32,
    fun h => hneq7 (by rw [h]; exact lowEq_refl 7 _)⟩

/-- `a1 ↦ W[0](a1) + b1(a1)` is NEVER modularly affine for ANY `coeff`, `initial`, and slope `α`. -/
theorem f01_not_mod_affine (coeff : Nat → Word) (initial : State) (α : Word) :
    ∃ u v : Word, f01 coeff initial u - f01 coeff initial v ≠ α * (u - v) := by
  obtain ⟨_, _, hneq7⟩ := f01_msb_step_low7 coeff initial
  let u := -(f01Delta initial)
  let u' := u + 0x80000000#32
  refine ⟨u', u, ?_⟩
  intro haff
  have hdiff : u' - u = 0x80000000#32 := by
    simp only [u']
    rw [BitVec.add_comm u, BitVec.add_sub_cancel]
  rw [hdiff] at haff
  have hmul_zero : lowEq 7 (α * 0x80000000#32) 0#32 := by
    rw [lowEq_iff_mod, BitVec.toNat_mul]
    have hmsb : (0x80000000#32 : Word).toNat = 2 ^ 31 := by decide
    rw [hmsb, BitVec.toNat_zero, Nat.zero_mod]
    have hdvd : 2 ^ 7 ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
    rw [Nat.mod_mod_of_dvd _ hdvd]
    have hsplit : 2 ^ 31 = 2 ^ 24 * 2 ^ 7 := by decide
    rw [hsplit, ← Nat.mul_assoc]
    exact Nat.mul_mod_left _ _
  have hsub0 : lowEq 7 (f01 coeff initial u' - f01 coeff initial u) 0#32 := by
    rw [haff]; exact hmul_zero
  exact hneq7 (lowEq_symm (lowEq_of_sub_zero (by omega) hsub0))

private theorem bit7_xor_four_step (A : Word) (s0_bit6 : Bool) :
    (let p0 := A
     let p1 := A + 0x40#32
     let p2 := if s0_bit6 then A - 0x40#32 else A + 0x40#32
     let p3 := if s0_bit6 then A else A + 0x80#32
     (p3 ^^^ p1 ^^^ p2 ^^^ p0).getLsbD 7 = true) := by
  dsimp only
  have hflip : ∀ B : Word, (B + 0x80#32).getLsbD 7 = !(B.getLsbD 7) := fun B => by
    have hsh : (0x80#32 : Word) = 1#32 <<< 7 := by decide
    rw [hsh]; exact add_bit_flips B (n := 7) (by omega)
  cases s0_bit6
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_xor, hflip A]
    cases (A.getLsbD 7) <;> cases ((A + 0x40#32).getLsbD 7) <;> rfl
  · simp only [↓reduceIte, BitVec.getLsbD_xor]
    have hshift : (A - 0x40#32) + 0x80#32 = A + 0x40#32 := by
      have h80 : (0x80#32 : Word) = 0x40#32 + 0x40#32 := by decide
      rw [h80, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    have h7 : (A + 0x40#32).getLsbD 7 = !((A - 0x40#32).getLsbD 7) := by
      rw [← hshift]; exact hflip (A - 0x40#32)
    rw [h7]
    cases (A.getLsbD 7) <;> cases ((A - 0x40#32).getLsbD 7) <;> rfl

private theorem bit7_xor_four_step_neg (A : Word) (s0_bit6 : Bool) :
    (let p0 := A
     let p1 := A - 0x40#32
     let p2 := if s0_bit6 then A + 0x40#32 else A - 0x40#32
     let p3 := if s0_bit6 then A else A - 0x80#32
     (p3 ^^^ p1 ^^^ p2 ^^^ p0).getLsbD 7 = true) := by
  dsimp only
  have hflip : ∀ B : Word, (B + 0x80#32).getLsbD 7 = !(B.getLsbD 7) := fun B => by
    have hsh : (0x80#32 : Word) = 1#32 <<< 7 := by decide
    rw [hsh]; exact add_bit_flips B (n := 7) (by omega)
  cases s0_bit6
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_xor]
    have h7 : A.getLsbD 7 = !((A - 0x80#32).getLsbD 7) := by
      have hadd : (A - 0x80#32) + 0x80#32 = A := BitVec.sub_add_cancel A 0x80#32
      conv => lhs; rw [← hadd]
      exact hflip (A - 0x80#32)
    rw [h7]
    cases ((A - 0x80#32).getLsbD 7) <;> cases ((A - 0x40#32).getLsbD 7) <;> rfl
  · simp only [↓reduceIte, BitVec.getLsbD_xor]
    have hshift : (A - 0x40#32) + 0x80#32 = A + 0x40#32 := by
      have h80 : (0x80#32 : Word) = 0x40#32 + 0x40#32 := by decide
      rw [h80, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    have h7 : (A + 0x40#32).getLsbD 7 = !((A - 0x40#32).getLsbD 7) := by
      rw [← hshift]; exact hflip (A - 0x40#32)
    rw [h7]
    cases (A.getLsbD 7) <;> cases ((A - 0x40#32).getLsbD 7) <;> rfl

private theorem f01_four_point_low8 (coeff : Nat → Word) (initial : State) :
    ∃ x : Word,
      let d1 : Word := 0x80000000#32
      let d2 : Word := 0x00080000#32
      let A : Word := f01 coeff initial x
      let s6 : Bool := (bigSigma0 x).getLsbD 6
      lowEq 8 (f01 coeff initial (x ^^^ d1)) (A - 0x40#32) ∧
      lowEq 8 (f01 coeff initial (x ^^^ d2)) (if s6 then A + 0x40#32 else A - 0x40#32) ∧
      lowEq 8 (f01 coeff initial (x ^^^ d1 ^^^ d2)) (if s6 then A else A - 0x80#32) := by
  let δ := f01Delta initial
  let x : Word := if (-δ).getLsbD 19 then (-δ) + 0x00080000#32 else -δ
  refine ⟨x, ?_⟩
  dsimp only
  have hsh19 : (0x00080000#32 : Word) = 1#32 <<< 19 := by decide
  have hx19 : x.getLsbD 19 = false := by
    cases h19 : (-δ).getLsbD 19
    · simp only [x, h19, Bool.false_eq_true, ↓reduceIte]
    · simp only [x, h19, ↓reduceIte, hsh19]
      exact add_bit_flips_true (n := 19) (by omega) h19
  have hxd1 : x ^^^ 0x80000000#32 = x + 0x80000000#32 := (add_msb_eq_xor x).symm
  have hxd2 : x ^^^ 0x00080000#32 = x + 0x00080000#32 := by
    rw [hsh19]; exact xor_bit_of_false (n := 19) (by omega) hx19
  have hx1_19 : (x + 0x80000000#32).getLsbD 19 = false := by
    rw [add_msb_eq_xor, BitVec.getLsbD_xor, hx19]; decide
  have hxd12 : x ^^^ 0x80000000#32 ^^^ 0x00080000#32 = x + 0x80000000#32 + 0x00080000#32 := by
    rw [hxd1, hsh19]; exact xor_bit_of_false (n := 19) (by omega) hx1_19
  have hlow_d1 : lowEq 8 (0x80000000#32 : Word) 0#32 := by rw [lowEq_iff_mod]; decide
  have hlow_d2 : lowEq 8 (0x00080000#32 : Word) 0#32 := by rw [lowEq_iff_mod]; decide
  have hx_d1_low : lowEq 8 (x ^^^ 0x80000000#32) x := by
    rw [hxd1]; simpa only [BitVec.add_zero] using lowEq_add (by omega : 8 ≤ 32) (lowEq_refl 8 x) hlow_d1
  have hx_d2_low : lowEq 8 (x ^^^ 0x00080000#32) x := by
    rw [hxd2]; simpa only [BitVec.add_zero] using lowEq_add (by omega : 8 ≤ 32) (lowEq_refl 8 x) hlow_d2
  have hx_d12_low : lowEq 8 (x ^^^ 0x80000000#32 ^^^ 0x00080000#32) x := by
    rw [hxd12]
    have h1 := lowEq_add (by omega : 8 ≤ 32) (lowEq_refl 8 x) hlow_d1
    have h2 := lowEq_add (by omega : 8 ≤ 32) h1 hlow_d2
    simpa only [BitVec.add_zero] using h2
  have hs0_d1 : lowEq 8 (bigSigma0 (x ^^^ 0x80000000#32)) (bigSigma0 x) := by
    rw [bigSigma0_xor]; exact lowEq_xor_const (lowEq_refl 8 _) lowEq_bigSigma0_msb
  have hs0_d2_raw : lowEq 8 (bigSigma0 (x ^^^ 0x00080000#32)) (bigSigma0 x ^^^ 0x40#32) := by
    rw [bigSigma0_xor]
    intro i hi
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, lowEq_bigSigma0_bit19 i hi]
  have hs0_d12_raw : lowEq 8 (bigSigma0 (x ^^^ 0x80000000#32 ^^^ 0x00080000#32))
      (bigSigma0 x ^^^ 0x40#32) := by
    rw [bigSigma0_xor, bigSigma0_xor]
    intro i hi
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
      lowEq_bigSigma0_msb i hi, BitVec.getLsbD_zero, Bool.xor_false, lowEq_bigSigma0_bit19 i hi]
  have hs0_shift : bigSigma0 x ^^^ 0x40#32 =
      if (bigSigma0 x).getLsbD 6 then bigSigma0 x - 0x40#32 else bigSigma0 x + 0x40#32 := by
    have hsh6 : (0x40#32 : Word) = 1#32 <<< 6 := by decide
    cases h6 : (bigSigma0 x).getLsbD 6
    · simp only [Bool.false_eq_true, ↓reduceIte, hsh6]
      exact xor_bit_of_false (n := 6) (by omega) h6
    · simp only [↓reduceIte]
      let y := bigSigma0 x ^^^ 0x40#32
      have hy6 : y.getLsbD 6 = false := by
        simp only [y, BitVec.getLsbD_xor, h6]; decide
      have hadd : y + 0x40#32 = bigSigma0 x := by
        rw [hsh6, ← xor_bit_of_false (n := 6) (by omega) hy6, ← hsh6]
        simp only [y, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      have hsub : bigSigma0 x - 0x40#32 = y := by
        rw [← hadd, BitVec.add_sub_cancel]
      exact hsub.symm
  have hs1_vals :
      lowEq 8 (bigSigma1 (x + δ)) 0#32 ∧
      lowEq 8 (bigSigma1 ((x ^^^ 0x80000000#32) + δ)) 0x40#32 ∧
      lowEq 8 (bigSigma1 ((x ^^^ 0x00080000#32) + δ)) 0#32 ∧
      lowEq 8 (bigSigma1 ((x ^^^ 0x80000000#32 ^^^ 0x00080000#32) + δ)) 0x40#32 := by
    rw [hxd12, hxd1, hxd2]
    cases h19 : (-δ).getLsbD 19
    · have hxdef : x = -δ := by simp only [x, h19, Bool.false_eq_true, ↓reduceIte]
      have h0 : x + δ = 0#32 := by rw [hxdef, BitVec.add_left_neg]
      have h1 : x + 0x80000000#32 + δ = 0x80000000#32 := by
        rw [hxdef]; calc
          -δ + 0x80000000#32 + δ = (-δ + δ) + 0x80000000#32 := by ac_rfl
          _ = 0x80000000#32 := by rw [BitVec.add_left_neg, BitVec.zero_add]
      have h2 : x + 0x00080000#32 + δ = 0x00080000#32 := by
        rw [hxdef]; calc
          -δ + 0x00080000#32 + δ = (-δ + δ) + 0x00080000#32 := by ac_rfl
          _ = 0x00080000#32 := by rw [BitVec.add_left_neg, BitVec.zero_add]
      have h3 : x + 0x80000000#32 + 0x00080000#32 + δ = 0x00080000#32 + 0x80000000#32 := by
        rw [hxdef]; calc
          -δ + 0x80000000#32 + 0x00080000#32 + δ = (-δ + δ) + (0x00080000#32 + 0x80000000#32) := by ac_rfl
          _ = 0x00080000#32 + 0x80000000#32 := by rw [BitVec.add_left_neg, BitVec.zero_add]
      rw [h0, h1, h2, h3]
      refine ⟨by rw [lowEq_iff_mod]; decide, lowEq_bigSigma1_msb,
        lowEq_bigSigma1_bit19, lowEq_bigSigma1_bit19_msb⟩
    · have hxdef : x = (-δ) + 0x00080000#32 := by simp only [x, h19, ↓reduceIte]
      have h0 : x + δ = 0x00080000#32 := by
        rw [hxdef]; calc
          -δ + 0x00080000#32 + δ = (-δ + δ) + 0x00080000#32 := by ac_rfl
          _ = 0x00080000#32 := by rw [BitVec.add_left_neg, BitVec.zero_add]
      have h1 : x + 0x80000000#32 + δ = 0x00080000#32 + 0x80000000#32 := by
        rw [hxdef]; calc
          -δ + 0x00080000#32 + 0x80000000#32 + δ = (-δ + δ) + (0x00080000#32 + 0x80000000#32) := by ac_rfl
          _ = 0x00080000#32 + 0x80000000#32 := by rw [BitVec.add_left_neg, BitVec.zero_add]
      have h2 : x + 0x00080000#32 + δ = 0x00100000#32 := by
        have hdbl : (0x00080000#32 : Word) + 0x00080000#32 = 0x00100000#32 := by decide
        rw [hxdef]; calc
          -δ + 0x00080000#32 + 0x00080000#32 + δ = (-δ + δ) + (0x00080000#32 + 0x00080000#32) := by ac_rfl
          _ = 0x00100000#32 := by rw [BitVec.add_left_neg, BitVec.zero_add, hdbl]
      have h3 : x + 0x80000000#32 + 0x00080000#32 + δ = 0x00100000#32 + 0x80000000#32 := by
        have hdbl : (0x00080000#32 : Word) + 0x00080000#32 = 0x00100000#32 := by decide
        rw [hxdef]; calc
          -δ + 0x00080000#32 + 0x80000000#32 + 0x00080000#32 + δ
              = (-δ + δ) + ((0x00080000#32 + 0x00080000#32) + 0x80000000#32) := by ac_rfl
          _ = 0x00100000#32 + 0x80000000#32 := by rw [BitVec.add_left_neg, BitVec.zero_add, hdbl]
      rw [h0, h1, h2, h3]
      exact ⟨lowEq_bigSigma1_bit19, lowEq_bigSigma1_bit19_msb,
        lowEq_bigSigma1_bit20, lowEq_bigSigma1_bit20_msb⟩
  obtain ⟨hs1_0, hs1_1, hs1_2, hs1_12⟩ := hs1_vals
  have hstep : ∀ (y Δ0 Δ1 : Word),
      lowEq 8 y x →
      lowEq 8 (bigSigma0 y) (bigSigma0 x + Δ0) →
      lowEq 8 (bigSigma1 (y + δ)) Δ1 →
      lowEq 8 (f01 coeff initial y) (f01 coeff initial x - Δ0 - Δ1) := by
    intro y Δ0 Δ1 hy hs0y hs1y
    have hyd : lowEq 8 (y + δ) (x + δ) := lowEq_add (by omega) hy (lowEq_refl 8 δ)
    rw [f01_exact_expansion, f01_exact_expansion]
    change lowEq 8
      (f01Const coeff initial + y - bigSigma0 y - majority y initial.a initial.b -
        bigSigma1 (y + δ) - choose (y + δ) initial.e initial.f)
      (f01Const coeff initial + x - bigSigma0 x - majority x initial.a initial.b -
        bigSigma1 (x + δ) - choose (x + δ) initial.e initial.f - Δ0 - Δ1)
    have hbase := lowEq_sub (by omega : 8 ≤ 32)
      (lowEq_sub (by omega : 8 ≤ 32)
        (lowEq_sub (by omega : 8 ≤ 32)
          (lowEq_sub (by omega : 8 ≤ 32)
            (lowEq_add (by omega : 8 ≤ 32) (lowEq_refl 8 (f01Const coeff initial)) hy)
            hs0y)
          (lowEq_majority hy (lowEq_refl 8 initial.a) (lowEq_refl 8 initial.b)))
        hs1y)
      (lowEq_choose hyd (lowEq_refl 8 initial.e) (lowEq_refl 8 initial.f))
    have hsub0 : lowEq 8
        (f01Const coeff initial + x - (bigSigma0 x + Δ0) - majority x initial.a initial.b -
          Δ1 - choose (x + δ) initial.e initial.f)
        (f01Const coeff initial + x - bigSigma0 x - majority x initial.a initial.b -
          bigSigma1 (x + δ) - choose (x + δ) initial.e initial.f - Δ0 - Δ1) := by
      have hr : f01Const coeff initial + x - (bigSigma0 x + Δ0) - majority x initial.a initial.b -
          Δ1 - choose (x + δ) initial.e initial.f =
          (f01Const coeff initial + x - bigSigma0 x - majority x initial.a initial.b -
            0#32 - choose (x + δ) initial.e initial.f - Δ0 - Δ1) := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_zero, BitVec.add_zero]
        ac_rfl
      rw [hr]
      exact lowEq_sub (by omega)
        (lowEq_sub (by omega)
          (lowEq_sub (by omega)
            (lowEq_sub (by omega) (lowEq_refl 8 _) (lowEq_symm hs1_0))
            (lowEq_refl 8 _))
          (lowEq_refl 8 _))
        (lowEq_refl 8 _)
    exact lowEq_trans hbase hsub0
  refine ⟨?_, ?_, ?_⟩
  · have h := hstep (x ^^^ 0x80000000#32) 0#32 0x40#32 hx_d1_low
      (by simpa only [BitVec.add_zero] using hs0_d1) hs1_1
    simpa only [BitVec.sub_zero] using h
  · rw [hs0_shift] at hs0_d2_raw
    cases hs6 : (bigSigma0 x).getLsbD 6
    · simp only [hs6, Bool.false_eq_true, ↓reduceIte] at hs0_d2_raw ⊢
      have h := hstep (x ^^^ 0x00080000#32) 0x40#32 0#32 hx_d2_low hs0_d2_raw hs1_2
      simpa only [BitVec.sub_zero] using h
    · simp only [hs6, ↓reduceIte] at hs0_d2_raw ⊢
      have h := hstep (x ^^^ 0x00080000#32) (-0x40#32) 0#32 hx_d2_low
        (by simpa only [BitVec.sub_eq_add_neg] using hs0_d2_raw) hs1_2
      have hneg : f01 coeff initial x - (-0x40#32) - 0#32 = f01 coeff initial x + 0x40#32 := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_neg, BitVec.neg_zero, BitVec.add_zero]
      simpa only [hneg] using h
  · rw [hs0_shift] at hs0_d12_raw
    cases hs6 : (bigSigma0 x).getLsbD 6
    · simp only [hs6, Bool.false_eq_true, ↓reduceIte] at hs0_d12_raw ⊢
      have h := hstep (x ^^^ 0x80000000#32 ^^^ 0x00080000#32) 0x40#32 0x40#32 hx_d12_low
        hs0_d12_raw hs1_12
      have h80 : f01 coeff initial x - 0x40#32 - 0x40#32 = f01 coeff initial x - 0x80#32 := by
        have hsum : (0x40#32 : Word) + 0x40#32 = 0x80#32 := by decide
        rw [BitVec.sub_sub, hsum]
      simpa only [h80] using h
    · simp only [hs6, ↓reduceIte] at hs0_d12_raw ⊢
      have h := hstep (x ^^^ 0x80000000#32 ^^^ 0x00080000#32) (-0x40#32) 0x40#32 hx_d12_low
        (by simpa only [BitVec.sub_eq_add_neg] using hs0_d12_raw) hs1_12
      have h0 : f01 coeff initial x - (-0x40#32) - 0x40#32 = f01 coeff initial x := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_neg, BitVec.add_assoc, BitVec.add_right_neg,
          BitVec.add_zero]
      simpa only [h0] using h

/-- `a1 ↦ W[0](a1) + b1(a1)` is NEVER GF(2)-affine for ANY `coeff` and ANY `initial : State`. -/
theorem f01_not_gf2_affine (coeff : Nat → Word) (initial : State) :
    ¬ (∀ u v : Word,
        f01 coeff initial (u ^^^ v) ^^^ f01 coeff initial u ^^^
          f01 coeff initial v ^^^ f01 coeff initial 0#32 = 0#32) := by
  intro haff
  obtain ⟨x, h1, h2, h12⟩ := f01_four_point_low8 coeff initial
  have hfour := gf2_affine_four_point (f := f01 coeff initial) haff x 0x80000000#32 0x00080000#32
  have hbit7_zero :
      (f01 coeff initial (x ^^^ 0x80000000#32 ^^^ 0x00080000#32) ^^^
        f01 coeff initial (x ^^^ 0x80000000#32) ^^^
        f01 coeff initial (x ^^^ 0x00080000#32) ^^^
        f01 coeff initial x).getLsbD 7 = false := by
    rw [hfour]; rfl
  simp only [BitVec.getLsbD_xor] at hbit7_zero
  rw [h12 7 (by omega), h1 7 (by omega), h2 7 (by omega)] at hbit7_zero
  have htrue := bit7_xor_four_step_neg (f01 coeff initial x) ((bigSigma0 x).getLsbD 6)
  simp only [BitVec.getLsbD_xor] at htrue
  rw [hbit7_zero] at htrue
  exact Bool.false_ne_true htrue

/-- `a1 ↦ K - f01(a1)` is NEVER GF(2)-affine for ANY `K`, `coeff`, and `initial : State`. -/
theorem sub_f01_not_gf2_affine (K : Word) (coeff : Nat → Word) (initial : State) :
    ¬ (∀ u v : Word,
        (K - f01 coeff initial (u ^^^ v)) ^^^ (K - f01 coeff initial u) ^^^
          (K - f01 coeff initial v) ^^^ (K - f01 coeff initial 0#32) = 0#32) := by
  intro haff
  obtain ⟨x, h1, h2, h12⟩ := f01_four_point_low8 coeff initial
  have hfour := gf2_affine_four_point (f := fun u => K - f01 coeff initial u) haff
    x 0x80000000#32 0x00080000#32
  have hbit7_zero :
      ((K - f01 coeff initial (x ^^^ 0x80000000#32 ^^^ 0x00080000#32)) ^^^
        (K - f01 coeff initial (x ^^^ 0x80000000#32)) ^^^
        (K - f01 coeff initial (x ^^^ 0x00080000#32)) ^^^
        (K - f01 coeff initial x)).getLsbD 7 = false := by
    rw [hfour]; rfl
  have hk1 : lowEq 8 (K - f01 coeff initial (x ^^^ 0x80000000#32))
      ((K - f01 coeff initial x) + 0x40#32) := by
    have h := lowEq_sub (by omega : 8 ≤ 32) (lowEq_refl 8 K) h1
    have hrew : K - (f01 coeff initial x - 0x40#32) = (K - f01 coeff initial x) + 0x40#32 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    simpa only [hrew] using h
  have hk2 : lowEq 8 (K - f01 coeff initial (x ^^^ 0x00080000#32))
      (if (bigSigma0 x).getLsbD 6 then (K - f01 coeff initial x) - 0x40#32
       else (K - f01 coeff initial x) + 0x40#32) := by
    have h := lowEq_sub (by omega : 8 ≤ 32) (lowEq_refl 8 K) h2
    cases hs6 : (bigSigma0 x).getLsbD 6
    · simp only [hs6, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hrew : K - (f01 coeff initial x - 0x40#32) = (K - f01 coeff initial x) + 0x40#32 := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
      simpa only [hrew] using h
    · simp only [hs6, ↓reduceIte] at h ⊢
      have hrew : K - (f01 coeff initial x + 0x40#32) = (K - f01 coeff initial x) - 0x40#32 := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      simpa only [hrew] using h
  have hk12 : lowEq 8 (K - f01 coeff initial (x ^^^ 0x80000000#32 ^^^ 0x00080000#32))
      (if (bigSigma0 x).getLsbD 6 then (K - f01 coeff initial x)
       else (K - f01 coeff initial x) + 0x80#32) := by
    have h := lowEq_sub (by omega : 8 ≤ 32) (lowEq_refl 8 K) h12
    cases hs6 : (bigSigma0 x).getLsbD 6
    · simp only [hs6, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hrew : K - (f01 coeff initial x - 0x80#32) = (K - f01 coeff initial x) + 0x80#32 := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
      simpa only [hrew] using h
    · simp only [hs6, ↓reduceIte] at h ⊢
      exact h
  simp only [BitVec.getLsbD_xor] at hbit7_zero
  rw [hk12 7 (by omega), hk1 7 (by omega), hk2 7 (by omega)] at hbit7_zero
  have htrue := bit7_xor_four_step (K - f01 coeff initial x) ((bigSigma0 x).getLsbD 6)
  simp only [BitVec.getLsbD_xor] at htrue
  rw [hbit7_zero] at htrue
  exact Bool.false_ne_true htrue

/-- **Angle B Universal No-Escape Theorem for `w1 = a2 + b1(a1)` Reparameterization**:
Setting `a2 := w1 - s.b1 a1` freezes `s0(W[1]) = s0(w1)` constant, YET for EVERY `s : LinearA6_20`
(ANY `initial`, ANY `target`, ANY `coeff`, ANY `c`, ANY `a10`) and EVERY `w1, a4, a6`, the
transformed residual `a1 ↦ s.localRes a1 (w1 - s.b1 a1) a4 a6 16` is STILL simultaneously:
1. never constant,
2. never modularly affine,
3. never GF(2)-affine,
4. never lower-triangular for any `1 ≤ k ≤ 31`! -/
theorem e16_reparam_w1_a1_no_escape (s : LinearA6_20) (w1 a4 a6 : Word) :
    let E : Word → Word := fun a1 => s.localRes a1 (w1 - s.b1 a1) a4 a6 16
    (∃ u v : Word, E u ≠ E v) ∧
    (∀ α : Word, ∃ u v : Word, E u - E v ≠ α * (u - v)) ∧
    ¬ (∀ u v : Word, E (u ^^^ v) ^^^ E u ^^^ E v ^^^ E 0#32 = 0#32) ∧
    (∀ k : Nat, 1 ≤ k → k ≤ 31 →
      ∃ u u' : Word, lowEq k u u' ∧ ¬ lowEq k (E u) (E u')) := by
  dsimp only
  let K : Word := g16 s.coeff s.target s.c s.a10 - sigma0Difference w1
  have hE : ∀ a1 : Word,
      s.localRes a1 (w1 - s.b1 a1) a4 a6 16 = K - f01 s.coeff s.initial a1 := fun a1 =>
    (e16_reparam_w1_3way_sep s a1 w1 a4 a6).2.1
  simp only [hE]
  refine ⟨?_, ?_, sub_f01_not_gf2_affine K s.coeff s.initial, ?_⟩
  · obtain ⟨u, v, hne⟩ := f01_not_const s.coeff s.initial
    refine ⟨u, v, fun h => hne ?_⟩
    have h' := congrArg (fun z => K - z) h
    have hcancel : ∀ x : Word, K - (K - x) = x := fun x => by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc
        K + (-K + x) = (K + -K) + x := by ac_rfl
        _ = x := by rw [BitVec.add_right_neg, BitVec.zero_add]
    simpa only [hcancel] using h'
  · intro α
    obtain ⟨u, v, hne⟩ := f01_not_mod_affine s.coeff s.initial (-α)
    refine ⟨u, v, fun h => hne ?_⟩
    have hsub : (K - f01 s.coeff s.initial u) - (K - f01 s.coeff s.initial v) =
        -(f01 s.coeff s.initial u - f01 s.coeff s.initial v) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc
        K + -f01 s.coeff s.initial u + (-K + f01 s.coeff s.initial v)
            = (K + -K) + (-f01 s.coeff s.initial u + f01 s.coeff s.initial v) := by ac_rfl
        _ = -f01 s.coeff s.initial u + f01 s.coeff s.initial v := by
              rw [BitVec.add_right_neg, BitVec.zero_add]
    rw [hsub] at h
    have hneg := congrArg (fun z => -z) h
    simpa only [BitVec.neg_neg, BitVec.neg_mul] using hneg
  · intro k hk1 hk31
    obtain ⟨u, u', hlow, hneq⟩ := f01_not_lower_triangular s.coeff s.initial k hk1 hk31
    refine ⟨u, u', hlow, ?_⟩
    rw [lowEq_sub_left_iff (by omega)]
    exact hneq

end WordRecurrences.StepLeanFirstCompKillKnot
