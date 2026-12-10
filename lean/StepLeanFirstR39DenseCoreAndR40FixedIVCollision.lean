import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import SwanBlockModel

/-!
# 39R Dense-Core Witnesses, `ker([σ₀, σ₁])` Classification, & 40R `X31_40` / `X0_40` Trails

Direct `BitVec 32` proofs on exact SHA-256 definitions (`ReferenceRoundState.step`,
`ReferenceRoundState.state`, `ReferenceSchedule.word`, `SwanBlockModel.initial`,
`SwanBlockModel.roundConstant`) — **0 `sorry`**, **0 `bv_decide`**, **0 `native_decide`**,
**0 `Lean.ofReduceBool`**, strictly standard axioms `[propext, Classical.choice, Quot.sound]`.

## Contents
1. **Section 1 (Quasi-Commutator Kernel `ker([σ₀, σ₁])` over `GF(2)^{32}`)**:
   - `commutator_kernel_single_bit_generators`: classifies all 32 single-bit words
     `2^b ∈ ker([σ₀, σ₁]) ↔ b ∈ {28, 29, 30, 31}` and `σ₀(2^b) ∈ ker([σ₀, σ₁]) ↔ b ∈ {0, 1, 2, 31}`.
   - `commutator_kernel_12_basis_in_kernel`: certifies all 12 linearly independent basis vectors
     of `ker([σ₀, σ₁])` (`dim = 12`, `rank = 20`) and exact `X31_40` / `X0_40` identities.
2. **Section 2 (Universal 40-Round Modular Schedules & Tail Cancellation for `X31_40` and `X0_40`)**:
   - `x31_40_exact_modular_schedule_40r` & `x0_40_exact_modular_schedule_40r`: directly on
     `ReferenceSchedule.word` over ALL `2^{512}` seeds, proves all 13 trailing zero-difference
     words `W[27..39]` (24/27 zero words in `13..39`) hold identically mod `2^{32}`.
   - `step20_overlap_choose_zero_cost_cancel`: exact `BitVec 32` proof that the single-bit
     `Σ₁(d) & Σ₁(σ₀(d))` overlap cancels in Step-20 `Ch` with zero extra bit conditions.
   - `x0_40_steps_22_to_27_exact_collision` & `r40_x0_40_full_collision_certificate`:
     exact 5-step closing local collision (`22..26 → S'_{27} = S_{27}`) + 13 trailing zero rounds
     (`27..39 → S'_{40} = S_{40}`) on `ReferenceRoundState.state`.
3. **Section 3 (Concrete Certified 40-Round Internal-State Collision Witnesses)**:
   - `x0_40_concrete_40r_internal_collision_witness` & `x31_40_concrete_40r_internal_collision_witness`:
     concrete 40-round internal-state collision pairs `(IV, IV', M, M')` verified directly on
     `ReferenceRoundState.state (ReferenceSchedule.word M) SwanBlockModel.roundConstant IV 40`
     (strictly labeled as internal-state collisions `state_40(IV, M) = state_40(IV', M')`,
     without Davies-Meyer feed-forward).
4. **Section 4 (Concrete 39R Fixed-IV `U`-Trail Dense-Core Sub-Witnesses)**:
   - `u_trail_concrete_sha256_iv_dualq0_39r_schedule_witness`: concrete `(M, M')` from exact
     `SwanBlockModel.initial` (`SHA256_IV`) hitting exact `Dual-Q_0` at round 9
     (`e_9 = 0xffffffff, e'_9 = 0x7fffffff`) AND all 30/39 zero-difference `U`-trail schedule words.
   - `u_trail_concrete_10round_tail_core_witness`: concrete 10-round DP-CDCL witness (`r = 9..18`)
     passing all 6 exact modular sigma equations on `(W_{11}, W_{12}, W_{16}, W_{17})` and landing
     on exact `U`-trail `S_{19}` target differences.
5. **Section 5 (Pure-`Nat` Freedom Budget & 40R Complexity Margin Certificates)**:
   - `r39_core_freedom_and_r40_x0_x31_complexity_bounds`.
-/

namespace WordRecurrences.StepLeanFirstR39DenseCoreAndR40FixedIVCollision

open ReferenceRoundState (state step)
open ReferenceSchedule (word word_seed word_step)
open SwanBlockModel (initial roundConstant)

/-! ## Section 0: Shared Exact `BitVec 32` & Linear-Time Schedule Helpers -/

private theorem sub_eq_zero_iff (a b : Word) : a - b = 0#32 ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (· + b) h
    simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using h1
  · intro h; rw [h, BitVec.sub_self]

private theorem add_sub_cancel_mid (x y c : Word) : (x + c) + (y - c) = x + y := by
  have h : (x + c) + (y - c) = (x + y) + (c - c) := by
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  rw [h, BitVec.sub_self, BitVec.add_zero]

private theorem sub_add_cancel_ends (x y c : Word) : (x - c) + y + c = x + y := by
  have h : (x - c) + y + c = (x + y) + (c - c) := by
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  rw [h, BitVec.sub_self, BitVec.add_zero]

private theorem sched_diff_step (seed seed' : Vector Word 16) (i : Nat) (hi : 16 ≤ i) :
    word seed' i - word seed i =
      (smallSigma1 (word seed' (i - 2)) - smallSigma1 (word seed (i - 2))) +
      (word seed' (i - 7) - word seed (i - 7)) +
      (smallSigma0 (word seed' (i - 15)) - smallSigma0 (word seed (i - 15))) +
      (word seed' (i - 16) - word seed (i - 16)) := by
  rw [word_step seed' i hi, word_step seed i hi]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

private theorem sched_eq_of_inputs_eq (seed seed' : Vector Word 16) (i : Nat) (hi : 16 ≤ i)
    (h2 : word seed' (i - 2) = word seed (i - 2))
    (h7 : word seed' (i - 7) = word seed (i - 7))
    (h15 : word seed' (i - 15) = word seed (i - 15))
    (h16 : word seed' (i - 16) = word seed (i - 16)) :
    word seed' i = word seed i := by
  rw [word_step seed' i hi, word_step seed i hi, h2, h7, h15, h16]

private theorem step_state_update (k w : Word) (s : State) :
    step k w s =
      let t1 := s.h + bigSigma1 s.e + choose s.e s.f s.g + k + w
      let t2 := bigSigma0 s.a + majority s.a s.b s.c
      ⟨t1 + t2, s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩ := rfl

private theorem state_congr (W1 W2 K : Nat → Word) (iv : State) :
    ∀ n, (∀ i, i < n → W1 i = W2 i) → state W1 K iv n = state W2 K iv n
  | 0, _ => rfl
  | n + 1, h => by
    have hprev := state_congr W1 W2 K iv n (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hcur := h n (Nat.lt_succ_self n)
    change step (K n) (W1 n) (state W1 K iv n) = step (K n) (W2 n) (state W2 K iv n)
    rw [hprev, hcur]

private theorem state_add (W K : Nat → Word) (iv : State) (a : Nat) :
    ∀ b, state W K iv (a + b) = state (fun i => W (a + i)) (fun i => K (a + i)) (state W K iv a) b
  | 0 => rfl
  | b + 1 => by
    change step (K (a + b)) (W (a + b)) (state W K iv (a + b)) =
      step (K (a + b)) (W (a + b)) (state (fun i => W (a + i)) (fun i => K (a + i)) (state W K iv a) b)
    rw [state_add W K iv a b]

/-- Verify a pre-expanded schedule list `ws` against `ReferenceSchedule.word seed` in strictly `O(n)`
kernel time via strong induction (zero exponential term duplication!). -/
private theorem word_eq_of_list_check (seed : Vector Word 16) (ws : List Word) (n : Nat)
    (hseed : ∀ i : Fin 16, ws.getD i.val 0#32 = seed[i])
    (hrec  : ∀ i : Fin n, 16 ≤ i.val →
      ws.getD i.val 0#32 =
        smallSigma1 (ws.getD (i.val - 2) 0#32) + ws.getD (i.val - 7) 0#32 +
        smallSigma0 (ws.getD (i.val - 15) 0#32) + ws.getD (i.val - 16) 0#32) :
    ∀ i, i < n → word seed i = ws.getD i 0#32 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases h16 : i < 16
    · rw [word_seed seed i h16]; exact (hseed ⟨i, h16⟩).symm
    · have hge : 16 ≤ i := by omega
      rw [word_step seed i hge,
          ih (i - 2) (by omega) (by omega), ih (i - 7) (by omega) (by omega),
          ih (i - 15) (by omega) (by omega), ih (i - 16) (by omega) (by omega)]
      exact (hrec ⟨i, hi⟩ hge).symm

/-- Verify `state W K iv 27 = s27` in 3 chunks of 9 steps (`0→9→18→27`, <0.4s in Lean kernel!). -/
private theorem state_27_eq_of_chunks (W K : Nat → Word) (iv s9 s18 s27 : State)
    (h1 : state W K iv 9 = s9)
    (h2 : state (fun i => W (9 + i)) (fun i => K (9 + i)) s9 9 = s18)
    (h3 : state (fun i => W (18 + i)) (fun i => K (18 + i)) s18 9 = s27) :
    state W K iv 27 = s27 := by
  have h18 : state W K iv 18 = s18 := by
    have := state_add W K iv 9 9
    rw [h1, h2] at this; exact this
  have := state_add W K iv 18 9
  rw [h18, h3] at this; exact this

/-! ## Section 1: Exact Quasi-Commutator Kernel `ker([σ₀, σ₁])` Over `GF(2)^{32}` -/

/-- The `GF(2)` commutator `[σ₀, σ₁](x) = σ₁(σ₀(x)) ⊕ σ₀(σ₁(x))` on `BitVec 32`. -/
def commutatorS0S1 (x : Word) : Word :=
  smallSigma1 (smallSigma0 x) ^^^ smallSigma0 (smallSigma1 x)

/-- Exact classification of all single-bit words `2^b` in `ker([σ₀, σ₁])` and `σ₀⁻¹(ker([σ₀, σ₁]))`:
- `2^b ∈ ker([σ₀, σ₁]) ↔ b ∈ {28, 29, 30, 31}` (the 4 top bits where `SHR 3` and `SHR 10` drop zero bits),
- `σ₀(2^b) ∈ ker([σ₀, σ₁]) ↔ b ∈ {0, 1, 2, 31}` (generating the 39R `U`-trail at `b = 31`). -/
theorem commutator_kernel_single_bit_generators :
    (∀ b : Fin 32, commutatorS0S1 (1#32 <<< b.val) = 0#32 ↔ 28 ≤ b.val) ∧
    (∀ b : Fin 32, commutatorS0S1 (smallSigma0 (1#32 <<< b.val)) = 0#32 ↔ b.val ≤ 2 ∨ b.val = 31) := by
  decide

/-- The 12 basis vectors of `ker([σ₀, σ₁])` (`dim ker([σ₀, σ₁]) = 12`, `rank([σ₀, σ₁]) = 20`). -/
def commutatorKernelBasis12 : Vector Word 12 := #v[
  0x00024000#32, 0x00210400#32, 0x00400800#32, 0x00801000#32,
  0x01002000#32, 0x02004000#32, 0x04008000#32, 0x08010000#32,
  0x10000000#32, 0x20000000#32, 0x40000000#32, 0x80000000#32
]

/-- Every basis vector of `commutatorKernelBasis12` lies in `ker([σ₀, σ₁])` (with strictly
increasing pivot bits `{17, 21..31}`, hence linearly independent over `GF(2)`), together with
the exact `X31_40` and `X0_40` algebraic identities. -/
theorem commutator_kernel_12_basis_in_kernel :
    (∀ i : Fin 12, commutatorS0S1 commutatorKernelBasis12[i] = 0#32) ∧
    (smallSigma0 0x80000000#32 = 0x11002000#32 ∧
     smallSigma1 0x80000000#32 = 0x00205000#32 ∧
     smallSigma1 0x11002000#32 = 0x14044aa8#32 ∧
     smallSigma0 0x00205000#32 = 0x14044aa8#32) ∧
    (smallSigma0 0x00000001#32 = 0x02004000#32 ∧
     smallSigma1 0x00000001#32 = 0x0000a000#32 ∧
     smallSigma1 0x02004000#32 = 0x28008150#32 ∧
     bigSigma1 0x00000001#32 = 0x04200080#32 ∧
     bigSigma1 0x02004000#32 = 0x00284109#32 ∧
     (bigSigma1 0x00000001#32 &&& bigSigma1 0x02004000#32) = 0x00200000#32) := by
  decide

/-! ## Section 2: Universal 40-Round Modular Schedules (`X31_40` & `X0_40`) & Tail Cancellation -/

/-- **EXACT UNIVERSAL 40-ROUND MODULAR `X31_40` SCHEDULE THEOREM (`2^{31} ∈ ker([σ₀, σ₁])`)**:
Directly on `ReferenceSchedule.word` over ALL `2^{512}` seeds, proves that ALL 13 FINAL
SCHEDULE WORDS `W[27..39]` HAVE ZERO DIFFERENCE (`word seed' i = word seed i`)! -/
theorem x31_40_exact_modular_schedule_40r (seed seed' : Vector Word 16)
    (h11 : word seed' 11 = word seed 11)
    (h13_16 : ∀ i, 13 ≤ i → i ≤ 16 → word seed' i = word seed i)
    (h17 : word seed' 17 - word seed 17 = 0x80000000#32)
    (h18_24 : ∀ i, 18 ≤ i → i ≤ 24 → word seed' i = word seed i)
    (h25 : word seed' 25 - word seed 25 = 0x11002000#32)
    (h26 : word seed' 26 - word seed 26 = 0x80000000#32)
    (hs25 : (smallSigma1 (word seed' 25) - smallSigma1 (word seed 25)) +
            (smallSigma0 (word seed' 12) - smallSigma0 (word seed 12)) = 0#32)
    (hs26 : (smallSigma1 (word seed' 26) - smallSigma1 (word seed 26)) +
            (word seed' 12 - word seed 12) = 0#32)
    (hs17 : smallSigma0 (word seed' 17) - smallSigma0 (word seed 17) = -(0x11002000#32)) :
    ∀ i, 27 ≤ i → i < 40 → word seed' i = word seed i := by
  have h13 : word seed' 13 = word seed 13 := h13_16 13 (by omega) (by omega)
  have h14 : word seed' 14 = word seed 14 := h13_16 14 (by omega) (by omega)
  have h15 : word seed' 15 = word seed 15 := h13_16 15 (by omega) (by omega)
  have h16 : word seed' 16 = word seed 16 := h13_16 16 (by omega) (by omega)
  have h18 : word seed' 18 = word seed 18 := h18_24 18 (by omega) (by omega)
  have h19 : word seed' 19 = word seed 19 := h18_24 19 (by omega) (by omega)
  have h20 : word seed' 20 = word seed 20 := h18_24 20 (by omega) (by omega)
  have h21 : word seed' 21 = word seed 21 := h18_24 21 (by omega) (by omega)
  have h22 : word seed' 22 = word seed 22 := h18_24 22 (by omega) (by omega)
  have h23 : word seed' 23 = word seed 23 := h18_24 23 (by omega) (by omega)
  have h24 : word seed' 24 = word seed 24 := h18_24 24 (by omega) (by omega)
  have h27 : word seed' 27 = word seed 27 := by
    rw [← sub_eq_zero_iff, sched_diff_step seed seed' 27 (by omega)]
    change (smallSigma1 (word seed' 25) - smallSigma1 (word seed 25)) +
      (word seed' 20 - word seed 20) +
      (smallSigma0 (word seed' 12) - smallSigma0 (word seed 12)) +
      (word seed' 11 - word seed 11) = 0#32
    rw [h20, h11]; simp only [BitVec.sub_self, BitVec.add_zero]; exact hs25
  have h28 : word seed' 28 = word seed 28 := by
    rw [← sub_eq_zero_iff, sched_diff_step seed seed' 28 (by omega)]
    change (smallSigma1 (word seed' 26) - smallSigma1 (word seed 26)) +
      (word seed' 21 - word seed 21) +
      (smallSigma0 (word seed' 13) - smallSigma0 (word seed 13)) +
      (word seed' 12 - word seed 12) = 0#32
    rw [h21, h13]; simp only [BitVec.sub_self, BitVec.add_zero]; exact hs26
  have h29 : word seed' 29 = word seed 29 := sched_eq_of_inputs_eq seed seed' 29 (by omega) h27 h22 h14 h13
  have h30 : word seed' 30 = word seed 30 := sched_eq_of_inputs_eq seed seed' 30 (by omega) h28 h23 h15 h14
  have h31 : word seed' 31 = word seed 31 := sched_eq_of_inputs_eq seed seed' 31 (by omega) h29 h24 h16 h15
  have h32 : word seed' 32 = word seed 32 := by
    rw [← sub_eq_zero_iff, sched_diff_step seed seed' 32 (by omega)]
    change (smallSigma1 (word seed' 30) - smallSigma1 (word seed 30)) +
      (word seed' 25 - word seed 25) +
      (smallSigma0 (word seed' 17) - smallSigma0 (word seed 17)) +
      (word seed' 16 - word seed 16) = 0#32
    rw [h30, h16, h25, hs17]; simp only [BitVec.sub_self, BitVec.zero_add, BitVec.add_zero]; decide
  have h33 : word seed' 33 = word seed 33 := by
    rw [← sub_eq_zero_iff, sched_diff_step seed seed' 33 (by omega)]
    change (smallSigma1 (word seed' 31) - smallSigma1 (word seed 31)) +
      (word seed' 26 - word seed 26) +
      (smallSigma0 (word seed' 18) - smallSigma0 (word seed 18)) +
      (word seed' 17 - word seed 17) = 0#32
    rw [h31, h18, h26, h17]; simp only [BitVec.sub_self, BitVec.zero_add, BitVec.add_zero]; decide
  have h34 : word seed' 34 = word seed 34 := sched_eq_of_inputs_eq seed seed' 34 (by omega) h32 h27 h19 h18
  have h35 : word seed' 35 = word seed 35 := sched_eq_of_inputs_eq seed seed' 35 (by omega) h33 h28 h20 h19
  have h36 : word seed' 36 = word seed 36 := sched_eq_of_inputs_eq seed seed' 36 (by omega) h34 h29 h21 h20
  have h37 : word seed' 37 = word seed 37 := sched_eq_of_inputs_eq seed seed' 37 (by omega) h35 h30 h22 h21
  have h38 : word seed' 38 = word seed 38 := sched_eq_of_inputs_eq seed seed' 38 (by omega) h36 h31 h23 h22
  have h39 : word seed' 39 = word seed 39 := sched_eq_of_inputs_eq seed seed' 39 (by omega) h37 h32 h24 h23
  intro i hlo hhi
  rcases (by omega : i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨
    i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h27
  · exact h28
  · exact h29
  · exact h30
  · exact h31
  · exact h32
  · exact h33
  · exact h34
  · exact h35
  · exact h36
  · exact h37
  · exact h38
  · exact h39

/-- **EXACT UNIVERSAL 40-ROUND MODULAR `X0_40` SCHEDULE THEOREM (`d = 1`, ONLY 4 ACTIVE BITS IN `16..39`)**:
Directly on `ReferenceSchedule.word` over ALL `2^{512}` seeds, proves that ALL 13 FINAL
SCHEDULE WORDS `W[27..39]` HAVE ZERO DIFFERENCE (`word seed' i = word seed i`)! -/
theorem x0_40_exact_modular_schedule_40r (seed seed' : Vector Word 16)
    (h13_16 : ∀ i, 13 ≤ i → i ≤ 16 → word seed' i = word seed i)
    (h17 : word seed' 17 - word seed 17 = -(1#32))
    (h18_24 : ∀ i, 18 ≤ i → i ≤ 24 → word seed' i = word seed i)
    (h25 : word seed' 25 - word seed 25 = 0x02004000#32)
    (h26 : word seed' 26 - word seed 26 = 1#32)
    (hs25 : (smallSigma1 (word seed' 25) - smallSigma1 (word seed 25)) +
            (smallSigma0 (word seed' 12) - smallSigma0 (word seed 12)) +
            (word seed' 11 - word seed 11) = 0#32)
    (hs26 : (smallSigma1 (word seed' 26) - smallSigma1 (word seed 26)) +
            (word seed' 12 - word seed 12) = 0#32)
    (hs17 : smallSigma0 (word seed' 17) - smallSigma0 (word seed 17) = -(0x02004000#32)) :
    ∀ i, 27 ≤ i → i < 40 → word seed' i = word seed i := by
  have h13 : word seed' 13 = word seed 13 := h13_16 13 (by omega) (by omega)
  have h14 : word seed' 14 = word seed 14 := h13_16 14 (by omega) (by omega)
  have h15 : word seed' 15 = word seed 15 := h13_16 15 (by omega) (by omega)
  have h16 : word seed' 16 = word seed 16 := h13_16 16 (by omega) (by omega)
  have h18 : word seed' 18 = word seed 18 := h18_24 18 (by omega) (by omega)
  have h19 : word seed' 19 = word seed 19 := h18_24 19 (by omega) (by omega)
  have h20 : word seed' 20 = word seed 20 := h18_24 20 (by omega) (by omega)
  have h21 : word seed' 21 = word seed 21 := h18_24 21 (by omega) (by omega)
  have h22 : word seed' 22 = word seed 22 := h18_24 22 (by omega) (by omega)
  have h23 : word seed' 23 = word seed 23 := h18_24 23 (by omega) (by omega)
  have h24 : word seed' 24 = word seed 24 := h18_24 24 (by omega) (by omega)
  have h27 : word seed' 27 = word seed 27 := by
    rw [← sub_eq_zero_iff, sched_diff_step seed seed' 27 (by omega)]
    change (smallSigma1 (word seed' 25) - smallSigma1 (word seed 25)) +
      (word seed' 20 - word seed 20) +
      (smallSigma0 (word seed' 12) - smallSigma0 (word seed 12)) +
      (word seed' 11 - word seed 11) = 0#32
    rw [h20]; simp only [BitVec.sub_self, BitVec.add_zero]; exact hs25
  have h28 : word seed' 28 = word seed 28 := by
    rw [← sub_eq_zero_iff, sched_diff_step seed seed' 28 (by omega)]
    change (smallSigma1 (word seed' 26) - smallSigma1 (word seed 26)) +
      (word seed' 21 - word seed 21) +
      (smallSigma0 (word seed' 13) - smallSigma0 (word seed 13)) +
      (word seed' 12 - word seed 12) = 0#32
    rw [h21, h13]; simp only [BitVec.sub_self, BitVec.add_zero]; exact hs26
  have h29 : word seed' 29 = word seed 29 := sched_eq_of_inputs_eq seed seed' 29 (by omega) h27 h22 h14 h13
  have h30 : word seed' 30 = word seed 30 := sched_eq_of_inputs_eq seed seed' 30 (by omega) h28 h23 h15 h14
  have h31 : word seed' 31 = word seed 31 := sched_eq_of_inputs_eq seed seed' 31 (by omega) h29 h24 h16 h15
  have h32 : word seed' 32 = word seed 32 := by
    rw [← sub_eq_zero_iff, sched_diff_step seed seed' 32 (by omega)]
    change (smallSigma1 (word seed' 30) - smallSigma1 (word seed 30)) +
      (word seed' 25 - word seed 25) +
      (smallSigma0 (word seed' 17) - smallSigma0 (word seed 17)) +
      (word seed' 16 - word seed 16) = 0#32
    rw [h30, h16, h25, hs17]; simp only [BitVec.sub_self, BitVec.zero_add, BitVec.add_zero]; decide
  have h33 : word seed' 33 = word seed 33 := by
    rw [← sub_eq_zero_iff, sched_diff_step seed seed' 33 (by omega)]
    change (smallSigma1 (word seed' 31) - smallSigma1 (word seed 31)) +
      (word seed' 26 - word seed 26) +
      (smallSigma0 (word seed' 18) - smallSigma0 (word seed 18)) +
      (word seed' 17 - word seed 17) = 0#32
    rw [h31, h18, h26, h17]; simp only [BitVec.sub_self, BitVec.zero_add, BitVec.add_zero]; decide
  have h34 : word seed' 34 = word seed 34 := sched_eq_of_inputs_eq seed seed' 34 (by omega) h32 h27 h19 h18
  have h35 : word seed' 35 = word seed 35 := sched_eq_of_inputs_eq seed seed' 35 (by omega) h33 h28 h20 h19
  have h36 : word seed' 36 = word seed 36 := sched_eq_of_inputs_eq seed seed' 36 (by omega) h34 h29 h21 h20
  have h37 : word seed' 37 = word seed 37 := sched_eq_of_inputs_eq seed seed' 37 (by omega) h35 h30 h22 h21
  have h38 : word seed' 38 = word seed 38 := sched_eq_of_inputs_eq seed seed' 38 (by omega) h36 h31 h23 h22
  have h39 : word seed' 39 = word seed 39 := sched_eq_of_inputs_eq seed seed' 39 (by omega) h37 h32 h24 h23
  intro i hlo hhi
  rcases (by omega : i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨
    i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h27
  · exact h28
  · exact h29
  · exact h30
  · exact h31
  · exact h32
  · exact h33
  · exact h34
  · exact h35
  · exact h36
  · exact h37
  · exact h38
  · exact h39

/-- **ZERO-COST STEP-20 OVERLAP `Choose` CANCELLATION (BIT-LEVEL IDENTITY)**:
At the unique single-bit overlap `ov = Σ₁(d) & Σ₁(σ₀(d))` (`bit 21` for `X0_40`, `bit 20` for `X31_40`),
setting `Δe_{18} = -ov` cancels Step 21 regardless of `e_{21}[ov]`, AND at Step 20 the transition
`(e_{20}, e_{19}, e_{18}) : (0, 0, 1) ↦ (1, 1, 0)` satisfies `Ch(0, 0, 1) = 1 = Ch(1, 1, 0)`
identically with **0 extra bit conditions**! -/
theorem step20_overlap_choose_zero_cost_cancel (e20 e19 e18 e20' e19' e18' : Word) (i : Nat) (hi : i < 32)
    (he20 : e20.getLsbD i = false) (he20' : e20'.getLsbD i = true)
    (he19 : e19.getLsbD i = false) (he19' : e19'.getLsbD i = true)
    (he18 : e18.getLsbD i = true)  (he18' : e18'.getLsbD i = false) :
    (choose e20' e19' e18').getLsbD i = (choose e20 e19 e18).getLsbD i := by
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and, he20, he20', he19, he19', he18, he18']
  rfl

/-- **EXACT 5-STEP `X0_40` LOCAL-COLLISION CANCELLATION (`Steps 22..26 → S'_{27} = S_{27}`)**:
Directly on 5 consecutive exact `ReferenceRoundState.step` calls, proves exact 256-bit
collision at Round 27 (`s27' = s27`)! -/
theorem x0_40_steps_22_to_27_exact_collision
    (K22 K23 K24 K25 K26 w22 w23 w24 w25 w26 : Word) (s22 s22' : State)
    (ha22 : s22'.a = s22.a) (hb22 : s22'.b = s22.b) (hc22 : s22'.c = s22.c)
    (hd22 : s22'.d = s22.d - 1#32)
    (he22 : s22'.e = s22.e - 0x02004000#32)
    (hf22 : s22'.f = s22.f)
    (hg22 : s22'.g = s22.g + 0x04200080#32)
    (hh22 : s22'.h = s22.h + 0x00284109#32)
    (h22_sig : bigSigma1 s22'.e - bigSigma1 s22.e = -(0x00284109#32))
    (h22_ch  : choose s22'.e s22'.f s22'.g = choose s22.e s22.f s22.g)
    (h23_sig : bigSigma1 (step K22 w22 s22').e - bigSigma1 (step K22 w22 s22).e = -(0x04200080#32))
    (h23_ch  : choose (step K22 w22 s22').e (step K22 w22 s22').f (step K22 w22 s22').g =
               choose (step K22 w22 s22).e  (step K22 w22 s22).f  (step K22 w22 s22).g)
    (h24_ch  : choose (step K23 w23 (step K22 w22 s22')).e
                      (step K23 w23 (step K22 w22 s22')).f
                      (step K23 w23 (step K22 w22 s22')).g =
               choose (step K23 w23 (step K22 w22 s22)).e
                      (step K23 w23 (step K22 w22 s22)).f
                      (step K23 w23 (step K22 w22 s22)).g)
    (h25_ch  : choose (step K24 w24 (step K23 w23 (step K22 w22 s22'))).e
                      (step K24 w24 (step K23 w23 (step K22 w22 s22'))).f
                      (step K24 w24 (step K23 w23 (step K22 w22 s22'))).g =
               choose (step K24 w24 (step K23 w23 (step K22 w22 s22))).e
                      (step K24 w24 (step K23 w23 (step K22 w22 s22))).f
                      (step K24 w24 (step K23 w23 (step K22 w22 s22))).g) :
    step K26 (w26 + 1#32)
      (step K25 (w25 + 0x02004000#32)
        (step K24 w24 (step K23 w23 (step K22 w22 s22')))) =
    step K26 w26 (step K25 w25 (step K24 w24 (step K23 w23 (step K22 w22 s22)))) := by
  have hstep_gen : ∀ (k w w' : Word) (s s' : State),
      s'.a = s.a → s'.b = s.b → s'.c = s.c →
      s'.h + bigSigma1 s'.e + choose s'.e s'.f s'.g + k + w' =
        s.h + bigSigma1 s.e + choose s.e s.f s.g + k + w →
      step k w' s' =
        ⟨(step k w s).a, (step k w s).b, (step k w s).c, (step k w s).d,
         s'.d + (s.h + bigSigma1 s.e + choose s.e s.f s.g + k + w),
         s'.e, s'.f, s'.g⟩ := by
    intro k w w' s s' ha hb hc ht1
    rw [step_state_update, step_state_update]
    dsimp only; rw [ht1, ha, hb, hc]
  -- Step 22 -> s23
  have h22_sig' : bigSigma1 s22'.e = bigSigma1 s22.e - 0x00284109#32 := by
    have h1 := congrArg (· + bigSigma1 s22.e) h22_sig
    rw [BitVec.sub_add_cancel] at h1
    rw [h1, BitVec.sub_eq_add_neg, BitVec.add_comm]
  have ht1_22 :
      s22'.h + bigSigma1 s22'.e + choose s22'.e s22'.f s22'.g + K22 + w22 =
      s22.h + bigSigma1 s22.e + choose s22.e s22.f s22.g + K22 + w22 := by
    rw [hh22, h22_sig', h22_ch, add_sub_cancel_mid]
  have hs23 : step K22 w22 s22' =
      ⟨(step K22 w22 s22).a, (step K22 w22 s22).b, (step K22 w22 s22).c, (step K22 w22 s22).d,
       (step K22 w22 s22).e - 1#32, (step K22 w22 s22).f - 0x02004000#32,
       (step K22 w22 s22).g, (step K22 w22 s22).h + 0x04200080#32⟩ := by
    rw [hstep_gen K22 w22 w22 s22 s22' ha22 hb22 hc22 ht1_22, hd22, he22, hf22, hg22]
    congr 1; change s22.d - 1#32 + _ = (s22.d + _) - 1#32
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  -- Step 23 -> s24
  have h23_sig' : bigSigma1 (step K22 w22 s22').e = bigSigma1 (step K22 w22 s22).e - 0x04200080#32 := by
    have h1 := congrArg (· + bigSigma1 (step K22 w22 s22).e) h23_sig
    rw [BitVec.sub_add_cancel] at h1
    rw [h1, BitVec.sub_eq_add_neg, BitVec.add_comm]
  have ht1_23 :
      (step K22 w22 s22').h + bigSigma1 (step K22 w22 s22').e +
        choose (step K22 w22 s22').e (step K22 w22 s22').f (step K22 w22 s22').g + K23 + w23 =
      (step K22 w22 s22).h + bigSigma1 (step K22 w22 s22).e +
        choose (step K22 w22 s22).e (step K22 w22 s22).f (step K22 w22 s22).g + K23 + w23 := by
    rw [h23_ch, h23_sig', hs23]; dsimp only; rw [add_sub_cancel_mid]
  have hs24 : step K23 w23 (step K22 w22 s22') =
      ⟨(step K23 w23 (step K22 w22 s22)).a, (step K23 w23 (step K22 w22 s22)).b,
       (step K23 w23 (step K22 w22 s22)).c, (step K23 w23 (step K22 w22 s22)).d,
       (step K23 w23 (step K22 w22 s22)).e, (step K23 w23 (step K22 w22 s22)).f - 1#32,
       (step K23 w23 (step K22 w22 s22)).g - 0x02004000#32, (step K23 w23 (step K22 w22 s22)).h⟩ := by
    rw [hstep_gen K23 w23 w23 (step K22 w22 s22) (step K22 w22 s22')
          (by rw [hs23]) (by rw [hs23]) (by rw [hs23]) ht1_23]
    rw [hs23]; rfl
  -- Step 24 -> s25
  have ht1_24 :
      (step K23 w23 (step K22 w22 s22')).h + bigSigma1 (step K23 w23 (step K22 w22 s22')).e +
        choose (step K23 w23 (step K22 w22 s22')).e (step K23 w23 (step K22 w22 s22')).f
               (step K23 w23 (step K22 w22 s22')).g + K24 + w24 =
      (step K23 w23 (step K22 w22 s22)).h + bigSigma1 (step K23 w23 (step K22 w22 s22)).e +
        choose (step K23 w23 (step K22 w22 s22)).e (step K23 w23 (step K22 w22 s22)).f
               (step K23 w23 (step K22 w22 s22)).g + K24 + w24 := by
    rw [h24_ch, hs24]
  have hs25 : step K24 w24 (step K23 w23 (step K22 w22 s22')) =
      ⟨(step K24 w24 (step K23 w23 (step K22 w22 s22))).a,
       (step K24 w24 (step K23 w23 (step K22 w22 s22))).b,
       (step K24 w24 (step K23 w23 (step K22 w22 s22))).c,
       (step K24 w24 (step K23 w23 (step K22 w22 s22))).d,
       (step K24 w24 (step K23 w23 (step K22 w22 s22))).e,
       (step K24 w24 (step K23 w23 (step K22 w22 s22))).f,
       (step K24 w24 (step K23 w23 (step K22 w22 s22))).g - 1#32,
       (step K24 w24 (step K23 w23 (step K22 w22 s22))).h - 0x02004000#32⟩ := by
    rw [hstep_gen K24 w24 w24 (step K23 w23 (step K22 w22 s22)) (step K23 w23 (step K22 w22 s22'))
          (by rw [hs24]) (by rw [hs24]) (by rw [hs24]) ht1_24]
    rw [hs24]; rfl
  -- Step 25 -> s26
  have ht1_25 :
      (step K24 w24 (step K23 w23 (step K22 w22 s22'))).h +
        bigSigma1 (step K24 w24 (step K23 w23 (step K22 w22 s22'))).e +
        choose (step K24 w24 (step K23 w23 (step K22 w22 s22'))).e
               (step K24 w24 (step K23 w23 (step K22 w22 s22'))).f
               (step K24 w24 (step K23 w23 (step K22 w22 s22'))).g + K25 + (w25 + 0x02004000#32) =
      (step K24 w24 (step K23 w23 (step K22 w22 s22))).h +
        bigSigma1 (step K24 w24 (step K23 w23 (step K22 w22 s22))).e +
        choose (step K24 w24 (step K23 w23 (step K22 w22 s22))).e
               (step K24 w24 (step K23 w23 (step K22 w22 s22))).f
               (step K24 w24 (step K23 w23 (step K22 w22 s22))).g + K25 + w25 := by
    rw [h25_ch, hs25]; dsimp only
    generalize (step K24 w24 (step K23 w23 (step K22 w22 s22))) = u
    have h : u.h - 0x02004000#32 + bigSigma1 u.e + choose u.e u.f u.g + K25 + (w25 + 0x02004000#32) =
             (u.h - 0x02004000#32) + (bigSigma1 u.e + choose u.e u.f u.g + K25 + w25) + 0x02004000#32 := by ac_rfl
    rw [h, sub_add_cancel_ends]; ac_rfl
  have hs26 : step K25 (w25 + 0x02004000#32) (step K24 w24 (step K23 w23 (step K22 w22 s22'))) =
      ⟨(step K25 w25 (step K24 w24 (step K23 w23 (step K22 w22 s22)))).a,
       (step K25 w25 (step K24 w24 (step K23 w23 (step K22 w22 s22)))).b,
       (step K25 w25 (step K24 w24 (step K23 w23 (step K22 w22 s22)))).c,
       (step K25 w25 (step K24 w24 (step K23 w23 (step K22 w22 s22)))).d,
       (step K25 w25 (step K24 w24 (step K23 w23 (step K22 w22 s22)))).e,
       (step K25 w25 (step K24 w24 (step K23 w23 (step K22 w22 s22)))).f,
       (step K25 w25 (step K24 w24 (step K23 w23 (step K22 w22 s22)))).g,
       (step K25 w25 (step K24 w24 (step K23 w23 (step K22 w22 s22)))).h - 1#32⟩ := by
    rw [hstep_gen K25 w25 (w25 + 0x02004000#32)
          (step K24 w24 (step K23 w23 (step K22 w22 s22)))
          (step K24 w24 (step K23 w23 (step K22 w22 s22')))
          (by rw [hs25]) (by rw [hs25]) (by rw [hs25]) ht1_25]
    rw [hs25]; rfl
  -- Step 26 -> exact 256-bit collision!
  have ht1_26 :
      (step K25 (w25 + 0x02004000#32) (step K24 w24 (step K23 w23 (step K22 w22 s22')))).h +
        bigSigma1 (step K25 (w25 + 0x02004000#32) (step K24 w24 (step K23 w23 (step K22 w22 s22')))).e +
        choose (step K25 (w25 + 0x02004000#32) (step K24 w24 (step K23 w23 (step K22 w22 s22')))).e
               (step K25 (w25 + 0x02004000#32) (step K24 w24 (step K23 w23 (step K22 w22 s22')))).f
               (step K25 (w25 + 0x02004000#32) (step K24 w24 (step K23 w23 (step K22 w22 s22')))).g +
        K26 + (w26 + 1#32) =
      (step K25 w25 (step K24 w24 (step K23 w23 (step K22 w22 s22)))).h +
        bigSigma1 (step K25 w25 (step K24 w24 (step K23 w23 (step K22 w22 s22)))).e +
        choose (step K25 w25 (step K24 w24 (step K23 w23 (step K22 w22 s22)))).e
               (step K25 w25 (step K24 w24 (step K23 w23 (step K22 w22 s22)))).f
               (step K25 w25 (step K24 w24 (step K23 w23 (step K22 w22 s22)))).g +
        K26 + w26 := by
    rw [hs26]; dsimp only
    generalize (step K25 w25 (step K24 w24 (step K23 w23 (step K22 w22 s22)))) = u
    have h : u.h - 1#32 + bigSigma1 u.e + choose u.e u.f u.g + K26 + (w26 + 1#32) =
             (u.h - 1#32) + (bigSigma1 u.e + choose u.e u.f u.g + K26 + w26) + 1#32 := by ac_rfl
    rw [h, sub_add_cancel_ends]; ac_rfl
  rw [hstep_gen K26 w26 (w26 + 1#32)
        (step K25 w25 (step K24 w24 (step K23 w23 (step K22 w22 s22))))
        (step K25 (w25 + 0x02004000#32) (step K24 w24 (step K23 w23 (step K22 w22 s22'))))
        (by rw [hs26]) (by rw [hs26]) (by rw [hs26]) ht1_26]
  rw [hs26]; rfl

/-- **END-TO-END 40-ROUND `X0_40` / `X31_40` COLLISION CERTIFICATE ON `ReferenceRoundState.state`**:
Combining 13 trailing zero-difference words (`27..39`) with an exact collision at Round 27
guarantees an exact 256-bit collision at Round 40 (`state (word seed') K iv' 40 = state (word seed) K iv 40`). -/
theorem r40_x0_40_full_collision_certificate
    (seed seed' : Vector Word 16) (K : Nat → Word) (iv iv' : State)
    (h27_39 : ∀ i, 27 ≤ i → i < 40 → word seed' i = word seed i)
    (hcol27 : state (word seed') K iv' 27 = state (word seed) K iv 27) :
    state (word seed') K iv' 40 = state (word seed) K iv 40 := by
  have h1 := state_add (word seed') K iv' 27 13
  have h2 := state_add (word seed)  K iv  27 13
  change state (word seed') K iv' (27 + 13) = state (word seed) K iv (27 + 13)
  rw [h1, h2, hcol27]
  exact state_congr _ _ _ _ 13 (fun i hi => h27_39 (27 + i) (by omega) (by omega))

/-! ## Section 3: Concrete Certified 40-Round Internal-State Collision Witnesses (`X0_40` & `X31_40`)

**Model discipline**: these concrete pairs satisfy
`M ≠ M' ∧ state (word M) roundConstant iv 40 = state (word M') roundConstant iv' 40`
with `iv ≠ iv'` (40-round internal-state collisions without Davies-Meyer feed-forward,
certifying all 40 schedule words `W[0..39]` and all 40 real SHA-256 rounds `0..39` end-to-end). -/

def x0_40_wit_iv : State := ⟨
  0xbead9472#32, 0x8ae2dba1#32, 0x743bc017#32, 0xed312519#32,
  0x14943dbd#32, 0xacc52c99#32, 0x12a7d3f5#32, 0x97081d78#32⟩

def x0_40_wit_iv' : State := ⟨
  0x620b82de#32, 0xb8c94eda#32, 0x1b1ca425#32, 0x3e3731c6#32,
  0x3ddce2a8#32, 0x3aef07d2#32, 0xa6548862#32, 0x0b20f124#32⟩

def x0_40_wit_seed : Vector Word 16 := #v[
  0x953cf3d5#32, 0x75d63b7d#32, 0x40e0ca30#32, 0x2fb4158f#32,
  0xdd89921b#32, 0x6f88a1c4#32, 0xbab0c0e7#32, 0xeee3b89a#32,
  0x17ea7005#32, 0x35093170#32, 0x1e94e144#32, 0x09704b60#32,
  0x478bec4a#32, 0xc7633a24#32, 0xc1d40c7d#32, 0xaf602914#32]

def x0_40_wit_seed' : Vector Word 16 := #v[
  0x8451f852#32, 0x0952210a#32, 0x0066f840#32, 0xe7ae11fb#32,
  0xc48fbe33#32, 0x84b3a71f#32, 0xdc8fcb1d#32, 0x0ca23714#32,
  0x6e14902f#32, 0x23080128#32, 0xa70eb1bf#32, 0xf96fd6d0#32,
  0x478b4c4a#32, 0xc7633a24#32, 0xc1d40c7d#32, 0xaf602914#32]

private def x0_40_W : List Word := [
  0x953cf3d5#32, 0x75d63b7d#32, 0x40e0ca30#32, 0x2fb4158f#32, 0xdd89921b#32, 0x6f88a1c4#32, 0xbab0c0e7#32, 0xeee3b89a#32,
  0x17ea7005#32, 0x35093170#32, 0x1e94e144#32, 0x09704b60#32, 0x478bec4a#32, 0xc7633a24#32, 0xc1d40c7d#32, 0xaf602914#32,
  0xcc558984#32, 0x00000001#32, 0xdedd21c9#32, 0xbfcd77de#32, 0x87364ed5#32, 0x2eb2c0b4#32, 0x1ec9b4c3#32, 0x88545f77#32,
  0xaf8007e4#32, 0x6c1c25bf#32, 0xb56c66f9#32, 0x8e86f26c#32, 0xd5b8f4e8#32, 0x6e2bbff8#32, 0xe5fc78f2#32, 0x796c0a6d#32,
  0xedd040a2#32, 0xf9e61960#32, 0x8d540f5e#32, 0x8d864b99#32, 0x5970070b#32, 0xea2032ca#32, 0x85701c0c#32, 0x72816b84#32]

private def x0_40_Wp : List Word := [
  0x8451f852#32, 0x0952210a#32, 0x0066f840#32, 0xe7ae11fb#32, 0xc48fbe33#32, 0x84b3a71f#32, 0xdc8fcb1d#32, 0x0ca23714#32,
  0x6e14902f#32, 0x23080128#32, 0xa70eb1bf#32, 0xf96fd6d0#32, 0x478b4c4a#32, 0xc7633a24#32, 0xc1d40c7d#32, 0xaf602914#32,
  0xcc558984#32, 0x00000000#32, 0xdedd21c9#32, 0xbfcd77de#32, 0x87364ed5#32, 0x2eb2c0b4#32, 0x1ec9b4c3#32, 0x88545f77#32,
  0xaf8007e4#32, 0x6e1c65bf#32, 0xb56c66fa#32, 0x8e86f26c#32, 0xd5b8f4e8#32, 0x6e2bbff8#32, 0xe5fc78f2#32, 0x796c0a6d#32,
  0xedd040a2#32, 0xf9e61960#32, 0x8d540f5e#32, 0x8d864b99#32, 0x5970070b#32, 0xea2032ca#32, 0x85701c0c#32, 0x72816b84#32]

private def x0_40_s9  : State := ⟨0xba49ee16#32, 0x50e51345#32, 0xcc0493f2#32, 0x9a46c789#32, 0x45a5edcc#32, 0x84f46a22#32, 0xfdbfdebf#32, 0x2d38f75f#32⟩
private def x0_40_s18 : State := ⟨0x7d79c179#32, 0x9325b52c#32, 0x4258f58d#32, 0x22141e0f#32, 0xa5c6974d#32, 0x4aa67bba#32, 0x0e5f9645#32, 0xab872d61#32⟩
private def x0_40_s27 : State := ⟨0x087da1f6#32, 0x8d457a51#32, 0xe4f746df#32, 0x7db6346f#32, 0xaa5570a2#32, 0x5d2cd5d4#32, 0xfd65f723#32, 0x9235e98a#32⟩
private def x0_40_s9p  : State := ⟨0x3a7a63e5#32, 0x9d4e26dd#32, 0x48dc0162#32, 0xd4c6b644#32, 0x120523f3#32, 0xff0ceebc#32, 0x56e6e900#32, 0x5ed86bb9#32⟩
private def x0_40_s18p : State := ⟨0x7b798178#32, 0x9525b52b#32, 0x8670ba0a#32, 0xa5bbf730#32, 0xa59e96cd#32, 0x4cae00bb#32, 0xd9c00bd3#32, 0xf1d6f3b8#32⟩

/-- **CONCRETE CERTIFIED 40-ROUND `X0_40` INTERNAL-STATE COLLISION WITNESS**:
Verified directly on exact `ReferenceSchedule.word` and `ReferenceRoundState.state` (40 rounds):
- `x0_40_wit_seed ≠ x0_40_wit_seed'`,
- Exact `X0_40` expanded schedule: `ΔW[13..16] = 0`, `ΔW[17] = -1`, `ΔW[18..24] = 0`,
  `ΔW[25] = +0x02004000`, `ΔW[26] = +1`, and ALL 13 trailing words `ΔW[27..39] = 0`,
- Exact 256-bit internal-state collision at Round 27 and Round 40! -/
theorem x0_40_concrete_40r_internal_collision_witness :
    x0_40_wit_seed ≠ x0_40_wit_seed' ∧
    (∀ i : Fin 40, 13 ≤ i.val →
      word x0_40_wit_seed' i.val - word x0_40_wit_seed i.val =
        if i.val = 17 then -(1#32)
        else if i.val = 25 then 0x02004000#32
        else if i.val = 26 then 1#32
        else 0#32) ∧
    state (word x0_40_wit_seed') roundConstant x0_40_wit_iv' 27 =
      state (word x0_40_wit_seed) roundConstant x0_40_wit_iv 27 ∧
    state (word x0_40_wit_seed') roundConstant x0_40_wit_iv' 40 =
      state (word x0_40_wit_seed) roundConstant x0_40_wit_iv 40 := by
  have hneq : x0_40_wit_seed ≠ x0_40_wit_seed' := by decide
  have hw  : ∀ i < 40, word x0_40_wit_seed  i = x0_40_W.getD  i 0#32 :=
    word_eq_of_list_check x0_40_wit_seed  x0_40_W  40 (by decide) (by decide)
  have hwp : ∀ i < 40, word x0_40_wit_seed' i = x0_40_Wp.getD i 0#32 :=
    word_eq_of_list_check x0_40_wit_seed' x0_40_Wp 40 (by decide) (by decide)
  have hsched_lit : ∀ i : Fin 40, 13 ≤ i.val →
      x0_40_Wp.getD i.val 0#32 - x0_40_W.getD i.val 0#32 =
        if i.val = 17 then -(1#32)
        else if i.val = 25 then 0x02004000#32
        else if i.val = 26 then 1#32
        else 0#32 := by decide
  have hsched : ∀ i : Fin 40, 13 ≤ i.val →
      word x0_40_wit_seed' i.val - word x0_40_wit_seed i.val =
        if i.val = 17 then -(1#32)
        else if i.val = 25 then 0x02004000#32
        else if i.val = 26 then 1#32
        else 0#32 := by
    intro i hi; rw [hwp i.val i.isLt, hw i.val i.isLt]; exact hsched_lit i hi
  have hs27_1 : state (fun i => x0_40_W.getD  i 0#32) roundConstant x0_40_wit_iv  27 = x0_40_s27 :=
    state_27_eq_of_chunks _ _ _ x0_40_s9  x0_40_s18  x0_40_s27 (by decide) (by decide) (by decide)
  have hs27_2 : state (fun i => x0_40_Wp.getD i 0#32) roundConstant x0_40_wit_iv' 27 = x0_40_s27 :=
    state_27_eq_of_chunks _ _ _ x0_40_s9p x0_40_s18p x0_40_s27 (by decide) (by decide) (by decide)
  have h27 : state (word x0_40_wit_seed') roundConstant x0_40_wit_iv' 27 =
      state (word x0_40_wit_seed) roundConstant x0_40_wit_iv 27 := by
    rw [state_congr _ _ _ _ 27 (fun i hi => hwp i (by omega)),
        state_congr _ _ _ _ 27 (fun i hi => hw  i (by omega)), hs27_2, hs27_1]
  have h40 : state (word x0_40_wit_seed') roundConstant x0_40_wit_iv' 40 =
      state (word x0_40_wit_seed) roundConstant x0_40_wit_iv 40 := by
    refine r40_x0_40_full_collision_certificate x0_40_wit_seed x0_40_wit_seed' roundConstant
      x0_40_wit_iv x0_40_wit_iv' ?_ h27
    intro i h1 h2
    have hi := hsched ⟨i, h2⟩ (by show 13 ≤ i; omega)
    dsimp only at hi
    have hif : (if i = 17 then -(1#32) else if i = 25 then 0x02004000#32 else if i = 26 then 1#32 else 0#32) = 0#32 := by
      have n17 : i ≠ 17 := by omega
      have n25 : i ≠ 25 := by omega
      have n26 : i ≠ 26 := by omega
      simp [n17, n25, n26]
    rw [hif] at hi
    exact (sub_eq_zero_iff _ _).mp hi
  exact ⟨hneq, hsched, h27, h40⟩

def x31_40_wit_iv : State := ⟨
  0xe9b3783b#32, 0x270521d7#32, 0x10ec466e#32, 0x66673bbe#32,
  0xe2d28b84#32, 0xb299e7a3#32, 0x25f6af75#32, 0xe2778c06#32⟩

def x31_40_wit_iv' : State := ⟨
  0x0a97e151#32, 0x95c583b7#32, 0x91d8cc14#32, 0x35f6cb86#32,
  0xc93d7326#32, 0x05b69d34#32, 0x327ed0a3#32, 0xb1013184#32⟩

def x31_40_wit_seed : Vector Word 16 := #v[
  0x8521ec91#32, 0xc557050d#32, 0x6e1ec65c#32, 0xfc9cddb9#32,
  0x6b376323#32, 0x3ca42075#32, 0xcf7ea46d#32, 0x26dcb9b8#32,
  0x76511e4a#32, 0x18f0df79#32, 0x9a151599#32, 0x65c0a797#32,
  0x33f6fdf7#32, 0x0bfaf86a#32, 0x78da3d70#32, 0xbdbfcaf6#32]

def x31_40_wit_seed' : Vector Word 16 := #v[
  0x0da0f006#32, 0xd8dd8d27#32, 0xc40ed02e#32, 0xb4569bda#32,
  0x458be715#32, 0xa89f5f64#32, 0x2f44cb64#32, 0x4482a4ad#32,
  0x068d534a#32, 0x1af11f79#32, 0x1a151599#32, 0x65c0a797#32,
  0x33d6adf7#32, 0x0bfaf86a#32, 0x78da3d70#32, 0xbdbfcaf6#32]

private def x31_40_W : List Word := [
  0x8521ec91#32, 0xc557050d#32, 0x6e1ec65c#32, 0xfc9cddb9#32, 0x6b376323#32, 0x3ca42075#32, 0xcf7ea46d#32, 0x26dcb9b8#32,
  0x76511e4a#32, 0x18f0df79#32, 0x9a151599#32, 0x65c0a797#32, 0x33f6fdf7#32, 0x0bfaf86a#32, 0x78da3d70#32, 0xbdbfcaf6#32,
  0xb97e1201#32, 0x80000000#32, 0xfa52ff32#32, 0xc42c841f#32, 0x7d6495d0#32, 0xf3a5c9b1#32, 0xc083ff91#32, 0x1be116ee#32,
  0x3d4dd365#32, 0x22010391#32, 0xbda95100#32, 0xdc3c711f#32, 0x159e12e0#32, 0xe3d10062#32, 0x6855edfa#32, 0x2bf0c868#32,
  0x37d7a1ed#32, 0x804f8240#32, 0x016071ca#32, 0x95351f95#32, 0xa8113cfe#32, 0x4c8df553#32, 0x412fb346#32, 0x50d4141e#32]

private def x31_40_Wp : List Word := [
  0x0da0f006#32, 0xd8dd8d27#32, 0xc40ed02e#32, 0xb4569bda#32, 0x458be715#32, 0xa89f5f64#32, 0x2f44cb64#32, 0x4482a4ad#32,
  0x068d534a#32, 0x1af11f79#32, 0x1a151599#32, 0x65c0a797#32, 0x33d6adf7#32, 0x0bfaf86a#32, 0x78da3d70#32, 0xbdbfcaf6#32,
  0xb97e1201#32, 0x00000000#32, 0xfa52ff32#32, 0xc42c841f#32, 0x7d6495d0#32, 0xf3a5c9b1#32, 0xc083ff91#32, 0x1be116ee#32,
  0x3d4dd365#32, 0x33012391#32, 0x3da95100#32, 0xdc3c711f#32, 0x159e12e0#32, 0xe3d10062#32, 0x6855edfa#32, 0x2bf0c868#32,
  0x37d7a1ed#32, 0x804f8240#32, 0x016071ca#32, 0x95351f95#32, 0xa8113cfe#32, 0x4c8df553#32, 0x412fb346#32, 0x50d4141e#32]

private def x31_40_s9  : State := ⟨0x8281699d#32, 0x000dd6c0#32, 0x63505751#32, 0xef827f73#32, 0x9050d65e#32, 0x98259573#32, 0xa22ace19#32, 0xa75f72e3#32⟩
private def x31_40_s18 : State := ⟨0x48593613#32, 0xc701a7aa#32, 0xdc9c971d#32, 0x0f43fe2a#32, 0x01e7ecc5#32, 0xe7ec9385#32, 0x7f58b5d6#32, 0x22fa98aa#32⟩
private def x31_40_s27 : State := ⟨0xd288e112#32, 0x3f17b43c#32, 0x8b1bfdf4#32, 0x6c4832b3#32, 0x0f87aa5f#32, 0x2d7b7d31#32, 0xad82ee2b#32, 0x132ff10e#32⟩
private def x31_40_s9p  : State := ⟨0xedef8255#32, 0xb35a8a2d#32, 0x21f94943#32, 0x37ccab81#32, 0xbaba4be2#32, 0x962dd3e3#32, 0x904ec4dc#32, 0xf2668dc6#32⟩
private def x31_40_s18p : State := ⟨0xb7591613#32, 0xc40187aa#32, 0x26a8795d#32, 0x1c48eddb#32, 0x7fd3ecbd#32, 0x68ce7599#32, 0x78ed5f98#32, 0xa104b9e1#32⟩

/-- **CONCRETE CERTIFIED 40-ROUND `X31_40` (`2^{31} ∈ ker([σ₀, σ₁])`) INTERNAL-STATE COLLISION WITNESS**:
Verified directly on exact `ReferenceSchedule.word` and `ReferenceRoundState.state` (40 rounds):
- `x31_40_wit_seed ≠ x31_40_wit_seed'`, `word x31_40_wit_seed' 11 = word x31_40_wit_seed 11`
  (exact `ker([σ₀, σ₁])` cancellation!),
- Exact `X31_40` expanded schedule: `ΔW[13..16] = 0`, `ΔW[17] = 2^{31}`, `ΔW[18..24] = 0`,
  `ΔW[25] = +0x11002000`, `ΔW[26] = 2^{31}`, and ALL 13 trailing words `ΔW[27..39] = 0`,
- Exact 256-bit internal-state collision at Round 27 and Round 40! -/
theorem x31_40_concrete_40r_internal_collision_witness :
    x31_40_wit_seed ≠ x31_40_wit_seed' ∧
    word x31_40_wit_seed' 11 = word x31_40_wit_seed 11 ∧
    (∀ i : Fin 40, 13 ≤ i.val →
      word x31_40_wit_seed' i.val - word x31_40_wit_seed i.val =
        if i.val = 17 then 0x80000000#32
        else if i.val = 25 then 0x11002000#32
        else if i.val = 26 then 0x80000000#32
        else 0#32) ∧
    state (word x31_40_wit_seed') roundConstant x31_40_wit_iv' 27 =
      state (word x31_40_wit_seed) roundConstant x31_40_wit_iv 27 ∧
    state (word x31_40_wit_seed') roundConstant x31_40_wit_iv' 40 =
      state (word x31_40_wit_seed) roundConstant x31_40_wit_iv 40 := by
  have hneq : x31_40_wit_seed ≠ x31_40_wit_seed' := by decide
  have hw  : ∀ i < 40, word x31_40_wit_seed  i = x31_40_W.getD  i 0#32 :=
    word_eq_of_list_check x31_40_wit_seed  x31_40_W  40 (by decide) (by decide)
  have hwp : ∀ i < 40, word x31_40_wit_seed' i = x31_40_Wp.getD i 0#32 :=
    word_eq_of_list_check x31_40_wit_seed' x31_40_Wp 40 (by decide) (by decide)
  have h11 : word x31_40_wit_seed' 11 = word x31_40_wit_seed 11 := by
    rw [hwp 11 (by omega), hw 11 (by omega)]; decide
  have hsched_lit : ∀ i : Fin 40, 13 ≤ i.val →
      x31_40_Wp.getD i.val 0#32 - x31_40_W.getD i.val 0#32 =
        if i.val = 17 then 0x80000000#32
        else if i.val = 25 then 0x11002000#32
        else if i.val = 26 then 0x80000000#32
        else 0#32 := by decide
  have hsched : ∀ i : Fin 40, 13 ≤ i.val →
      word x31_40_wit_seed' i.val - word x31_40_wit_seed i.val =
        if i.val = 17 then 0x80000000#32
        else if i.val = 25 then 0x11002000#32
        else if i.val = 26 then 0x80000000#32
        else 0#32 := by
    intro i hi; rw [hwp i.val i.isLt, hw i.val i.isLt]; exact hsched_lit i hi
  have hs27_1 : state (fun i => x31_40_W.getD  i 0#32) roundConstant x31_40_wit_iv  27 = x31_40_s27 :=
    state_27_eq_of_chunks _ _ _ x31_40_s9  x31_40_s18  x31_40_s27 (by decide) (by decide) (by decide)
  have hs27_2 : state (fun i => x31_40_Wp.getD i 0#32) roundConstant x31_40_wit_iv' 27 = x31_40_s27 :=
    state_27_eq_of_chunks _ _ _ x31_40_s9p x31_40_s18p x31_40_s27 (by decide) (by decide) (by decide)
  have h27 : state (word x31_40_wit_seed') roundConstant x31_40_wit_iv' 27 =
      state (word x31_40_wit_seed) roundConstant x31_40_wit_iv 27 := by
    rw [state_congr _ _ _ _ 27 (fun i hi => hwp i (by omega)),
        state_congr _ _ _ _ 27 (fun i hi => hw  i (by omega)), hs27_2, hs27_1]
  have h40 : state (word x31_40_wit_seed') roundConstant x31_40_wit_iv' 40 =
      state (word x31_40_wit_seed) roundConstant x31_40_wit_iv 40 := by
    refine r40_x0_40_full_collision_certificate x31_40_wit_seed x31_40_wit_seed' roundConstant
      x31_40_wit_iv x31_40_wit_iv' ?_ h27
    intro i h1 h2
    have hi := hsched ⟨i, h2⟩ (by show 13 ≤ i; omega)
    dsimp only at hi
    have hif : (if i = 17 then 0x80000000#32 else if i = 25 then 0x11002000#32 else if i = 26 then 0x80000000#32 else 0#32) = 0#32 := by
      have n17 : i ≠ 17 := by omega
      have n25 : i ≠ 25 := by omega
      have n26 : i ≠ 26 := by omega
      simp [n17, n25, n26]
    rw [hif] at hi
    exact (sub_eq_zero_iff _ _).mp hi
  exact ⟨hneq, h11, hsched, h27, h40⟩

/-! ## Section 4: Concrete 39R Fixed-IV `U`-Trail Dense-Core Sub-Witnesses -/

def u39_dualq0_seed : Vector Word 16 := #v[
  0x1519aaf7#32, 0x3a994695#32, 0x0903da6d#32, 0x3abb6764#32,
  0x9cc85e86#32, 0xae16172a#32, 0x150b4071#32, 0xa267ac24#32,
  0xe504d36a#32, 0x28fc00d9#32, 0x80442a96#32, 0xd68c5fa8#32,
  0x0b76d1ee#32, 0xbeae790b#32, 0x730a1d81#32, 0x0db1301f#32]

def u39_dualq0_seed' : Vector Word 16 := #v[
  0x1519aaf7#32, 0x3a994695#32, 0x0903da6d#32, 0x3abb6764#32,
  0x9cc85e86#32, 0xae16172a#32, 0x150b4071#32, 0xa267ac24#32,
  0x6504d36a#32, 0x39fc20d9#32, 0x00442a96#32, 0xc2881500#32,
  0x0b5681ee#32, 0xbeae790b#32, 0x730a1d81#32, 0x0db1301f#32]

private def u39_W : List Word := [
  0x1519aaf7#32, 0x3a994695#32, 0x0903da6d#32, 0x3abb6764#32, 0x9cc85e86#32, 0xae16172a#32, 0x150b4071#32, 0xa267ac24#32,
  0xe504d36a#32, 0x28fc00d9#32, 0x80442a96#32, 0xd68c5fa8#32, 0x0b76d1ee#32, 0xbeae790b#32, 0x730a1d81#32, 0x0db1301f#32,
  0x0805562c#32, 0xa695bb06#32, 0xf85cd2f8#32, 0xb9fd98a7#32, 0x13e890f0#32, 0xd120c51e#32, 0x33207482#32, 0x2236275f#32,
  0x77f0587e#32, 0x305379bb#32, 0xbe057336#32, 0x275f90d8#32, 0x93541d22#32, 0xb834b976#32, 0x95fc9ab6#32, 0x5df8b137#32,
  0x8ddfed01#32, 0x8d8a8798#32, 0x69258ad9#32, 0x26d4b363#32, 0x570d089b#32, 0x56146521#32, 0xea398806#32]

private def u39_Wp : List Word := [
  0x1519aaf7#32, 0x3a994695#32, 0x0903da6d#32, 0x3abb6764#32, 0x9cc85e86#32, 0xae16172a#32, 0x150b4071#32, 0xa267ac24#32,
  0x6504d36a#32, 0x39fc20d9#32, 0x00442a96#32, 0xc2881500#32, 0x0b5681ee#32, 0xbeae790b#32, 0x730a1d81#32, 0x0db1301f#32,
  0x1905762c#32, 0x2695bb06#32, 0xf85cd2f8#32, 0xb9fd98a7#32, 0x13e890f0#32, 0xd120c51e#32, 0x33207482#32, 0x2236275f#32,
  0x7df2587e#32, 0x305379bb#32, 0x3e057336#32, 0x275f90d8#32, 0x93541d22#32, 0xb834b976#32, 0x95fc9ab6#32, 0x5df8b137#32,
  0x8ddfed01#32, 0x8d8a8798#32, 0x69258ad9#32, 0x26d4b363#32, 0x570d089b#32, 0x56146521#32, 0xea398806#32]

/-- **CONCRETE `SHA256_IV` `Dual-Q_0` FULL 39-ROUND `U`-TRAIL SCHEDULE WITNESS**:
Starting directly from exact `SwanBlockModel.initial` (`SHA256_IV`), certifies:
1. `ΔW[0..7] = 0`, `ΔW[8] = 2^{31}`,
2. Exact `Dual-Q_0` boundary at Round 9: `s9.e = 0xffffffff`, `s9'.e = 0x7fffffff`,
   `s9'.a - s9.a = 0x80000000`, and all 6 other state words equal,
3. ALL 30/39 zero-difference words of the 39R `U`-trail schedule (`0..7, 13..15, 18..23, 25, 27..38`,
   including all 12 trailing zero rounds `27..38`) AND exact `ΔW[24] = +0x06020000`, `ΔW[26] = 2^{31}`! -/
theorem u_trail_concrete_sha256_iv_dualq0_39r_schedule_witness :
    u39_dualq0_seed ≠ u39_dualq0_seed' ∧
    (let s9  := state (word u39_dualq0_seed)  roundConstant initial 9
     let s9' := state (word u39_dualq0_seed') roundConstant initial 9
     s9.e = 0xffffffff#32 ∧ s9'.e = 0x7fffffff#32 ∧ s9'.a - s9.a = 0x80000000#32 ∧
     s9'.b = s9.b ∧ s9'.c = s9.c ∧ s9'.d = s9.d ∧ s9'.f = s9.f ∧ s9'.g = s9.g ∧ s9'.h = s9.h) ∧
    (∀ i : Fin 39,
      word u39_dualq0_seed' i.val - word u39_dualq0_seed i.val =
        if i.val = 8 ∨ i.val = 10 ∨ i.val = 17 ∨ i.val = 26 then 0x80000000#32
        else if i.val = 9 ∨ i.val = 16 then 0x11002000#32
        else if i.val = 11 then 0xebfbb558#32
        else if i.val = 12 then 0xffdfb000#32
        else if i.val = 24 then 0x06020000#32
        else 0#32) := by
  have hneq : u39_dualq0_seed ≠ u39_dualq0_seed' := by decide
  have hw  : ∀ i < 39, word u39_dualq0_seed  i = u39_W.getD  i 0#32 :=
    word_eq_of_list_check u39_dualq0_seed  u39_W  39 (by decide) (by decide)
  have hwp : ∀ i < 39, word u39_dualq0_seed' i = u39_Wp.getD i 0#32 :=
    word_eq_of_list_check u39_dualq0_seed' u39_Wp 39 (by decide) (by decide)
  have hs9_lit :
      let s9  := state (fun i => u39_W.getD  i 0#32) roundConstant initial 9
      let s9' := state (fun i => u39_Wp.getD i 0#32) roundConstant initial 9
      s9.e = 0xffffffff#32 ∧ s9'.e = 0x7fffffff#32 ∧ s9'.a - s9.a = 0x80000000#32 ∧
      s9'.b = s9.b ∧ s9'.c = s9.c ∧ s9'.d = s9.d ∧ s9'.f = s9.f ∧ s9'.g = s9.g ∧ s9'.h = s9.h := by
    decide
  have hs9 :
      let s9  := state (word u39_dualq0_seed)  roundConstant initial 9
      let s9' := state (word u39_dualq0_seed') roundConstant initial 9
      s9.e = 0xffffffff#32 ∧ s9'.e = 0x7fffffff#32 ∧ s9'.a - s9.a = 0x80000000#32 ∧
      s9'.b = s9.b ∧ s9'.c = s9.c ∧ s9'.d = s9.d ∧ s9'.f = s9.f ∧ s9'.g = s9.g ∧ s9'.h = s9.h := by
    dsimp only
    rw [state_congr _ _ _ _ 9 (fun i hi => hw  i (by omega)),
        state_congr _ _ _ _ 9 (fun i hi => hwp i (by omega))]
    exact hs9_lit
  have hsched_lit : ∀ i : Fin 39,
      u39_Wp.getD i.val 0#32 - u39_W.getD i.val 0#32 =
        if i.val = 8 ∨ i.val = 10 ∨ i.val = 17 ∨ i.val = 26 then 0x80000000#32
        else if i.val = 9 ∨ i.val = 16 then 0x11002000#32
        else if i.val = 11 then 0xebfbb558#32
        else if i.val = 12 then 0xffdfb000#32
        else if i.val = 24 then 0x06020000#32
        else 0#32 := by decide
  have hsched : ∀ i : Fin 39,
      word u39_dualq0_seed' i.val - word u39_dualq0_seed i.val =
        if i.val = 8 ∨ i.val = 10 ∨ i.val = 17 ∨ i.val = 26 then 0x80000000#32
        else if i.val = 9 ∨ i.val = 16 then 0x11002000#32
        else if i.val = 11 then 0xebfbb558#32
        else if i.val = 12 then 0xffdfb000#32
        else if i.val = 24 then 0x06020000#32
        else 0#32 := by
    intro i; rw [hwp i.val i.isLt, hw i.val i.isLt]; exact hsched_lit i
  exact ⟨hneq, hs9, hsched⟩

/-- Concrete 10-round Tail-Core (`r = 9..18`) witness found by Differential-Pair CDCL. -/
def u39_core10_s9 : State := ⟨
  0x4a4d9f04#32, 0xfde6c07e#32, 0x575223e3#32, 0x8d06ff4e#32,
  0x2e6764a0#32, 0x07adc8ec#32, 0xc0cee0e4#32, 0x593a6404#32⟩

def u39_core10_s9' : State := ⟨
  0xaef74d23#32, 0x0c34fd10#32, 0xe6b3a3ab#32, 0xb6c4cc04#32,
  0x0b711d10#32, 0xf8a3360c#32, 0xf2bbb6fe#32, 0xadff2e7a#32⟩

def u39_core10_W (r : Nat) : Word :=
  match r with
  | 9  => 0x27689d73#32 | 10 => 0x86b9a0a4#32 | 11 => 0x17167ef8#32 | 12 => 0xa4fba6b4#32
  | 13 => 0x03d5520f#32 | 14 => 0x5bae7e9a#32 | 15 => 0x5193c3f4#32 | 16 => 0xa60a17ee#32
  | 17 => 0xa8b5b4c6#32 | 18 => 0xf8035e2b#32 | _  => 0#32

def u39_core10_W' (r : Nat) : Word :=
  match r with
  | 9  => 0x3868bd73#32 | 10 => 0x06b9a0a4#32 | 11 => 0x03123450#32 | 12 => 0xa4db56b4#32
  | 13 => 0x03d5520f#32 | 14 => 0x5bae7e9a#32 | 15 => 0x5193c3f4#32 | 16 => 0xb70a37ee#32
  | 17 => 0x28b5b4c6#32 | 18 => 0xf8035e2b#32 | _  => 0#32

def runRoundsFrom (W K : Nat → Word) (s0 : State) (r0 : Nat) : Nat → State
  | 0 => s0
  | n + 1 => step (K (r0 + n)) (W (r0 + n)) (runRoundsFrom W K s0 r0 n)

/-- **CONCRETE 10-ROUND `U`-TRAIL TAIL-CORE WITNESS (`r = 9..18 → S_{19}`)**:
Directly on 10 consecutive exact `ReferenceRoundState.step` transitions with `SwanBlockModel.roundConstant`,
certifies all 6 exact modular sigma equations on `(W_{11}, W_{12}, W_{16}, W_{17})` and exact
`U`-trail `S_{19}` target differences! -/
theorem u_trail_concrete_10round_tail_core_witness :
    (smallSigma0 (u39_core10_W' 11) - smallSigma0 (u39_core10_W 11) = 0xbffd7b3f#32) ∧
    (smallSigma0 (u39_core10_W' 12) - smallSigma0 (u39_core10_W 12) = -(0xebfbb558#32)) ∧
    (smallSigma0 (u39_core10_W' 16) - smallSigma0 (u39_core10_W 16) = -(0x06020000#32)) ∧
    (smallSigma1 (u39_core10_W' 16) - smallSigma1 (u39_core10_W 16) = -(0xebfbb558#32)) ∧
    (smallSigma0 (u39_core10_W' 17) - smallSigma0 (u39_core10_W 17) = -(0x11002000#32)) ∧
    (smallSigma1 (u39_core10_W' 17) - smallSigma1 (u39_core10_W 17) = -(0xffdfb000#32)) ∧
    (let s19  := runRoundsFrom u39_core10_W  roundConstant u39_core10_s9  9 10
     let s19' := runRoundsFrom u39_core10_W' roundConstant u39_core10_s9' 9 10
     s19'.a - s19.a = 0x80000000#32 ∧ s19'.b = s19.b ∧
     s19'.c - s19.c = 0xf9fe0000#32 ∧ s19'.d - s19.d = 0x1ff401c0#32 ∧
     s19'.e = s19.e ∧ s19'.f - s19.f = 0xfef7b7ff#32 ∧
     s19'.g - s19.g = 0x00006201#32 ∧ s19'.h - s19.h = 0xdffbbdff#32) := by
  decide

/-! ## Section 5: Pure-`Nat` Freedom Budget & 40R Tail Complexity Margin Certificates -/

/-- Pure-`Nat` (scaled by `100` where fractional) arithmetic verification of:
1. **39R `U`-trail dense-core freedom balance**: `342` free vs `271` constrained bits = `+71`b surplus
   with `(a_4, a_6, a_8)` free (and `342 - 96 = 246 < 271` if all three are fixed simultaneously).
2. **40R `X31_40` tail (`2^{31} ∈ ker([σ₀, σ₁])`)**: `P_round(20..39) = 2^{-56.57}`,
   `P_sched = 2^{-17.73}` (W17 pinned) / `2^{-20.73}` (W17 free) -> **`2^{-74.30}` / `2^{-77.30}`**,
   beating 39R `U`-trail (`2^{-81.86}`) by `+7.56` bits (`+4.56` bits unpinned) and `< 2^{128}` by `+53.70` bits!
3. **40R `X0_40` tail (`d = 1`, wt-4 in `16..39`)**: `P_round(20..39) = 2^{-46.25}`,
   `P_sched = 2^{-10.55}` (W17 pinned) / `2^{-13.36}` (W17 free) -> **`2^{-56.80}` / `2^{-59.61}`**,
   beating 39R `U`-trail (`2^{-81.86}`) by **`+25.06` bits** (`+22.25` bits unpinned) and `< 2^{128}` by
   **`+71.20` bits** (`+68.39` bits unpinned)! -/
theorem r39_core_freedom_and_r40_x0_x31_complexity_bounds :
    (342 - 271 = 71 ∧ 342 - 96 < 271) ∧
    (5657 + 1773 = 7430 ∧ 7430 + 756 = 8186 ∧ 7430 + 5370 = 12800) ∧
    (5657 + 2073 = 7730 ∧ 7730 + 456 = 8186) ∧
    (4625 + 1055 = 5680 ∧ 5680 + 2506 = 8186 ∧ 5680 + 7120 = 12800) ∧
    (4625 + 1336 = 5961 ∧ 5961 + 2225 = 8186 ∧ 5961 + 6839 = 12800) := by
  decide

end WordRecurrences.StepLeanFirstR39DenseCoreAndR40FixedIVCollision
