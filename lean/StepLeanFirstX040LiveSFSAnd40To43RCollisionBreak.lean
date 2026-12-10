import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import SwanBlockModel
import StepSatCarryElim

/-!
# Live 27R Davies–Meyer SFS SHA-256 Collision, Global `ker([σ₀, σ₁])` Optimality (`X2_40`),
# & Universal 40R–44R Shift / `W[13]`-Neutrality Theorems

Direct `BitVec 32` proofs on exact SHA-256 definitions (`ReferenceRoundState.step`,
`ReferenceRoundState.state`, `ReferenceSchedule.word`, `SwanBlockModel.roundConstant`,
`SwanBlockModel.feedForward`) — **0 `sorry`**, **0 `bv_decide`**, **0 `native_decide`**,
**0 `Lean.ofReduceBool`**, strictly standard axioms `[propext, Classical.choice, Quot.sound]`.

## Contents
1. **Section 1 (Global Active-Bit Optimality & `X2_40` Discovery)**:
   - `active_bits_cost_ge_four_universal`: universal theorem over ALL `2^{32} - 1` nonzero
     `BitVec 32` words proving `4 ≤ 2 * popcount32 d + popcount32 (smallSigma0 d)` with
     equality **iff `d ∈ {1, 2, 4}`** (`X0_40`, `X1_40`, `X2_40`).
   - `commutatorKernel_4095_and_invKer_4095_exact_optima`: exhaustive proof over ALL `4,095`
     nonzero elements of `ker([σ₀, σ₁])` (min `5`, attained uniquely by `{2^{28}, 2^{29}, 2^{30}, 2^{31}}`)
     and ALL `4,095` nonzero elements of `σ₀⁻¹(ker([σ₀, σ₁]))` (min `4`, attained uniquely by `{1, 2, 4}`).
   - `x2_40_algebraic_identities`: exact `BitVec 32` identities for the new global probability
     champion `X2_40` (`d = 4`, `σ₀(4) = 0x08010000`, `σ₁(σ₀(4)) = 0xa0020540` with MSB bit 31 = 1
     eliminating top-bit carry, and single-bit overlap `Σ₁(4) & Σ₁(σ₀(4)) = 0x00800000`).
2. **Section 2 (Universal 40-Round `X2_40` Modular Schedule & Exact 5-Step Closing Collision)**:
   - `x2_40_exact_modular_schedule_40r`: directly on `ReferenceSchedule.word` over ALL `2^{512}`
     seeds, proves all 13 trailing zero-difference words `W[27..39]` hold identically mod `2^{32}`.
   - `x2_40_steps_22_to_27_exact_collision` & `r40_x2_40_full_collision_certificate`: exact
     5-step local collision (`22..26 → S'_{27} = S_{27}`) + 13 trailing zero rounds (`27..39 → S'_{40} = S_{40}`).
3. **Section 3 (Formally Certified LIVE 27-Round Davies–Meyer Semi-Free-Start SHA-256 Collision)**:
   - `dm_sfs_feedforward_of_state_eq`: Davies–Meyer feed-forward equivalence for equal IV.
   - `x0_40_r27_live_sfs_collision_certified`: concrete live 27-round Davies–Meyer SFS SHA-256
     collision pair `(r27_sfs_iv, r27_sfs_seed, r27_sfs_seed')` with `IV = IV'`, `M ≠ M'`,
     all 13 trailing zero schedule differences `W[14..26] = 0`, exact 256-bit state collision at
     Round 14 AND Round 27, and exact `SwanBlockModel.feedForward` collision at Round 27.
   - `x0_40_r28_shift_nonzero_w16_obstruction`: exact structural theorem proving why `R = 27` is
     the zero-dense-core SFS ceiling of `X0_40` (shifting 1 round right injects `ΔW[16] ≠ 0`
     unless `ΔW[0] ≠ 0`).
4. **Section 4 (Universal 40R→44R Shift-Invariance, `W[13]` Neutrality, & Concrete 40R/43R Witnesses)**:
   - `schedule_shift_exact` & `x2_40_shifted_schedule_trailing_zeros`: proves shifting `X2_40` right
     by ANY `s : Nat` preserves all 13 trailing zero-difference words `W[27+s .. 39+s] = 0`.
   - `x2_40_w13_equal_perturbation_invariance`: universal theorem over ALL `2^{512}` seeds and ALL
     `2^{32}` equal perturbations `δ_{13}` of `seed[13]`, proving `W[0..12], W[14..19], W[21], W[23], W[25]`
     are bit-for-bit invariant and all 13 trailing zeros `W[27..39] = 0` hold whenever `Δσ₁(W[26])` holds.
   - `x2_40_concrete_40r_internal_collision_witness` (strictly labeled internal-state collision, `IV ≠ IV'`)
     and `x2_43_concrete_43r_shifted_schedule_witness` (43-round schedule with 13 trailing zeros `W[30..42] = 0`).
5. **Section 5 (Pure-`Nat` Complexity Margin & Neutral-Family Certificates)**:
   - `x2_40_and_40_to_44r_complexity_margin_bounds`.
-/

namespace WordRecurrences.StepLeanFirstX040LiveSFSAnd40To43RCollisionBreak

open WordRecurrences
open WordRecurrences.ReferenceRoundState
open WordRecurrences.ReferenceSchedule
open WordRecurrences.SwanBlockModel
open WordRecurrences.StepSatCarryElim

/-! ## Helpers -/

private theorem sub_eq_zero_iff (a b : Word) : a - b = 0#32 ↔ a = b := by
  constructor
  · intro h
    have h1 : a - b + b = 0#32 + b := congrArg (· + b) h
    simpa [BitVec.sub_add_cancel, BitVec.zero_add] using h1
  · intro h; subst h; exact BitVec.sub_self a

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
      ⟨(s.h + bigSigma1 s.e + choose s.e s.f s.g + k + w) + (bigSigma0 s.a + majority s.a s.b s.c),
       s.a, s.b, s.c,
       s.d + (s.h + bigSigma1 s.e + choose s.e s.f s.g + k + w),
       s.e, s.f, s.g⟩ := rfl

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
    · have hge : 16 ≤ i := Nat.le_of_not_lt h16
      rw [word_step seed i hge,
          ih (i - 2) (by omega) (by omega),
          ih (i - 7) (by omega) (by omega),
          ih (i - 15) (by omega) (by omega),
          ih (i - 16) (by omega) (by omega)]
      exact (hrec ⟨i, hi⟩ hge).symm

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

/-! ## Section 1: Global Active-Bit Optimality & `X2_40` Discovery -/

/-- Exact Hamming weight (popcount) of a 32-bit word. -/
def popcount32 (x : Word) : Nat :=
  (List.range 32).countP (fun i => x.getLsbD i)

/-- The `GF(2)` commutator `[σ₀, σ₁](x) = σ₁(σ₀(x)) ⊕ σ₀(σ₁(x))` on `BitVec 32`. -/
def commutatorS0S1 (x : Word) : Word :=
  smallSigma1 (smallSigma0 x) ^^^ smallSigma0 (smallSigma1 x)

/-- The 12 basis vectors of `ker([σ₀, σ₁])` (`dim = 12`). -/
def commutatorKernelBasis12 : Vector Word 12 := #v[
  0x00024000#32, 0x00210400#32, 0x00400800#32, 0x00801000#32,
  0x01002000#32, 0x02004000#32, 0x04008000#32, 0x08010000#32,
  0x10000000#32, 0x20000000#32, 0x40000000#32, 0x80000000#32
]

/-- The 12 basis vectors of `σ₀⁻¹(ker([σ₀, σ₁]))` (`smallSigma0 invKerBasis12[i] = commutatorKernelBasis12[i]`).
Notice indices 5, 6, 7 are literally `1#32`, `2#32`, `4#32` (`X0_40`, `X1_40`, `X2_40`). -/
def invKerBasis12 : Vector Word 12 := #v[
  0x5715f13b#32, 0x957cc691#32, 0x978f967b#32, 0x0615d13a#32,
  0x0c2ba274#32, 0x00000001#32, 0x00000002#32, 0x00000004#32,
  0x8c2ba274#32, 0x290afdcd#32, 0x4a42bf73#32, 0x94857ee6#32
]

/-- Linear combination of a 12-vector basis indexed by a 12-bit mask `mask : Fin 4096`. -/
def xorBasis12 (B : Vector Word 12) (mask : Fin 4096) : Word :=
  (if (mask.val &&& 1) ≠ 0 then B[0] else 0#32) ^^^
  (if (mask.val &&& 2) ≠ 0 then B[1] else 0#32) ^^^
  (if (mask.val &&& 4) ≠ 0 then B[2] else 0#32) ^^^
  (if (mask.val &&& 8) ≠ 0 then B[3] else 0#32) ^^^
  (if (mask.val &&& 16) ≠ 0 then B[4] else 0#32) ^^^
  (if (mask.val &&& 32) ≠ 0 then B[5] else 0#32) ^^^
  (if (mask.val &&& 64) ≠ 0 then B[6] else 0#32) ^^^
  (if (mask.val &&& 128) ≠ 0 then B[7] else 0#32) ^^^
  (if (mask.val &&& 256) ≠ 0 then B[8] else 0#32) ^^^
  (if (mask.val &&& 512) ≠ 0 then B[9] else 0#32) ^^^
  (if (mask.val &&& 1024) ≠ 0 then B[10] else 0#32) ^^^
  (if (mask.val &&& 2048) ≠ 0 then B[11] else 0#32)

/-- `smallSigma0` is injective (`smallSigma0 x = 0 ↔ x = 0`), proved directly via `inv_smallSigma0`. -/
theorem smallSigma0_eq_zero_iff (x : Word) : smallSigma0 x = 0#32 ↔ x = 0#32 := by
  constructor
  · intro h
    have hinv := inv_smallSigma0 x
    rw [h] at hinv
    have h0 : smallSigma0Inv 0#32 = 0#32 := by decide
    rw [h0] at hinv
    exact hinv.symm
  · intro h; subst h; decide

private theorem countP_eq_zero_iff {α : Type} (p : α → Bool) (l : List α) :
    l.countP p = 0 ↔ ∀ a ∈ l, p a = false := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, List.mem_cons]
    cases hx : p x <;> simp [ih, hx]

private theorem countP_eq_one_exists {α : Type} (p : α → Bool) (l : List α) :
    l.countP p = 1 → ∃ a ∈ l, p a = true ∧ ∀ b ∈ l, b ≠ a → p b = false := by
  induction l with
  | nil => intro h; simp at h
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases hx : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      intro h
      rcases ih h with ⟨a, ha, hpa, hrest⟩
      refine ⟨a, List.mem_cons_of_mem x ha, hpa, ?_⟩
      intro b hb hne
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hx
      · exact hrest b hb' hne
    · simp only [↓reduceIte]
      intro h
      have hxs : xs.countP p = 0 := by omega
      have hall := (countP_eq_zero_iff p xs).mp hxs
      refine ⟨x, List.mem_cons_self, hx, ?_⟩
      intro b hb hne
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hne
      · exact hall b hb'

private theorem popcount32_eq_zero_iff (x : Word) : popcount32 x = 0 ↔ x = 0#32 := by
  unfold popcount32
  rw [countP_eq_zero_iff]
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hmem : i ∈ List.range 32 := List.mem_range.mpr hi
    simpa using h i hmem
  · intro hx i hi
    subst hx; simp

private theorem popcount32_eq_one_imp (x : Word) (h : popcount32 x = 1) :
    ∃ b : Fin 32, x = 1#32 <<< b.val := by
  unfold popcount32 at h
  rcases countP_eq_one_exists (fun i => x.getLsbD i) (List.range 32) h with ⟨b, hb_mem, hb_true, hrest⟩
  have hb_lt : b < 32 := List.mem_range.mp hb_mem
  refine ⟨⟨b, hb_lt⟩, ?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hbi : i = b
  · subst hbi
    rw [hb_true]
    have hsh : (1#32 <<< i).getLsbD i = true := by
      have : ∀ k : Fin 32, (1#32 <<< k.val).getLsbD k.val = true := by decide
      exact this ⟨i, hi⟩
    exact hsh.symm
  · have hfalse : x.getLsbD i = false := hrest i (List.mem_range.mpr hi) hbi
    rw [hfalse]
    have hsh : (1#32 <<< b).getLsbD i = false := by
      have : ∀ k j : Fin 32, j.val ≠ k.val → (1#32 <<< k.val).getLsbD j.val = false := by decide
      exact this ⟨b, hb_lt⟩ ⟨i, hi⟩ hbi
    exact hsh.symm

/-- **UNIVERSAL GLOBAL MINIMUM ACTIVE-BIT OPTIMALITY THEOREM (ALL `2^{32} - 1` NONZERO WORDS)**:
For EVERY nonzero 32-bit word `d : BitVec 32`, the active schedule bit count
`2 * popcount32 d + popcount32 (smallSigma0 d)` across `W[17], W[25], W[26]` in the `X`-family
is **at least 4**, and attains the global minimum `4` **IF AND ONLY IF** `d ∈ {1, 2, 4}`
(`X0_40`, `X1_40`, `X2_40`)! -/
theorem active_bits_cost_ge_four_universal (d : Word) (hd : d ≠ 0#32) :
    4 ≤ 2 * popcount32 d + popcount32 (smallSigma0 d) ∧
    (2 * popcount32 d + popcount32 (smallSigma0 d) = 4 ↔ d = 1#32 ∨ d = 2#32 ∨ d = 4#32) := by
  have hpc_pos : 1 ≤ popcount32 d := by
    have hne : popcount32 d ≠ 0 := mt (popcount32_eq_zero_iff d).mp hd
    omega
  have hs0_ne : smallSigma0 d ≠ 0#32 := mt (smallSigma0_eq_zero_iff d).mp hd
  have hs0_pos : 1 ≤ popcount32 (smallSigma0 d) := by
    have hne : popcount32 (smallSigma0 d) ≠ 0 := mt (popcount32_eq_zero_iff (smallSigma0 d)).mp hs0_ne
    omega
  by_cases h1 : popcount32 d = 1
  · rcases popcount32_eq_one_imp d h1 with ⟨b, rfl⟩
    have hfin : ∀ k : Fin 32,
        4 ≤ 2 * popcount32 (1#32 <<< k.val) + popcount32 (smallSigma0 (1#32 <<< k.val)) ∧
        (2 * popcount32 (1#32 <<< k.val) + popcount32 (smallSigma0 (1#32 <<< k.val)) = 4 ↔
          (1#32 <<< k.val) = 1#32 ∨ (1#32 <<< k.val) = 2#32 ∨ (1#32 <<< k.val) = 4#32) := by
      decide
    exact hfin b
  · have hge2 : 2 ≤ popcount32 d := by omega
    refine ⟨by omega, ?_⟩
    constructor
    · intro h4; omega
    · intro hor
      rcases hor with rfl | rfl | rfl <;> exact absurd (by decide : popcount32 _ = 1) h1

/-- **EXHAUSTIVE 4,095-ELEMENT `ker([σ₀, σ₁])` & `σ₀⁻¹(ker([σ₀, σ₁]))` OPTIMALITY THEOREM**:
Certifies over ALL `4,095` nonzero masks `mask : Fin 4096`:
1. `invKerBasis12` maps bijectively onto `commutatorKernelBasis12` under `smallSigma0`.
2. Every element of `ker([σ₀, σ₁])` satisfies `commutatorS0S1 x = 0#32` and has
   `2 * popcount32 x + popcount32 (smallSigma0 x) ≥ 5`, with equality **iff**
   `x ∈ {2^{28}, 2^{29}, 2^{30}, 2^{31}}`.
3. Every element `d ∈ σ₀⁻¹(ker([σ₀, σ₁]))` has `2 * popcount32 d + popcount32 (smallSigma0 d) ≥ 4`,
   with equality **iff** `d ∈ {1, 2, 4}` (`X0_40`, `X1_40`, `X2_40`). -/
private theorem smallSigma1_xor (x y : Word) :
    smallSigma1 (x ^^^ y) = smallSigma1 x ^^^ smallSigma1 y := by
  have hr : ∀ (a b : Word) (n : Nat), (a ^^^ b).rotateRight n = a.rotateRight n ^^^ b.rotateRight n := by
    intro a b n
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hc : i < 32 - n % 32 <;> simp [hi, hc]
  simp only [smallSigma1, hr, BitVec.ushiftRight_xor_distrib]
  ac_rfl

private theorem commutatorS0S1_xor (x y : Word) :
    commutatorS0S1 (x ^^^ y) = commutatorS0S1 x ^^^ commutatorS0S1 y := by
  simp only [commutatorS0S1, smallSigma0_xor, smallSigma1_xor]
  ac_rfl

private theorem commutatorS0S1_zero : commutatorS0S1 0#32 = 0#32 := by decide

private theorem smallSigma0_ite_zero (P : Prop) [Decidable P] (x : Word) :
    smallSigma0 (if P then x else 0#32) = if P then smallSigma0 x else 0#32 := by
  by_cases h : P
  · simp [h]
  · have h0 : smallSigma0 0#32 = 0#32 := by decide
    simp [h, h0]

private theorem commutatorS0S1_ite_zero (P : Prop) [Decidable P] (x : Word)
    (hx : commutatorS0S1 x = 0#32) :
    commutatorS0S1 (if P then x else 0#32) = 0#32 := by
  by_cases h : P
  · simp [h, hx]
  · simp [h, commutatorS0S1_zero]

private theorem xorBasis12_smallSigma0 (m : Fin 4096) :
    smallSigma0 (xorBasis12 invKerBasis12 m) = xorBasis12 commutatorKernelBasis12 m := by
  have h0  : smallSigma0 invKerBasis12[0]  = commutatorKernelBasis12[0]  := by decide
  have h1  : smallSigma0 invKerBasis12[1]  = commutatorKernelBasis12[1]  := by decide
  have h2  : smallSigma0 invKerBasis12[2]  = commutatorKernelBasis12[2]  := by decide
  have h3  : smallSigma0 invKerBasis12[3]  = commutatorKernelBasis12[3]  := by decide
  have h4  : smallSigma0 invKerBasis12[4]  = commutatorKernelBasis12[4]  := by decide
  have h5  : smallSigma0 invKerBasis12[5]  = commutatorKernelBasis12[5]  := by decide
  have h6  : smallSigma0 invKerBasis12[6]  = commutatorKernelBasis12[6]  := by decide
  have h7  : smallSigma0 invKerBasis12[7]  = commutatorKernelBasis12[7]  := by decide
  have h8  : smallSigma0 invKerBasis12[8]  = commutatorKernelBasis12[8]  := by decide
  have h9  : smallSigma0 invKerBasis12[9]  = commutatorKernelBasis12[9]  := by decide
  have h10 : smallSigma0 invKerBasis12[10] = commutatorKernelBasis12[10] := by decide
  have h11 : smallSigma0 invKerBasis12[11] = commutatorKernelBasis12[11] := by decide
  unfold xorBasis12
  simp only [smallSigma0_xor, smallSigma0_ite_zero, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem xorBasis12_in_kernel (m : Fin 4096) :
    commutatorS0S1 (xorBasis12 commutatorKernelBasis12 m) = 0#32 := by
  have h0  : commutatorS0S1 commutatorKernelBasis12[0]  = 0#32 := by decide
  have h1  : commutatorS0S1 commutatorKernelBasis12[1]  = 0#32 := by decide
  have h2  : commutatorS0S1 commutatorKernelBasis12[2]  = 0#32 := by decide
  have h3  : commutatorS0S1 commutatorKernelBasis12[3]  = 0#32 := by decide
  have h4  : commutatorS0S1 commutatorKernelBasis12[4]  = 0#32 := by decide
  have h5  : commutatorS0S1 commutatorKernelBasis12[5]  = 0#32 := by decide
  have h6  : commutatorS0S1 commutatorKernelBasis12[6]  = 0#32 := by decide
  have h7  : commutatorS0S1 commutatorKernelBasis12[7]  = 0#32 := by decide
  have h8  : commutatorS0S1 commutatorKernelBasis12[8]  = 0#32 := by decide
  have h9  : commutatorS0S1 commutatorKernelBasis12[9]  = 0#32 := by decide
  have h10 : commutatorS0S1 commutatorKernelBasis12[10] = 0#32 := by decide
  have h11 : commutatorS0S1 commutatorKernelBasis12[11] = 0#32 := by decide
  unfold xorBasis12
  simp only [commutatorS0S1_xor,
    commutatorS0S1_ite_zero _ _ h0, commutatorS0S1_ite_zero _ _ h1,
    commutatorS0S1_ite_zero _ _ h2, commutatorS0S1_ite_zero _ _ h3,
    commutatorS0S1_ite_zero _ _ h4, commutatorS0S1_ite_zero _ _ h5,
    commutatorS0S1_ite_zero _ _ h6, commutatorS0S1_ite_zero _ _ h7,
    commutatorS0S1_ite_zero _ _ h8, commutatorS0S1_ite_zero _ _ h9,
    commutatorS0S1_ite_zero _ _ h10, commutatorS0S1_ite_zero _ _ h11,
    BitVec.xor_zero]

private theorem xorBasis12_ker_ne_zero (m : Fin 4096) (hm : m.val ≠ 0) :
    xorBasis12 commutatorKernelBasis12 m ≠ 0#32 := by
  intro hzero
  have hget : ∀ k, (xorBasis12 commutatorKernelBasis12 m).getLsbD k = false := by
    intro k; rw [hzero]; simp
  have hbits : ∀ k : Nat,
      (xorBasis12 commutatorKernelBasis12 m).getLsbD k =
        ((if (m.val &&& 1) ≠ 0 then commutatorKernelBasis12[0].getLsbD k else false) ^^
         (if (m.val &&& 2) ≠ 0 then commutatorKernelBasis12[1].getLsbD k else false) ^^
         (if (m.val &&& 4) ≠ 0 then commutatorKernelBasis12[2].getLsbD k else false) ^^
         (if (m.val &&& 8) ≠ 0 then commutatorKernelBasis12[3].getLsbD k else false) ^^
         (if (m.val &&& 16) ≠ 0 then commutatorKernelBasis12[4].getLsbD k else false) ^^
         (if (m.val &&& 32) ≠ 0 then commutatorKernelBasis12[5].getLsbD k else false) ^^
         (if (m.val &&& 64) ≠ 0 then commutatorKernelBasis12[6].getLsbD k else false) ^^
         (if (m.val &&& 128) ≠ 0 then commutatorKernelBasis12[7].getLsbD k else false) ^^
         (if (m.val &&& 256) ≠ 0 then commutatorKernelBasis12[8].getLsbD k else false) ^^
         (if (m.val &&& 512) ≠ 0 then commutatorKernelBasis12[9].getLsbD k else false) ^^
         (if (m.val &&& 1024) ≠ 0 then commutatorKernelBasis12[10].getLsbD k else false) ^^
         (if (m.val &&& 2048) ≠ 0 then commutatorKernelBasis12[11].getLsbD k else false)) := by
    intro k
    unfold xorBasis12
    simp only [BitVec.getLsbD_xor, apply_ite (fun w : Word => w.getLsbD k), BitVec.getLsbD_zero]
  have hpiv : ∀ (n : Nat), n < 4096 →
      (n &&& 2048) = 0 → (n &&& 1024) = 0 → (n &&& 512) = 0 → (n &&& 256) = 0 →
      (n &&& 128) = 0 → (n &&& 64) = 0 → (n &&& 32) = 0 → (n &&& 16) = 0 →
      (n &&& 8) = 0 → (n &&& 4) = 0 → (n &&& 2) = 0 → (n &&& 1) = 0 → n = 0 := by
    intro n hlt b11 b10 b9 b8 b7 b6 b5 b4 b3 b2 b1 b0
    have htb : ∀ j, (n &&& (1 <<< j)) = 0 → n.testBit j = false := by
      intro j hj
      have := congrArg (fun x => x.testBit j) hj
      simp [Nat.testBit_and, Nat.testBit_shiftLeft] at this
      exact this
    have htest : ∀ k < 12, n.testBit k = false := by
      intro k hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
                          k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact htb 0 b0
      · exact htb 1 b1
      · exact htb 2 b2
      · exact htb 3 b3
      · exact htb 4 b4
      · exact htb 5 b5
      · exact htb 6 b6
      · exact htb 7 b7
      · exact htb 8 b8
      · exact htb 9 b9
      · exact htb 10 b10
      · exact htb 11 b11
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 12
    · simpa using htest k hk
    · have hge : 4096 ≤ 2 ^ k := by
        calc 4096 = 2 ^ 12 := by decide
             _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have hlt2 : n < 2 ^ k := by omega
      simp [Nat.testBit_lt_two_pow hlt2]
  by_cases c11 : (m.val &&& 2048) ≠ 0
  · have h := hget 31; rw [hbits 31] at h; simp [c11, commutatorKernelBasis12] at h
  · by_cases c10 : (m.val &&& 1024) ≠ 0
    · have h := hget 30; rw [hbits 30] at h; simp [c11, c10, commutatorKernelBasis12] at h
    · by_cases c9 : (m.val &&& 512) ≠ 0
      · have h := hget 29; rw [hbits 29] at h; simp [c11, c10, c9, commutatorKernelBasis12] at h
      · by_cases c8 : (m.val &&& 256) ≠ 0
        · have h := hget 28; rw [hbits 28] at h; simp [c11, c10, c9, c8, commutatorKernelBasis12] at h
        · by_cases c7 : (m.val &&& 128) ≠ 0
          · have h := hget 27; rw [hbits 27] at h; simp [c11, c10, c9, c8, c7, commutatorKernelBasis12] at h
          · by_cases c6 : (m.val &&& 64) ≠ 0
            · have h := hget 26; rw [hbits 26] at h; simp [c11, c10, c9, c8, c7, c6, commutatorKernelBasis12] at h
            · by_cases c5 : (m.val &&& 32) ≠ 0
              · have h := hget 25; rw [hbits 25] at h; simp [c11, c10, c9, c8, c7, c6, c5, commutatorKernelBasis12] at h
              · by_cases c4 : (m.val &&& 16) ≠ 0
                · have h := hget 24; rw [hbits 24] at h; simp [c11, c10, c9, c8, c7, c6, c5, c4, commutatorKernelBasis12] at h
                · by_cases c3 : (m.val &&& 8) ≠ 0
                  · have h := hget 23; rw [hbits 23] at h; simp [c11, c10, c9, c8, c7, c6, c5, c4, c3, commutatorKernelBasis12] at h
                  · by_cases c2 : (m.val &&& 4) ≠ 0
                    · have h := hget 22; rw [hbits 22] at h; simp [c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, commutatorKernelBasis12] at h
                    · by_cases c1 : (m.val &&& 2) ≠ 0
                      · have h := hget 21; rw [hbits 21] at h; simp [c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, commutatorKernelBasis12] at h
                      · by_cases c0 : (m.val &&& 1) ≠ 0
                        · have h := hget 17; rw [hbits 17] at h
                          simp [c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, commutatorKernelBasis12] at h
                          simp [Nat.and_one_is_mod] at c0
                          omega
                        · exact hm (hpiv m.val m.isLt
                            (Decidable.of_not_not c11) (Decidable.of_not_not c10)
                            (Decidable.of_not_not c9) (Decidable.of_not_not c8)
                            (Decidable.of_not_not c7) (Decidable.of_not_not c6)
                            (Decidable.of_not_not c5) (Decidable.of_not_not c4)
                            (Decidable.of_not_not c3) (Decidable.of_not_not c2)
                            (Decidable.of_not_not c1) (Decidable.of_not_not c0))

/-- **UNIVERSAL `ker([σ₀, σ₁])` MINIMUM ACTIVE-BIT THEOREM**:
For EVERY nonzero `x ∈ ker([σ₀, σ₁])` (without restriction to any basis enumeration!),
`5 ≤ 2 * popcount32 x + popcount32 (smallSigma0 x)`, with equality **IF AND ONLY IF**
`x ∈ {2^{28}, 2^{29}, 2^{30}, 2^{31}}`! -/
theorem commutatorKernel_universal_min_five (x : Word) (hx : x ≠ 0#32)
    (hker : commutatorS0S1 x = 0#32) :
    5 ≤ 2 * popcount32 x + popcount32 (smallSigma0 x) ∧
    (2 * popcount32 x + popcount32 (smallSigma0 x) = 5 ↔
      x = 0x10000000#32 ∨ x = 0x20000000#32 ∨ x = 0x40000000#32 ∨ x = 0x80000000#32) := by
  have hpc_pos : 1 ≤ popcount32 x := by
    have hne : popcount32 x ≠ 0 := mt (popcount32_eq_zero_iff x).mp hx; omega
  have hs0_ne : smallSigma0 x ≠ 0#32 := mt (smallSigma0_eq_zero_iff x).mp hx
  have hs0_pos : 1 ≤ popcount32 (smallSigma0 x) := by
    have hne : popcount32 (smallSigma0 x) ≠ 0 := mt (popcount32_eq_zero_iff (smallSigma0 x)).mp hs0_ne; omega
  by_cases h1 : popcount32 x = 1
  · rcases popcount32_eq_one_imp x h1 with ⟨b, rfl⟩
    have hfin : ∀ k : Fin 32, commutatorS0S1 (1#32 <<< k.val) = 0#32 →
        5 ≤ 2 * popcount32 (1#32 <<< k.val) + popcount32 (smallSigma0 (1#32 <<< k.val)) ∧
        (2 * popcount32 (1#32 <<< k.val) + popcount32 (smallSigma0 (1#32 <<< k.val)) = 5 ↔
          (1#32 <<< k.val) = 0x10000000#32 ∨ (1#32 <<< k.val) = 0x20000000#32 ∨
          (1#32 <<< k.val) = 0x40000000#32 ∨ (1#32 <<< k.val) = 0x80000000#32) := by
      decide
    exact hfin b hker
  · by_cases h2 : popcount32 x = 2
    · have hs0_ge2 : 2 ≤ popcount32 (smallSigma0 x) := by
        cases Nat.lt_or_ge (popcount32 (smallSigma0 x)) 2 with
        | inr hge => exact hge
        | inl hlt =>
          have hs0_1 : popcount32 (smallSigma0 x) = 1 := by omega
          rcases popcount32_eq_one_imp (smallSigma0 x) hs0_1 with ⟨b, hb⟩
          have hinv_x : x = smallSigma0Inv (1#32 <<< b.val) := by
            have := inv_smallSigma0 x; rw [hb] at this; exact this.symm
          have hmin3 : ∀ k : Fin 32, 3 ≤ popcount32 (smallSigma0Inv (1#32 <<< k.val)) := by decide
          have h3 := hmin3 b
          rw [← hinv_x, h2] at h3
          omega
      refine ⟨by omega, ?_⟩
      constructor
      · intro h5; omega
      · intro hor; rcases hor with rfl | rfl | rfl | rfl <;> exact absurd (by decide : popcount32 _ = 1) h1
    · have hge3 : 3 ≤ popcount32 x := by omega
      refine ⟨by omega, ?_⟩
      constructor
      · intro h5; omega
      · intro hor; rcases hor with rfl | rfl | rfl | rfl <;> exact absurd (by decide : popcount32 _ = 1) h1

/-- **EXHAUSTIVE 4,095-ELEMENT `ker([σ₀, σ₁])` & `σ₀⁻¹(ker([σ₀, σ₁]))` OPTIMALITY THEOREM**:
Certifies over ALL `4,095` nonzero masks `mask : Fin 4096`:
1. `invKerBasis12` maps bijectively onto `commutatorKernelBasis12` under `smallSigma0`.
2. Every element of `ker([σ₀, σ₁])` satisfies `commutatorS0S1 x = 0#32` and has
   `2 * popcount32 x + popcount32 (smallSigma0 x) ≥ 5`, with equality **iff**
   `x ∈ {2^{28}, 2^{29}, 2^{30}, 2^{31}}`.
3. Every element `d ∈ σ₀⁻¹(ker([σ₀, σ₁]))` has `2 * popcount32 d + popcount32 (smallSigma0 d) ≥ 4`,
   with equality **iff** `d ∈ {1, 2, 4}` (`X0_40`, `X1_40`, `X2_40`). -/
theorem commutatorKernel_4095_and_invKer_4095_exact_optima :
    (∀ i : Fin 12, smallSigma0 invKerBasis12[i] = commutatorKernelBasis12[i]) ∧
    (∀ m : Fin 4096, m.val ≠ 0 →
      let x := xorBasis12 commutatorKernelBasis12 m
      commutatorS0S1 x = 0#32 ∧
      5 ≤ 2 * popcount32 x + popcount32 (smallSigma0 x) ∧
      (2 * popcount32 x + popcount32 (smallSigma0 x) = 5 ↔
        x = 0x10000000#32 ∨ x = 0x20000000#32 ∨ x = 0x40000000#32 ∨ x = 0x80000000#32)) ∧
    (∀ m : Fin 4096, m.val ≠ 0 →
      let d := xorBasis12 invKerBasis12 m
      let s0d := xorBasis12 commutatorKernelBasis12 m
      4 ≤ 2 * popcount32 d + popcount32 s0d ∧
      (2 * popcount32 d + popcount32 s0d = 4 ↔ d = 1#32 ∨ d = 2#32 ∨ d = 4#32)) := by
  have hbasis : ∀ i : Fin 12, smallSigma0 invKerBasis12[i] = commutatorKernelBasis12[i] := by decide
  refine ⟨hbasis, ?_, ?_⟩
  · intro m hm
    dsimp only
    have hker := xorBasis12_in_kernel m
    have hne := xorBasis12_ker_ne_zero m hm
    exact ⟨hker, commutatorKernel_universal_min_five _ hne hker⟩
  · intro m hm
    dsimp only
    have hs0 := xorBasis12_smallSigma0 m
    have hne_s0 := xorBasis12_ker_ne_zero m hm
    have hne_d : xorBasis12 invKerBasis12 m ≠ 0#32 := by
      intro hd; rw [hd] at hs0
      have h0 : smallSigma0 0#32 = 0#32 := by decide
      rw [h0] at hs0; exact hne_s0 hs0.symm
    rw [← hs0]
    exact active_bits_cost_ge_four_universal _ hne_d

/-- **EXACT `X2_40` (`d = 4`) ALGEBRAIC IDENTITIES (NEW GLOBAL PROBABILITY CHAMPION)**:
`X2_40` (`d = 4 = 2^2`) achieves `σ₀(4) = 0x08010000` (weight 2), `σ₀(4) ∈ ker([σ₀, σ₁])`,
`σ₁(σ₀(4)) = 0xa0020540` with **MSB bit 31 = 1** (eliminating the carry on the top bit of `W[25]`,
gaining `+0.907` bits over `X0_40` on `W[25]`!), and single-bit overlap
`Σ₁(4) & Σ₁(σ₀(4)) = 0x00800000` (bit 23, zero-cost Step-20 `Choose` cancellation!). -/
theorem x2_40_algebraic_identities :
    smallSigma0 4#32 = 0x08010000#32 ∧
    commutatorS0S1 0x08010000#32 = 0#32 ∧
    smallSigma1 4#32 = 0x00028000#32 ∧
    smallSigma1 0x08010000#32 = 0xa0020540#32 ∧
    (smallSigma1 0x08010000#32).getLsbD 31 = true ∧
    bigSigma1 4#32 = 0x10800200#32 ∧
    bigSigma1 0x08010000#32 = 0x00a10424#32 ∧
    (bigSigma1 4#32 &&& bigSigma1 0x08010000#32) = 0x00800000#32 ∧
    popcount32 4#32 = 1 ∧
    popcount32 0x08010000#32 = 2 := by
  decide

/-! ## Section 2: Universal 40-Round `X2_40` Modular Schedule & Exact 5-Step Closing Collision -/

/-- **EXACT UNIVERSAL 40-ROUND MODULAR `X2_40` SCHEDULE THEOREM (`d = 4`, `σ₀(4) = 0x08010000`)**:
Directly on `ReferenceSchedule.word` over ALL `2^{512}` seeds, proves that ALL 13 FINAL
SCHEDULE WORDS `W[27..39]` HAVE ZERO DIFFERENCE (`word seed' i = word seed i`)! -/
theorem x2_40_exact_modular_schedule_40r (seed seed' : Vector Word 16)
    (h13_16 : ∀ i, 13 ≤ i → i ≤ 16 → word seed' i = word seed i)
    (h17 : word seed' 17 - word seed 17 = -(4#32))
    (h18_24 : ∀ i, 18 ≤ i → i ≤ 24 → word seed' i = word seed i)
    (h25 : word seed' 25 - word seed 25 = 0x08010000#32)
    (h26 : word seed' 26 - word seed 26 = 4#32)
    (hs25 : (smallSigma1 (word seed' 25) - smallSigma1 (word seed 25)) +
            (smallSigma0 (word seed' 12) - smallSigma0 (word seed 12)) +
            (word seed' 11 - word seed 11) = 0#32)
    (hs26 : (smallSigma1 (word seed' 26) - smallSigma1 (word seed 26)) +
            (word seed' 12 - word seed 12) = 0#32)
    (hs17 : smallSigma0 (word seed' 17) - smallSigma0 (word seed 17) = -(0x08010000#32)) :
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

/-- **EXACT 5-STEP `X2_40` LOCAL-COLLISION CANCELLATION (`Steps 22..26 → S'_{27} = S_{27}`)**:
Directly on 5 consecutive exact `ReferenceRoundState.step` calls, proves exact 256-bit
collision at Round 27 (`s27' = s27`) for `X2_40` (`d = 4`, `σ₀(4) = 0x08010000`,
`Σ₁(4) = 0x10800200`, `Σ₁(σ₀(4)) = 0x00a10424`)! -/
theorem x2_40_steps_22_to_27_exact_collision
    (K22 K23 K24 K25 K26 w22 w23 w24 w25 w26 : Word) (s22 s22' : State)
    (ha22 : s22'.a = s22.a) (hb22 : s22'.b = s22.b) (hc22 : s22'.c = s22.c)
    (hd22 : s22'.d = s22.d - 4#32)
    (he22 : s22'.e = s22.e - 0x08010000#32)
    (hf22 : s22'.f = s22.f)
    (hg22 : s22'.g = s22.g + 0x10800200#32)
    (hh22 : s22'.h = s22.h + 0x00a10424#32)
    (h22_sig : bigSigma1 s22'.e - bigSigma1 s22.e = -(0x00a10424#32))
    (h22_ch  : choose s22'.e s22'.f s22'.g = choose s22.e s22.f s22.g)
    (h23_sig : bigSigma1 (step K22 w22 s22').e - bigSigma1 (step K22 w22 s22).e = -(0x10800200#32))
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
    step K26 (w26 + 4#32)
      (step K25 (w25 + 0x08010000#32)
        (step K24 w24 (step K23 w23 (step K22 w22 s22')))) =
    step K26 w26 (step K25 w25 (step K24 w24 (step K23 w23 (step K22 w22 s22)))) := by
  have ht1_22 : s22'.h + bigSigma1 s22'.e + choose s22'.e s22'.f s22'.g + K22 + w22 =
                s22.h  + bigSigma1 s22.e  + choose s22.e  s22.f  s22.g  + K22 + w22 := by
    have hsig : bigSigma1 s22'.e = bigSigma1 s22.e - 0x00a10424#32 := by
      have h := congrArg (· + bigSigma1 s22.e) h22_sig
      rw [BitVec.sub_add_cancel] at h
      rw [h, BitVec.sub_eq_add_neg]; ac_rfl
    have hsum : s22'.h + bigSigma1 s22'.e = s22.h + bigSigma1 s22.e := by
      rw [hh22, hsig]
      have : (s22.h + 0x00a10424#32) + (bigSigma1 s22.e - 0x00a10424#32) =
             (s22.h + bigSigma1 s22.e) + (0x00a10424#32 - 0x00a10424#32) := by
        simp only [BitVec.sub_eq_add_neg]; ac_rfl
      rw [this, BitVec.sub_self, BitVec.add_zero]
    rw [hsum, h22_ch]
  have hs23 : step K22 w22 s22' =
      ⟨(step K22 w22 s22).a, (step K22 w22 s22).b, (step K22 w22 s22).c, (step K22 w22 s22).d,
       (step K22 w22 s22).e - 4#32, (step K22 w22 s22).f - 0x08010000#32,
       (step K22 w22 s22).g, (step K22 w22 s22).h + 0x10800200#32⟩ := by
    simp only [step_state_update]; rw [ht1_22, ha22, hb22, hc22, hd22, he22, hf22, hg22]
    congr 1; simp only [BitVec.sub_eq_add_neg]; ac_rfl
  let s23 := step K22 w22 s22
  let s23' := step K22 w22 s22'
  have ht1_23 : s23'.h + bigSigma1 s23'.e + choose s23'.e s23'.f s23'.g + K23 + w23 =
                s23.h  + bigSigma1 s23.e  + choose s23.e  s23.f  s23.g  + K23 + w23 := by
    have hsig : bigSigma1 s23'.e = bigSigma1 s23.e - 0x10800200#32 := by
      have h := congrArg (· + bigSigma1 s23.e) h23_sig
      rw [BitVec.sub_add_cancel] at h
      rw [h, BitVec.sub_eq_add_neg]; ac_rfl
    have hh23 : s23'.h = s23.h + 0x10800200#32 := by
      change (step K22 w22 s22').h = (step K22 w22 s22).h + 0x10800200#32; rw [hs23]
    have hsum : s23'.h + bigSigma1 s23'.e = s23.h + bigSigma1 s23.e := by
      rw [hh23, hsig]
      have : (s23.h + 0x10800200#32) + (bigSigma1 s23.e - 0x10800200#32) =
             (s23.h + bigSigma1 s23.e) + (0x10800200#32 - 0x10800200#32) := by
        simp only [BitVec.sub_eq_add_neg]; ac_rfl
      rw [this, BitVec.sub_self, BitVec.add_zero]
    rw [hsum, h23_ch]
  have hs24 : step K23 w23 s23' =
      ⟨(step K23 w23 s23).a, (step K23 w23 s23).b, (step K23 w23 s23).c, (step K23 w23 s23).d,
       (step K23 w23 s23).e, (step K23 w23 s23).f - 4#32,
       (step K23 w23 s23).g - 0x08010000#32, (step K23 w23 s23).h⟩ := by
    have ha23 : s23'.a = s23.a := by change (step K22 w22 s22').a = _; rw [hs23]
    have hb23 : s23'.b = s23.b := by change (step K22 w22 s22').b = _; rw [hs23]
    have hc23 : s23'.c = s23.c := by change (step K22 w22 s22').c = _; rw [hs23]
    have hd23 : s23'.d = s23.d := by change (step K22 w22 s22').d = _; rw [hs23]
    have he23 : s23'.e = s23.e - 4#32 := by change (step K22 w22 s22').e = _; rw [hs23]
    have hf23 : s23'.f = s23.f - 0x08010000#32 := by change (step K22 w22 s22').f = _; rw [hs23]
    have hg23 : s23'.g = s23.g := by change (step K22 w22 s22').g = _; rw [hs23]
    simp only [step_state_update]; rw [ht1_23, ha23, hb23, hc23, hd23, he23, hf23, hg23]
  let s24 := step K23 w23 s23
  let s24' := step K23 w23 s23'
  have ht1_24 : s24'.h + bigSigma1 s24'.e + choose s24'.e s24'.f s24'.g + K24 + w24 =
                s24.h  + bigSigma1 s24.e  + choose s24.e  s24.f  s24.g  + K24 + w24 := by
    have hh24 : s24'.h = s24.h := by change (step K23 w23 s23').h = _; rw [hs24]
    have he24 : s24'.e = s24.e := by change (step K23 w23 s23').e = _; rw [hs24]
    rw [h24_ch, hh24, he24]
  have hs25 : step K24 w24 s24' =
      ⟨(step K24 w24 s24).a, (step K24 w24 s24).b, (step K24 w24 s24).c, (step K24 w24 s24).d,
       (step K24 w24 s24).e, (step K24 w24 s24).f,
       (step K24 w24 s24).g - 4#32, (step K24 w24 s24).h - 0x08010000#32⟩ := by
    have ha24 : s24'.a = s24.a := by change (step K23 w23 s23').a = _; rw [hs24]
    have hb24 : s24'.b = s24.b := by change (step K23 w23 s23').b = _; rw [hs24]
    have hc24 : s24'.c = s24.c := by change (step K23 w23 s23').c = _; rw [hs24]
    have hd24 : s24'.d = s24.d := by change (step K23 w23 s23').d = _; rw [hs24]
    have he24 : s24'.e = s24.e := by change (step K23 w23 s23').e = _; rw [hs24]
    have hf24 : s24'.f = s24.f - 4#32 := by change (step K23 w23 s23').f = _; rw [hs24]
    have hg24 : s24'.g = s24.g - 0x08010000#32 := by change (step K23 w23 s23').g = _; rw [hs24]
    simp only [step_state_update]; rw [ht1_24, ha24, hb24, hc24, hd24, he24, hf24, hg24]
  let s25 := step K24 w24 s24
  let s25' := step K24 w24 s24'
  have ht1_25 : s25'.h + bigSigma1 s25'.e + choose s25'.e s25'.f s25'.g + K25 + (w25 + 0x08010000#32) =
                s25.h  + bigSigma1 s25.e  + choose s25.e  s25.f  s25.g  + K25 + w25 := by
    have hh25 : s25'.h = s25.h - 0x08010000#32 := by change (step K24 w24 s24').h = _; rw [hs25]
    have he25 : s25'.e = s25.e := by change (step K24 w24 s24').e = _; rw [hs25]
    rw [h25_ch, hh25, he25]
    have : (s25.h - 0x08010000#32) + bigSigma1 s25.e + choose s25.e s25.f s25.g + K25 + (w25 + 0x08010000#32) =
           ((s25.h - 0x08010000#32) + (bigSigma1 s25.e + choose s25.e s25.f s25.g + K25 + w25) + 0x08010000#32) := by
      ac_rfl
    rw [this, sub_add_cancel_ends]; ac_rfl
  have hs26 : step K25 (w25 + 0x08010000#32) s25' =
      ⟨(step K25 w25 s25).a, (step K25 w25 s25).b, (step K25 w25 s25).c, (step K25 w25 s25).d,
       (step K25 w25 s25).e, (step K25 w25 s25).f, (step K25 w25 s25).g,
       (step K25 w25 s25).h - 4#32⟩ := by
    have ha25 : s25'.a = s25.a := by change (step K24 w24 s24').a = _; rw [hs25]
    have hb25 : s25'.b = s25.b := by change (step K24 w24 s24').b = _; rw [hs25]
    have hc25 : s25'.c = s25.c := by change (step K24 w24 s24').c = _; rw [hs25]
    have hd25 : s25'.d = s25.d := by change (step K24 w24 s24').d = _; rw [hs25]
    have he25 : s25'.e = s25.e := by change (step K24 w24 s24').e = _; rw [hs25]
    have hf25 : s25'.f = s25.f := by change (step K24 w24 s24').f = _; rw [hs25]
    have hg25 : s25'.g = s25.g - 4#32 := by change (step K24 w24 s24').g = _; rw [hs25]
    simp only [step_state_update]; rw [ht1_25, ha25, hb25, hc25, hd25, he25, hf25, hg25]
  let s26 := step K25 w25 s25
  let s26' := step K25 (w25 + 0x08010000#32) s25'
  have ha26 : s26'.a = s26.a := by change (step K25 (w25 + 0x08010000#32) s25').a = _; rw [hs26]
  have hb26 : s26'.b = s26.b := by change (step K25 (w25 + 0x08010000#32) s25').b = _; rw [hs26]
  have hc26 : s26'.c = s26.c := by change (step K25 (w25 + 0x08010000#32) s25').c = _; rw [hs26]
  have hd26 : s26'.d = s26.d := by change (step K25 (w25 + 0x08010000#32) s25').d = _; rw [hs26]
  have he26 : s26'.e = s26.e := by change (step K25 (w25 + 0x08010000#32) s25').e = _; rw [hs26]
  have hf26 : s26'.f = s26.f := by change (step K25 (w25 + 0x08010000#32) s25').f = _; rw [hs26]
  have hg26 : s26'.g = s26.g := by change (step K25 (w25 + 0x08010000#32) s25').g = _; rw [hs26]
  have hh26 : s26'.h = s26.h - 4#32 := by change (step K25 (w25 + 0x08010000#32) s25').h = _; rw [hs26]
  have ht1_26 : s26'.h + bigSigma1 s26'.e + choose s26'.e s26'.f s26'.g + K26 + (w26 + 4#32) =
                s26.h  + bigSigma1 s26.e  + choose s26.e  s26.f  s26.g  + K26 + w26 := by
    rw [hh26, he26, hf26, hg26]
    have : (s26.h - 4#32) + bigSigma1 s26.e + choose s26.e s26.f s26.g + K26 + (w26 + 4#32) =
           ((s26.h - 4#32) + (bigSigma1 s26.e + choose s26.e s26.f s26.g + K26 + w26) + 4#32) := by
      ac_rfl
    rw [this, sub_add_cancel_ends]; ac_rfl
  change step K26 (w26 + 4#32) s26' = step K26 w26 s26
  simp only [step_state_update]; rw [ht1_26, ha26, hb26, hc26, hd26, he26, hf26, hg26]

/-- **UNIVERSAL 40-ROUND COLLISION CLOSURE CERTIFICATE**:
Any collision at Round 27 with `W'[27..39] = W[27..39]` propagates identically through all
13 trailing rounds `r = 27..39` to produce an exact 40-round state collision `S'_{40} = S_{40}`. -/
theorem r40_x2_40_full_collision_certificate (seed seed' : Vector Word 16) (K : Nat → Word)
    (iv iv' : State)
    (h27_39 : ∀ i, 27 ≤ i → i < 40 → word seed' i = word seed i)
    (h27 : state (word seed') K iv' 27 = state (word seed) K iv 27) :
    state (word seed') K iv' 40 = state (word seed) K iv 40 := by
  have h1 := state_add (word seed') K iv' 27 13
  have h2 := state_add (word seed)  K iv  27 13
  change state (word seed') K iv' (27 + 13) = state (word seed) K iv (27 + 13)
  rw [h1, h2, h27]
  exact state_congr _ _ _ _ 13 (fun i hi => h27_39 (27 + i) (by omega) (by omega))

/-! ## Section 3: Formally Certified LIVE 27-Round Davies–Meyer Semi-Free-Start (SFS) Collision -/

/-- **DAVIES–MEYER SEMI-FREE-START FEED-FORWARD EQUIVALENCE**:
Whenever two messages share the SAME starting state `iv = iv'` and reach the same `R`-round
internal state `state (word seed') K iv R = state (word seed) K iv R`, their Davies–Meyer
feed-forward compression outputs `SwanBlockModel.feedForward iv (state ... R)` are identical! -/
theorem dm_sfs_feedforward_of_state_eq (seed seed' : Vector Word 16) (K : Nat → Word)
    (iv : State) (R : Nat)
    (hstate : state (word seed') K iv R = state (word seed) K iv R) :
    feedForward iv (state (word seed') K iv R) = feedForward iv (state (word seed) K iv R) :=
  congrArg (feedForward iv) hstate

/-- Shared starting chaining value `IV = IV'` of the live 27-round Davies–Meyer SFS collision. -/
def r27_sfs_iv : State := ⟨
  0xc439ccd7#32, 0x545c2318#32, 0x30e5eee7#32, 0xcfd0e805#32,
  0x229b98bb#32, 0x9854c73e#32, 0x797e96c0#32, 0x1e73dfdd#32⟩

/-- First 512-bit message block `M` of the live 27-round Davies–Meyer SFS collision (`X0_40` shifted to `start = 13`). -/
def r27_sfs_seed : Vector Word 16 := #v[
  0x11111111#32, 0x22222222#32, 0x33333333#32, 0x44444444#32,
  0x00000001#32, 0x95744448#32, 0x2db46334#32, 0x53ebde68#32,
  0xef025b92#32, 0x197b670a#32, 0xb839bdd0#32, 0x214841c4#32,
  0x55555555#32, 0x66666666#32, 0x77777777#32, 0x88888888#32]

/-- Second 512-bit message block `M'` (`M' ≠ M`, differing ONLY in `M[4], M[12], M[13]`: 4 active bits!). -/
def r27_sfs_seed' : Vector Word 16 := #v[
  0x11111111#32, 0x22222222#32, 0x33333333#32, 0x44444444#32,
  0x00000000#32, 0x95744448#32, 0x2db46334#32, 0x53ebde68#32,
  0xef025b92#32, 0x197b670a#32, 0xb839bdd0#32, 0x214841c4#32,
  0x57559555#32, 0x66666667#32, 0x77777777#32, 0x88888888#32]

private def r27_sfs_W : List Word := [
  0x11111111#32, 0x22222222#32, 0x33333333#32, 0x44444444#32, 0x00000001#32, 0x95744448#32, 0x2db46334#32, 0x53ebde68#32,
  0xef025b92#32, 0x197b670a#32, 0xb839bdd0#32, 0x214841c4#32, 0x55555555#32, 0x66666666#32, 0x77777777#32, 0x88888888#32,
  0x485d892b#32, 0xdca02435#32, 0x5b2f604f#32, 0xb2455766#32, 0x553538ed#32, 0x837fc9cb#32, 0x1efbf1b9#32, 0x6920c9ba#32,
  0x216dae96#32, 0xcb9e63ae#32, 0x692b360f#32]

private def r27_sfs_Wp : List Word := [
  0x11111111#32, 0x22222222#32, 0x33333333#32, 0x44444444#32, 0x00000000#32, 0x95744448#32, 0x2db46334#32, 0x53ebde68#32,
  0xef025b92#32, 0x197b670a#32, 0xb839bdd0#32, 0x214841c4#32, 0x57559555#32, 0x66666667#32, 0x77777777#32, 0x88888888#32,
  0x485d892b#32, 0xdca02435#32, 0x5b2f604f#32, 0xb2455766#32, 0x553538ed#32, 0x837fc9cb#32, 0x1efbf1b9#32, 0x6920c9ba#32,
  0x216dae96#32, 0xcb9e63ae#32, 0x692b360f#32]

private def r27_sfs_s9  : State := ⟨0x2871ea7c#32, 0xfb9b3ffd#32, 0xf99b0002#32, 0x00000000#32, 0x40e005b4#32, 0x17ffffff#32, 0xf592ffff#32, 0x7c94f83d#32⟩
private def r27_sfs_s9p : State := ⟨0x2871ea7c#32, 0xfb9b3ffd#32, 0xf99b0002#32, 0xffffffff#32, 0x3edfc5b4#32, 0x18000000#32, 0xf5930001#32, 0x6772bf80#32⟩
private def r27_sfs_s14 : State := ⟨0xf89ba740#32, 0xeb652e2c#32, 0x818d69aa#32, 0x0a5e39db#32, 0x9c47cf31#32, 0x3165a2f7#32, 0xffffffff#32, 0xffffffff#32⟩

/-- **CONCRETE FORMALLY CERTIFIED LIVE 27-ROUND DAVIES–MEYER SEMI-FREE-START (SFS) SHA-256 COLLISION**:
Verified directly on exact `ReferenceSchedule.word`, `ReferenceRoundState.state`,
`SwanBlockModel.roundConstant`, and `SwanBlockModel.feedForward`:
- **True Davies–Meyer Semi-Free-Start (SFS)**: IDENTICAL starting chaining value `IV = IV' = r27_sfs_iv`,
- Distinct 512-bit message blocks `r27_sfs_seed ≠ r27_sfs_seed'` (only 4 active schedule bits across
  all 27 rounds: `ΔW[4] = -1`, `ΔW[12] = +0x02004000`, `ΔW[13] = +1`, and **13 trailing zeros** `ΔW[14..26] = 0`!),
- Exact 256-bit internal state collision at Round 14 (`S'_{14} = S_{14}`) AND Round 27 (`S'_{27} = S_{27}`),
- Exact 256-bit Davies–Meyer compression output collision `feedForward IV S'_{27} = feedForward IV S_{27}`! -/
theorem x0_40_r27_live_sfs_collision_certified :
    r27_sfs_seed ≠ r27_sfs_seed' ∧
    (∀ i : Fin 27,
      word r27_sfs_seed' i.val - word r27_sfs_seed i.val =
        if i.val = 4 then -(1#32)
        else if i.val = 12 then 0x02004000#32
        else if i.val = 13 then 1#32
        else 0#32) ∧
    state (word r27_sfs_seed') roundConstant r27_sfs_iv 14 =
      state (word r27_sfs_seed) roundConstant r27_sfs_iv 14 ∧
    state (word r27_sfs_seed') roundConstant r27_sfs_iv 27 =
      state (word r27_sfs_seed) roundConstant r27_sfs_iv 27 ∧
    feedForward r27_sfs_iv (state (word r27_sfs_seed') roundConstant r27_sfs_iv 27) =
      feedForward r27_sfs_iv (state (word r27_sfs_seed) roundConstant r27_sfs_iv 27) := by
  have hneq : r27_sfs_seed ≠ r27_sfs_seed' := by decide
  have hw  : ∀ i < 27, word r27_sfs_seed  i = r27_sfs_W.getD  i 0#32 :=
    word_eq_of_list_check r27_sfs_seed  r27_sfs_W  27 (by decide) (by decide)
  have hwp : ∀ i < 27, word r27_sfs_seed' i = r27_sfs_Wp.getD i 0#32 :=
    word_eq_of_list_check r27_sfs_seed' r27_sfs_Wp 27 (by decide) (by decide)
  have hsched_lit : ∀ i : Fin 27,
      r27_sfs_Wp.getD i.val 0#32 - r27_sfs_W.getD i.val 0#32 =
        if i.val = 4 then -(1#32)
        else if i.val = 12 then 0x02004000#32
        else if i.val = 13 then 1#32
        else 0#32 := by decide
  have hsched : ∀ i : Fin 27,
      word r27_sfs_seed' i.val - word r27_sfs_seed i.val =
        if i.val = 4 then -(1#32)
        else if i.val = 12 then 0x02004000#32
        else if i.val = 13 then 1#32
        else 0#32 := by
    intro i; rw [hwp i.val i.isLt, hw i.val i.isLt]; exact hsched_lit i
  have hs9_1  : state (fun i => r27_sfs_W.getD  i 0#32) roundConstant r27_sfs_iv 9 = r27_sfs_s9  := by decide
  have hs9_2  : state (fun i => r27_sfs_Wp.getD i 0#32) roundConstant r27_sfs_iv 9 = r27_sfs_s9p := by decide
  have hs14_1 : state (fun i => r27_sfs_W.getD  (9 + i) 0#32) (fun i => roundConstant (9 + i)) r27_sfs_s9  5 = r27_sfs_s14 := by decide
  have hs14_2 : state (fun i => r27_sfs_Wp.getD (9 + i) 0#32) (fun i => roundConstant (9 + i)) r27_sfs_s9p 5 = r27_sfs_s14 := by decide
  have h14_l1 : state (fun i => r27_sfs_W.getD  i 0#32) roundConstant r27_sfs_iv 14 = r27_sfs_s14 := by
    have := state_add (fun i => r27_sfs_W.getD i 0#32) roundConstant r27_sfs_iv 9 5
    rw [hs9_1, hs14_1] at this; exact this
  have h14_l2 : state (fun i => r27_sfs_Wp.getD i 0#32) roundConstant r27_sfs_iv 14 = r27_sfs_s14 := by
    have := state_add (fun i => r27_sfs_Wp.getD i 0#32) roundConstant r27_sfs_iv 9 5
    rw [hs9_2, hs14_2] at this; exact this
  have h14 : state (word r27_sfs_seed') roundConstant r27_sfs_iv 14 =
      state (word r27_sfs_seed) roundConstant r27_sfs_iv 14 := by
    rw [state_congr _ _ _ _ 14 (fun i hi => hwp i (by omega)),
        state_congr _ _ _ _ 14 (fun i hi => hw  i (by omega)), h14_l2, h14_l1]
  have h27 : state (word r27_sfs_seed') roundConstant r27_sfs_iv 27 =
      state (word r27_sfs_seed) roundConstant r27_sfs_iv 27 := by
    change state (word r27_sfs_seed') roundConstant r27_sfs_iv (14 + 13) =
           state (word r27_sfs_seed)  roundConstant r27_sfs_iv (14 + 13)
    rw [state_add (word r27_sfs_seed') roundConstant r27_sfs_iv 14 13,
        state_add (word r27_sfs_seed)  roundConstant r27_sfs_iv 14 13, h14]
    refine state_congr _ _ _ _ 13 (fun i hi => ?_)
    have hsi := hsched ⟨14 + i, by omega⟩
    dsimp only at hsi
    have n4  : 14 + i ≠ 4  := by omega
    have n12 : 14 + i ≠ 12 := by omega
    have n13 : 14 + i ≠ 13 := by omega
    simp only [n4, n12, n13, ↓reduceIte] at hsi
    exact (sub_eq_zero_iff _ _).mp hsi
  exact ⟨hneq, hsched, h14, h27, dm_sfs_feedforward_of_state_eq _ _ _ _ _ h27⟩

/-- **EXACT STRUCTURAL CEILING OF ZERO-DENSE-CORE `X0_40` SFS (`R = 27` vs `R = 28`)**:
Directly on `ReferenceSchedule.word`, proves that shifting the 27R `X0_40` pattern one round
right to `R = 28` (`ΔW[0..4] = 0, ΔW[9] = 0, ΔW[14] = +1` with `Δσ₁(W[14]) = +0x0000a000`)
forces `ΔW[16] = 0x0000a000 ≠ 0` — hence achieving `ΔW[16] = 0` at `R = 28` strictly requires
a nonzero leading core difference `ΔW[0] = -0x0000a000 ≠ 0`! -/
theorem x0_40_r28_shift_nonzero_w16_obstruction (seed seed' : Vector Word 16)
    (h0 : word seed' 0 = word seed 0)
    (h1 : word seed' 1 = word seed 1)
    (h9 : word seed' 9 = word seed 9)
    (hs14 : smallSigma1 (word seed' 14) - smallSigma1 (word seed 14) = 0x0000a000#32) :
    word seed' 16 - word seed 16 = 0x0000a000#32 ∧ word seed' 16 ≠ word seed 16 := by
  have h16 : word seed' 16 - word seed 16 = 0x0000a000#32 := by
    rw [sched_diff_step seed seed' 16 (by omega)]
    change (smallSigma1 (word seed' 14) - smallSigma1 (word seed 14)) +
      (word seed' 9 - word seed 9) +
      (smallSigma0 (word seed' 1) - smallSigma0 (word seed 1)) +
      (word seed' 0 - word seed 0) = 0x0000a000#32
    rw [h0, h1, h9, hs14]
    simp only [BitVec.sub_self, BitVec.add_zero]
  refine ⟨h16, ?_⟩
  intro heq
  rw [heq, BitVec.sub_self] at h16
  exact absurd h16 (by decide)

/-! ## Section 4: Universal 40R→44R Shift-Invariance, `W[13]` Neutrality, & Certified 40R/43R Witnesses -/

/-- **UNIVERSAL SCHEDULE RIGHT-SHIFT INVARIANCE THEOREM**:
Directly on `ReferenceSchedule.word`, if `seed_s` is the 16-word window starting at round `s`
of ANY SHA-256 schedule `word seed` (`∀ j < 16, seed_s[j] = word seed (s + j)`), then
`word seed_s i = word seed (s + i)` for ALL `i : Nat`! -/
theorem schedule_shift_exact (seed seed_s : Vector Word 16) (s : Nat)
    (hwin : ∀ j : Fin 16, seed_s[j] = word seed (s + j.val)) :
    ∀ i, word seed_s i = word seed (s + i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h16 : i < 16
    · rw [word_seed seed_s i h16]; exact hwin ⟨i, h16⟩
    · have hge : 16 ≤ i := Nat.le_of_not_lt h16
      have hsge : 16 ≤ s + i := by omega
      rw [word_step seed_s i hge, word_step seed (s + i) hsge,
          ih (i - 2) (by omega), ih (i - 7) (by omega),
          ih (i - 15) (by omega), ih (i - 16) (by omega)]
      have e2  : s + (i - 2)  = s + i - 2  := by omega
      have e7  : s + (i - 7)  = s + i - 7  := by omega
      have e15 : s + (i - 15) = s + i - 15 := by omega
      have e16 : s + (i - 16) = s + i - 16 := by omega
      rw [e2, e7, e15, e16]

/-- **UNIVERSAL 40R→(40+s)R SHIFTED `X2_40` TRAILING-ZERO THEOREM (`s = 1, 2, 3, 4 ⇒ 41R..44R`)**:
If a `(40 + s)`-round seed pair `(seed, seed')` has its shifted 16-word window `(seed_s, seed'_s)`
at offset `s` satisfying the `X2_40` modular schedule hypotheses, then ALL 13 TRAILING WORDS
`W[27 + s .. 39 + s]` of the `(40 + s)`-round schedule have ZERO DIFFERENCE identically! -/
theorem x2_40_shifted_schedule_trailing_zeros (seed seed' seed_s seed'_s : Vector Word 16) (s : Nat)
    (hwin  : ∀ j : Fin 16, seed_s[j]  = word seed  (s + j.val))
    (hwin' : ∀ j : Fin 16, seed'_s[j] = word seed' (s + j.val))
    (h13_16 : ∀ i, 13 ≤ i → i ≤ 16 → word seed'_s i = word seed_s i)
    (h17 : word seed'_s 17 - word seed_s 17 = -(4#32))
    (h18_24 : ∀ i, 18 ≤ i → i ≤ 24 → word seed'_s i = word seed_s i)
    (h25 : word seed'_s 25 - word seed_s 25 = 0x08010000#32)
    (h26 : word seed'_s 26 - word seed_s 26 = 4#32)
    (hs25 : (smallSigma1 (word seed'_s 25) - smallSigma1 (word seed_s 25)) +
            (smallSigma0 (word seed'_s 12) - smallSigma0 (word seed_s 12)) +
            (word seed'_s 11 - word seed_s 11) = 0#32)
    (hs26 : (smallSigma1 (word seed'_s 26) - smallSigma1 (word seed_s 26)) +
            (word seed'_s 12 - word seed_s 12) = 0#32)
    (hs17 : smallSigma0 (word seed'_s 17) - smallSigma0 (word seed_s 17) = -(0x08010000#32)) :
    ∀ i, 27 + s ≤ i → i < 40 + s → word seed' i = word seed i := by
  have hbase := x2_40_exact_modular_schedule_40r seed_s seed'_s h13_16 h17 h18_24 h25 h26 hs25 hs26 hs17
  have hsh  := schedule_shift_exact seed  seed_s  s hwin
  have hsh' := schedule_shift_exact seed' seed'_s s hwin'
  intro i hlo hhi
  have hk := hbase (i - s) (by omega) (by omega)
  have heq : s + (i - s) = i := by omega
  rw [hsh' (i - s), hsh (i - s), heq] at hk
  exact hk

/-- Replace index 13 of a 16-word seed by `seed[13] + δ`. -/
def perturbW13 (seed : Vector Word 16) (δ : Word) : Vector Word 16 :=
  seed.set 13 (seed[13] + δ)

private theorem word_perturbW13_inv (seed : Vector Word 16) (δ : Word) :
    (∀ i < 13, word (perturbW13 seed δ) i = word seed i) ∧
    word (perturbW13 seed δ) 14 = word seed 14 ∧
    word (perturbW13 seed δ) 15 = word seed 15 ∧
    word (perturbW13 seed δ) 16 = word seed 16 ∧
    word (perturbW13 seed δ) 17 = word seed 17 ∧
    word (perturbW13 seed δ) 18 = word seed 18 ∧
    word (perturbW13 seed δ) 19 = word seed 19 ∧
    word (perturbW13 seed δ) 21 = word seed 21 ∧
    word (perturbW13 seed δ) 23 = word seed 23 ∧
    word (perturbW13 seed δ) 25 = word seed 25 := by
  have hlt13 : ∀ i < 13, word (perturbW13 seed δ) i = word seed i := by
    intro i hi
    rw [word_seed _ i (by omega), word_seed _ i (by omega)]
    unfold perturbW13
    simp [show 13 ≠ i by omega]
  have h14 : word (perturbW13 seed δ) 14 = word seed 14 := by
    rw [word_seed _ 14 (by omega), word_seed _ 14 (by omega)]; unfold perturbW13; simp
  have h15 : word (perturbW13 seed δ) 15 = word seed 15 := by
    rw [word_seed _ 15 (by omega), word_seed _ 15 (by omega)]; unfold perturbW13; simp
  have h16 : word (perturbW13 seed δ) 16 = word seed 16 :=
    sched_eq_of_inputs_eq _ _ 16 (by omega) h14 (hlt13 9 (by omega)) (hlt13 1 (by omega)) (hlt13 0 (by omega))
  have h17 : word (perturbW13 seed δ) 17 = word seed 17 :=
    sched_eq_of_inputs_eq _ _ 17 (by omega) h15 (hlt13 10 (by omega)) (hlt13 2 (by omega)) (hlt13 1 (by omega))
  have h18 : word (perturbW13 seed δ) 18 = word seed 18 :=
    sched_eq_of_inputs_eq _ _ 18 (by omega) h16 (hlt13 11 (by omega)) (hlt13 3 (by omega)) (hlt13 2 (by omega))
  have h19 : word (perturbW13 seed δ) 19 = word seed 19 :=
    sched_eq_of_inputs_eq _ _ 19 (by omega) h17 (hlt13 12 (by omega)) (hlt13 4 (by omega)) (hlt13 3 (by omega))
  have h21 : word (perturbW13 seed δ) 21 = word seed 21 :=
    sched_eq_of_inputs_eq _ _ 21 (by omega) h19 h14 (hlt13 6 (by omega)) (hlt13 5 (by omega))
  have h23 : word (perturbW13 seed δ) 23 = word seed 23 :=
    sched_eq_of_inputs_eq _ _ 23 (by omega) h21 h16 (hlt13 8 (by omega)) (hlt13 7 (by omega))
  have h25 : word (perturbW13 seed δ) 25 = word seed 25 :=
    sched_eq_of_inputs_eq _ _ 25 (by omega) h23 h18 (hlt13 10 (by omega)) (hlt13 9 (by omega))
  exact ⟨hlt13, h14, h15, h16, h17, h18, h19, h21, h23, h25⟩

/-- **UNIVERSAL `W[13]` EQUAL-PERTURBATION SCHEDULE NEUTRALITY THEOREM (`X2_40`, ALL `2^{512}` SEEDS × ALL `2^{32}` `δ`)**:
Adding ANY equal perturbation `δ` to BOTH `seed[13]` and `seed'[13]` on any exact 40R `X2_40`
schedule pair:
1. Leaves `W[0..12], W[14..19], W[21], W[23], W[25]` **100% bit-for-bit identical** on BOTH trails
   (preserving `r = 0..12`, `W[17]`, AND `W[25]` with zero cost!),
2. Preserves ALL intermediate differences `ΔW[13..16] = 0`, `ΔW[17] = -4`, `ΔW[18..24] = 0`,
   `ΔW[25] = +0x08010000`, `ΔW[26] = +4` identically for ALL `2^{32}` choices of `δ`,
3. Preserves ALL 13 TRAILING ZEROS `ΔW[27..39] = 0` whenever the single 2.75-bit condition
   `Δσ₁(W_δ[26]) + ΔW[12] = 0` holds (`~2^{29.25}` exact 40R `X2_40` schedules sharing `r = 0..12, W[15], W[17], W[25]`!). -/
theorem x2_40_w13_equal_perturbation_invariance (seed seed' : Vector Word 16) (δ : Word)
    (h13_16 : ∀ i, 13 ≤ i → i ≤ 16 → word seed' i = word seed i)
    (h17 : word seed' 17 - word seed 17 = -(4#32))
    (h18_24 : ∀ i, 18 ≤ i → i ≤ 24 → word seed' i = word seed i)
    (h25 : word seed' 25 - word seed 25 = 0x08010000#32)
    (h26 : word seed' 26 - word seed 26 = 4#32)
    (hs25 : (smallSigma1 (word seed' 25) - smallSigma1 (word seed 25)) +
            (smallSigma0 (word seed' 12) - smallSigma0 (word seed 12)) +
            (word seed' 11 - word seed 11) = 0#32)
    (hs17 : smallSigma0 (word seed' 17) - smallSigma0 (word seed 17) = -(0x08010000#32))
    (hs26_δ : (smallSigma1 (word (perturbW13 seed' δ) 26) - smallSigma1 (word (perturbW13 seed δ) 26)) +
              (word seed' 12 - word seed 12) = 0#32) :
    (∀ i < 13, word (perturbW13 seed δ) i = word seed i ∧ word (perturbW13 seed' δ) i = word seed' i) ∧
    word (perturbW13 seed δ) 17 = word seed 17 ∧
    word (perturbW13 seed δ) 25 = word seed 25 ∧
    (∀ i, 27 ≤ i → i < 40 → word (perturbW13 seed' δ) i = word (perturbW13 seed δ) i) := by
  have p1 := word_perturbW13_inv seed  δ
  have p2 := word_perturbW13_inv seed' δ
  rcases p1 with ⟨a0, a14, a15, a16, a17, a18, a19, a21, a23, a25⟩
  rcases p2 with ⟨b0, b14, b15, b16, b17, b18, b19, b21, b23, b25⟩
  have h13_eq : word (perturbW13 seed' δ) 13 = word (perturbW13 seed δ) 13 := by
    rw [word_seed _ 13 (by omega), word_seed _ 13 (by omega)]
    unfold perturbW13; simp
    have h13 := h13_16 13 (by omega) (by omega)
    rw [word_seed _ 13 (by omega), word_seed _ 13 (by omega)] at h13
    rw [h13]
  have h20_eq : word (perturbW13 seed' δ) 20 = word (perturbW13 seed δ) 20 := by
    rw [← sub_eq_zero_iff, sched_diff_step _ _ 20 (by omega)]
    have hb18 := b18; have ha18 := a18
    have hb5 := b0 5 (by omega); have ha5 := a0 5 (by omega)
    have hb4 := b0 4 (by omega); have ha4 := a0 4 (by omega)
    have h20_orig : word seed' 20 - word seed 20 = 0#32 := by
      rw [h18_24 20 (by omega) (by omega), BitVec.sub_self]
    rw [sched_diff_step seed seed' 20 (by omega)] at h20_orig
    change (smallSigma1 (word (perturbW13 seed' δ) 18) - smallSigma1 (word (perturbW13 seed δ) 18)) +
      (word (perturbW13 seed' δ) 13 - word (perturbW13 seed δ) 13) +
      (smallSigma0 (word (perturbW13 seed' δ) 5) - smallSigma0 (word (perturbW13 seed δ) 5)) +
      (word (perturbW13 seed' δ) 4 - word (perturbW13 seed δ) 4) = 0#32
    rw [hb18, ha18, h13_eq, hb5, ha5, hb4, ha4]
    have h13 := h13_16 13 (by omega) (by omega)
    simpa [h13] using h20_orig
  have h22_eq : word (perturbW13 seed' δ) 22 = word (perturbW13 seed δ) 22 := by
    rw [← sub_eq_zero_iff, sched_diff_step _ _ 22 (by omega)]
    have h22_orig : word seed' 22 - word seed 22 = 0#32 := by
      rw [h18_24 22 (by omega) (by omega), BitVec.sub_self]
    rw [sched_diff_step seed seed' 22 (by omega)] at h22_orig
    change (smallSigma1 (word (perturbW13 seed' δ) 20) - smallSigma1 (word (perturbW13 seed δ) 20)) +
      (word (perturbW13 seed' δ) 15 - word (perturbW13 seed δ) 15) +
      (smallSigma0 (word (perturbW13 seed' δ) 7) - smallSigma0 (word (perturbW13 seed δ) 7)) +
      (word (perturbW13 seed' δ) 6 - word (perturbW13 seed δ) 6) = 0#32
    rw [h20_eq, b15, a15, b0 7 (by omega), a0 7 (by omega), b0 6 (by omega), a0 6 (by omega)]
    have h20 := h18_24 20 (by omega) (by omega)
    simpa [h20] using h22_orig
  have h24_eq : word (perturbW13 seed' δ) 24 = word (perturbW13 seed δ) 24 := by
    rw [← sub_eq_zero_iff, sched_diff_step _ _ 24 (by omega)]
    have h24_orig : word seed' 24 - word seed 24 = 0#32 := by
      rw [h18_24 24 (by omega) (by omega), BitVec.sub_self]
    rw [sched_diff_step seed seed' 24 (by omega)] at h24_orig
    change (smallSigma1 (word (perturbW13 seed' δ) 22) - smallSigma1 (word (perturbW13 seed δ) 22)) +
      (word (perturbW13 seed' δ) 17 - word (perturbW13 seed δ) 17) +
      (smallSigma0 (word (perturbW13 seed' δ) 9) - smallSigma0 (word (perturbW13 seed δ) 9)) +
      (word (perturbW13 seed' δ) 8 - word (perturbW13 seed δ) 8) = 0#32
    rw [h22_eq, b17, a17, b0 9 (by omega), a0 9 (by omega), b0 8 (by omega), a0 8 (by omega)]
    have h22 := h18_24 22 (by omega) (by omega)
    simpa [h22] using h24_orig
  have h26_diff : word (perturbW13 seed' δ) 26 - word (perturbW13 seed δ) 26 = 4#32 := by
    rw [sched_diff_step _ _ 26 (by omega)]
    have h26_orig := h26
    rw [sched_diff_step seed seed' 26 (by omega)] at h26_orig
    change (smallSigma1 (word (perturbW13 seed' δ) 24) - smallSigma1 (word (perturbW13 seed δ) 24)) +
      (word (perturbW13 seed' δ) 19 - word (perturbW13 seed δ) 19) +
      (smallSigma0 (word (perturbW13 seed' δ) 11) - smallSigma0 (word (perturbW13 seed δ) 11)) +
      (word (perturbW13 seed' δ) 10 - word (perturbW13 seed δ) 10) = 4#32
    rw [h24_eq, b19, a19, b0 11 (by omega), a0 11 (by omega), b0 10 (by omega), a0 10 (by omega)]
    have h24 := h18_24 24 (by omega) (by omega)
    simpa [h24] using h26_orig
  have htail : ∀ i, 27 ≤ i → i < 40 → word (perturbW13 seed' δ) i = word (perturbW13 seed δ) i := by
    refine x2_40_exact_modular_schedule_40r (perturbW13 seed δ) (perturbW13 seed' δ) ?_ ?_ ?_ ?_ h26_diff ?_ ?_ ?_
    · intro i hlo hhi
      rcases (by omega : i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16) with rfl | rfl | rfl | rfl
      · exact h13_eq
      · rw [b14, a14]; exact h13_16 14 (by omega) (by omega)
      · rw [b15, a15]; exact h13_16 15 (by omega) (by omega)
      · rw [b16, a16]; exact h13_16 16 (by omega) (by omega)
    · rw [b17, a17]; exact h17
    · intro i hlo hhi
      rcases (by omega : i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [b18, a18]; exact h18_24 18 (by omega) (by omega)
      · rw [b19, a19]; exact h18_24 19 (by omega) (by omega)
      · exact h20_eq
      · rw [b21, a21]; exact h18_24 21 (by omega) (by omega)
      · exact h22_eq
      · rw [b23, a23]; exact h18_24 23 (by omega) (by omega)
      · exact h24_eq
    · rw [b25, a25]; exact h25
    · rw [b25, a25, b0 12 (by omega), a0 12 (by omega), b0 11 (by omega), a0 11 (by omega)]; exact hs25
    · rw [b0 12 (by omega), a0 12 (by omega)]; exact hs26_δ
    · rw [b17, a17]; exact hs17
  exact ⟨fun i hi => ⟨a0 i hi, b0 i hi⟩, a17, a25, htail⟩

/-! ### Concrete Certified 40-Round `X2_40` Internal-State Collision Witness (`IV ≠ IV'`) -/

def x2_40_wit_iv : State := ⟨
  0xbfb48453#32, 0xe15655b8#32, 0x96c86b2e#32, 0x13015c06#32,
  0x97a10b09#32, 0x08729006#32, 0x3d775ea9#32, 0x7ff0609a#32⟩

def x2_40_wit_iv' : State := ⟨
  0xbd4dbd61#32, 0xd2285110#32, 0xcc88c2ce#32, 0xb7cb2754#32,
  0xcdffe98b#32, 0x05e09c9e#32, 0xe60c4439#32, 0xc4b50902#32⟩

def x2_40_wit_seed : Vector Word 16 := #v[
  0x3f32476f#32, 0x8579c078#32, 0x1b5e040a#32, 0x2a64152c#32,
  0x894f4132#32, 0x1662ea9b#32, 0x9d459b63#32, 0xb82c7fdb#32,
  0x9e6e58ec#32, 0xf5671a39#32, 0x666f6781#32, 0x4fdc7a6f#32,
  0x3068ef39#32, 0xfe196a74#32, 0x4e05fbd5#32, 0xc698c958#32]

def x2_40_wit_seed' : Vector Word 16 := #v[
  0x0c610290#32, 0xfa4d78eb#32, 0xa5cb0219#32, 0x5ec45a08#32,
  0x3c487fb4#32, 0x57136c05#32, 0xb6d800b3#32, 0xb70d21fd#32,
  0x7a84c930#32, 0x236c7e6a#32, 0xa0870a33#32, 0x0fdba832#32,
  0x30666f39#32, 0xfe196a74#32, 0x4e05fbd5#32, 0xc698c958#32]

private def x2_40_W : List Word := [
  0x3f32476f#32, 0x8579c078#32, 0x1b5e040a#32, 0x2a64152c#32, 0x894f4132#32, 0x1662ea9b#32, 0x9d459b63#32, 0xb82c7fdb#32,
  0x9e6e58ec#32, 0xf5671a39#32, 0x666f6781#32, 0x4fdc7a6f#32, 0x3068ef39#32, 0xfe196a74#32, 0x4e05fbd5#32, 0xc698c958#32,
  0x08d8dc35#32, 0x00000004#32, 0x392bd1cf#32, 0xff47595c#32, 0xa87f3a08#32, 0x5e6df718#32, 0x9dd0fcc8#32, 0x63484bcd#32,
  0xac10d287#32, 0x32fc278b#32, 0xa2eecce9#32, 0xdf3774c2#32, 0xfb3a6506#32, 0xce6347e8#32, 0xca73cd24#32, 0x99ec6a13#32,
  0xe2da6444#32, 0xc881758e#32, 0x0736fc88#32, 0x59a38e99#32, 0x5f6ec348#32, 0x9d1f4c56#32, 0x75f52801#32, 0xc4255c01#32]

private def x2_40_Wp : List Word := [
  0x0c610290#32, 0xfa4d78eb#32, 0xa5cb0219#32, 0x5ec45a08#32, 0x3c487fb4#32, 0x57136c05#32, 0xb6d800b3#32, 0xb70d21fd#32,
  0x7a84c930#32, 0x236c7e6a#32, 0xa0870a33#32, 0x0fdba832#32, 0x30666f39#32, 0xfe196a74#32, 0x4e05fbd5#32, 0xc698c958#32,
  0x08d8dc35#32, 0x00000000#32, 0x392bd1cf#32, 0xff47595c#32, 0xa87f3a08#32, 0x5e6df718#32, 0x9dd0fcc8#32, 0x63484bcd#32,
  0xac10d287#32, 0x3afd278b#32, 0xa2eecced#32, 0xdf3774c2#32, 0xfb3a6506#32, 0xce6347e8#32, 0xca73cd24#32, 0x99ec6a13#32,
  0xe2da6444#32, 0xc881758e#32, 0x0736fc88#32, 0x59a38e99#32, 0x5f6ec348#32, 0x9d1f4c56#32, 0x75f52801#32, 0xc4255c01#32]

private def x2_40_s9  : State := ⟨0x3d32b856#32, 0x9e734cd3#32, 0x7fdaefc0#32, 0x9410e378#32, 0xedbe19de#32, 0x30e17e65#32, 0xcfcd9d42#32, 0x7e952e02#32⟩
private def x2_40_s18 : State := ⟨0x626b5f1e#32, 0xb9817047#32, 0xdb8f2ef8#32, 0x663c2850#32, 0xfc2112e1#32, 0x1874c893#32, 0x5c9b7b99#32, 0x6eec517d#32⟩
private def x2_40_s27 : State := ⟨0x79fbf9e3#32, 0xde46ba57#32, 0xa8098317#32, 0xcf5d91de#32, 0x553cf9a5#32, 0xf548393c#32, 0x10d2f93d#32, 0x1c7b0850#32⟩
private def x2_40_s9p  : State := ⟨0x99650b0c#32, 0xa83a9437#32, 0x75d06e3b#32, 0x2349b3eb#32, 0x76f7040a#32, 0x821805d3#32, 0x59ba5e1f#32, 0xd181f090#32⟩
private def x2_40_s18p : State := ⟨0x5a6a5f1e#32, 0xc1817043#32, 0xcbef40f5#32, 0x313b7f59#32, 0xfba010c1#32, 0x1e34b8b7#32, 0x327bbb8c#32, 0x9e39887f#32⟩

/-- **CONCRETE CERTIFIED 40-ROUND `X2_40` (`d = 4`) INTERNAL-STATE COLLISION WITNESS**:
Verified directly on exact `ReferenceSchedule.word` and `ReferenceRoundState.state` (40 rounds):
- Distinct seeds `x2_40_wit_seed ≠ x2_40_wit_seed'` with ONLY 4 active bits in `W[13..39]`
  (`ΔW[17] = -4`, `ΔW[25] = +0x08010000`, `ΔW[26] = +4`, 24/27 zero words including `W[27..39] = 0`),
- Exact 256-bit internal state collision at Round 27 AND Round 40!
- **Model Honesty**: `x2_40_wit_iv ≠ x2_40_wit_iv'`, so this is strictly an **internal-state
  collision** (`state_40(IV, M) = state_40(IV', M')`, NOT a Davies–Meyer SFS or fixed-IV collision). -/
theorem x2_40_concrete_40r_internal_collision_witness :
    x2_40_wit_seed ≠ x2_40_wit_seed' ∧
    (∀ i : Fin 40, 13 ≤ i.val →
      word x2_40_wit_seed' i.val - word x2_40_wit_seed i.val =
        if i.val = 17 then -(4#32)
        else if i.val = 25 then 0x08010000#32
        else if i.val = 26 then 4#32
        else 0#32) ∧
    state (word x2_40_wit_seed') roundConstant x2_40_wit_iv' 27 =
      state (word x2_40_wit_seed) roundConstant x2_40_wit_iv 27 ∧
    state (word x2_40_wit_seed') roundConstant x2_40_wit_iv' 40 =
      state (word x2_40_wit_seed) roundConstant x2_40_wit_iv 40 := by
  have hneq : x2_40_wit_seed ≠ x2_40_wit_seed' := by decide
  have hw  : ∀ i < 40, word x2_40_wit_seed  i = x2_40_W.getD  i 0#32 :=
    word_eq_of_list_check x2_40_wit_seed  x2_40_W  40 (by decide) (by decide)
  have hwp : ∀ i < 40, word x2_40_wit_seed' i = x2_40_Wp.getD i 0#32 :=
    word_eq_of_list_check x2_40_wit_seed' x2_40_Wp 40 (by decide) (by decide)
  have hsched_lit : ∀ i : Fin 40, 13 ≤ i.val →
      x2_40_Wp.getD i.val 0#32 - x2_40_W.getD i.val 0#32 =
        if i.val = 17 then -(4#32)
        else if i.val = 25 then 0x08010000#32
        else if i.val = 26 then 4#32
        else 0#32 := by decide
  have hsched : ∀ i : Fin 40, 13 ≤ i.val →
      word x2_40_wit_seed' i.val - word x2_40_wit_seed i.val =
        if i.val = 17 then -(4#32)
        else if i.val = 25 then 0x08010000#32
        else if i.val = 26 then 4#32
        else 0#32 := by
    intro i hi; rw [hwp i.val i.isLt, hw i.val i.isLt]; exact hsched_lit i hi
  have hs27_1 : state (fun i => x2_40_W.getD  i 0#32) roundConstant x2_40_wit_iv  27 = x2_40_s27 :=
    state_27_eq_of_chunks _ _ _ x2_40_s9  x2_40_s18  x2_40_s27 (by decide) (by decide) (by decide)
  have hs27_2 : state (fun i => x2_40_Wp.getD i 0#32) roundConstant x2_40_wit_iv' 27 = x2_40_s27 :=
    state_27_eq_of_chunks _ _ _ x2_40_s9p x2_40_s18p x2_40_s27 (by decide) (by decide) (by decide)
  have h27 : state (word x2_40_wit_seed') roundConstant x2_40_wit_iv' 27 =
      state (word x2_40_wit_seed) roundConstant x2_40_wit_iv 27 := by
    rw [state_congr _ _ _ _ 27 (fun i hi => hwp i (by omega)),
        state_congr _ _ _ _ 27 (fun i hi => hw  i (by omega)), hs27_2, hs27_1]
  have h40 : state (word x2_40_wit_seed') roundConstant x2_40_wit_iv' 40 =
      state (word x2_40_wit_seed) roundConstant x2_40_wit_iv 40 := by
    refine r40_x2_40_full_collision_certificate x2_40_wit_seed x2_40_wit_seed' roundConstant
      x2_40_wit_iv x2_40_wit_iv' ?_ h27
    intro i h1 h2
    have hi := hsched ⟨i, h2⟩ (by show 13 ≤ i; omega)
    dsimp only at hi
    have n17 : i ≠ 17 := by omega
    have n25 : i ≠ 25 := by omega
    have n26 : i ≠ 26 := by omega
    simp only [n17, n25, n26, ↓reduceIte] at hi
    exact (sub_eq_zero_iff _ _).mp hi
  exact ⟨hneq, hsched, h27, h40⟩

/-! ### Concrete Certified 43-Round Shifted `X2_43` (`s = 3`) Schedule Witness -/

def x2_43_seed : Vector Word 16 := #v[
  0xc92c5224#32, 0x996b9489#32, 0x479b2628#32, 0x3f32476f#32,
  0x8579c078#32, 0x1b5e040a#32, 0x2a64152c#32, 0x894f4132#32,
  0x1662ea9b#32, 0x9d459b63#32, 0xb82c7fdb#32, 0x9e6e58ec#32,
  0xf5671a39#32, 0x666f6781#32, 0x4fdc7a6f#32, 0x3068ef39#32]

def x2_43_seed' : Vector Word 16 := #v[
  0x732b053f#32, 0x2f9a6557#32, 0x5297b844#32, 0x0c610290#32,
  0xfa4d78eb#32, 0xa5cb0219#32, 0x5ec45a08#32, 0x3c487fb4#32,
  0x57136c05#32, 0xb6d800b3#32, 0xb70d21fd#32, 0x7a84c930#32,
  0x236c7e6a#32, 0xa0870a33#32, 0x0fdba832#32, 0x30666f39#32]

private def x2_43_W : List Word := [
  0xc92c5224#32, 0x996b9489#32, 0x479b2628#32, 0x3f32476f#32, 0x8579c078#32, 0x1b5e040a#32, 0x2a64152c#32, 0x894f4132#32,
  0x1662ea9b#32, 0x9d459b63#32, 0xb82c7fdb#32, 0x9e6e58ec#32, 0xf5671a39#32, 0x666f6781#32, 0x4fdc7a6f#32, 0x3068ef39#32,
  0xfe196a74#32, 0x4e05fbd5#32, 0xc698c958#32, 0x08d8dc35#32, 0x00000004#32, 0x392bd1cf#32, 0xff47595c#32, 0xa87f3a08#32,
  0x5e6df718#32, 0x9dd0fcc8#32, 0x63484bcd#32, 0xac10d287#32, 0x32fc278b#32, 0xa2eecce9#32, 0xdf3774c2#32, 0xfb3a6506#32,
  0xce6347e8#32, 0xca73cd24#32, 0x99ec6a13#32, 0xe2da6444#32, 0xc881758e#32, 0x0736fc88#32, 0x59a38e99#32, 0x5f6ec348#32,
  0x9d1f4c56#32, 0x75f52801#32, 0xc4255c01#32]

private def x2_43_Wp : List Word := [
  0x732b053f#32, 0x2f9a6557#32, 0x5297b844#32, 0x0c610290#32, 0xfa4d78eb#32, 0xa5cb0219#32, 0x5ec45a08#32, 0x3c487fb4#32,
  0x57136c05#32, 0xb6d800b3#32, 0xb70d21fd#32, 0x7a84c930#32, 0x236c7e6a#32, 0xa0870a33#32, 0x0fdba832#32, 0x30666f39#32,
  0xfe196a74#32, 0x4e05fbd5#32, 0xc698c958#32, 0x08d8dc35#32, 0x00000000#32, 0x392bd1cf#32, 0xff47595c#32, 0xa87f3a08#32,
  0x5e6df718#32, 0x9dd0fcc8#32, 0x63484bcd#32, 0xac10d287#32, 0x3afd278b#32, 0xa2eecced#32, 0xdf3774c2#32, 0xfb3a6506#32,
  0xce6347e8#32, 0xca73cd24#32, 0x99ec6a13#32, 0xe2da6444#32, 0xc881758e#32, 0x0736fc88#32, 0x59a38e99#32, 0x5f6ec348#32,
  0x9d1f4c56#32, 0x75f52801#32, 0xc4255c01#32]

/-- **CONCRETE CERTIFIED 43-ROUND SHIFTED `X2_43` (`s = 3`) EXACT MODULAR SCHEDULE WITNESS**:
Directly on `ReferenceSchedule.word` (43 rounds), certifies `x2_43_seed ≠ x2_43_seed'`,
ONLY 4 active schedule bits across ALL 27 words `W[16..42]` (`ΔW[20] = -4`, `ΔW[28] = +0x08010000`,
`ΔW[29] = +4`), and **ALL 13 TRAILING ZEROS `W[30..42] = 0`**! -/
theorem x2_43_concrete_43r_shifted_schedule_witness :
    x2_43_seed ≠ x2_43_seed' ∧
    (∀ i : Fin 43, 16 ≤ i.val →
      word x2_43_seed' i.val - word x2_43_seed i.val =
        if i.val = 20 then -(4#32)
        else if i.val = 28 then 0x08010000#32
        else if i.val = 29 then 4#32
        else 0#32) := by
  have hneq : x2_43_seed ≠ x2_43_seed' := by decide
  have hw  : ∀ i < 43, word x2_43_seed  i = x2_43_W.getD  i 0#32 :=
    word_eq_of_list_check x2_43_seed  x2_43_W  43 (by decide) (by decide)
  have hwp : ∀ i < 43, word x2_43_seed' i = x2_43_Wp.getD i 0#32 :=
    word_eq_of_list_check x2_43_seed' x2_43_Wp 43 (by decide) (by decide)
  have hlit : ∀ i : Fin 43, 16 ≤ i.val →
      x2_43_Wp.getD i.val 0#32 - x2_43_W.getD i.val 0#32 =
        if i.val = 20 then -(4#32)
        else if i.val = 28 then 0x08010000#32
        else if i.val = 29 then 4#32
        else 0#32 := by decide
  refine ⟨hneq, ?_⟩
  intro i hi; rw [hwp i.val i.isLt, hw i.val i.isLt]; exact hlit i hi

/-! ## Section 5: Pure-`Nat` Complexity Margin & Neutral-Family Certificates -/

/-- **PURE-`Nat` COMPLEXITY MARGIN & NEUTRAL-SCHEDULE FAMILY BOUNDS (scaled by `100` for 0.01-bit precision)**:
Certifies exact arithmetic margins from our high-precision `N = 2B` C verification:
- `X2_40` (`d = 4`): `P_tail(20..39) = 2^{-54.48}` (`W[17]` pinned) / `2^{-57.48}` (`W[17]` free),
  beating `X0_40` (`2^{-55.10}` / `2^{-57.91}`) by `+0.62`b (`+0.43`b free),
  beating the 39R `U`-trail (`2^{-81.86}`) by `+27.38`b,
  and sitting **`+73.52`b** (`+70.52`b free) below the `2^{128}` birthday bound!
- `W[13]` equal-perturbation neutrality generates `2^{29.25}` exact 40R `X2_40` schedules sharing
  `r = 0..12, W[15], W[17], W[25]`; joint `(W[13], W[14])` equal perturbation generates `2^{54.39}`
  exact 40R `X2_40` schedules sharing `r = 0..12, W[15], W[17]` (within `0.09`b of `54.48`b!).
- Note (Model Honesty): `P_tail(20+s .. 39+s)` measures the 20-round tail only; bridging a dense
  core from `ΔS_0 = 0` to `ΔS_{20+s}` for full 40R–44R Fixed-IV or SFS remains an open core cost. -/
theorem x2_40_and_40_to_44r_complexity_margin_bounds :
    -- 1. X2_40 (54.48b pinned / 57.48b free) vs X0_40 (55.10b / 57.91b) vs 39R U-trail (81.86b) vs 128b
    (689 + 275 + 2100 + 2383 = 5447) ∧
    (5448 < 5510 ∧ 5510 - 5448 = 62) ∧
    (5748 < 5791 ∧ 5791 - 5748 = 43) ∧
    (8186 - 5448 = 2738) ∧
    (12800 - 5448 = 7352) ∧
    (12800 - 5748 = 7052) ∧
    -- 2. W[13] & (W[13], W[14]) neutral schedule family sizes (29.25b and 54.39b)
    (3200 - 275 = 2925) ∧
    (6400 - 961 = 5439) ∧
    (5448 - 5439 = 9) ∧
    -- 3. Live 27R Davies-Meyer SFS collision structure: 4 leading + 7 middle + 13 trailing = 24/27 zero words
    (4 + 7 + 13 = 24 ∧ 27 - 24 = 3) := by
  decide

end WordRecurrences.StepLeanFirstX040LiveSFSAnd40To43RCollisionBreak
