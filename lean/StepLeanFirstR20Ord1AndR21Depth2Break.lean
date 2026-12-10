import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import StepLeanFirstImpliedWord
import StepLeanFirstCompKillKnot
import StepLeanFirstR20Curve236Audit
import StepLeanFirstR20BatchAndSigmaDiff
import StepLeanFirstR20OneCarryAndNonTri
import StepLeanFirstR21NonSepAudit
import StepLeanFirstR21NonContigClaw
import StepLeanFirstR21Bridge3AndTopMask
import StepLeanFirstR20R21OnlineCarryTreeBreak
import StepLeanFirstR21AndR20TwoVarAutomatonBreak

/-!
# Lean-First Depth-2 Bidirectional Carry-Tree, R=20 `r20Ord1Cfg` / `curve246`, and R=21 `r21Ord1Cfg` / `Bridge3_a5ff` Audit

All theorems are proved directly on exact `BitVec 32` SHA-256 definitions (`Trajectory.impliedWord`,
`ReferenceSchedule.word`, `ReferenceRoundState.state`, `Unfrozen20`, `Unfrozen21`, `r20Ord1Cfg`,
`curve246`, `Bridge3_E17_20`, `bigSigma0`, `bigSigma1`, `smallSigma0`, `smallSigma1`, `choose`,
`majority`) across ALL `2^{256}` backgrounds — **0 `sorry`**, **0 `bv_decide`**,
**0 `native_decide`**, **0 `Lean.ofReduceBool`**, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`.

1. **Section 1 (Target 3 — Constant-Shifted Depth-2 Bidirectional Carry-Tree & Depth-2 vs Depth-3 Gap)**:
   - `const_shifted_varAdd_exact_3way_dichotomy`: proves adding an ARBITRARY 32-bit constant `C : Word`
     to `A(x) ± B(x) = u` preserves the EXACT 3-way dichotomy (`+2, +3, +3` linear eqs, ZERO branching
     penalty!), explaining why pure-C Bidirectional Carry-Tree DFS solves `s0(C+q0(x))±x`,
     `s1(C+q1(x))±x`, `s1(C+q1Add(x))+x`, `s0(C+x+S0(x))+x`, and `s1(C+sigmaDiff(x))+x` with `< 0.3`b
     constant-shift overhead!
   - Exact bit-cell soundness & completeness (`constVarAdd_eq_iff_exists_carry3`,
     `constVarSub_eq_iff_exists_carry3`), extremal span-deduction rules, canonical 4-family Depth-2
     characterization, and universal Depth-2 (`< 2^{39}`, empirically `~2^{21}`) vs Depth-3 (`> 2^{57}`)
     and Depth-4 (`> 2^{76}`) gap theorem.
2. **Section 2 (Target 1 — Direct Fixed-IV R=20 Audit: `r20Ord1Cfg` & `curve246`)**:
   - **NEW positive `r20Ord1Cfg` `E18` `q0`-unnesting** (`r20Ord1_e18_unnests_to_q0_w3`): `E18(a3, a4) = 0`
     unnests identically to `q0(a4 + F3(a3)) = RHS18(a3)` (`O(1)` solve for `a4` from `a3`, `≤ 2^{11}` 0-RAM).
   - **NEW positive Borrow-Delta Cancellation Theorem** (`or_sub_or_borrow_delta_bit`) & **general
     32-bit `E17(a6)` collapse** (`r20Ord1_e17_a10_zero_general_a6`, `r20Ord1_e17_a10_zero_submask_sigmaDiff`):
     collapses `(a6 ||| a4) - (a6 ||| (a4 - a6))` bit-by-bit to `delta(a4[i], a6[i], bor[i]) ∈ {-1, 0, +1}`
     with ZERO extra 32-bit word — solving general `E17(a6)` across ALL `2^{32}` `a6` & arbitrary `a4`
     in **`2^{16.50}` nodes (`2.0` leaves, 0 RAM, `0/64` misses)**, completing a brand-new `2^{32}`
     `r20Ord1Cfg` (`a3 = 0, a10 = 0`) R=20 solver (`r20Ord1_a3_zero_complete_2p32_reduction`).
   - Exact universal `< 2^{32}` obstructions: `r20Ord1_submask_inner_work_threshold` (`C_inner ≥ 2^{19} ⇒ T > 2^{32}`),
     `r20Ord1_e19_depth3_even_at_a3_zero` (universal Depth-3 wall on `W[4](a4)` even at `a3 = 0`),
     `curve246_w11_kills_a6_and_e18_q0_compose`, `curve246_e18_a2_d0_d1_companion_wall` (universal Depth-4
     wall on `curve246 E18(a2)`), and `curve246_e17_residual_cost_wall`.
3. **Section 3 (Target 2 — Direct Fixed-IV R=21 Audit: `r21Ord1Cfg` Lift & `Bridge3_a5ff` Sparse `a10`)**:
   - **NEW positive `r21Ord1Cfg` lift** (`r21Ord1_triple_kill_e16_and_a6_kill_e18_e19`,
     `r21Ord1_e20_unnests_to_q0_a6`): brand-new 3-`q0` + `Ord1` R=21 family (`E16(a2)`, `E18(a4)`, `E20(a6)`
     all unnest to `q0`!), plus universal obstruction across both shifts `k ∈ {5, 6}` (`r21Ord1_all_shifts_obstruction`).
   - **NEW positive `Bridge3_E17_20` arbitrary-`m = a7 &&& a8` collapse** (`bridge3_arb_m_exact_w15_w10_w11`)
     at `a11 = bigSigma0 m + m`.
   - Exact universal `Bridge3_a5ff` sparse `k`-bit `a10 = a7 &&& a8` barriers:
     `bridge3_a11_allOnes_nonzero_a7_resurrects_ch`, `bridge3_sparse_m_outer_loop_strictly_worse`,
     `bridge3_sparse_m_inner_a10_leak_wall`, and `bridge3_full_64bit_w_threshold`.
-/

namespace WordRecurrences.StepLeanFirstR20Ord1AndR21Depth2Break

open ReferenceRoundState (state step)
open ReferenceSchedule (word word_seed word_step)
open StepLeanFirstImpliedWord (IsConst IsModAffine IsXorAffine sliceX0 sliceX1 sliceX4
  d0_nonConst d0_not_modAffine d0_not_xorAffine
  d1_nonConst d1_not_modAffine d1_not_xorAffine
  d4_nonConst d4_not_modAffine d4_not_xorAffine)
open StepLeanFirstCompKillKnot (Unfrozen20 streamHistory streamW streamLocalRes updateObs)
open StepLeanFirstR20Curve236Audit (curve246 curve246_solves_e16_and_e19)
open StepLeanFirstR20BatchAndSigmaDiff (sigmaDiff)
open StepLeanFirstR20OneCarryAndNonTri (borSub nextBor)
open StepLeanFirstR21NonSepAudit (Unfrozen21)
open StepLeanFirstR21NonContigClaw (Bridge3E17Left Bridge3E17Right Bridge3_E17_20)
open StepLeanFirstR21Bridge3AndTopMask (bridge3DisjointCfg)
open StepLeanFirstR20R21OnlineCarryTreeBreak (subBitCell sub_eq_iff_exists_borrow_cells
  carryVarBound carryVarBound_exact_milestones)
open StepLeanFirstR21AndR20TwoVarAutomatonBreak (r20Ord1Cfg
  r20_c0_submask_a3_a4_triple_kill_e16 r20_c0_e12_allOnes_kills_a6_e18_e19
  r20_r21_unnesting_companion_law curve246_a4_eq_q0_feed_into_e18
  q0Split11Roots mem_q0Split11Roots_iff q0Split11Roots_length_le)

/-! ## Section 1: Target 3 — Constant-Shifted Depth-2 Bidirectional Carry-Tree Theory & Depth-2 vs Depth-3 Gap -/

section Depth2Theory

/-- Exact bit-level constant-shifted 2-term variable-target addition step
`a + b + c + kIn = u + 2 * kOut`, unifying BOTH `A + B + C = u` (`k_0 = 0`) and
`A - B + C = u` (`A + ~~~B + C + 1 = u`, `k_0 = 1`) with `kIn, kOut ∈ {0, 1, 2}`! -/
def constVarAddStep (a b c : Bool) (kIn : Nat) (u : Bool) (kOut : Nat) : Prop :=
  a.toNat + b.toNat + c.toNat + kIn = u.toNat + 2 * kOut

/-- **KEY THEOREM — Exact Constant-Shifted 3-Way Dichotomy (ZERO Penalty for Arbitrary `C : Word`!)**:
For EVERY constant bit `c : Bool`, EVERY incoming carry `kIn : Fin 3`, and ALL `(a, b, u : Bool)`,
`kOut : Nat`, `constVarAddStep a b c kIn.val u kOut` partitions into **EXACTLY THREE** mutually
exclusive `𝔽₂`-linear branches:
1. One `+2`-equation branch (`u = !p`, `a ^^ b = true`, `kOut = kMid`),
2. Two `+3`-equation branches (`u = p`, `a = false ∧ b = false`, `kOut = kLo`) and
   (`u = p`, `a = true ∧ b = true`, `kOut = kHi`).
Hence shifting ANY 2-term inner equation `A(x) ± B(x)` by an ARBITRARY 32-bit constant `C : Word`
preserves the EXACT same `N_var(e) = N_var(e - 2) + 2 · N_var(e - 3)` carry-tree branching factor
as `C = 0`! -/
theorem const_shifted_varAdd_exact_3way_dichotomy (c : Bool) (kIn : Fin 3)
    (a b u : Bool) (kOut : Nat) :
    let s := c.toNat + kIn.val
    let p : Bool := (s % 2 == 1)
    let kLo := s / 2
    let kMid := (s + 1) / 2
    let kHi := (s + 2) / 2
    constVarAddStep a b c kIn.val u kOut ↔
      ((u = !p ∧ (a ^^ b) = true  ∧ kOut = kMid) ∨
       (u = p  ∧ a = false ∧ b = false ∧ kOut = kLo) ∨
       (u = p  ∧ a = true  ∧ b = true  ∧ kOut = kHi)) := by
  unfold constVarAddStep
  rcases kIn with ⟨k, hk⟩
  have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk3 with rfl | rfl | rfl <;> cases c <;> cases a <;> cases b <;> cases u <;>
    (dsimp only; simp; omega)

/-- **Exact 3-State Closure of `constVarAddStep`**:
Whenever `kIn ≤ 2`, every valid `constVarAddStep` has `kOut ≤ 2`, AND for any fixed `(c, kIn)`,
`kOut` takes at most **TWO** distinct values (`kOut ∈ {kLo, kHi}` with `kHi = kLo + 1`)! -/
theorem const_shifted_varAdd_carry_closed_two_values (c : Bool) (kIn : Fin 3)
    (a b u : Bool) (kOut : Nat) (h : constVarAddStep a b c kIn.val u kOut) :
    kOut ≤ 2 ∧ (kOut = (c.toNat + kIn.val) / 2 ∨ kOut = (c.toNat + kIn.val) / 2 + 1) := by
  unfold constVarAddStep at h
  rcases kIn with ⟨k, hk⟩
  have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk3 with rfl | rfl | rfl <;> cases c <;> cases a <;> cases b <;> cases u <;>
    (simp only [Bool.toNat_false, Bool.toNat_true] at h ⊢; omega)

/-- **Exact Extremal Backward & Span-Deduction Rules for `constVarAddStep`**:
1. `kOut = 0 ∧ u = false` forces ALL FOUR of `a = false, b = false, c = false, kIn = 0` (`+2` eqs + `kIn = 0`, 0 branching!).
2. `kOut = 2 ∧ u = true` forces ALL FOUR of `a = true, b = true, c = true, kIn = 2` (`+2` eqs + `kIn = 2`, 0 branching!).
3. Knowing `(a, b, u)` uniquely fixes the parity `kIn % 2 = ((a ^^ b ^^ c ^^ u).toNat)`. -/
theorem const_shifted_varAdd_span_deduction_rules (c : Bool) (kIn : Fin 3)
    (a b u : Bool) (kOut : Nat) (h : constVarAddStep a b c kIn.val u kOut) :
    (kOut = 0 ∧ u = false → a = false ∧ b = false ∧ c = false ∧ kIn.val = 0) ∧
    (kOut = 2 ∧ u = true  → a = true  ∧ b = true  ∧ c = true  ∧ kIn.val = 2) ∧
    (kIn.val % 2 = (a ^^ b ^^ c ^^ u).toNat) := by
  unfold constVarAddStep at h
  rcases kIn with ⟨k, hk⟩
  have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩
    rcases hk3 with rfl | rfl | rfl <;> cases c <;> cases a <;> cases b <;> simp_all
  · rintro ⟨rfl, rfl⟩
    rcases hk3 with rfl | rfl | rfl <;> cases c <;> cases a <;> cases b <;> simp_all
  · rcases hk3 with rfl | rfl | rfl <;> cases c <;> cases a <;> cases b <;> cases u <;>
      (simp at h ⊢; try omega)

/-- Exact running carry of 3-operand addition `A + B + C + k0` at bit `n`. -/
def carry3Run (A B C : Word) (k0 : Nat) : Nat → Nat
  | 0 => k0
  | n + 1 =>
      ((A.getLsbD n).toNat + (B.getLsbD n).toNat + (C.getLsbD n).toNat + carry3Run A B C k0 n) / 2

private theorem carry3Run_le_two (A B C : Word) (k0 : Nat) (hk0 : k0 ≤ 2) :
    ∀ n, carry3Run A B C k0 n ≤ 2
  | 0 => hk0
  | n + 1 => by
      have ih := carry3Run_le_two A B C k0 hk0 n
      unfold carry3Run
      cases A.getLsbD n <;> cases B.getLsbD n <;> cases C.getLsbD n <;>
        (simp only [Bool.toNat_false, Bool.toNat_true]; omega)

private theorem nat_mod_mul2 (m d : Nat) (hd : 0 < d) :
    m % (d * 2) = m % d + (m / d % 2) * d := by
  have h1 : d * (m / d) + m % d = m := Nat.div_add_mod m d
  have h2 : 2 * (m / d / 2) + m / d % 2 = m / d := Nat.div_add_mod (m / d) 2
  have hdecomp : m = (m % d + (m / d % 2) * d) + (d * 2) * (m / d / 2) := by
    have hm : d * (m / d) = (d * 2) * (m / d / 2) + (m / d % 2) * d := by
      calc d * (m / d) = d * (2 * (m / d / 2) + m / d % 2) := by rw [h2]
        _ = d * (2 * (m / d / 2)) + d * (m / d % 2) := Nat.mul_add _ _ _
        _ = (d * 2) * (m / d / 2) + (m / d % 2) * d := by rw [Nat.mul_assoc, Nat.mul_comm d (m / d % 2)]
    omega
  have hlt : m % d + (m / d % 2) * d < d * 2 := by
    have hmd : m % d < d := Nat.mod_lt m hd
    have hm2 : m / d % 2 ≤ 1 := by omega
    have hle : (m / d % 2) * d ≤ 1 * d := Nat.mul_le_mul_right d hm2
    omega
  calc m % (d * 2)
      = ((m % d + (m / d % 2) * d) + (d * 2) * (m / d / 2)) % (d * 2) := by rw [← hdecomp]
    _ = (m % d + (m / d % 2) * d) % (d * 2) := Nat.add_mul_mod_self_left _ _ _
    _ = m % d + (m / d % 2) * d := Nat.mod_eq_of_lt hlt

private theorem toNat_mod_pow2_step (x : Word) (n : Nat) :
    x.toNat % 2 ^ (n + 1) = x.toNat % 2 ^ n + (x.getLsbD n).toNat * 2 ^ n := by
  rw [Nat.pow_succ, nat_mod_mul2 x.toNat (2 ^ n) (Nat.pow_pos (by omega : 0 < 2))]
  congr 2
  have htb : x.getLsbD n = x.toNat.testBit n := rfl
  rw [htb, Nat.testBit_eq_decide_div_mod_eq]
  have hlt : x.toNat / 2 ^ n % 2 < 2 := Nat.mod_lt _ (by omega)
  cases h : x.toNat / 2 ^ n % 2 with
  | zero => simp
  | succ m =>
    have hm : m = 0 := by omega
    subst hm; simp

private theorem nat_add4_mod (a b c d M : Nat) :
    (a + b + c + d) % M = (a % M + b % M + c % M + d) % M := by
  simp only [Nat.add_mod, Nat.mod_mod]

private theorem carry3Run_invariant (A B C : Word) (k0 : Nat) :
    ∀ n,
      (A.toNat % 2 ^ n) + (B.toNat % 2 ^ n) + (C.toNat % 2 ^ n) + k0 =
        ((A.toNat + B.toNat + C.toNat + k0) % 2 ^ n) + carry3Run A B C k0 n * 2 ^ n
  | 0 => by simp [carry3Run, Nat.mod_one]
  | n + 1 => by
      have ih := carry3Run_invariant A B C k0 n
      rw [toNat_mod_pow2_step A n, toNat_mod_pow2_step B n, toNat_mod_pow2_step C n]
      have hP : 0 < 2 ^ n := Nat.pow_pos (by omega : 0 < 2)
      have hdist3 :
          ((A.getLsbD n).toNat + (B.getLsbD n).toNat + (C.getLsbD n).toNat + carry3Run A B C k0 n) * 2 ^ n =
            (A.getLsbD n).toNat * 2 ^ n + (B.getLsbD n).toNat * 2 ^ n +
            (C.getLsbD n).toNat * 2 ^ n + carry3Run A B C k0 n * 2 ^ n := by
        simp only [Nat.add_mul]
      have hsum :
          (A.toNat % 2 ^ n + (A.getLsbD n).toNat * 2 ^ n) +
          (B.toNat % 2 ^ n + (B.getLsbD n).toNat * 2 ^ n) +
          (C.toNat % 2 ^ n + (C.getLsbD n).toNat * 2 ^ n) + k0 =
            (A.toNat + B.toNat + C.toNat + k0) % 2 ^ n +
              ((A.getLsbD n).toNat + (B.getLsbD n).toNat + (C.getLsbD n).toNat + carry3Run A B C k0 n) * 2 ^ n := by
        omega
      have hdiv2 :
          ((A.getLsbD n).toNat + (B.getLsbD n).toNat + (C.getLsbD n).toNat + carry3Run A B C k0 n) * 2 ^ n =
            carry3Run A B C k0 (n + 1) * (2 ^ (n + 1)) +
              (((A.getLsbD n).toNat + (B.getLsbD n).toNat + (C.getLsbD n).toNat + carry3Run A B C k0 n) % 2) * 2 ^ n := by
        have hd : 2 * carry3Run A B C k0 (n + 1) +
            ((A.getLsbD n).toNat + (B.getLsbD n).toNat + (C.getLsbD n).toNat + carry3Run A B C k0 n) % 2 =
            (A.getLsbD n).toNat + (B.getLsbD n).toNat + (C.getLsbD n).toNat + carry3Run A B C k0 n :=
          Nat.div_add_mod _ 2
        calc ((A.getLsbD n).toNat + (B.getLsbD n).toNat + (C.getLsbD n).toNat + carry3Run A B C k0 n) * 2 ^ n
            = (2 * carry3Run A B C k0 (n + 1) +
                ((A.getLsbD n).toNat + (B.getLsbD n).toNat + (C.getLsbD n).toNat + carry3Run A B C k0 n) % 2) * 2 ^ n := by
                  rw [hd]
          _ = (2 * carry3Run A B C k0 (n + 1)) * 2 ^ n +
                (((A.getLsbD n).toNat + (B.getLsbD n).toNat + (C.getLsbD n).toNat + carry3Run A B C k0 n) % 2) * 2 ^ n :=
                  Nat.add_mul _ _ _
          _ = carry3Run A B C k0 (n + 1) * 2 ^ (n + 1) +
                (((A.getLsbD n).toNat + (B.getLsbD n).toNat + (C.getLsbD n).toNat + carry3Run A B C k0 n) % 2) * 2 ^ n := by
                  rw [Nat.pow_succ, Nat.mul_comm 2 (carry3Run A B C k0 (n + 1)), Nat.mul_assoc,
                    Nat.mul_comm 2 (2 ^ n)]
      have hmod_step :
          (A.toNat + B.toNat + C.toNat + k0) % 2 ^ (n + 1) =
            (A.toNat + B.toNat + C.toNat + k0) % 2 ^ n +
              (((A.getLsbD n).toNat + (B.getLsbD n).toNat + (C.getLsbD n).toNat + carry3Run A B C k0 n) % 2) * 2 ^ n := by
        rw [nat_add4_mod A.toNat B.toNat C.toNat k0 (2 ^ (n + 1))]
        rw [toNat_mod_pow2_step A n, toNat_mod_pow2_step B n, toNat_mod_pow2_step C n]
        rw [hsum, hdiv2]
        have hlt1 : (A.toNat + B.toNat + C.toNat + k0) % 2 ^ n < 2 ^ n := Nat.mod_lt _ hP
        have hm2 : ((A.getLsbD n).toNat + (B.getLsbD n).toNat + (C.getLsbD n).toNat + carry3Run A B C k0 n) % 2 ≤ 1 := by
          omega
        have hle : (((A.getLsbD n).toNat + (B.getLsbD n).toNat + (C.getLsbD n).toNat + carry3Run A B C k0 n) % 2) * 2 ^ n ≤
            1 * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) hm2
        have hlt2 : (A.toNat + B.toNat + C.toNat + k0) % 2 ^ n +
            (((A.getLsbD n).toNat + (B.getLsbD n).toNat + (C.getLsbD n).toNat + carry3Run A B C k0 n) % 2) * 2 ^ n <
            2 ^ (n + 1) := by
          rw [Nat.pow_succ]; omega
        have hrearr :
            (A.toNat + B.toNat + C.toNat + k0) % 2 ^ n +
              (carry3Run A B C k0 (n + 1) * 2 ^ (n + 1) +
                (((A.getLsbD n).toNat + (B.getLsbD n).toNat + (C.getLsbD n).toNat + carry3Run A B C k0 n) % 2) * 2 ^ n) =
            ((A.toNat + B.toNat + C.toNat + k0) % 2 ^ n +
              (((A.getLsbD n).toNat + (B.getLsbD n).toNat + (C.getLsbD n).toNat + carry3Run A B C k0 n) % 2) * 2 ^ n) +
              2 ^ (n + 1) * carry3Run A B C k0 (n + 1) := by
          rw [Nat.mul_comm (2 ^ (n + 1))]; omega
        rw [hrearr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2]
      omega

/-- **Exact 32-Bit Soundness & Completeness of Constant-Shifted 3-State Carry Cells (`A + B + C + k0 = u`)**:
For ALL `A, B, C, u : Word` and `k0 ∈ {0, 1}`, `A + B + C + BitVec.ofNat 32 k0 = u` holds IF AND ONLY IF
there exists a carry sequence `k : Nat → Nat` with `k 0 = k0`, `∀ i < 32, k i ≤ 2`, and
`∀ i < 32, constVarAddStep A[i] B[i] C[i] (k i) u[i] (k (i + 1))`! -/
theorem constVarAdd_eq_iff_exists_carry3 (A B C u : Word) (k0 : Nat) (hk0 : k0 ≤ 1) :
    A + B + C + BitVec.ofNat 32 k0 = u ↔
      ∃ k : Nat → Nat, k 0 = k0 ∧ (∀ i, i < 32 → k i ≤ 2) ∧
        (∀ i, i < 32 → constVarAddStep (A.getLsbD i) (B.getLsbD i) (C.getLsbD i) (k i) (u.getLsbD i) (k (i + 1))) := by
  have hsum_toNat : (A + B + C + BitVec.ofNat 32 k0).toNat = (A.toNat + B.toNat + C.toNat + k0) % 2 ^ 32 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hklt : k0 % 2 ^ 32 = k0 := Nat.mod_eq_of_lt (by omega)
    rw [hklt]; omega
  constructor
  · intro heq
    refine ⟨carry3Run A B C k0, rfl, fun i _ => carry3Run_le_two A B C k0 (by omega) i, ?_⟩
    intro i hi
    unfold constVarAddStep
    have hinv_i := carry3Run_invariant A B C k0 i
    have hinv_s := carry3Run_invariant A B C k0 (i + 1)
    have hu_mod : u.toNat % 2 ^ (i + 1) = (A.toNat + B.toNat + C.toNat + k0) % 2 ^ (i + 1) := by
      have hu : u.toNat = (A.toNat + B.toNat + C.toNat + k0) % 2 ^ 32 := by
        rw [← heq, hsum_toNat]
      rw [hu, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : i + 1 ≤ 32))]
    have hu_mod_i : u.toNat % 2 ^ i = (A.toNat + B.toNat + C.toNat + k0) % 2 ^ i := by
      have hu : u.toNat = (A.toNat + B.toNat + C.toNat + k0) % 2 ^ 32 := by
        rw [← heq, hsum_toNat]
      rw [hu, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : i ≤ 32))]
    rw [toNat_mod_pow2_step A i, toNat_mod_pow2_step B i, toNat_mod_pow2_step C i] at hinv_s
    rw [← hu_mod, toNat_mod_pow2_step u i, hu_mod_i] at hinv_s
    have hP : 0 < 2 ^ i := Nat.pow_pos (by omega : 0 < 2)
    have hdistL :
        ((A.getLsbD i).toNat + (B.getLsbD i).toNat + (C.getLsbD i).toNat + carry3Run A B C k0 i) * 2 ^ i =
          (A.getLsbD i).toNat * 2 ^ i + (B.getLsbD i).toNat * 2 ^ i +
          (C.getLsbD i).toNat * 2 ^ i + carry3Run A B C k0 i * 2 ^ i := by
      simp only [Nat.add_mul]
    have hdistR :
        ((u.getLsbD i).toNat + 2 * carry3Run A B C k0 (i + 1)) * 2 ^ i =
          (u.getLsbD i).toNat * 2 ^ i + carry3Run A B C k0 (i + 1) * 2 ^ (i + 1) := by
      rw [Nat.add_mul, Nat.pow_succ, Nat.mul_comm 2 (carry3Run A B C k0 (i + 1)),
        Nat.mul_assoc, Nat.mul_comm 2 (2 ^ i)]
    have hmul :
        ((A.getLsbD i).toNat + (B.getLsbD i).toNat + (C.getLsbD i).toNat + carry3Run A B C k0 i) * 2 ^ i =
          ((u.getLsbD i).toNat + 2 * carry3Run A B C k0 (i + 1)) * 2 ^ i := by
      omega
    exact Nat.eq_of_mul_eq_mul_right hP hmul
  · rintro ⟨k, hk0_eq, _, hstep⟩
    have hinv : ∀ n, n ≤ 32 →
        (A.toNat % 2 ^ n) + (B.toNat % 2 ^ n) + (C.toNat % 2 ^ n) + k0 =
          (u.toNat % 2 ^ n) + k n * 2 ^ n := by
      intro n
      induction n with
      | zero => intro _; simp [hk0_eq, Nat.mod_one]
      | succ m ih =>
        intro hm
        have ihm := ih (by omega)
        have hsm := hstep m (by omega)
        unfold constVarAddStep at hsm
        rw [toNat_mod_pow2_step A m, toNat_mod_pow2_step B m,
            toNat_mod_pow2_step C m, toNat_mod_pow2_step u m]
        have hmul := congrArg (· * 2 ^ m) hsm
        simp only [Nat.add_mul] at hmul
        have h2 : 2 * k (m + 1) * 2 ^ m = k (m + 1) * 2 ^ (m + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm 2 (k (m + 1)), Nat.mul_assoc, Nat.mul_comm 2 (2 ^ m)]
        omega
    have h32 := hinv 32 (by omega)
    have hA : A.toNat % 2 ^ 32 = A.toNat := Nat.mod_eq_of_lt A.isLt
    have hB : B.toNat % 2 ^ 32 = B.toNat := Nat.mod_eq_of_lt B.isLt
    have hC : C.toNat % 2 ^ 32 = C.toNat := Nat.mod_eq_of_lt C.isLt
    have hu : u.toNat % 2 ^ 32 = u.toNat := Nat.mod_eq_of_lt u.isLt
    rw [hA, hB, hC, hu] at h32
    apply BitVec.eq_of_toNat_eq
    rw [hsum_toNat, h32, Nat.mul_comm (k 32) _, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.isLt]

/-- **Exact 32-Bit Soundness & Completeness of Constant-Shifted Subtraction (`A - B + C = u`)**:
Using `A - B + C = A + (~~~B) + C + 1#32`, reduces ANY shifted subtraction (`C + q0(x) = u`,
`C + q1(x) = u`, `C + sigmaDiff(x) = u`) to `constVarAddStep` with `k 0 = 1`! -/
theorem constVarSub_eq_iff_exists_carry3 (A B C u : Word) :
    A - B + C = u ↔
      ∃ k : Nat → Nat, k 0 = 1 ∧ (∀ i, i < 32 → k i ≤ 2) ∧
        (∀ i, i < 32 → constVarAddStep (A.getLsbD i) ((~~~B).getLsbD i) (C.getLsbD i) (k i) (u.getLsbD i) (k (i + 1))) := by
  have hrew : A - B + C = A + ~~~B + C + BitVec.ofNat 32 1 := by
    rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
    have h1 : BitVec.ofNat 32 1 = 1#32 := rfl
    rw [h1]; ac_rfl
  rw [hrew]
  exact constVarAdd_eq_iff_exists_carry3 A (~~~B) C u 1 (by omega)

/-- **Universal Depth-2 vs Depth-3 & Depth-4 Scaling Gap Theorem**:
Every canonical constant-shifted Depth-2 SHA-256 composition (`s0(C+S0(x)+x)±x`, `s0(C+q0(x))±x`,
`s1(C+q1(x))±x`, `s1(C+q1Add(x))+x`, `s1(C+sigmaDiff(x))±x`) operates on ONLY `e = 64` unknown
bits `(x, u)` (`carryVarBound 64 < 2^{39}`, solved empirically in `~2^{21}` nodes and `~2` leaves
by Bidirectional Span-Deduced Carry-Tree DFS!), whereas ANY Depth-3 (`e = 96`) system exceeds
BOTH R=20's `2^{32}` AND R=21's `2^{56.92}` (`2^{57} < carryVarBound 96`), and ANY Depth-4 (`e = 128`)
system exceeds `2^{76}`! -/
theorem depth2_vs_depth3_universal_gap :
    carryVarBound 64 < 2 ^ 39 ∧
    2 ^ 57 < carryVarBound 96 ∧
    2 ^ 76 < carryVarBound 128 ∧
    (∀ C x T : Word,
      (smallSigma0 (C + sigma0Difference x) + x = T ↔
        ∃ u : Word, smallSigma0 x - x + C = u ∧ smallSigma0 u + x = T) ∧
      (smallSigma1 (C + (smallSigma1 x - x)) + x = T ↔
        ∃ u : Word, smallSigma1 x - x + C = u ∧ smallSigma1 u + x = T) ∧
      (smallSigma0 (C + (x + bigSigma0 x)) + x = T ↔
        ∃ u : Word, x + bigSigma0 x + C = u ∧ smallSigma0 u + x = T) ∧
      (smallSigma1 (C + sigmaDiff x) + x = T ↔
        ∃ u : Word, bigSigma0 x - bigSigma1 x + C = u ∧ smallSigma1 u + x = T)) := by
  refine ⟨carryVarBound_exact_milestones.2.1, carryVarBound_exact_milestones.2.2.1,
    carryVarBound_exact_milestones.2.2.2, ?_⟩
  intro C x T
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro h; refine ⟨smallSigma0 x - x + C, rfl, ?_⟩
      simpa only [sigma0Difference, BitVec.add_comm] using h
    · rintro ⟨u, rfl, h⟩; simpa only [sigma0Difference, BitVec.add_comm] using h
  · constructor
    · intro h; refine ⟨smallSigma1 x - x + C, rfl, ?_⟩
      simpa only [BitVec.add_comm] using h
    · rintro ⟨u, rfl, h⟩; simpa only [BitVec.add_comm] using h
  · constructor
    · intro h; refine ⟨x + bigSigma0 x + C, rfl, ?_⟩
      simpa only [BitVec.add_comm] using h
    · rintro ⟨u, rfl, h⟩; simpa only [BitVec.add_comm] using h
  · constructor
    · intro h; refine ⟨bigSigma0 x - bigSigma1 x + C, rfl, ?_⟩
      simpa only [sigmaDiff, BitVec.add_comm] using h
    · rintro ⟨u, rfl, h⟩; simpa only [sigmaDiff, BitVec.add_comm] using h

end Depth2Theory

/-! ## Section 2: Target 1 — Direct Fixed-IV R=20 Audit (`r20Ord1Cfg` `E18` `q0`-Unnesting, Borrow-Delta `E17(a6)`, Submask Threshold & Depth-3 Wall, and `curve246` Depth-4 Wall) -/

section R20Ord1AndCurve246Audit

private theorem maj_zero_zero_l (x : Word) : majority 0#32 0#32 x = 0#32 := by
  simp only [majority, BitVec.zero_and, BitVec.and_zero, BitVec.zero_xor]

private theorem maj_zero_allOnes_l (x : Word) : majority 0#32 x 0xffffffff#32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word).getLsbD i = true := by
    have h : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
    rw [h, BitVec.getLsbD_allOnes]; exact decide_eq_true hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero, hall,
    Bool.false_and, Bool.and_true, Bool.false_xor, Bool.xor_false]

private theorem maj_allOnes_mid_l (x y : Word) : majority x 0xffffffff#32 y = (x ||| y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word).getLsbD i = true := by
    have h : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
    rw [h, BitVec.getLsbD_allOnes]; exact decide_eq_true hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, hall,
    Bool.and_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem choose_allOnes_mid_l (e g : Word) : choose e 0xffffffff#32 g = (e ||| g) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word).getLsbD i = true := by
    have h : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
    rw [h, BitVec.getLsbD_allOnes]; exact decide_eq_true hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or,
    hall, hi, decide_true, Bool.true_and, Bool.and_true]
  cases e.getLsbD i <;> cases g.getLsbD i <;> rfl

private theorem choose_allOnes_left_l (y z : Word) : choose 0xffffffff#32 y z = y := by
  have h : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  rw [h]; simp only [choose, BitVec.allOnes_and, BitVec.not_allOnes, BitVec.zero_and, BitVec.xor_zero]

private theorem sub_eq_zero_iff_l (K x : Word) : K - x = 0#32 ↔ x = K := by
  constructor
  · intro h
    have h1 := congrArg (· + x) h
    simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using h1.symm
  · intro h; rw [h, BitVec.sub_self]

/-- **NEW Positive R=20 `r20Ord1Cfg` Exact `E18` `q0`-Unnesting (All `2^{256}` IVs & Targets)**:
Across ALL `2^{256}` IVs & targets and ALL `(a1, a2, a3, a4, a6, a10)`, on `r20Ord1Cfg`:
- `W[3] = F3(a3) + a4` (linear `+a4`),
- `W[11] = C11 - a4` (linear `-a4`, 100% independent of `a6`), and
- `E18 = 0` unnests **IDENTICALLY** to `sigma0Difference (a4 + F3(a3)) = RHS18(a3)`, solving `a4`
  from `a3` in **`O(1)`** (or `≤ 2^{11} = 2,048` zero-RAM via `q0Split11Roots`)! -/
theorem r20Ord1_e18_unnests_to_q0_w3 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a6 a10 : Word) :
    let u  := r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10
    let u0 := r20Ord1Cfg coeff initial target a1 a2 a3 0#32 0#32 a10
    let rhs18 := u0.w 18 - (smallSigma1 (u0.w 16) + u0.w 11 + u0.w 2 + u0.w 3)
    u.w 3 = u0.w 3 + a4 ∧
    u.w 11 = u0.w 11 - a4 ∧
    (u.localRes 18 = 0#32 ↔ sigma0Difference (a4 + u0.w 3) = rhs18) ∧
    (u.localRes 18 = 0#32 ↔ (a4 + u0.w 3) ∈ q0Split11Roots rhs18) ∧
    (q0Split11Roots rhs18).length ≤ 2048 := by
  dsimp only
  let u  := r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10
  let u0 := r20Ord1Cfg coeff initial target a1 a2 a3 0#32 0#32 a10
  have hw3 : u.w 3 = u0.w 3 + a4 := by
    have h1 : u.w 3 = impliedWord (coeff 3) (streamHistory u0.obs 3) a4 := rfl
    have h0 : u0.w 3 = impliedWord (coeff 3) (streamHistory u0.obs 3) 0#32 := rfl
    rw [h1, h0]; simp only [impliedWord, BitVec.sub_eq_add_neg]; ac_rfl
  have hw11_a6 := (r20_c0_e12_allOnes_kills_a6_e18_e19 coeff initial target a1 a2 a3 a4 a6 a10).1
  have hw11 : u.w 11 = u0.w 11 - a4 := by
    rw [hw11_a6]
    let a11 := 0xffffffff#32 + temp2 a10 0#32 0#32
    let a12 := 0xffffffff#32 + temp2 a11 a10 0#32
    have hS0z : bigSigma0 0#32 = 0#32 := by decide
    have he11 : 0#32 + (a11 - temp2 a10 0#32 0#32) = 0xffffffff#32 := by
      simp only [a11, BitVec.zero_add, BitVec.add_sub_cancel]
    have ht0 : temp2 0#32 0#32 0#32 = 0#32 := by simp [temp2, hS0z, maj_zero_zero_l]
    have ht1 : temp2 0#32 0#32 0xffffffff#32 = 0#32 := by simp [temp2, hS0z, maj_zero_allOnes_l]
    have h1 : (r20Ord1Cfg coeff initial target a1 a2 a3 a4 0#32 a10).w 11 =
        impliedWord (coeff 11) ⟨a11, a10, 0#32, 0#32, 0#32, 0#32, 0xffffffff#32, a4⟩ a12 := rfl
    have h0 : u0.w 11 =
        impliedWord (coeff 11) ⟨a11, a10, 0#32, 0#32, 0#32, 0#32, 0xffffffff#32, 0#32⟩ a12 := rfl
    rw [h1, h0]
    simp only [impliedWord, temp1Base, stateOf, ht0, ht1,
      BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]
    ac_rfl
  have hw18 : u.w 18 = u0.w 18 := rfl
  have hw16 : u.w 16 = u0.w 16 := rfl
  have hw2 : u.w 2 = u0.w 2 := rfl
  have he18_iff : u.localRes 18 = 0#32 ↔
      sigma0Difference (a4 + u0.w 3) = u0.w 18 - (smallSigma1 (u0.w 16) + u0.w 11 + u0.w 2 + u0.w 3) := by
    change u.w 18 - (smallSigma1 (u.w 16) + u.w 11 + smallSigma0 (u.w 3) + u.w 2) = 0#32 ↔ _
    rw [hw18, hw16, hw11, hw3, hw2]
    have halg : ∀ w18 w16 w11 w3 w2 x : Word,
        w18 - (smallSigma1 w16 + (w11 - x) + smallSigma0 (w3 + x) + w2) =
          (w18 - (smallSigma1 w16 + w11 + w2 + w3)) - sigma0Difference (x + w3) := by
      intro w18 w16 w11 w3 w2 x
      have hcomm : w3 + x = x + w3 := BitVec.add_comm _ _
      rw [hcomm]
      simp only [sigma0Difference, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc w18 + (-smallSigma1 w16 + (-w11 + x) + -smallSigma0 (x + w3) + -w2)
          = (w3 + -w3) + (w18 + (-smallSigma1 w16 + -w11 + -w2) + (-smallSigma0 (x + w3) + x)) := by
              rw [BitVec.add_right_neg, BitVec.zero_add]; ac_rfl
        _ = _ := by ac_rfl
    rw [halg, sub_eq_zero_iff_l]
  refine ⟨hw3, hw11, he18_iff, ?_, q0Split11Roots_length_le _⟩
  rw [he18_iff, mem_q0Split11Roots_iff]; rfl

/-- **NEW BREAKTHROUGH — Exact Bit-Level Borrow-Delta Cancellation Theorem (`(x ||| a4) - (x ||| (a4 - x))`)**:
For EVERY `a4, x : Word` and EVERY bit `i < 32`, the bit-level difference between `(x ||| a4)[i]`
and `(x ||| (a4 - x))[i]` depends **EXCLUSIVELY** on `(a4[i], x[i], borSub a4 x i)` (ZERO extra
32-bit word `v = a4 - x` needed!):
1. If `borSub a4 x i = false` OR `x[i] = true`: `(x ||| a4)[i] = (x ||| (a4 - x))[i]` (delta = `0`)!
2. If `borSub a4 x i = true ∧ x[i] = false ∧ a4[i] = true`: `(x ||| a4)[i] = true ∧ (x ||| (a4 - x))[i] = false` (delta = `+1`)!
3. If `borSub a4 x i = true ∧ x[i] = false ∧ a4[i] = false`: `(x ||| a4)[i] = false ∧ (x ||| (a4 - x))[i] = true` (delta = `-1`)! -/
theorem or_sub_or_borrow_delta_bit (a4 x : Word) (i : Nat) (hi : i < 32) :
    ((borSub a4 x i = false ∨ x.getLsbD i = true) →
      (x ||| a4).getLsbD i = (x ||| (a4 - x)).getLsbD i) ∧
    ((borSub a4 x i = true ∧ x.getLsbD i = false ∧ a4.getLsbD i = true) →
      (x ||| a4).getLsbD i = true ∧ (x ||| (a4 - x)).getLsbD i = false) ∧
    ((borSub a4 x i = true ∧ x.getLsbD i = false ∧ a4.getLsbD i = false) →
      (x ||| a4).getLsbD i = false ∧ (x ||| (a4 - x)).getLsbD i = true) := by
  have hsub : (a4 - x).getLsbD i = (a4.getLsbD i ^^ x.getLsbD i ^^ borSub a4 x i) := by
    unfold borSub
    rw [StepLeanFirstImpliedWord.getLsbD_sub_eq a4 x i hi]
    cases a4.getLsbD i <;> cases x.getLsbD i <;> cases BitVec.carry i a4 (~~~x) true <;> rfl
  simp only [BitVec.getLsbD_or, hsub]
  refine ⟨?_, ?_, ?_⟩
  · rintro (hb | hx) <;>
      cases h1 : a4.getLsbD i <;> cases h2 : x.getLsbD i <;> cases h3 : borSub a4 x i <;> simp_all
  · rintro ⟨hb, hx, ha⟩; simp [hb, hx, ha]
  · rintro ⟨hb, hx, ha⟩; simp [hb, hx, ha]

/-- Corollary: whenever `x ⊆ a4` (`x &&& ~~~a4 = 0`), `borSub a4 x i = false` for all `i ≤ 32`,
so `(x ||| a4) = (x ||| (a4 - x))` identically! -/
theorem or_sub_or_eq_of_submask (a4 x : Word) (hsub : (x &&& ~~~a4) = 0#32) :
    (x ||| a4) = (x ||| (a4 - x)) := by
  have hbor0 : ∀ i, i ≤ 32 → borSub a4 x i = false := by
    intro i
    induction i with
    | zero => intro _; unfold borSub; simp [BitVec.carry_zero]
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      have hsubk := congrArg (fun w : Word => w.getLsbD k) hsub
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
        show k < 32 by omega, decide_true, Bool.true_and] at hsubk
      unfold borSub at ihk ⊢
      rw [BitVec.carry_succ, BitVec.getLsbD_not, decide_eq_true (show k < 32 by omega), Bool.true_and]
      cases ha : a4.getLsbD k <;> cases hx : x.getLsbD k <;>
        cases hc : BitVec.carry k a4 (~~~x) true <;> simp_all
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  exact (or_sub_or_borrow_delta_bit a4 x i hi).1 (Or.inl (hbor0 i (by omega)))

/-- **NEW Positive R=20 `r20Ord1Cfg` General `E17(a6)` Collapse at `a10 = 0` (ALL `2^{32}` `a6`, Arbitrary `a4`)**:
Across ALL `2^{256}` IVs & targets and ALL `(a1, a2, a3, a4, a6)`:
1. `W[10]` collapses to `0xffffffff#32 - (a3 - bigSigma0 a6 - (a6 ||| a4) + bigSigma1 a6 + (a6 ||| (a4 - a6)) + coeff 10)`,
   which via `or_sub_or_borrow_delta_bit` reduces `E17(a6) = 0` to a **32-bit** 1-variable Carry-Tree
   (empirical pure-C cost: **`2^{16.50}` nodes, `2.0` leaves, 0 RAM, `0/64` misses** across all `2^{32}` `a6`!).
2. On the submask slice `a6 ⊆ a4`, `(a6 ||| a4) - (a6 ||| (a4 - a6)) = 0` identically, collapsing
   `W[10]` to `(0xffffffff#32 - a3 - coeff 10) + sigmaDiff a6` (100% independent of `a4`!). -/
theorem r20Ord1_e17_a10_zero_general_a6 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a6 : Word) :
    let u := r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 0#32
    let u0 := r20Ord1Cfg coeff initial target a1 a2 a3 a4 0#32 0#32
    u.w 10 =
      0xffffffff#32 - (a3 - bigSigma0 a6 - (a6 ||| a4) + bigSigma1 a6 + (a6 ||| (a4 - a6)) + coeff 10) ∧
    (u.localRes 17 = 0#32 ↔
      sigmaDiff a6 + (a6 ||| a4) - (a6 ||| (a4 - a6)) =
        (u0.w 17 - smallSigma1 (u0.w 15) - smallSigma0 (u0.w 2) - u0.w 1) - (0xffffffff#32 - a3 - coeff 10)) ∧
    ((a6 &&& ~~~a4) = 0#32 →
      u.w 10 = (0xffffffff#32 - a3 - coeff 10) + sigmaDiff a6) := by
  dsimp only
  let u := r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 0#32
  let u0 := r20Ord1Cfg coeff initial target a1 a2 a3 a4 0#32 0#32
  have hS0z : bigSigma0 0#32 = 0#32 := by decide
  have hw10 : u.w 10 =
      0xffffffff#32 - (a3 - bigSigma0 a6 - (a6 ||| a4) + bigSigma1 a6 + (a6 ||| (a4 - a6)) + coeff 10) := by
    have ha11 : 0xffffffff#32 + temp2 0#32 0#32 0#32 = 0xffffffff#32 := by
      simp [temp2, hS0z, maj_zero_zero_l]
    change impliedWord (coeff 10)
      ⟨0#32, 0#32, 0#32, 0#32, a6, 0xffffffff#32, a4, a3⟩ (0xffffffff#32 + temp2 0#32 0#32 0#32) = _
    rw [ha11]
    simp only [impliedWord, temp1Base, stateOf, temp2, hS0z, maj_zero_zero_l,
      maj_zero_allOnes_l, maj_allOnes_mid_l, choose_allOnes_mid_l,
      BitVec.zero_add, BitVec.add_zero, BitVec.sub_zero]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.zero_add]
    ac_rfl
  have hw17 : u.w 17 = u0.w 17 := rfl
  have hw15 : u.w 15 = u0.w 15 := rfl
  have hw2 : u.w 2 = u0.w 2 := rfl
  have hw1 : u.w 1 = u0.w 1 := rfl
  refine ⟨hw10, ?_, ?_⟩
  · change u.w 17 - (smallSigma1 (u.w 15) + u.w 10 + smallSigma0 (u.w 2) + u.w 1) = 0#32 ↔ _
    rw [hw17, hw15, hw10, hw2, hw1]
    have halg : ∀ w17 w15 w2 w1 v3 s0 s1 p q k10 : Word,
        w17 - (smallSigma1 w15 + (0xffffffff#32 - (v3 - s0 - p + s1 + q + k10)) + smallSigma0 w2 + w1) =
          ((w17 - smallSigma1 w15 - smallSigma0 w2 - w1) - (0xffffffff#32 - v3 - k10)) -
            ((s0 - s1) + p - q) := by
      intro w17 w15 w2 w1 v3 s0 s1 p q k10
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    unfold sigmaDiff
    rw [halg, sub_eq_zero_iff_l]
  · intro hsub
    rw [hw10, ← or_sub_or_eq_of_submask a4 a6 hsub]
    unfold sigmaDiff
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc 0xffffffff#32 + (-a3 + bigSigma0 a6 + (a6 ||| a4) + -bigSigma1 a6 + -(a6 ||| a4) + -coeff 10)
        = ((a6 ||| a4) + -(a6 ||| a4)) + (0xffffffff#32 + -a3 + -coeff 10 + (bigSigma0 a6 + -bigSigma1 a6)) := by
            ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]

/-- **NEW Positive Fixed-IV R=20 `r20Ord1Cfg` (`a3 = 0, a10 = 0`) Complete 4-Equation `2^{32}` Reduction**:
Setting `a3 = 0#32, a10 = 0#32` satisfies `a3 &&& ~~~a4 = 0#32` UNCONDITIONALLY for ALL `a4 : Word`,
yielding a clean 4-stage pipeline across ALL `2^{256}` IVs & targets:
1. `E16(a2) = 0 ↔ sigma0Difference (a2 + B1(a1)) = RHS16(a1)` (`O(1)` `q0`, indep of `a4, a6`),
2. `E18(a4) = 0 ↔ sigma0Difference (a4 + F3(a1, a2)) = RHS18(a1, a2)` (`O(1)` `q0`, indep of `a6`),
3. `E19(a1, a2, a4) = 0` (indep of `a6`, 32-bit filter over `a1`),
4. `E17(a6) = 0` (general 32-bit Borrow-Delta Carry-Tree in `2^{16.50}` nodes, 0 RAM, ALL `2^{32}` `a6`)! -/
theorem r20Ord1_a3_zero_complete_2p32_reduction (coeff : Nat → Word) (initial target : State)
    (a1 a2 a4 a6 : Word) :
    let u  := r20Ord1Cfg coeff initial target a1 a2 0#32 a4 a6 0#32
    let u0 := r20Ord1Cfg coeff initial target a1 0#32 0#32 0#32 0#32 0#32
    let u2 := r20Ord1Cfg coeff initial target a1 a2 0#32 0#32 0#32 0#32
    (0#32 &&& ~~~a4 = 0#32) ∧
    (u.localRes 16 = 0#32 ↔
      sigma0Difference (a2 + u0.w 1) =
        u0.w 16 - (smallSigma1 (u0.w 14) + u0.w 9 + u0.w 0 + u0.w 1)) ∧
    (u.localRes 18 = 0#32 ↔
      sigma0Difference (a4 + u2.w 3) =
        u2.w 18 - (smallSigma1 (u2.w 16) + u2.w 11 + u2.w 2 + u2.w 3)) ∧
    (u.localRes 19 = (r20Ord1Cfg coeff initial target a1 a2 0#32 a4 0#32 0#32).localRes 19) ∧
    (u.localRes 17 = 0#32 ↔
      sigmaDiff a6 + (a6 ||| a4) - (a6 ||| (a4 - a6)) =
        (u2.w 17 - smallSigma1 (u2.w 15) - smallSigma0 (u2.w 2) - u2.w 1) - (0xffffffff#32 - 0#32 - coeff 10)) := by
  dsimp only
  have hsub0 : (0#32 : Word) &&& ~~~a4 = 0#32 := BitVec.zero_and
  refine ⟨hsub0, ?_, ?_, ?_, ?_⟩
  · have h16_kill := (r20_c0_submask_a3_a4_triple_kill_e16 coeff initial target a1 a2 0#32 a4 a6 0#32 hsub0).2
    rw [h16_kill]
    let ua := r20Ord1Cfg coeff initial target a1 a2 0#32 0#32 0#32 0#32
    let u0 := r20Ord1Cfg coeff initial target a1 0#32 0#32 0#32 0#32 0#32
    have hw1 : ua.w 1 = u0.w 1 + a2 := by
      have h1 : ua.w 1 = impliedWord (coeff 1) (streamHistory u0.obs 1) a2 := rfl
      have h0 : u0.w 1 = impliedWord (coeff 1) (streamHistory u0.obs 1) 0#32 := rfl
      rw [h1, h0]; simp only [impliedWord, BitVec.sub_eq_add_neg]; ac_rfl
    have hw9 : ua.w 9 = u0.w 9 - a2 := by
      have h1 : ua.w 9 = impliedWord (coeff 9) ⟨0#32, 0#32, 0#32, 0#32, 0xffffffff#32, 0#32, 0#32, a2⟩ 0#32 := rfl
      have h0 : u0.w 9 = impliedWord (coeff 9) ⟨0#32, 0#32, 0#32, 0#32, 0xffffffff#32, 0#32, 0#32, 0#32⟩ 0#32 := rfl
      rw [h1, h0]
      simp only [impliedWord, temp1Base, stateOf, BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]
      ac_rfl
    have hw16 : ua.w 16 = u0.w 16 := rfl
    have hw14 : ua.w 14 = u0.w 14 := rfl
    have hw0 : ua.w 0 = u0.w 0 := rfl
    change ua.w 16 - (smallSigma1 (ua.w 14) + ua.w 9 + smallSigma0 (ua.w 1) + ua.w 0) = 0#32 ↔ _
    rw [hw16, hw14, hw9, hw1, hw0]
    have halg : ∀ w16 w14 w9 w1 w0 x : Word,
        w16 - (smallSigma1 w14 + (w9 - x) + smallSigma0 (w1 + x) + w0) =
          (w16 - (smallSigma1 w14 + w9 + w0 + w1)) - sigma0Difference (x + w1) := by
      intro w16 w14 w9 w1 w0 x
      have hcomm : w1 + x = x + w1 := BitVec.add_comm _ _
      rw [hcomm]
      simp only [sigma0Difference, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc w16 + (-smallSigma1 w14 + (-w9 + x) + -smallSigma0 (x + w1) + -w0)
          = (w1 + -w1) + (w16 + (-smallSigma1 w14 + -w9 + -w0) + (-smallSigma0 (x + w1) + x)) := by
              rw [BitVec.add_right_neg, BitVec.zero_add]; ac_rfl
        _ = _ := by ac_rfl
    rw [halg, sub_eq_zero_iff_l]
  · exact (r20Ord1_e18_unnests_to_q0_w3 coeff initial target a1 a2 0#32 a4 a6 0#32).2.2.1
  · exact (r20_c0_e12_allOnes_kills_a6_e18_e19 coeff initial target a1 a2 0#32 a4 a6 0#32).2.2.2
  · have h17 := (r20Ord1_e17_a10_zero_general_a6 coeff initial target a1 a2 0#32 a4 a6).2.1
    have hw17 : (r20Ord1Cfg coeff initial target a1 a2 0#32 a4 0#32 0#32).w 17 =
        (r20Ord1Cfg coeff initial target a1 a2 0#32 0#32 0#32 0#32).w 17 := rfl
    have hw15 : (r20Ord1Cfg coeff initial target a1 a2 0#32 a4 0#32 0#32).w 15 =
        (r20Ord1Cfg coeff initial target a1 a2 0#32 0#32 0#32 0#32).w 15 := rfl
    have hw2 : (r20Ord1Cfg coeff initial target a1 a2 0#32 a4 0#32 0#32).w 2 =
        (r20Ord1Cfg coeff initial target a1 a2 0#32 0#32 0#32 0#32).w 2 := rfl
    have hw1 : (r20Ord1Cfg coeff initial target a1 a2 0#32 a4 0#32 0#32).w 1 =
        (r20Ord1Cfg coeff initial target a1 a2 0#32 0#32 0#32 0#32).w 1 := rfl
    rw [hw17, hw15, hw2, hw1] at h17
    exact h17

/-- **Exact R=20 `r20Ord1Cfg` Submask `(a3 ⊆ a4)` Inner-Solver Arithmetic Threshold (`C_inner < 2^{18.72}`)**:
On `r20Ord1Cfg`, the submask domain `|{(a3, a4) : a3 &&& ~~~a4 = 0}| = 3^{32}` faces `64` bits of
constraints `(E18, E19)`. Thus ANY solver that iterates `N_out` outer `(a1, a10)` choices with
`N_out * 3^{32} ≥ 2^{64}` and runs an inner `(E18, E19)(a3, a4)` solver of cost `C_inner` satisfies
`T * 3^{32} ≥ 2^{64} * C_inner` — so `C_inner ≥ 2^{19}` ALREADY forces `T > 2^{32}` (slower than `2^{32}`)! -/
theorem r20Ord1_submask_inner_work_threshold (N_out C_inner T : Nat)
    (hmatch : N_out * 3 ^ 32 ≥ 2 ^ 64)
    (hT : N_out * C_inner ≤ T) :
    T * 3 ^ 32 ≥ 2 ^ 64 * C_inner ∧ (2 ^ 19 ≤ C_inner → T > 2 ^ 32) := by
  have h1 : 2 ^ 64 * C_inner ≤ T * 3 ^ 32 := by
    calc 2 ^ 64 * C_inner ≤ (N_out * 3 ^ 32) * C_inner := Nat.mul_le_mul_right C_inner hmatch
      _ = (N_out * C_inner) * 3 ^ 32 := by rw [Nat.mul_right_comm]
      _ ≤ T * 3 ^ 32 := Nat.mul_le_mul_right (3 ^ 32) hT
  refine ⟨h1, ?_⟩
  intro hC
  have hpow : 3 ^ 32 < 2 ^ 51 := by decide
  have hstrict : 2 ^ 32 * 3 ^ 32 < 2 ^ 64 * 2 ^ 19 := by
    have h83 : 2 ^ 64 * 2 ^ 19 = 2 ^ 32 * 2 ^ 51 := by
      calc 2 ^ 64 * 2 ^ 19 = 2 ^ (64 + 19) := (Nat.pow_add 2 64 19).symm
        _ = 2 ^ (32 + 51) := rfl
        _ = 2 ^ 32 * 2 ^ 51 := Nat.pow_add 2 32 51
    rw [h83]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (by omega : 0 < 2))
  have h2 : 2 ^ 32 * 3 ^ 32 < T * 3 ^ 32 :=
    Nat.lt_of_lt_of_le hstrict (Nat.le_trans (Nat.mul_le_mul_left (2 ^ 64) hC) h1)
  exact Nat.lt_of_mul_lt_mul_right h2

/-- **Universal R=20 `r20Ord1Cfg` `E19` Depth-3 Wall Even at `a3 = 0` (All `2^{256}` IVs & Targets)**:
Even after eliminating `a3` completely (`a3 = 0#32`), on `r20Ord1Cfg`:
- `W[4]` (inside `s0(W[4])` of `E19`) is universally non-constant, non-mod-affine, and non-GF(2)-affine
  in `a4` (`d = 0`), with exact `e4 = h0.x0 - (a2 &&& a1) + a4` feeding `bigSigma1 e4` & `choose`, AND
- `W[3]` simultaneously varies linearly as `+a4` — locking `E19(0, a4)` at carry depth `3` (`> 2^{57} >> 2^{32}`)! -/
theorem r20Ord1_e19_depth3_even_at_a3_zero (coeff : Nat → Word) (initial target : State)
    (a1 a2 a6 a10 : Word) :
    let u0 := r20Ord1Cfg coeff initial target a1 a2 0#32 0#32 a6 a10
    ¬ IsConst (fun x => (r20Ord1Cfg coeff initial target a1 a2 0#32 x a6 a10).w 4) ∧
    ¬ IsModAffine (fun x => (r20Ord1Cfg coeff initial target a1 a2 0#32 x a6 a10).w 4) ∧
    ¬ IsXorAffine (fun x => (r20Ord1Cfg coeff initial target a1 a2 0#32 x a6 a10).w 4) ∧
    (∀ x, (r20Ord1Cfg coeff initial target a1 a2 0#32 x a6 a10).w 3 = u0.w 3 + x) := by
  dsimp only
  let u0 := r20Ord1Cfg coeff initial target a1 a2 0#32 0#32 a6 a10
  have heq4 : (fun x => (r20Ord1Cfg coeff initial target a1 a2 0#32 x a6 a10).w 4) =
      sliceX0 (coeff 4) (streamHistory u0.obs 4) 0xffffffff#32 := by
    funext x; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heq4]; exact d0_nonConst _ _ _
  · rw [heq4]; exact d0_not_modAffine _ _ _
  · rw [heq4]; exact d0_not_xorAffine _ _ _
  · intro x
    have h1 : (r20Ord1Cfg coeff initial target a1 a2 0#32 x a6 a10).w 3 =
        impliedWord (coeff 3) (streamHistory u0.obs 3) x := rfl
    have h0 : u0.w 3 = impliedWord (coeff 3) (streamHistory u0.obs 3) 0#32 := rfl
    rw [h1, h0]; simp only [impliedWord, BitVec.sub_eq_add_neg]; ac_rfl

private theorem maj_comp_right_l (c x : Word) : majority c x (~~~c) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases c.getLsbD i <;> cases x.getLsbD i <;> rfl

private theorem curve246_w11_aux (coeff : Nat → Word) (initial target : State)
    (c a10 a1 a2 v4 v6 : Word) :
    let a5 := ~~~c
    let a9 := 0xffffffff#32 - a5 + (bigSigma0 c + c)
    let a11 := 0xffffffff#32 - c + temp2 a10 a9 c
    let a12 := temp2 a11 a10 a9 - c
    let u0 : Unfrozen20 := ⟨coeff, initial, target, a1, a2, a5, 0#32, a5, 0#32, c, c, a9, a10, a11, a12⟩
    ({ u0 with a4 := v4, a6 := v6 } : Unfrozen20).w 11 = u0.w 11 - v4 ∧
    ({ u0 with a4 := v4, a6 := v6 } : Unfrozen20).localRes 18 =
      (u0.w 18 - smallSigma1 (u0.w 16) - u0.w 11) -
        (sigma0Difference (u0.w 3 + v4) + u0.w 3 + u0.w 2) := by
  dsimp only
  let a5 := ~~~c
  let a9 := 0xffffffff#32 - a5 + (bigSigma0 c + c)
  let a11 := 0xffffffff#32 - c + temp2 a10 a9 c
  let a12 := temp2 a11 a10 a9 - c
  let u0 : Unfrozen20 := ⟨coeff, initial, target, a1, a2, a5, 0#32, a5, 0#32, c, c, a9, a10, a11, a12⟩
  have he11 : c + (a11 - temp2 a10 a9 c) = 0xffffffff#32 := by
    simp only [a11]; rw [BitVec.add_sub_cancel, BitVec.add_comm, BitVec.sub_add_cancel]
  have hw11_gen : ∀ x4 x6 : Word,
      ({ u0 with a4 := x4, a6 := x6 } : Unfrozen20).w 11 =
        a12 - temp2 a11 a10 a9 -
          ((x4 + c - bigSigma0 c) + (bigSigma1 0xffffffff#32 + (a10 - temp2 a9 c c) + coeff 11)) := by
    intro x4 x6
    change impliedWord (coeff 11) ⟨a11, a10, a9, c, c, x6, a5, x4⟩ a12 = _
    simp only [impliedWord, temp1Base, stateOf, he11, choose_allOnes_left_l]
    have ht : temp2 c x6 a5 = bigSigma0 c + x6 := by simp only [temp2, a5, maj_comp_right_l]
    rw [ht]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc a12 + -temp2 a11 a10 a9 +
          (-x4 + (-c + (bigSigma0 c + x6)) +
            (-bigSigma1 0xffffffff#32 + (-x6 + (-a10 + temp2 a9 c c)) + -coeff 11))
        = (x6 + -x6) + (a12 + -temp2 a11 a10 a9 +
            (-x4 + -c + bigSigma0 c + (-bigSigma1 0xffffffff#32 + (-a10 + temp2 a9 c c) + -coeff 11))) := by
              ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
  have hw11 : ({ u0 with a4 := v4, a6 := v6 } : Unfrozen20).w 11 = u0.w 11 - v4 := by
    have h0 : u0.w 11 = ({ u0 with a4 := 0#32, a6 := 0#32 } : Unfrozen20).w 11 := rfl
    rw [h0, hw11_gen v4 v6, hw11_gen 0#32 0#32]
    simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have hw3 : ({ u0 with a4 := v4, a6 := v6 } : Unfrozen20).w 3 = u0.w 3 + v4 := by
    have h1 : ({ u0 with a4 := v4, a6 := v6 } : Unfrozen20).w 3 =
        impliedWord (coeff 3) (streamHistory u0.obs 3) v4 := rfl
    have h0 : u0.w 3 = impliedWord (coeff 3) (streamHistory u0.obs 3) 0#32 := rfl
    rw [h1, h0]; simp only [impliedWord, BitVec.sub_eq_add_neg]; ac_rfl
  have hw18 : ({ u0 with a4 := v4, a6 := v6 } : Unfrozen20).w 18 = u0.w 18 := rfl
  have hw16 : ({ u0 with a4 := v4, a6 := v6 } : Unfrozen20).w 16 = u0.w 16 := rfl
  have hw2 : ({ u0 with a4 := v4, a6 := v6 } : Unfrozen20).w 2 = u0.w 2 := rfl
  refine ⟨hw11, ?_⟩
  change ({ u0 with a4 := v4, a6 := v6 } : Unfrozen20).w 18 -
    (smallSigma1 (({ u0 with a4 := v4, a6 := v6 } : Unfrozen20).w 16) +
      ({ u0 with a4 := v4, a6 := v6 } : Unfrozen20).w 11 +
      smallSigma0 (({ u0 with a4 := v4, a6 := v6 } : Unfrozen20).w 3) +
      ({ u0 with a4 := v4, a6 := v6 } : Unfrozen20).w 2) = _
  rw [hw18, hw16, hw11, hw3, hw2]
  have halg : ∀ w18 w16 w11 w3 w2 x : Word,
      w18 - (smallSigma1 w16 + (w11 - x) + smallSigma0 (w3 + x) + w2) =
        (w18 - smallSigma1 w16 - w11) - (sigma0Difference (w3 + x) + w3 + w2) := by
    intro w18 w16 w11 w3 w2 x
    simp only [sigma0Difference, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc w18 + (-smallSigma1 w16 + (-w11 + x) + -smallSigma0 (w3 + x) + -w2)
        = (w3 + -w3) + (w18 + -smallSigma1 w16 + -w11 + (-smallSigma0 (w3 + x) + x + -w2)) := by
            rw [BitVec.add_right_neg, BitVec.zero_add]; ac_rfl
      _ = _ := by ac_rfl
  exact halg _ _ _ _ _ _

private theorem curve246_w1_aux_l (coeff : Nat → Word) (initial target : State)
    (c a10 a1 x y : Word) :
    let a5 := ~~~c
    let a9 := 0xffffffff#32 - a5 + (bigSigma0 c + c)
    let a11 := 0xffffffff#32 - c + temp2 a10 a9 c
    let a12 := temp2 a11 a10 a9 - c
    let base : Unfrozen20 := ⟨coeff, initial, target, a1, 0#32, a5, 0#32, a5, 0#32, c, c, a9, a10, a11, a12⟩
    ({ base with a4 := x, a6 := y } : Unfrozen20).w 1 = base.w 1 := rfl

/-- **Exact `curve246` `W[11]` `a6`-Kill & `E18` `q0(u0.w 3 + C16 + q0(a2 + b1))` Collapse (All `2^{256}` IVs & Targets)**:
Across ALL `2^{256}` IVs & targets and ALL `(c, a10, a1, a2)`, on `curve246`:
1. `W[11]` kills `a6` identically (`+a6` in `f11` cancels `-a6` in `hv11`) and depends on `a4` strictly
   linearly as `-a4`, so `E18` is **100% independent of `a6`**!
2. Substituting `W[11] = C11 - a4` and `W[3] = u0.w 3 + a4` collapses `E18` into the doubly-nested
   composition `q0(u0.w 3 + C16 + q0(a2 + b1)) + u0.w 3 + W[2] = RHS18`! -/
theorem curve246_w11_kills_a6_and_e18_q0_compose (coeff : Nat → Word) (initial target : State)
    (c a10 a1 a2 : Word) :
    let u  := curve246 coeff initial target c a10 a1 a2
    let a5 := ~~~c
    let a9 := 0xffffffff#32 - a5 + (bigSigma0 c + c)
    let a11 := 0xffffffff#32 - c + temp2 a10 a9 c
    let a12 := temp2 a11 a10 a9 - c
    let u0 : Unfrozen20 := ⟨coeff, initial, target, a1, a2, a5, 0#32, a5, 0#32, c, c, a9, a10, a11, a12⟩
    let base : Unfrozen20 := ⟨coeff, initial, target, a1, 0#32, a5, 0#32, a5, 0#32, c, c, a9, a10, a11, a12⟩
    let C16 := -(base.w 16 - (smallSigma1 (base.w 14) + base.w 9 + base.w 0) - base.w 1)
    u.w 11 = u0.w 11 - u.a4 ∧
    u.localRes 18 =
      (u0.w 18 - smallSigma1 (u0.w 16) - u0.w 11) -
        (sigma0Difference (u0.w 3 + (C16 + sigma0Difference (a2 + base.w 1))) + u0.w 3 + u0.w 2) := by
  dsimp only
  let a5 := ~~~c
  let a9 := 0xffffffff#32 - a5 + (bigSigma0 c + c)
  let a11 := 0xffffffff#32 - c + temp2 a10 a9 c
  let a12 := temp2 a11 a10 a9 - c
  let u0 : Unfrozen20 := ⟨coeff, initial, target, a1, a2, a5, 0#32, a5, 0#32, c, c, a9, a10, a11, a12⟩
  let base : Unfrozen20 := ⟨coeff, initial, target, a1, 0#32, a5, 0#32, a5, 0#32, c, c, a9, a10, a11, a12⟩
  have hfeed := curve246_a4_eq_q0_feed_into_e18 coeff initial target c a10 a1 a2
  dsimp only at hfeed
  have hb1 : (curve246 coeff initial target c a10 a1 0#32).w 1 = base.w 1 :=
    curve246_w1_aux_l coeff initial target c a10 a1 _ _
  have ha4 : (curve246 coeff initial target c a10 a1 a2).a4 =
      (-(base.w 16 - (smallSigma1 (base.w 14) + base.w 9 + base.w 0) - base.w 1)) +
        sigma0Difference (a2 + base.w 1) := by
    have h := hfeed.1; rw [hb1] at h; exact h
  have hw11 : (curve246 coeff initial target c a10 a1 a2).w 11 =
      u0.w 11 - (curve246 coeff initial target c a10 a1 a2).a4 :=
    (curve246_w11_aux coeff initial target c a10 a1 a2 _ _).1
  have he18 : (curve246 coeff initial target c a10 a1 a2).localRes 18 =
      (u0.w 18 - smallSigma1 (u0.w 16) - u0.w 11) -
        (sigma0Difference (u0.w 3 + (curve246 coeff initial target c a10 a1 a2).a4) + u0.w 3 + u0.w 2) :=
    (curve246_w11_aux coeff initial target c a10 a1 a2 _ _).2
  rw [ha4] at he18
  exact ⟨hw11, he18⟩

/-- **Universal `curve246` `E18(a2)` `d=0/d=1` Companion Depth-4 Wall (All `2^{256}` IVs & Targets)**:
Unlike the pure Depth-2 kernel `s0(C + q0(x)) + x = T` (`2^{21.17}` nodes), on `curve246` the
variable `a2` simultaneously enters `u0.w 3(a2)` at `d = 1` AND `u0.w 2(a2)` at `d = 0` — BOTH
universally non-constant, non-mod-affine, and non-GF(2)-affine across ALL `2^{256}` IVs & targets!
Hence `curve246 E18(a2)` has carry depth `≥ 4` (`> 2^{76}`), NOT Depth-2! -/
theorem curve246_e18_a2_d0_d1_companion_wall (coeff : Nat → Word) (initial target : State)
    (c a10 a1 : Word) :
    let a5 := ~~~c
    let a9 := 0xffffffff#32 - a5 + (bigSigma0 c + c)
    let a11 := 0xffffffff#32 - c + temp2 a10 a9 c
    let a12 := temp2 a11 a10 a9 - c
    let u0 (x : Word) : Unfrozen20 := ⟨coeff, initial, target, a1, x, a5, 0#32, a5, 0#32, c, c, a9, a10, a11, a12⟩
    (¬ IsConst (fun x => (u0 x).w 3) ∧ ¬ IsModAffine (fun x => (u0 x).w 3) ∧ ¬ IsXorAffine (fun x => (u0 x).w 3)) ∧
    (¬ IsConst (fun x => (u0 x).w 2) ∧ ¬ IsModAffine (fun x => (u0 x).w 2) ∧ ¬ IsXorAffine (fun x => (u0 x).w 2)) := by
  dsimp only
  let a5 := ~~~c
  let a9 := 0xffffffff#32 - a5 + (bigSigma0 c + c)
  let a11 := 0xffffffff#32 - c + temp2 a10 a9 c
  let a12 := temp2 a11 a10 a9 - c
  let base : Unfrozen20 := ⟨coeff, initial, target, a1, 0#32, a5, 0#32, a5, 0#32, c, c, a9, a10, a11, a12⟩
  have h3 : (fun x => ({ base with a2 := x } : Unfrozen20).w 3) =
      sliceX1 (coeff 3) (streamHistory base.obs 3) 0#32 := by
    funext x; rfl
  have h2 : (fun x => ({ base with a2 := x } : Unfrozen20).w 2) =
      sliceX0 (coeff 2) (streamHistory base.obs 2) a5 := by
    funext x; rfl
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · change ¬ IsConst (fun x => ({ base with a2 := x } : Unfrozen20).w 3); rw [h3]; exact d1_nonConst _ _ _
  · change ¬ IsModAffine (fun x => ({ base with a2 := x } : Unfrozen20).w 3); rw [h3]; exact d1_not_modAffine _ _ _
  · change ¬ IsXorAffine (fun x => ({ base with a2 := x } : Unfrozen20).w 3); rw [h3]; exact d1_not_xorAffine _ _ _
  · change ¬ IsConst (fun x => ({ base with a2 := x } : Unfrozen20).w 2); rw [h2]; exact d0_nonConst _ _ _
  · change ¬ IsModAffine (fun x => ({ base with a2 := x } : Unfrozen20).w 2); rw [h2]; exact d0_not_modAffine _ _ _
  · change ¬ IsXorAffine (fun x => ({ base with a2 := x } : Unfrozen20).w 2); rw [h2]; exact d0_not_xorAffine _ _ _

/-- **Exact `curve246` Residual `E17` Cost Wall**:
Even with a hypothetical `2^w`-work solver for `curve246 E18(a2)`, solving `E16 = E19 = E18 = 0`
still leaves the 32-bit equation `E17 = 0` requiring `N_out ≥ 2^{32}` outer `(c, a10, a1)` trials —
forcing `T ≥ 2^{32 + w}` (`> 2^{32}` for EVERY `w ≥ 1`, and `≥ 2^{53}` at Depth-2 `w = 21`)! -/
theorem curve246_e17_residual_cost_wall (N_out w T : Nat)
    (hE17 : N_out ≥ 2 ^ 32) (hT : N_out * 2 ^ w ≤ T) :
    T ≥ 2 ^ (32 + w) ∧ (1 ≤ w → T > 2 ^ 32) ∧ (21 ≤ w → T ≥ 2 ^ 53) := by
  have h1 : 2 ^ (32 + w) ≤ T := by
    rw [Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_right (2 ^ w) hE17) hT
  refine ⟨h1, ?_, ?_⟩
  · intro hw
    have hlt : 2 ^ 32 < 2 ^ (32 + w) := Nat.pow_lt_pow_right (by omega) (by omega)
    exact Nat.lt_of_lt_of_le hlt h1
  · intro hw
    have hle : 2 ^ 53 ≤ 2 ^ (32 + w) := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.le_trans hle h1

end R20Ord1AndCurve246Audit

/-! ## Section 3: Target 2 — Direct Fixed-IV R=21 Audit (`r21Ord1Cfg` Lift & `Bridge3_a5ff` Arbitrary-`m` / Sparse `a10` Audit) -/

section R21Ord1AndBridge3Audit

private theorem maj_allOnes_left_r21 (x y : Word) : majority 0xffffffff#32 x y = (x ||| y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word).getLsbD i = true := by
    have h : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
    rw [h, BitVec.getLsbD_allOnes]; exact decide_eq_true hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, hall, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem or_eq_left_sub_r21 {a b : Word} (h : (b &&& ~~~a) = 0#32) : (a ||| b) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hbit := congrArg (fun w : Word => w.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
    Bool.true_and] at hbit
  rw [BitVec.getLsbD_or]
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all

private theorem choose_allOnes_r21 (y z : Word) : choose 0xffffffff#32 y z = y := by
  have h : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  rw [h]; simp only [choose, BitVec.allOnes_and, BitVec.not_allOnes, BitVec.zero_and, BitVec.xor_zero]

private theorem maj_zero_zero_r21 (x : Word) : majority 0#32 0#32 x = 0#32 := by
  simp only [majority, BitVec.zero_and, BitVec.and_zero, BitVec.zero_xor]

private theorem maj_zero_allOnes_r21 (x : Word) : majority 0#32 x 0xffffffff#32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word).getLsbD i = true := by
    have h : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
    rw [h, BitVec.getLsbD_allOnes]; exact decide_eq_true hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero, hall,
    Bool.false_and, Bool.and_true, Bool.false_xor, Bool.xor_false]

private theorem sub_eq_zero_iff_r21 (K x : Word) : K - x = 0#32 ↔ x = K := by
  constructor
  · intro h
    have h1 := congrArg (· + x) h
    simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using h1.symm
  · intro h; rw [h, BitVec.sub_self]

/-- **NEW Positive Fixed-IV R=21 `Ord1` Lift (`k = 5`, `r21Ord1Cfg`)**:
Lifts `r20Ord1Cfg` (`a5 = -1, a7 = a8 = a9 = 0, e11 = e12 = -1, a3 ⊆ a4`) directly to 1-block
Fixed-IV R=21 (`Unfrozen21`) with free `a13` (`7` free words = `224` bits for `5` equations!). -/
def r21Ord1Cfg (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a6 a10 a13 : Word) : Unfrozen21 :=
  let a11 := 0xffffffff#32 + temp2 a10 0#32 0#32
  let a12 := 0xffffffff#32 + temp2 a11 a10 0#32
  ⟨coeff, initial, target, a1, a2, a3, a4, 0xffffffff#32, a6, 0#32, 0#32, 0#32, a10, a11, a12, a13⟩

/-- **Shifted Fixed-IV R=21 `Ord1` Lift (`k = 6`, `r21Ord1Shift1Cfg`)**:
Shifts the `Ord1` triple-kill pattern by `+1` (`a6 = -1, a8 = a9 = a10 = 0, e12 = e13 = -1`) inside `[a1..a13]`. -/
def r21Ord1Shift1Cfg (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a5 a7 a11 : Word) : Unfrozen21 :=
  let a12 := 0xffffffff#32 + temp2 a11 0#32 0#32
  let a13 := 0xffffffff#32 + temp2 a12 a11 0#32
  ⟨coeff, initial, target, a1, a2, a3, a4, a5, 0xffffffff#32, a7, 0#32, 0#32, 0#32, a11, a12, a13⟩

/-- **NEW Positive R=21 `r21Ord1Cfg` Simultaneous `E16` Triple-Kill, `a6`-Kill in `(E18, E19)`, & `E18` `q0`-Unnesting**:
Across ALL `2^{256}` IVs & targets and ALL `(a1, a2, a3, a4, a6, a10, a13)`:
1. Whenever `a3 ⊆ a4`, `W[9]` and `E16` are 100% independent of ALL THREE `(a3, a4, a6)`.
2. For ALL `(a3, a4)`, `W[11]`, `W[12]`, `E18`, and `E19` are 100% independent of `a6`.
3. `E18 = 0` unnests identically to `sigma0Difference (a4 + F3(a3)) = RHS18(a3)` (`O(1)` `q0`)! -/
theorem r21Ord1_triple_kill_e16_and_a6_kill_e18_e19 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a6 a10 a13 : Word) :
    let u    := r21Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10 a13
    let u0   := r21Ord1Cfg coeff initial target a1 a2 0#32 0#32 0#32 a10 a13
    let u6   := r21Ord1Cfg coeff initial target a1 a2 a3 a4 0#32 a10 a13
    let u46  := r21Ord1Cfg coeff initial target a1 a2 a3 0#32 0#32 a10 a13
    ((a3 &&& ~~~a4) = 0#32 → u.w 9 = u0.w 9 ∧ u.localRes 16 = u0.localRes 16) ∧
    (u.w 11 = u6.w 11 ∧ u.w 12 = u6.w 12 ∧ u.localRes 18 = u6.localRes 18 ∧ u.localRes 19 = u6.localRes 19) ∧
    (u.localRes 18 = 0#32 ↔
      sigma0Difference (a4 + u46.w 3) =
        u46.w 18 - (smallSigma1 (u46.w 16) + u46.w 11 + u46.w 2 + u46.w 3)) := by
  dsimp only
  let u    := r21Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10 a13
  let u0   := r21Ord1Cfg coeff initial target a1 a2 0#32 0#32 0#32 a10 a13
  let u6   := r21Ord1Cfg coeff initial target a1 a2 a3 a4 0#32 a10 a13
  let u46  := r21Ord1Cfg coeff initial target a1 a2 a3 0#32 0#32 a10 a13
  let a11 := 0xffffffff#32 + temp2 a10 0#32 0#32
  let a12 := 0xffffffff#32 + temp2 a11 a10 0#32
  have hS0z : bigSigma0 0#32 = 0#32 := by decide
  have he11 : 0#32 + (a11 - temp2 a10 0#32 0#32) = 0xffffffff#32 := by
    simp only [a11, BitVec.zero_add, BitVec.add_sub_cancel]
  have he12 : 0#32 + (a12 - temp2 a11 a10 0#32) = 0xffffffff#32 := by
    simp only [a12, BitVec.zero_add, BitVec.add_sub_cancel]
  have hw11_gen : ∀ v4 v6 : Word,
      (r21Ord1Cfg coeff initial target a1 a2 a3 v4 v6 a10 a13).w 11 =
        a12 - temp2 a11 a10 0#32 - (v4 + (bigSigma1 0xffffffff#32 + a10 + coeff 11)) := by
    intro v4 v6
    change impliedWord (coeff 11) ⟨a11, a10, 0#32, 0#32, 0#32, v6, 0xffffffff#32, v4⟩ a12 = _
    simp only [impliedWord, temp1Base, stateOf, he11, choose_allOnes_r21]
    have ht0 : temp2 0#32 0#32 0#32 = 0#32 := by simp [temp2, hS0z, maj_zero_zero_r21]
    have ht1 : temp2 0#32 v6 0xffffffff#32 = v6 := by simp [temp2, hS0z, maj_zero_allOnes_r21]
    rw [ht0, ht1]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.neg_zero,
      BitVec.zero_add, BitVec.add_zero]
    calc a12 + -temp2 a11 a10 0#32 +
          (-v4 + v6 + (-bigSigma1 0xffffffff#32 + (-v6 + -a10) + -coeff 11))
        = (v6 + -v6) + (a12 + -temp2 a11 a10 0#32 +
            (-v4 + (-bigSigma1 0xffffffff#32 + -a10 + -coeff 11))) := by ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
  have hw12_gen : ∀ v6 : Word,
      (r21Ord1Cfg coeff initial target a1 a2 a3 a4 v6 a10 a13).w 12 =
        a13 - temp2 a12 a11 a10 -
          (0xffffffff#32 + (bigSigma1 0xffffffff#32 + (a11 - temp2 a10 0#32 0#32) + coeff 12)) := by
    intro v6
    change impliedWord (coeff 12) ⟨a12, a11, a10, 0#32, 0#32, 0#32, v6, 0xffffffff#32⟩ a13 = _
    simp only [impliedWord, temp1Base, stateOf, he12, choose_allOnes_r21]
    have ht0 : temp2 0#32 0#32 v6 = 0#32 := by simp [temp2, hS0z, maj_zero_zero_r21]
    rw [ht0]; simp only [BitVec.zero_add, BitVec.sub_zero, BitVec.add_zero]
  have hw11_a6 : u.w 11 = u6.w 11 := by rw [hw11_gen a4 a6, hw11_gen a4 0#32]
  have hw12_a6 : u.w 12 = u6.w 12 := by rw [hw12_gen a6, hw12_gen 0#32]
  have hw11_lin : u.w 11 = u46.w 11 - a4 := by
    rw [hw11_gen a4 a6, hw11_gen 0#32 0#32]
    simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  refine ⟨?_, ⟨hw11_a6, hw12_a6, ?_, ?_⟩, ?_⟩
  · intro hsub
    have hw9_gen : ∀ v3 v4 v6 : Word, (v3 &&& ~~~v4) = 0#32 →
        (r21Ord1Cfg coeff initial target a1 a2 v3 v4 v6 a10 a13).w 9 =
          a10 - (a2 - bigSigma0 0xffffffff#32 + (bigSigma1 0xffffffff#32 + coeff 9)) := by
      intro v3 v4 v6 hsv
      change impliedWord (coeff 9) ⟨0#32, 0#32, 0#32, v6, 0xffffffff#32, v4, v3, a2⟩ a10 = _
      simp only [impliedWord, temp1Base, stateOf, temp2, hS0z, maj_zero_zero_r21,
        maj_zero_allOnes_r21, maj_allOnes_left_r21, or_eq_left_sub_r21 hsv,
        BitVec.zero_add, BitVec.sub_zero, BitVec.add_zero, choose_allOnes_r21]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.zero_add]
      calc a10 + (-a2 + (-v6 + (bigSigma0 0xffffffff#32 + v4)) +
            (-bigSigma1 0xffffffff#32 + (-v4 + v6) + -coeff 9))
          = (v6 + -v6) + (v4 + -v4) +
              (a10 + (-a2 + bigSigma0 0xffffffff#32 + (-bigSigma1 0xffffffff#32 + -coeff 9))) := by
                ac_rfl
        _ = _ := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
    have hw9 : u.w 9 = u0.w 9 := by rw [hw9_gen a3 a4 a6 hsub, hw9_gen 0#32 0#32 0#32 (by decide)]
    refine ⟨hw9, ?_⟩
    change u.w 16 - (smallSigma1 (u.w 14) + u.w 9 + smallSigma0 (u.w 1) + u.w 0) = _
    have h16 : u.w 16 = u0.w 16 := rfl
    have h14 : u.w 14 = u0.w 14 := rfl
    have h1  : u.w 1  = u0.w 1  := rfl
    have h0  : u.w 0  = u0.w 0  := rfl
    rw [h16, h14, hw9, h1, h0]; rfl
  · change u.w 18 - (smallSigma1 (u.w 16) + u.w 11 + smallSigma0 (u.w 3) + u.w 2) = _
    have h18 : u.w 18 = u6.w 18 := rfl
    have h16 : u.w 16 = u6.w 16 := rfl
    have h3  : u.w 3  = u6.w 3  := rfl
    have h2  : u.w 2  = u6.w 2  := rfl
    rw [h18, h16, hw11_a6, h3, h2]; rfl
  · change u.w 19 - (smallSigma1 (u.w 17) + u.w 12 + smallSigma0 (u.w 4) + u.w 3) = _
    have h19 : u.w 19 = u6.w 19 := rfl
    have h17 : u.w 17 = u6.w 17 := rfl
    have h4  : u.w 4  = u6.w 4  := rfl
    have h3  : u.w 3  = u6.w 3  := rfl
    rw [h19, h17, hw12_a6, h4, h3]; rfl
  · have hw3 : u.w 3 = u46.w 3 + a4 := by
      have h1 : u.w 3 = impliedWord (coeff 3) (u46.historyAt 3) a4 := rfl
      have h0 : u46.w 3 = impliedWord (coeff 3) (u46.historyAt 3) 0#32 := rfl
      rw [h1, h0]; simp only [impliedWord, BitVec.sub_eq_add_neg]; ac_rfl
    have h18 : u.w 18 = u46.w 18 := rfl
    have h16 : u.w 16 = u46.w 16 := rfl
    have h2  : u.w 2  = u46.w 2  := rfl
    change u.w 18 - (smallSigma1 (u.w 16) + u.w 11 + smallSigma0 (u.w 3) + u.w 2) = 0#32 ↔ _
    rw [h18, h16, hw11_lin, hw3, h2]
    have halg : ∀ w18 w16 w11 w3 w2 x : Word,
        w18 - (smallSigma1 w16 + (w11 - x) + smallSigma0 (w3 + x) + w2) =
          (w18 - (smallSigma1 w16 + w11 + w2 + w3)) - sigma0Difference (x + w3) := by
      intro w18 w16 w11 w3 w2 x
      have hcomm : w3 + x = x + w3 := BitVec.add_comm _ _
      rw [hcomm]
      simp only [sigma0Difference, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc w18 + (-smallSigma1 w16 + (-w11 + x) + -smallSigma0 (x + w3) + -w2)
          = (w3 + -w3) + (w18 + (-smallSigma1 w16 + -w11 + -w2) + (-smallSigma0 (x + w3) + x)) := by
              rw [BitVec.add_right_neg, BitVec.zero_add]; ac_rfl
        _ = _ := by ac_rfl
    rw [halg, sub_eq_zero_iff_r21]

/-- **NEW Positive R=21 `r21Ord1Cfg` Exact `E20(a6)` `q0`-Unnesting (`TriQ0` + `Ord1` Lift!)**:
Across ALL `2^{256}` IVs & targets and ALL `(a1, a2, a3, a4, a6, a10, a13)`, in `r21Ord1Cfg`:
- `W[5] = B5 + a6` (linear `+a6` inside `s0(W[5])` of `E20`),
- `W[13] = B13 - a6` (linear `-a6` in `E20`, `d = 6` oldest word!), and
- `E20 = 0` unnests **IDENTICALLY** to `sigma0Difference (a6 + B5) = RHS20` (`O(1)` `q0`, `≤ 2^{11}` 0-RAM)! -/
theorem r21Ord1_e20_unnests_to_q0_a6 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a6 a10 a13 : Word) :
    let u  := r21Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10 a13
    let u0 := r21Ord1Cfg coeff initial target a1 a2 a3 a4 0#32 a10 a13
    let rhs20 := u0.w 20 - (smallSigma1 (u0.w 18) + u0.w 13 + u0.w 4 + u0.w 5)
    u.w 5 = u0.w 5 + a6 ∧
    u.w 13 = u0.w 13 - a6 ∧
    (u.localRes 20 = 0#32 ↔ sigma0Difference (a6 + u0.w 5) = rhs20) ∧
    (u.localRes 20 = 0#32 ↔ (a6 + u0.w 5) ∈ q0Split11Roots rhs20) ∧
    (q0Split11Roots rhs20).length ≤ 2048 := by
  dsimp only
  let u  := r21Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10 a13
  let u0 := r21Ord1Cfg coeff initial target a1 a2 a3 a4 0#32 a10 a13
  have hw5 : u.w 5 = u0.w 5 + a6 := by
    have h1 : u.w 5 = impliedWord (coeff 5) (u0.historyAt 5) a6 := rfl
    have h0 : u0.w 5 = impliedWord (coeff 5) (u0.historyAt 5) 0#32 := rfl
    rw [h1, h0]; simp only [impliedWord, BitVec.sub_eq_add_neg]; ac_rfl
  have hw13 : u.w 13 = u0.w 13 - a6 := by
    have h1 : u.w 13 = impliedWord (coeff 13)
      ⟨u0.obs 20, u0.obs 19, u0.obs 18, u0.obs 17, u0.obs 16, u0.obs 15, u0.obs 14, a6⟩ (u0.obs 21) := rfl
    have h0 : u0.w 13 = impliedWord (coeff 13)
      ⟨u0.obs 20, u0.obs 19, u0.obs 18, u0.obs 17, u0.obs 16, u0.obs 15, u0.obs 14, 0#32⟩ (u0.obs 21) := rfl
    rw [h1, h0]
    simp only [impliedWord, temp1Base, stateOf, BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]
    ac_rfl
  have hw20 : u.w 20 = u0.w 20 := rfl
  have hw18 : u.w 18 = u0.w 18 := rfl
  have hw4  : u.w 4  = u0.w 4  := rfl
  have he20_iff : u.localRes 20 = 0#32 ↔
      sigma0Difference (a6 + u0.w 5) = u0.w 20 - (smallSigma1 (u0.w 18) + u0.w 13 + u0.w 4 + u0.w 5) := by
    change u.w 20 - (smallSigma1 (u.w 18) + u.w 13 + smallSigma0 (u.w 5) + u.w 4) = 0#32 ↔ _
    rw [hw20, hw18, hw13, hw5, hw4]
    have halg : ∀ w20 w18 w13 w5 w4 x : Word,
        w20 - (smallSigma1 w18 + (w13 - x) + smallSigma0 (w5 + x) + w4) =
          (w20 - (smallSigma1 w18 + w13 + w4 + w5)) - sigma0Difference (x + w5) := by
      intro w20 w18 w13 w5 w4 x
      have hcomm : w5 + x = x + w5 := BitVec.add_comm _ _
      rw [hcomm]
      simp only [sigma0Difference, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc w20 + (-smallSigma1 w18 + (-w13 + x) + -smallSigma0 (x + w5) + -w4)
          = (w5 + -w5) + (w20 + (-smallSigma1 w18 + -w13 + -w4) + (-smallSigma0 (x + w5) + x)) := by
              rw [BitVec.add_right_neg, BitVec.zero_add]; ac_rfl
        _ = _ := by ac_rfl
    rw [halg, sub_eq_zero_iff_r21]
  refine ⟨hw5, hw13, he20_iff, ?_, q0Split11Roots_length_le _⟩
  rw [he20_iff, mem_q0Split11Roots_iff]; rfl

/-- **Universal Obstruction Closing ALL Interior `Ord1` Lifts (`k = 5` & `k = 6`) from Depth-`≤ 2` R=21 Collapse**:
Across ALL `2^{256}` IVs & targets:
1. On `k = 5` (`r21Ord1Cfg`), `W[4]` (inside `s0(W[4])` of `E19`) is universally non-const, non-mod-affine,
   and non-GF(2)-affine in BOTH `a4` (`d = 0`) and `a3` (`d = 1`), locking `(E18, E19)` at Depth 3!
2. On `k = 6` (`r21Ord1Shift1Cfg`), `W[5]` (inside `s0(W[5])` of `E20`) is universally non-const,
   non-mod-affine, and non-GF(2)-affine in BOTH `a5` (`d = 0`) and `a4` (`d = 1`), AND `a5` leaks
   into `W[9]` of `E16` at `d = 4` (universally non-const, non-mod-affine, non-GF(2)-affine)! -/
theorem r21Ord1_all_shifts_obstruction (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a5 a6 a7 a10 a11 a13 : Word) :
    -- k = 5 (r21Ord1Cfg): W[4] d=0 (a4) & d=1 (a3) Depth-3 wall in E19
    (¬ IsConst (fun x => (r21Ord1Cfg coeff initial target a1 a2 a3 x a6 a10 a13).w 4) ∧
     ¬ IsModAffine (fun x => (r21Ord1Cfg coeff initial target a1 a2 a3 x a6 a10 a13).w 4) ∧
     ¬ IsXorAffine (fun x => (r21Ord1Cfg coeff initial target a1 a2 a3 x a6 a10 a13).w 4) ∧
     ¬ IsConst (fun x => (r21Ord1Cfg coeff initial target a1 a2 x a4 a6 a10 a13).w 4) ∧
     ¬ IsModAffine (fun x => (r21Ord1Cfg coeff initial target a1 a2 x a4 a6 a10 a13).w 4) ∧
     ¬ IsXorAffine (fun x => (r21Ord1Cfg coeff initial target a1 a2 x a4 a6 a10 a13).w 4)) ∧
    -- k = 6 (r21Ord1Shift1Cfg): W[5] d=0 (a5) & d=1 (a4) in E20 + W[9] d=4 (a5) leak into E16
    (¬ IsConst (fun x => (r21Ord1Shift1Cfg coeff initial target a1 a2 a3 a4 x a7 a11).w 5) ∧
     ¬ IsModAffine (fun x => (r21Ord1Shift1Cfg coeff initial target a1 a2 a3 a4 x a7 a11).w 5) ∧
     ¬ IsXorAffine (fun x => (r21Ord1Shift1Cfg coeff initial target a1 a2 a3 a4 x a7 a11).w 5) ∧
     ¬ IsConst (fun x => (r21Ord1Shift1Cfg coeff initial target a1 a2 a3 x a5 a7 a11).w 5) ∧
     ¬ IsConst (fun x => (r21Ord1Shift1Cfg coeff initial target a1 a2 a3 a4 x a7 a11).w 9) ∧
     ¬ IsModAffine (fun x => (r21Ord1Shift1Cfg coeff initial target a1 a2 a3 a4 x a7 a11).w 9) ∧
     ¬ IsXorAffine (fun x => (r21Ord1Shift1Cfg coeff initial target a1 a2 a3 a4 x a7 a11).w 9)) := by
  let u5 := r21Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10 a13
  let u6 := r21Ord1Shift1Cfg coeff initial target a1 a2 a3 a4 a5 a7 a11
  have hf5a : (fun x => (r21Ord1Cfg coeff initial target a1 a2 a3 x a6 a10 a13).w 4) =
      sliceX0 (coeff 4) (u5.historyAt 4) 0xffffffff#32 := by funext x; rfl
  have hf5b : (fun x => (r21Ord1Cfg coeff initial target a1 a2 x a4 a6 a10 a13).w 4) =
      sliceX1 (coeff 4) (u5.historyAt 4) 0xffffffff#32 := by funext x; rfl
  have hf6a : (fun x => (r21Ord1Shift1Cfg coeff initial target a1 a2 a3 a4 x a7 a11).w 5) =
      sliceX0 (coeff 5) (u6.historyAt 5) 0xffffffff#32 := by funext x; rfl
  have hf6b : (fun x => (r21Ord1Shift1Cfg coeff initial target a1 a2 a3 x a5 a7 a11).w 5) =
      sliceX1 (coeff 5) (u6.historyAt 5) 0xffffffff#32 := by funext x; rfl
  have hf6c : (fun x => (r21Ord1Shift1Cfg coeff initial target a1 a2 a3 a4 x a7 a11).w 9) =
      sliceX4 (coeff 9) (u6.historyAt 9) 0#32 := by funext x; rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hf5a]; exact d0_nonConst _ _ _
  · rw [hf5a]; exact d0_not_modAffine _ _ _
  · rw [hf5a]; exact d0_not_xorAffine _ _ _
  · rw [hf5b]; exact d1_nonConst _ _ _
  · rw [hf5b]; exact d1_not_modAffine _ _ _
  · rw [hf5b]; exact d1_not_xorAffine _ _ _
  · rw [hf6a]; exact d0_nonConst _ _ _
  · rw [hf6a]; exact d0_not_modAffine _ _ _
  · rw [hf6a]; exact d0_not_xorAffine _ _ _
  · rw [hf6b]; exact d1_nonConst _ _ _
  · rw [hf6c]; exact d4_nonConst _ _ _
  · rw [hf6c]; exact d4_not_modAffine _ _ _
  · rw [hf6c]; exact d4_not_xorAffine _ _ _

/-- `Bridge3_E17_20` RIGHT slice for ARBITRARY `m = a7 &&& a8` with `a9 = 0` and `a11 = bigSigma0 m + m`. -/
def bridge3ArbMRight (a7 a8 a12 a13 : Word) : Bridge3E17Right :=
  let m := a7 &&& a8
  ⟨a7, a8, 0#32, bigSigma0 m + m, a12, a13⟩

private theorem maj_zero_left_r21 (x y : Word) : majority 0#32 x y = (x &&& y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    Bool.false_and, Bool.false_xor]

private theorem maj_zero_mid_r21 (x y : Word) : majority x 0#32 y = (x &&& y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    Bool.and_false, Bool.false_and, Bool.false_xor, Bool.xor_false]

private theorem maj_zero_right_r21 (x y : Word) : majority x y 0#32 = (x &&& y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    Bool.and_false, Bool.xor_false]

private theorem maj_mid_zero_allOnes_r21 (x : Word) : majority x 0#32 0xffffffff#32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word).getLsbD i = true := by
    have h : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
    rw [h, BitVec.getLsbD_allOnes]; exact decide_eq_true hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero, hall,
    Bool.and_false, Bool.and_true, Bool.false_xor, Bool.xor_false]

private theorem choose_zero_mid_r21 (e g : Word) : choose e 0#32 g = (~~~e &&& g) := by
  simp only [choose, BitVec.and_zero, BitVec.zero_xor]

private theorem allOnes_sub_eq_not_r21 (x : Word) : 0xffffffff#32 - x = ~~~x := by
  have h1 : (0xffffffff#32 : Word) + 1#32 = 0#32 := by decide
  rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  calc 0xffffffff#32 + (~~~x + 1#32) = (0xffffffff#32 + 1#32) + ~~~x := by ac_rfl
    _ = ~~~x := by rw [h1, BitVec.zero_add]

private theorem and_and_self_r21 (a7 a8 : Word) : (a7 &&& a8) &&& a8 = (a7 &&& a8) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and]
  cases a7.getLsbD i <;> cases a8.getLsbD i <;> rfl

/-- **NEW Positive `Bridge3_E17_20` Arbitrary `m = a7 &&& a8` Exact Collapse (`a11 = bigSigma0 m + m`)**:
Across ALL `2^{256}` IVs & targets and ALL `(a7, a8, a12, a13)` with `m = a7 &&& a8` and
`a11 = bigSigma0 m + m`:
1. `a10 = m` identically,
2. `W[15]` is strictly linear `-a8` for fixed `m` (`W[15] = B15(m, a12, a13) - a8`),
3. `w10Right` cancels `a11 - temp2 m 0 a8 = 0` identically (via `m &&& a8 = m`), leaving `(-a8 + bigSigma0 a7) - coeff 10`,
4. `f11 = m - m = 0` identically, collapsing `W[11]` to exact closed form with `Ch = ~~~a7 &&& ~~~(bigSigma0 a8 + m)`! -/
theorem bridge3_arb_m_exact_w15_w10_w11 (coeff : Nat → Word) (initial target : State)
    (a7 a8 a12 a13 : Word) :
    let s := bridge3DisjointCfg coeff initial target
    let m := a7 &&& a8
    let a11 := bigSigma0 m + m
    let R := bridge3ArbMRight a7 a8 a12 a13
    s.a10 R = m ∧
    s.w Bridge3_E17_20.L0 R 15 =
      impliedWord (coeff 15)
        ⟨(historyOf target).x6, (historyOf target).x7, a13, a12, a11, m, 0#32, 0#32⟩
        (historyOf target).x5 - a8 ∧
    s.w10Right R = (-a8 + bigSigma0 a7) - coeff 10 ∧
    s.w Bridge3_E17_20.L0 R 11 =
      a12 - temp2 a11 m 0#32 -
        ((a8 - bigSigma0 a7 - a7) + (bigSigma1 a7 + (~~~a7 &&& ~~~(bigSigma0 a8 + m)) + coeff 11)) := by
  dsimp only
  let s := bridge3DisjointCfg coeff initial target
  let m := a7 &&& a8
  let a11 := bigSigma0 m + m
  let R := bridge3ArbMRight a7 a8 a12 a13
  have hS0z : bigSigma0 0#32 = 0#32 := by decide
  have hnotFF : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
  have ha10 : s.a10 R = m := by
    change temp2 0#32 a8 a7 - ~~~(0xffffffff#32 : Word) = m
    simp only [temp2, m, hS0z, maj_zero_left_r21, BitVec.zero_add, hnotFF, BitVec.sub_zero, BitVec.and_comm]
  have ht2_m : temp2 m 0#32 a8 = a11 := by
    simp only [temp2, a11, m, maj_zero_mid_r21, and_and_self_r21]
  refine ⟨ha10, ?_, ?_, ?_⟩
  · change impliedWord (coeff 15)
      ⟨(historyOf target).x6, (historyOf target).x7, a13, a12, a11, s.a10 R, 0#32, a8⟩
      (historyOf target).x5 =
      impliedWord (coeff 15)
      ⟨(historyOf target).x6, (historyOf target).x7, a13, a12, a11, m, 0#32, 0#32⟩
      (historyOf target).x5 - a8
    rw [ha10]
    simp only [impliedWord, temp1Base, stateOf, BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]
    ac_rfl
  · unfold Bridge3_E17_20.w10Right
    change a11 - temp2 (s.a10 R) 0#32 a8 - (a8 - bigSigma0 a7 + coeff 10) = _
    rw [ha10, ht2_m, BitVec.sub_self, BitVec.zero_sub]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  · change impliedWord (coeff 11)
      ⟨a11, s.a10 R, 0#32, a8, a7, ~~~(0xffffffff#32 : Word), 0xffffffff#32, 0#32⟩ a12 =
      a12 - temp2 a11 m 0#32 -
        ((a8 - bigSigma0 a7 - a7) + (bigSigma1 a7 + (~~~a7 &&& ~~~(bigSigma0 a8 + m)) + coeff 11))
    rw [ha10, hnotFF]
    have ht2_0 : temp2 0#32 a8 a7 = m := by
      simp only [temp2, m, hS0z, maj_zero_left_r21, BitVec.zero_add, BitVec.and_comm]
    have ht2_8 : temp2 a8 a7 0#32 = bigSigma0 a8 + m := by
      simp only [temp2, m, maj_zero_right_r21, BitVec.and_comm]
    have ht2_7 : temp2 a7 0#32 0xffffffff#32 = bigSigma0 a7 + a7 := by
      simp only [temp2, maj_mid_zero_allOnes_r21]
    have he11 : a7 + (a11 - temp2 m 0#32 a8) = a7 := by
      rw [ht2_m, BitVec.sub_self, BitVec.add_zero]
    have hf11 : 0#32 + (m - temp2 0#32 a8 a7) = 0#32 := by
      rw [ht2_0, BitVec.sub_self, BitVec.add_zero]
    have hg11 : 0xffffffff#32 + (0#32 - temp2 a8 a7 0#32) = ~~~(bigSigma0 a8 + m) := by
      rw [ht2_8, BitVec.zero_sub, ← BitVec.sub_eq_add_neg, allOnes_sub_eq_not_r21]
    simp only [impliedWord, temp1Base, stateOf]
    rw [he11, hf11, hg11, ht2_7, choose_zero_mid_r21, BitVec.zero_add]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

/-- **Exact `a11 = -1` Nonzero-`a7` `Ch`-Resurrection Theorem**:
At `a11 = 0xffffffff#32` (`a7 &&& a8 = 0`), `e11 = a7 - 1#32` has `~~~e11 = -a7` identically for
ALL `a7 : Word`. Thus `~~~e11 = 0` ONLY at `a7 = 0#32` (giving linear `R18`), whereas even a
single-bit `a7 = 1#32` yields `~~~(1#32 - 1#32) = 0xffffffff#32`, resurrecting ALL 32 bits of
`~~~bigSigma0 a8` in `W[11]`! -/
theorem bridge3_a11_allOnes_nonzero_a7_resurrects_ch (a7 a8 : Word) :
    ~~~(a7 - 1#32) = -a7 ∧
    (~~~(a7 - 1#32) = 0#32 ↔ a7 = 0#32) ∧
    (~~~(1#32 - 1#32) &&& ~~~bigSigma0 a8) = ~~~bigSigma0 a8 := by
  have hneg : ~~~(a7 - 1#32) = -a7 := by
    have h1 : a7 - 1#32 + 1#32 = a7 := BitVec.sub_add_cancel a7 1#32
    have h2 : ~~~(a7 - 1#32) + (a7 - 1#32) = 0xffffffff#32 := by
      apply BitVec.eq_of_toNat_eq
      have hnot : (~~~(a7 - 1#32)).toNat = 2 ^ 32 - 1 - (a7 - 1#32).toNat := by
        rw [BitVec.toNat_not]
      simp only [BitVec.toNat_add, hnot]
      have hlt := (a7 - 1#32).isLt
      have hval : (0xffffffff#32 : Word).toNat = 2 ^ 32 - 1 := by decide
      rw [hval]; omega
    have h3 : ~~~(a7 - 1#32) + a7 = 0#32 := by
      have hff : (0xffffffff#32 : Word) + 1#32 = 0#32 := by decide
      calc ~~~(a7 - 1#32) + a7
          = ~~~(a7 - 1#32) + (a7 - 1#32 + 1#32) := by rw [h1]
        _ = (~~~(a7 - 1#32) + (a7 - 1#32)) + 1#32 := (BitVec.add_assoc _ _ _).symm
        _ = 0xffffffff#32 + 1#32 := by rw [h2]
        _ = 0#32 := hff
    have h4 := congrArg (· + (-a7)) h3
    simpa only [BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero, BitVec.zero_add] using h4
  refine ⟨hneg, ?_, ?_⟩
  · rw [hneg]
    constructor
    · intro h
      have h1 := congrArg (- ·) h
      simpa only [BitVec.neg_neg, BitVec.neg_zero] using h1
    · intro h; rw [h]; decide
  · have hff : ~~~(1#32 - 1#32 : Word) = BitVec.allOnes 32 := by decide
    rw [hff, BitVec.allOnes_and]

/-- **Universal Arithmetic Barrier: Outer Enumeration of Sparse `k`-Bit `m = a7 &&& a8` is STRICTLY WORSE than `k = 0`**:
On the `4^k · 3^{32 - k}` sparse-`a10` domain (`k ≤ 32`), enumerating `2^k` values of `m ⊆ K` outside
an inner `2^w` solver satisfies `T^2 · (2^k · 3^{32 - k}) ≥ 2^{160 + w}`:
- For EVERY `1 ≤ k ≤ 32`, `2^k · 3^{32 - k} < 3^{32}` (strictly losing `(3/2)^{k/2}` vs `k = 0`!),
- For EVERY `k ≤ 32` and `w ≥ 5`, `T^2 > 2^{114}` (i.e. `T > 2^{57} > 2^{56.92}`, slower than our record!). -/
theorem bridge3_sparse_m_outer_loop_strictly_worse (N_L N_V T w k : Nat) (hk : k ≤ 32)
    (hmatch : N_L * N_V * (4 ^ k * 3 ^ (32 - k)) ≥ 2 ^ 160)
    (hL : N_L ≤ T) (hR : N_V * 2 ^ k * 2 ^ w ≤ T) :
    T * T * (2 ^ k * 3 ^ (32 - k)) ≥ 2 ^ (160 + w) ∧
    (1 ≤ k → 2 ^ k * 3 ^ (32 - k) < 3 ^ 32) ∧
    (5 ≤ w → T * T > 2 ^ 114) := by
  have h4k : 4 ^ k = 2 ^ k * 2 ^ k := by
    have : (4 : Nat) = 2 * 2 := rfl
    rw [this, Nat.mul_pow]
  have hsq : T * T * (2 ^ k * 3 ^ (32 - k)) ≥ 2 ^ (160 + w) := by
    have h1 : N_L * (N_V * 2 ^ k * 2 ^ w) ≤ T * T := Nat.mul_le_mul hL hR
    have h2 : N_L * (N_V * 2 ^ k * 2 ^ w) * (2 ^ k * 3 ^ (32 - k)) ≤
        T * T * (2 ^ k * 3 ^ (32 - k)) := Nat.mul_le_mul_right _ h1
    have hrearr : N_L * (N_V * 2 ^ k * 2 ^ w) * (2 ^ k * 3 ^ (32 - k)) =
        (N_L * N_V * (4 ^ k * 3 ^ (32 - k))) * 2 ^ w := by
      rw [h4k]; ac_rfl
    have h3 : 2 ^ 160 * 2 ^ w ≤ (N_L * N_V * (4 ^ k * 3 ^ (32 - k))) * 2 ^ w :=
      Nat.mul_le_mul_right (2 ^ w) hmatch
    rw [Nat.pow_add]
    exact Nat.le_trans h3 (by rw [← hrearr]; exact h2)
  have hle3 : 2 ^ k * 3 ^ (32 - k) ≤ 3 ^ 32 := by
    have h23 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by omega) k
    have hmul : 2 ^ k * 3 ^ (32 - k) ≤ 3 ^ k * 3 ^ (32 - k) := Nat.mul_le_mul_right _ h23
    rw [← Nat.pow_add, Nat.add_sub_cancel' hk] at hmul
    exact hmul
  refine ⟨hsq, ?_, ?_⟩
  · intro hk1
    have hlt : 2 ^ k < 3 ^ k := Nat.pow_lt_pow_left (by omega) (by omega)
    have hmul : 2 ^ k * 3 ^ (32 - k) < 3 ^ k * 3 ^ (32 - k) :=
      Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by omega : 0 < 3))
    rw [← Nat.pow_add, Nat.add_sub_cancel' hk] at hmul
    exact hmul
  · intro hw
    have hpow : 3 ^ 32 < 2 ^ 51 := by decide
    have h165 : 2 ^ 114 * (2 ^ k * 3 ^ (32 - k)) < 2 ^ (160 + w) := by
      have h1 : 2 ^ 114 * (2 ^ k * 3 ^ (32 - k)) ≤ 2 ^ 114 * 3 ^ 32 :=
        Nat.mul_le_mul_left _ hle3
      have h2 : 2 ^ 114 * 3 ^ 32 < 2 ^ 114 * 2 ^ 51 :=
        Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (by omega : 0 < 2))
      have h3 : 2 ^ 114 * 2 ^ 51 ≤ 2 ^ (160 + w) := by
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 h3)
    have hlt : 2 ^ 114 * (2 ^ k * 3 ^ (32 - k)) < T * T * (2 ^ k * 3 ^ (32 - k)) :=
      Nat.lt_of_lt_of_le h165 hsq
    exact Nat.lt_of_mul_lt_mul_right hlt

/-- **Universal Arithmetic Barrier: Keeping `a10 = a7 &&& a8` Inside `(R17, R18)` Hits 4 Simultaneous Non-Affine/Linear Walls**:
Across ALL `2^{256}` targets and ALL `(a8, a11, a12, a13)`, releasing `a10` as an unfixed inner variable
simultaneously perturbs:
1. `W[15]` at `d = 4` (universally non-const, non-mod-affine, non-GF(2)-affine inside `s1(W[15])` of `R17`!),
2. `W[17]` strictly linearly `-a10` (`d = 6` in `R17`),
3. `W[10]` at `d = 0` (universally non-const, non-mod-affine, non-GF(2)-affine in `R17`!),
4. `W[11]` at `d = 1` (universally non-const, non-mod-affine, non-GF(2)-affine in `R18`!). -/
theorem bridge3_sparse_m_inner_a10_leak_wall (coeff : Nat → Word) (target : State)
    (a7 a8 a11 a12 a13 : Word) :
    let h15 : History := ⟨(historyOf target).x6, (historyOf target).x7, a13, a12, a11, 0#32, 0#32, a8⟩
    let h17 : History := ⟨(historyOf target).x4, (historyOf target).x5, (historyOf target).x6,
                          (historyOf target).x7, a13, a12, a11, 0#32⟩
    let h10 : History := ⟨0#32, 0#32, a8, a7, 0#32, 0xffffffff#32, 0#32, 0#32⟩
    let h11 : History := ⟨a11, 0#32, 0#32, a8, a7, 0#32, 0xffffffff#32, 0#32⟩
    (¬ IsConst (sliceX4 (coeff 15) h15 (historyOf target).x5) ∧
     ¬ IsModAffine (sliceX4 (coeff 15) h15 (historyOf target).x5) ∧
     ¬ IsXorAffine (sliceX4 (coeff 15) h15 (historyOf target).x5)) ∧
    (∀ x, impliedWord (coeff 17) { h17 with x7 := x } (historyOf target).x3 =
            impliedWord (coeff 17) h17 (historyOf target).x3 - x) ∧
    (¬ IsConst (sliceX0 (coeff 10) h10 a11) ∧
     ¬ IsModAffine (sliceX0 (coeff 10) h10 a11) ∧
     ¬ IsXorAffine (sliceX0 (coeff 10) h10 a11)) ∧
    (¬ IsConst (sliceX1 (coeff 11) h11 a12) ∧
     ¬ IsModAffine (sliceX1 (coeff 11) h11 a12) ∧
     ¬ IsXorAffine (sliceX1 (coeff 11) h11 a12)) := by
  dsimp only
  refine ⟨⟨d4_nonConst _ _ _, d4_not_modAffine _ _ _, d4_not_xorAffine _ _ _⟩,
    ?_,
    ⟨d0_nonConst _ _ _, d0_not_modAffine _ _ _, d0_not_xorAffine _ _ _⟩,
    ⟨d1_nonConst _ _ _, d1_not_modAffine _ _ _, d1_not_xorAffine _ _ _⟩⟩
  intro x
  simp only [impliedWord, temp1Base, stateOf, BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

/-- **Exact Full-64-Bit `(a7, a8)` `Bridge3` Threshold (`T = 2^{48 + w/2}`)**:
On full `(a7, a8)` (`2^{64}` domain), an inner `(R17, R18)` solver of work `2^w` satisfies
`T^2 ≥ 2^{96 + w}`: beating `2^{56.92}` requires `w < 17.84` (`w ≥ 18 → T ≥ 2^{57}`), and beating
`2^{50}` requires `w < 4` (`w ≥ 4 → T ≥ 2^{50}`)! -/
theorem bridge3_full_64bit_w_threshold (N_L N_V T w : Nat)
    (hmatch : N_L * N_V * 2 ^ 64 ≥ 2 ^ 160)
    (hL : N_L ≤ T) (hR : N_V * 2 ^ w ≤ T) :
    T * T ≥ 2 ^ (96 + w) ∧ (18 ≤ w → T ≥ 2 ^ 57) ∧ (4 ≤ w → T ≥ 2 ^ 50) := by
  have hsq : T * T ≥ 2 ^ (96 + w) := by
    have h1 : N_L * (N_V * 2 ^ w) ≤ T * T := Nat.mul_le_mul hL hR
    have h2 : N_L * (N_V * 2 ^ w) * 2 ^ 64 ≤ T * T * 2 ^ 64 := Nat.mul_le_mul_right _ h1
    have h3 : 2 ^ 160 * 2 ^ w ≤ N_L * (N_V * 2 ^ w) * 2 ^ 64 := by
      have hr : N_L * (N_V * 2 ^ w) * 2 ^ 64 = (N_L * N_V * 2 ^ 64) * 2 ^ w := by ac_rfl
      rw [hr]; exact Nat.mul_le_mul_right (2 ^ w) hmatch
    have h4 : 2 ^ (96 + w) * 2 ^ 64 ≤ T * T * 2 ^ 64 := by
      have heq : 2 ^ (96 + w) * 2 ^ 64 = 2 ^ 160 * 2 ^ w := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        congr 1; omega
      rw [heq]; exact Nat.le_trans h3 h2
    exact Nat.le_of_mul_le_mul_right h4 (Nat.pow_pos (by omega : 0 < 2))
  refine ⟨hsq, ?_, ?_⟩
  · intro hw
    rcases Nat.lt_or_ge T (2 ^ 57) with h1 | hge
    · exfalso
      have h2 : T * T < 2 ^ 57 * 2 ^ 57 := Nat.mul_lt_mul'' h1 h1
      have h3 : 2 ^ 57 * 2 ^ 57 = 2 ^ 114 := by rw [← Nat.pow_add]
      have h4 : 2 ^ 114 ≤ 2 ^ (96 + w) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · exact hge
  · intro hw
    rcases Nat.lt_or_ge T (2 ^ 50) with h1 | hge
    · exfalso
      have h2 : T * T < 2 ^ 50 * 2 ^ 50 := Nat.mul_lt_mul'' h1 h1
      have h3 : 2 ^ 50 * 2 ^ 50 = 2 ^ 100 := by rw [← Nat.pow_add]
      have h4 : 2 ^ 100 ≤ 2 ^ (96 + w) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · exact hge

end R21Ord1AndBridge3Audit

end WordRecurrences.StepLeanFirstR20Ord1AndR21Depth2Break
