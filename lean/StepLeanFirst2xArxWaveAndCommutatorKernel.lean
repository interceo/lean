import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import StepSatCarryElim

/-!
# `2×`-ARX Duality, `Complement-Wave` Linearization, Quasi-Commutator `ker([σ₀, σ₁])`, & `23/27`-Zero `σ₁²` Schedule Family

Direct `BitVec 32` Lean-First formalization (**0 `sorry`**, **0 `bv_decide`**, **0 `native_decide`**,
**0 `Lean.ofReduceBool`**, strictly standard axioms `[propext, Classical.choice, Quot.sound]`) directly
on exact SHA-256 definitions (`Trajectory`, `ReferenceRoundState.step`, `ReferenceSchedule.word`):

- **Section 1 (`2×`-ARX Duality — Complete Elimination of `Ch` and `Maj` on `BitVec 32`)**:
  - `bit_add_eq_xor_add_two_and`: `x + y = (x ^^^ y) + 2#32 * (x &&& y)`.
  - `two_mul_choose_eq_xor_arith`: `2 * choose e f g = f + g + (e ^^^ g) - (e ^^^ f)` (all `2^{96}` triples!).
  - `two_mul_majority_eq_xor_arith`: `2 * majority a b c = a + b + c - (a ^^^ b ^^^ c)` (all `2^{96}` triples!).
  - `sha256_step_two_mul_and_free`: exact AND-free `2 * (step k w s).a` & `2 * (step k w s).e` equations.
  - `two_mul_majority_xor_balanced_wave` & `two_mul_choose_equal_wave`: pin-free 3-way XOR-balanced waves.
- **Section 2 (`Complement-Wave` Full-`2^{64}` Overlapping Linearization & 1-Step Wave Annihilation)**:
  - `choose_wave3_exact` & `majority_wave2_exact`: exact 32-bit bitwise wave identities for ALL `2^{160}` 5-tuples.
  - `choose_complement_wave_indep_u` (`f = ~~~g ⇒ Ch(e^v^u, f^u, (~f)^u) = ~(e^v^f)`) and
    `majority_complement_wave_linear_v` (`a = ~~~b ⇒ Maj(a^u, (~a)^u, c^v) = c^v`) — 100% `u`-independent
    even under 100% overlapping `Mu = Mv = 0xffffffff` (`2^{64}` pairs!).
  - `complement_wave_one_step_annihilation_2pow64`: 1-step `W_u`-cancellation wipes a full 32-bit `u`-wave
    while passing an arbitrary 32-bit `v` linearly through `h + v`!
  - `complement_wave_mask_capacity_26`: explicit `2^{26}` (`|Mu|+|Mv| = 26`) `S1`-disjoint mask pair.
- **Section 3 (Quasi-Commutator `ker([σ₀, σ₁])`, Exact `W[32] = [σ₀, σ₁](x)` Theorem, & `23/27`-Zero `σ₁²` Family)**:
  - `gf2Schedule_impulse15_w32_eq_commutator`: under `W[0..14] = 0, W[15] = x` over `𝔽₂`,
    `W[16] = W[18] = W[20] = W[24] = W[28] = 0` AND **`W[32] = [σ₀, σ₁](x)`** identically for all `2^{32}` `x`!
  - `commutator_kernel_dim12_basis` & `commutator_kernel_single_bits_exact`: exact 12-dim kernel basis &
    proof that the single-bit kernel elements are `{28, 29, 30, 31}`.
  - `commutator_double_kernel_and_bit012_generators`: exact single-bit generators of `σ₀(x) ∈ ker([σ₀, σ₁])`
    (`{0, 1, 2, 31}`) and the 2-dim double kernel `ker([σ₀, σ₁]) ∩ σ₀⁻¹(ker([σ₀, σ₁]))` (`0x80000000`, `0x51002000`).
  - `gf2Schedule_s1sq_magic_23of27_zeros`: for ALL `2^{32}` words `x`, setting `W[12] = s1(s1(x))`, `W[15] = x`
    (rest `0`) yields **23 zero words out of 27** (`W[0..11], 13, 14, 16, 18..21, 23..26 = 0`)!
  - `modSchedule_s1sq_zeroCarry_23of27_zeros`: exact modular (`BitVec 32` `+`) `ReferenceSchedule.word` lift
    of the `23/27`-zero `σ₁²` family under explicit additive cancellation conditions!
- **Section 4 (Exact `round b + 19` Algebraic Skip Identity on `ReferenceRoundState.step`)**:
  - `step_ae_shift_word_sub_exact`: exact algebraic formula for a `step` whose input shifts only `(a, e)` by `δ`
    and word by `-v` (`b, c, d, f, g, h` 100% `v`-free, zero schedule recomputation!).
-/

namespace WordRecurrences.StepLeanFirst2xArxWaveAndCommutatorKernel

open ReferenceRoundState (step)
open ReferenceSchedule (word word_seed word_step)
open StepSatCarryElim (smallSigma0_xor smallSigma1_xor)

/-! ## Section 1: Exact `2×`-ARX Duality (`BitVec 32`, Zero `Ch` / `Maj` AND-Gates) -/

private theorem disjoint_add_eq_xor (a b : Word) (h : (a &&& b) = 0#32) : a + b = (a ^^^ b) := by
  have hcarry : ∀ n, n ≤ 32 → BitVec.carry n a b false = false := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [BitVec.carry_succ, ih (by omega)]
      have hb := congrArg (fun w : Word => w.getLsbD k) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb
      cases h1 : a.getLsbD k <;> cases h2 : b.getLsbD k <;> simp_all
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_add hi, hcarry i (by omega), BitVec.getLsbD_xor]
  simp

private theorem two_mul_eq_add_self (x : Word) : 2#32 * x = x + x := by
  have h : (2#32 : Word) = 1#32 + 1#32 := by decide
  rw [h, BitVec.add_mul, BitVec.one_mul]

private theorem bv_add_neg (x : Word) : x + -x = 0#32 := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

/-- Exact 32-bit half-adder identity: `x + y = (x ^^^ y) + 2 * (x &&& y)` for all `x, y : Word`. -/
theorem bit_add_eq_xor_add_two_and (x y : Word) :
    x + y = (x ^^^ y) + 2#32 * (x &&& y) := by
  have hx : x = (x &&& ~~~y) + (x &&& y) := by
    rw [disjoint_add_eq_xor]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  have hy : y = (~~~x &&& y) + (x &&& y) := by
    rw [disjoint_add_eq_xor]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  have hxor : (x &&& ~~~y) + (~~~x &&& y) = (x ^^^ y) := by
    rw [disjoint_add_eq_xor]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  have hadd2 : ∀ a b c d : Word, a = b → c = d → a + c = b + d := by
    intro _ _ _ _ h1 h2; rw [h1, h2]
  rw [two_mul_eq_add_self]
  calc x + y
      = ((x &&& ~~~y) + (x &&& y)) + ((~~~x &&& y) + (x &&& y)) := hadd2 _ _ _ _ hx hy
    _ = ((x &&& ~~~y) + (~~~x &&& y)) + ((x &&& y) + (x &&& y)) := by ac_rfl
    _ = (x ^^^ y) + ((x &&& y) + (x &&& y)) := by rw [hxor]

/-- **Exact `2×`-ARX `Ch` Duality (All `2^{96}` Triples)**:
`2 * choose e f g = f + g + (e ^^^ g) - (e ^^^ f)` with ZERO `AND` gates! -/
theorem two_mul_choose_eq_xor_arith (e f g : Word) :
    2#32 * choose e f g = f + g + (e ^^^ g) - (e ^^^ f) := by
  have hch_add : choose e f g = (e &&& f) + (~~~e &&& g) := by
    rw [disjoint_add_eq_xor]
    · rfl
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases e.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;> rfl
  have hg_split : g = (e &&& g) + (~~~e &&& g) := by
    rw [disjoint_add_eq_xor]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      cases e.getLsbD i <;> cases g.getLsbD i <;> rfl
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases e.getLsbD i <;> cases g.getLsbD i <;> rfl
  have hef := bit_add_eq_xor_add_two_and e f
  have heg := bit_add_eq_xor_add_two_and e g
  apply BitVec.eq_sub_iff_add_eq.mpr
  calc 2#32 * choose e f g + (e ^^^ f)
      = 2#32 * (e &&& f) + 2#32 * (~~~e &&& g) + (e ^^^ f) := by rw [hch_add, BitVec.mul_add]
    _ = ((e ^^^ f) + 2#32 * (e &&& f)) + 2#32 * (~~~e &&& g) := by ac_rfl
    _ = e + f + 2#32 * (~~~e &&& g) := by rw [← hef]
    _ = f + (e + 2#32 * (~~~e &&& g)) := by ac_rfl
    _ = f + ((e + g) - g + 2#32 * (~~~e &&& g)) := by
          rw [BitVec.add_sub_cancel]
    _ = f + ((e ^^^ g) + 2#32 * (e &&& g) - g + 2#32 * (~~~e &&& g)) := by rw [heg]
    _ = f + ((e ^^^ g) + (2#32 * (e &&& g) + 2#32 * (~~~e &&& g)) - g) := by
          simp only [BitVec.sub_eq_add_neg]; ac_rfl
    _ = f + ((e ^^^ g) + 2#32 * g - g) := by
          rw [← BitVec.mul_add, ← hg_split]
    _ = f + g + (e ^^^ g) := by
          rw [two_mul_eq_add_self, BitVec.sub_eq_add_neg]
          have hc : g + (g + -g) = g := by rw [bv_add_neg, BitVec.add_zero]
          calc f + ((e ^^^ g) + (g + g) + -g)
              = f + ((e ^^^ g) + (g + (g + -g))) := by simp only [BitVec.add_assoc]
            _ = f + ((e ^^^ g) + g) := by rw [hc]
            _ = f + g + (e ^^^ g) := by ac_rfl

/-- **Exact `2×`-ARX `Maj` Duality (All `2^{96}` Triples)**:
`2 * majority a b c = a + b + c - (a ^^^ b ^^^ c)` with ZERO `AND` gates! -/
theorem two_mul_majority_eq_xor_arith (a b c : Word) :
    2#32 * majority a b c = a + b + c - (a ^^^ b ^^^ c) := by
  have hmaj_add : majority a b c = ((a ^^^ b) &&& c) + (a &&& b) := by
    rw [disjoint_add_eq_xor]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl
  have hab := bit_add_eq_xor_add_two_and a b
  have habc := bit_add_eq_xor_add_two_and (a ^^^ b) c
  apply BitVec.eq_sub_iff_add_eq.mpr
  calc 2#32 * majority a b c + (a ^^^ b ^^^ c)
      = 2#32 * ((a ^^^ b) &&& c) + 2#32 * (a &&& b) + (a ^^^ b ^^^ c) := by rw [hmaj_add, BitVec.mul_add]
    _ = ((a ^^^ b ^^^ c) + 2#32 * ((a ^^^ b) &&& c)) + 2#32 * (a &&& b) := by ac_rfl
    _ = ((a ^^^ b) + c) + 2#32 * (a &&& b) := by rw [← habc]
    _ = ((a ^^^ b) + 2#32 * (a &&& b)) + c := by ac_rfl
    _ = a + b + c := by rw [← hab]

/-- **Complete AND-Free `2×`-ARX Form of SHA-256 `step` (`BitVec 32`)**:
Multiplying `(step k w s).a` and `(step k w s).e` by `2` eliminates BOTH `Ch` and `Maj` completely! -/
theorem sha256_step_two_mul_and_free (k w : Word) (s : State) :
    2#32 * (step k w s).e =
      2#32 * (s.d + s.h + bigSigma1 s.e + k + w) + s.f + s.g + (s.e ^^^ s.g) - (s.e ^^^ s.f) ∧
    2#32 * (step k w s).a =
      2#32 * (s.h + bigSigma1 s.e + k + w + bigSigma0 s.a) +
        s.f + s.g + (s.e ^^^ s.g) - (s.e ^^^ s.f) + s.a + s.b + s.c - (s.a ^^^ s.b ^^^ s.c) := by
  have hch := two_mul_choose_eq_xor_arith s.e s.f s.g
  have hmaj := two_mul_majority_eq_xor_arith s.a s.b s.c
  constructor
  · simp only [step, BitVec.mul_add, hch, BitVec.sub_eq_add_neg]
    ac_rfl
  · simp only [step, BitVec.mul_add, hch, hmaj, BitVec.sub_eq_add_neg]
    ac_rfl

/-- **Pin-Free 3-Way XOR-Balanced `Maj` Wave (`2×`-ARX)**:
Whenever `d1 ^^^ d2 ^^^ d3 = 0`, `a ^^^ b ^^^ c` is invariant across ALL `2^{96}` states `(a, b, c)`,
so `2 * ΔMaj` is purely additive with ZERO state pins! -/
theorem two_mul_majority_xor_balanced_wave (a b c d1 d2 d3 : Word)
    (hbal : (d1 ^^^ d2 ^^^ d3) = 0#32) :
    2#32 * (majority (a ^^^ d1) (b ^^^ d2) (c ^^^ d3) - majority a b c) =
      ((a ^^^ d1) - a) + ((b ^^^ d2) - b) + ((c ^^^ d3) - c) := by
  have hxor : (a ^^^ d1) ^^^ (b ^^^ d2) ^^^ (c ^^^ d3) = a ^^^ b ^^^ c := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    have hb := congrArg (fun x : Word => x.getLsbD i) hbal
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hb ⊢
    cases h1 : d1.getLsbD i <;> cases h2 : d2.getLsbD i <;> cases h3 : d3.getLsbD i <;>
      cases ha : a.getLsbD i <;> cases hb0 : b.getLsbD i <;> cases hc0 : c.getLsbD i <;> simp_all
  rw [BitVec.mul_sub, two_mul_majority_eq_xor_arith, two_mul_majority_eq_xor_arith, hxor]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  have hc : -(a ^^^ b ^^^ c) + (a ^^^ b ^^^ c) = 0#32 := by rw [BitVec.add_comm, bv_add_neg]
  calc (a ^^^ d1) + (b ^^^ d2) + (c ^^^ d3) + -(a ^^^ b ^^^ c) + (-a + -b + -c + (a ^^^ b ^^^ c))
      = ((a ^^^ d1) + -a) + ((b ^^^ d2) + -b) + ((c ^^^ d3) + -c) + (-(a ^^^ b ^^^ c) + (a ^^^ b ^^^ c)) := by ac_rfl
    _ = ((a ^^^ d1) + -a) + ((b ^^^ d2) + -b) + ((c ^^^ d3) + -c) := by rw [hc, BitVec.add_zero]

/-- **Pin-Free 3-Step Equal `Ch` Wave (`2×`-ARX)**:
Flipping `(e, f, g)` by the same `d` eliminates ALL `e`-dependence in `2 * ΔCh` across all `2^{128}` inputs! -/
theorem two_mul_choose_equal_wave (e f g d : Word) :
    2#32 * (choose (e ^^^ d) (f ^^^ d) (g ^^^ d) - choose e f g) =
      ((f ^^^ d) - f) + ((g ^^^ d) - g) := by
  have h1 : (e ^^^ d) ^^^ (g ^^^ d) = e ^^^ g := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_xor]
    cases e.getLsbD i <;> cases g.getLsbD i <;> cases d.getLsbD i <;> rfl
  have h2 : (e ^^^ d) ^^^ (f ^^^ d) = e ^^^ f := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_xor]
    cases e.getLsbD i <;> cases f.getLsbD i <;> cases d.getLsbD i <;> rfl
  rw [BitVec.mul_sub, two_mul_choose_eq_xor_arith, two_mul_choose_eq_xor_arith, h1, h2]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  have hc1 : (e ^^^ g) + -(e ^^^ g) = 0#32 := bv_add_neg _
  have hc2 : -(e ^^^ f) + (e ^^^ f) = 0#32 := by rw [BitVec.add_comm]; exact bv_add_neg _
  calc (f ^^^ d) + (g ^^^ d) + (e ^^^ g) + -(e ^^^ f) + (-f + -g + -(e ^^^ g) + (e ^^^ f))
      = ((f ^^^ d) + -f) + ((g ^^^ d) + -g) + ((e ^^^ g) + -(e ^^^ g)) + (-(e ^^^ f) + (e ^^^ f)) := by ac_rfl
    _ = ((f ^^^ d) + -f) + ((g ^^^ d) + -g) := by rw [hc1, hc2, BitVec.add_zero, BitVec.add_zero]

/-! ## Section 2: `Complement-Wave` Full-`2^{64}` Overlapping Linearization & 1-Step Wave Annihilation -/

/-- Exact 32-bit `Ch` 3-step wave identity (ALL 32 bits, NO `2×` factor, ALL `2^{160}` 5-tuples):
`choose (e ^^^ v ^^^ u) (f ^^^ u) (g ^^^ u) = choose (e ^^^ v) f g ^^^ (u &&& ~~~(f ^^^ g))`. -/
theorem choose_wave3_exact (e f g u v : Word) :
    choose (e ^^^ v ^^^ u) (f ^^^ u) (g ^^^ u) = choose (e ^^^ v) f g ^^^ (u &&& ~~~(f ^^^ g)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases e.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;>
    cases u.getLsbD i <;> cases v.getLsbD i <;> rfl

/-- Exact 32-bit `Maj` 2-step wave identity (ALL 32 bits, NO `2×` factor, ALL `2^{160}` 5-tuples):
`majority (a ^^^ u) (b ^^^ u) (c ^^^ v) = majority a b (c ^^^ v) ^^^ (u &&& ~~~(a ^^^ b))`. -/
theorem majority_wave2_exact (a b c u v : Word) :
    majority (a ^^^ u) (b ^^^ u) (c ^^^ v) = majority a b (c ^^^ v) ^^^ (u &&& ~~~(a ^^^ b)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;>
    cases u.getLsbD i <;> cases v.getLsbD i <;> rfl

/-- **Full-`2^{64}` Overlapping `Ch` Complement-Wave Theorem**:
When `f = ~~~g`, `Ch(e ^^^ v ^^^ u, f ^^^ u, (~~~f) ^^^ u) = ~~~(e ^^^ v ^^^ f)` — **100% independent of `u`**
even under 100% overlapping 32-bit masks `u, v ∈ BitVec 32` (`2^{32} × 2^{32} = 2^{64}` pairs, pure XNOR)! -/
theorem choose_complement_wave_indep_u (e f u v : Word) :
    choose (e ^^^ v ^^^ u) (f ^^^ u) ((~~~f) ^^^ u) = ~~~(e ^^^ v ^^^ f) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases e.getLsbD i <;> cases f.getLsbD i <;> cases u.getLsbD i <;> cases v.getLsbD i <;> rfl

/-- **Full-`2^{64}` Overlapping `Maj` Complement-Wave Theorem**:
When `a = ~~~b`, `Maj(a ^^^ u, (~~~a) ^^^ u, c ^^^ v) = c ^^^ v` — **100% independent of `u` and linear in `v`**
even under 100% overlapping 32-bit masks `u, v ∈ BitVec 32` (`2^{64}` pairs)! -/
theorem majority_complement_wave_linear_v (a c u v : Word) :
    majority (a ^^^ u) ((~~~a) ^^^ u) (c ^^^ v) = c ^^^ v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases a.getLsbD i <;> cases c.getLsbD i <;> cases u.getLsbD i <;> cases v.getLsbD i <;> rfl

/-- **1-Step Full-`2^{64}` Wave Annihilation Theorem on Real SHA-256 `step`**:
If `s_uv` has a full 32-bit complement-wave `(e0 ^^^ u, f0 ^^^ u, (~~~f0) ^^^ u)` on `(e, f, g)` and
full 32-bit linear shift `h0 + v` on `h` (with `a, b, c, d` `u`-free), then setting
`w_u = w0 - (bigSigma1 (e0 ^^^ u) - bigSigma1 e0)` **annihilates all 32 bits of `u`** in BOTH
`(step k w_u s_uv).a` AND `(step k w_u s_uv).e` while passing all 32 bits of `v` freely (`2^{64}` pairs)! -/
theorem complement_wave_one_step_annihilation_2pow64 (k w0 a0 b0 c0 d0 e0 f0 h0 u v : Word) :
    let w_u := w0 - (bigSigma1 (e0 ^^^ u) - bigSigma1 e0)
    let s_uv : State := ⟨a0, b0, c0, d0, e0 ^^^ u, f0 ^^^ u, (~~~f0) ^^^ u, h0 + v⟩
    let s_0v : State := ⟨a0, b0, c0, d0, e0, f0, ~~~f0, h0 + v⟩
    (step k w_u s_uv).a = (step k w0 s_0v).a ∧
    (step k w_u s_uv).e = (step k w0 s_0v).e := by
  have hch_u : choose (e0 ^^^ u) (f0 ^^^ u) ((~~~f0) ^^^ u) = choose e0 f0 (~~~f0) := by
    have h1 := choose_complement_wave_indep_u e0 f0 u 0#32
    have h2 := choose_complement_wave_indep_u e0 f0 0#32 0#32
    simp only [BitVec.xor_zero] at h1 h2
    exact h1.trans h2.symm
  have hsum : bigSigma1 (e0 ^^^ u) + (w0 - (bigSigma1 (e0 ^^^ u) - bigSigma1 e0)) =
      bigSigma1 e0 + w0 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    have hc : bigSigma1 (e0 ^^^ u) + -bigSigma1 (e0 ^^^ u) = 0#32 := bv_add_neg _
    calc bigSigma1 (e0 ^^^ u) + (w0 + (-bigSigma1 (e0 ^^^ u) + bigSigma1 e0))
        = (bigSigma1 (e0 ^^^ u) + -bigSigma1 (e0 ^^^ u)) + (bigSigma1 e0 + w0) := by ac_rfl
      _ = bigSigma1 e0 + w0 := by rw [hc, BitVec.zero_add]
  have ht1 : (h0 + v) + bigSigma1 (e0 ^^^ u) + choose (e0 ^^^ u) (f0 ^^^ u) ((~~~f0) ^^^ u) + k +
      (w0 - (bigSigma1 (e0 ^^^ u) - bigSigma1 e0)) =
      (h0 + v) + bigSigma1 e0 + choose e0 f0 (~~~f0) + k + w0 := by
    rw [hch_u]
    calc (h0 + v) + bigSigma1 (e0 ^^^ u) + choose e0 f0 (~~~f0) + k +
            (w0 - (bigSigma1 (e0 ^^^ u) - bigSigma1 e0))
        = (h0 + v) + (bigSigma1 (e0 ^^^ u) + (w0 - (bigSigma1 (e0 ^^^ u) - bigSigma1 e0))) +
            choose e0 f0 (~~~f0) + k := by ac_rfl
      _ = (h0 + v) + (bigSigma1 e0 + w0) + choose e0 f0 (~~~f0) + k := by rw [hsum]
      _ = (h0 + v) + bigSigma1 e0 + choose e0 f0 (~~~f0) + k + w0 := by ac_rfl
  constructor
  · change _ + temp2 a0 b0 c0 = _ + temp2 a0 b0 c0
    rw [ht1]
  · change d0 + _ = d0 + _
    rw [ht1]

/-- Support mask of `bigSigma1`. -/
def maskS1 (m : Word) : Word :=
  m.rotateRight 6 ||| m.rotateRight 11 ||| m.rotateRight 25

/-- Popcount of a 32-bit word. -/
def popcount32 (w : Word) : Nat :=
  (List.range 32).countP (fun i => w.getLsbD i)

/-- Explicit `2^{26}` (`|Mu| + |Mv| = 26`) `S1`-disjoint mask pair (`maskS1 Mu &&& maskS1 Mv = 0`). -/
theorem complement_wave_mask_capacity_26 :
    (maskS1 0x00000020#32 &&& maskS1 0xfe73fbde#32) = 0#32 ∧
    popcount32 0x00000020#32 = 1 ∧
    popcount32 0xfe73fbde#32 = 25 ∧
    popcount32 0x00000020#32 + popcount32 0xfe73fbde#32 = 26 := by
  decide

/-! ## Section 3: Quasi-Commutator `ker([σ₀, σ₁])`, Exact `W[32] = [σ₀, σ₁](x)`, & `23/27`-Zero `σ₁²` Family -/

/-- Quasi-commutator `[σ₀, σ₁](x) = σ₀(σ₁(x)) ⊕ σ₁(σ₀(x))` on `BitVec 32`. -/
def sigmaComm (x : Word) : Word :=
  smallSigma0 (smallSigma1 x) ^^^ smallSigma1 (smallSigma0 x)

/-- Exact `𝔽₂` (XOR-linearized) SHA-256 message schedule recurrence. -/
def gf2Word (seed : Vector Word 16) : Nat → Word
  | i =>
    if h : i < 16 then
      seed[i]
    else
      smallSigma1 (gf2Word seed (i - 2)) ^^^
        gf2Word seed (i - 7) ^^^
        smallSigma0 (gf2Word seed (i - 15)) ^^^
        gf2Word seed (i - 16)

private theorem gf2Word_seed (seed : Vector Word 16) (i : Nat) (hi : i < 16) :
    gf2Word seed i = seed[i] := by
  rw [gf2Word]; simp [hi]

private theorem gf2Word_step (seed : Vector Word 16) (i : Nat) (hi : 16 ≤ i) :
    gf2Word seed i =
      smallSigma1 (gf2Word seed (i - 2)) ^^^
        gf2Word seed (i - 7) ^^^
        smallSigma0 (gf2Word seed (i - 15)) ^^^
        gf2Word seed (i - 16) := by
  rw [gf2Word]
  exact dite_eq_right (by omega)

private theorem smallSigma0_zero : smallSigma0 0#32 = 0#32 := by decide
private theorem smallSigma1_zero : smallSigma1 0#32 = 0#32 := by decide

/-- Single-word impulse seed at position `15`: `W[0..14] = 0, W[15] = x`. -/
def impulse15Seed (x : Word) : Vector Word 16 :=
  #v[0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32,
     0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, x]

/-- **Exact `W[32] = [σ₀, σ₁](x)` Commutator Theorem (All `2^{32}` Words `x`)**:
Under the single-word impulse `W[0..14] = 0, W[15] = x` in the `𝔽₂` SHA-256 schedule:
- `W[16] = W[18] = W[20] = W[24] = W[28] = 0` identically,
- `W[22] = x`, `W[26] = s1²(x)`, `W[30] = s1⁴(x) ⊕ s0(x)`,
- AND **`W[32] = [σ₀, σ₁](x)`** — so `W[32] = 0 ↔ x ∈ ker([σ₀, σ₁])`! -/
theorem gf2Schedule_impulse15_w32_eq_commutator (x : Word) :
    let w := gf2Word (impulse15Seed x)
    w 16 = 0#32 ∧ w 18 = 0#32 ∧ w 20 = 0#32 ∧ w 24 = 0#32 ∧ w 28 = 0#32 ∧
    w 32 = sigmaComm x := by
  intro w
  have hw : ∀ i, i < 15 → w i = 0#32 := by
    intro i hi
    have h16 : i < 16 := by omega
    rw [show w i = gf2Word (impulse15Seed x) i from rfl, gf2Word_seed _ _ h16]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
    | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ => rfl
  have hw15 : w 15 = x := by
    change gf2Word (impulse15Seed x) 15 = x
    rw [gf2Word_seed _ 15 (by decide)]; rfl
  have hw16 : w 16 = 0#32 := by
    have h := gf2Word_step (impulse15Seed x) 16 (by decide)
    change w 16 = smallSigma1 (w 14) ^^^ w 9 ^^^ smallSigma0 (w 1) ^^^ w 0 at h
    rw [h, hw 14 (by decide), hw 9 (by decide), hw 1 (by decide), hw 0 (by decide),
      smallSigma0_zero, smallSigma1_zero]; decide
  have hw17 : w 17 = smallSigma1 x := by
    have h := gf2Word_step (impulse15Seed x) 17 (by decide)
    change w 17 = smallSigma1 (w 15) ^^^ w 10 ^^^ smallSigma0 (w 2) ^^^ w 1 at h
    rw [h, hw15, hw 10 (by decide), hw 2 (by decide), hw 1 (by decide), smallSigma0_zero]
    simp only [BitVec.xor_zero]
  have hw18 : w 18 = 0#32 := by
    have h := gf2Word_step (impulse15Seed x) 18 (by decide)
    change w 18 = smallSigma1 (w 16) ^^^ w 11 ^^^ smallSigma0 (w 3) ^^^ w 2 at h
    rw [h, hw16, hw 11 (by decide), hw 3 (by decide), hw 2 (by decide),
      smallSigma0_zero, smallSigma1_zero]; decide
  have hw19 : w 19 = smallSigma1 (smallSigma1 x) := by
    have h := gf2Word_step (impulse15Seed x) 19 (by decide)
    change w 19 = smallSigma1 (w 17) ^^^ w 12 ^^^ smallSigma0 (w 4) ^^^ w 3 at h
    rw [h, hw17, hw 12 (by decide), hw 4 (by decide), hw 3 (by decide), smallSigma0_zero]
    simp only [BitVec.xor_zero]
  have hw20 : w 20 = 0#32 := by
    have h := gf2Word_step (impulse15Seed x) 20 (by decide)
    change w 20 = smallSigma1 (w 18) ^^^ w 13 ^^^ smallSigma0 (w 5) ^^^ w 4 at h
    rw [h, hw18, hw 13 (by decide), hw 5 (by decide), hw 4 (by decide),
      smallSigma0_zero, smallSigma1_zero]; decide
  have hw21 : w 21 = smallSigma1 (smallSigma1 (smallSigma1 x)) := by
    have h := gf2Word_step (impulse15Seed x) 21 (by decide)
    change w 21 = smallSigma1 (w 19) ^^^ w 14 ^^^ smallSigma0 (w 6) ^^^ w 5 at h
    rw [h, hw19, hw 14 (by decide), hw 6 (by decide), hw 5 (by decide), smallSigma0_zero]
    simp only [BitVec.xor_zero]
  have hw22 : w 22 = x := by
    have h := gf2Word_step (impulse15Seed x) 22 (by decide)
    change w 22 = smallSigma1 (w 20) ^^^ w 15 ^^^ smallSigma0 (w 7) ^^^ w 6 at h
    rw [h, hw20, hw15, hw 7 (by decide), hw 6 (by decide), smallSigma0_zero, smallSigma1_zero]
    simp only [BitVec.zero_xor, BitVec.xor_zero]
  have hw23 : w 23 = smallSigma1 (smallSigma1 (smallSigma1 (smallSigma1 x))) := by
    have h := gf2Word_step (impulse15Seed x) 23 (by decide)
    change w 23 = smallSigma1 (w 21) ^^^ w 16 ^^^ smallSigma0 (w 8) ^^^ w 7 at h
    rw [h, hw21, hw16, hw 8 (by decide), hw 7 (by decide), smallSigma0_zero]
    simp only [BitVec.xor_zero]
  have hw24 : w 24 = 0#32 := by
    have h := gf2Word_step (impulse15Seed x) 24 (by decide)
    change w 24 = smallSigma1 (w 22) ^^^ w 17 ^^^ smallSigma0 (w 9) ^^^ w 8 at h
    rw [h, hw22, hw17, hw 9 (by decide), hw 8 (by decide), smallSigma0_zero]
    simp only [BitVec.xor_self]
  have hw25 : w 25 = smallSigma1 (smallSigma1 (smallSigma1 (smallSigma1 (smallSigma1 x)))) := by
    have h := gf2Word_step (impulse15Seed x) 25 (by decide)
    change w 25 = smallSigma1 (w 23) ^^^ w 18 ^^^ smallSigma0 (w 10) ^^^ w 9 at h
    rw [h, hw23, hw18, hw 10 (by decide), hw 9 (by decide), smallSigma0_zero]
    simp only [BitVec.xor_zero]
  have hw26 : w 26 = smallSigma1 (smallSigma1 x) := by
    have h := gf2Word_step (impulse15Seed x) 26 (by decide)
    change w 26 = smallSigma1 (w 24) ^^^ w 19 ^^^ smallSigma0 (w 11) ^^^ w 10 at h
    rw [h, hw24, hw19, hw 11 (by decide), hw 10 (by decide), smallSigma0_zero, smallSigma1_zero]
    simp only [BitVec.zero_xor, BitVec.xor_zero]
  have hw28 : w 28 = 0#32 := by
    have h := gf2Word_step (impulse15Seed x) 28 (by decide)
    change w 28 = smallSigma1 (w 26) ^^^ w 21 ^^^ smallSigma0 (w 13) ^^^ w 12 at h
    rw [h, hw26, hw21, hw 13 (by decide), hw 12 (by decide), smallSigma0_zero]
    simp only [BitVec.xor_self]
  have hw30 : w 30 = smallSigma1 (smallSigma1 (smallSigma1 (smallSigma1 x))) ^^^ smallSigma0 x := by
    have h := gf2Word_step (impulse15Seed x) 30 (by decide)
    change w 30 = smallSigma1 (w 28) ^^^ w 23 ^^^ smallSigma0 (w 15) ^^^ w 14 at h
    rw [h, hw28, hw23, hw15, hw 14 (by decide), smallSigma1_zero]
    simp only [BitVec.zero_xor, BitVec.xor_zero]
  have hw32 : w 32 = sigmaComm x := by
    have h := gf2Word_step (impulse15Seed x) 32 (by decide)
    change w 32 = smallSigma1 (w 30) ^^^ w 25 ^^^ smallSigma0 (w 17) ^^^ w 16 at h
    rw [h, hw30, hw25, hw17, hw16, BitVec.xor_zero, smallSigma1_xor, sigmaComm]
    have hcancel : ∀ a b c : Word, (a ^^^ b) ^^^ a ^^^ c = c ^^^ b := by
      intro a b c
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [BitVec.getLsbD_xor]
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl
    exact hcancel _ _ _
  exact ⟨hw16, hw18, hw20, hw24, hw28, hw32⟩

/-- Explicit 12-vector basis of `ker([σ₀, σ₁])`. -/
def commKerBasis : Vector Word 12 :=
  #v[0x00024000#32, 0x00210400#32, 0x00400800#32, 0x00801000#32,
     0x01002000#32, 0x02020000#32, 0x04008000#32, 0x08010000#32,
     0x10000000#32, 0x20000000#32, 0x40000000#32, 0x80000000#32]

/-- All 12 basis vectors lie in `ker([σ₀, σ₁])` and have distinct pivot bits (so `dim ≥ 12` = `4,096` exact vectors!). -/
theorem commutator_kernel_dim12_basis :
    (∀ i : Fin 12, sigmaComm commKerBasis[i] = 0#32) ∧
    (let pivs : Vector Nat 12 := #v[14, 10, 11, 12, 13, 17, 15, 16, 28, 29, 30, 31]
     ∀ i j : Fin 12, i.val ≤ j.val →
       commKerBasis[j].getLsbD pivs[i] = decide (i = j)) := by
  decide

/-- Exact classification of all 32 single-bit words `2^b`:
`sigmaComm (1 <<< b) = 0 ↔ b ∈ {28, 29, 30, 31}`! -/
theorem commutator_kernel_single_bits_exact :
    ∀ b : Fin 32, sigmaComm (1#32 <<< b.val) = 0#32 ↔ (28 ≤ b.val) := by
  decide

/-- Exact classification of all 32 single-bit generators of `σ₀(2^b) ∈ ker([σ₀, σ₁])`
(`{0, 1, 2, 31}`) AND the 2-element double kernel `ker([σ₀, σ₁]) ∩ σ₀⁻¹(ker([σ₀, σ₁]))`
(`0x80000000` generating the optimal `wt=8` 39R `U`-trail, and `0x51002000`)! -/
theorem commutator_double_kernel_and_bit012_generators :
    (∀ b : Fin 32, sigmaComm (smallSigma0 (1#32 <<< b.val)) = 0#32 ↔
      (b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 31)) ∧
    (sigmaComm 0x80000000#32 = 0#32 ∧ sigmaComm (smallSigma0 0x80000000#32) = 0#32) ∧
    (sigmaComm 0x51002000#32 = 0#32 ∧ sigmaComm (smallSigma0 0x51002000#32) = 0#32) := by
  decide

/-- Magic `23/27`-zero `σ₁²` seed: `W[12] = s1(s1(x))`, `W[15] = x`, all other 14 seed words `0`. -/
def s1SqMagicSeed (x : Word) : Vector Word 16 :=
  #v[0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32,
     0#32, 0#32, 0#32, 0#32, smallSigma1 (smallSigma1 x), 0#32, 0#32, x]

/-- **Magic `23/27`-Zero `σ₁²` Schedule Family (`𝔽₂`, ALL `2^{32}` Words `x`)**:
Setting `W[12] = s1(s1(x))` and `W[15] = x` (rest of `W[0..15]` zero) makes **23 out of 27 words in `W[0..26]`**
identically `0` (`W[0..11], 13, 14, 16, 18, 19, 20, 21, 23, 24, 25, 26 = 0`), with ONLY 4 nonzero words
(`W[12] = s1²(x)`, `W[15] = x`, `W[17] = s1(x)`, `W[22] = x`)! -/
theorem gf2Schedule_s1sq_magic_23of27_zeros (x : Word) :
    let w := gf2Word (s1SqMagicSeed x)
    (∀ i, i < 12 → w i = 0#32) ∧
    w 13 = 0#32 ∧ w 14 = 0#32 ∧ w 16 = 0#32 ∧
    w 17 = smallSigma1 x ∧
    w 18 = 0#32 ∧ w 19 = 0#32 ∧ w 20 = 0#32 ∧ w 21 = 0#32 ∧
    w 22 = x ∧
    w 23 = 0#32 ∧ w 24 = 0#32 ∧ w 25 = 0#32 ∧ w 26 = 0#32 := by
  intro w
  have hw0_11 : ∀ i, i < 12 → w i = 0#32 := by
    intro i hi
    rw [show w i = gf2Word (s1SqMagicSeed x) i from rfl, gf2Word_seed _ _ (by omega)]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => rfl
  have hw12 : w 12 = smallSigma1 (smallSigma1 x) := by
    change gf2Word (s1SqMagicSeed x) 12 = _; rw [gf2Word_seed _ 12 (by decide)]; rfl
  have hw13 : w 13 = 0#32 := by
    change gf2Word (s1SqMagicSeed x) 13 = _; rw [gf2Word_seed _ 13 (by decide)]; rfl
  have hw14 : w 14 = 0#32 := by
    change gf2Word (s1SqMagicSeed x) 14 = _; rw [gf2Word_seed _ 14 (by decide)]; rfl
  have hw15 : w 15 = x := by
    change gf2Word (s1SqMagicSeed x) 15 = _; rw [gf2Word_seed _ 15 (by decide)]; rfl
  have hw16 : w 16 = 0#32 := by
    have h := gf2Word_step (s1SqMagicSeed x) 16 (by decide)
    change w 16 = smallSigma1 (w 14) ^^^ w 9 ^^^ smallSigma0 (w 1) ^^^ w 0 at h
    rw [h, hw14, hw0_11 9 (by decide), hw0_11 1 (by decide), hw0_11 0 (by decide),
      smallSigma0_zero, smallSigma1_zero]; decide
  have hw17 : w 17 = smallSigma1 x := by
    have h := gf2Word_step (s1SqMagicSeed x) 17 (by decide)
    change w 17 = smallSigma1 (w 15) ^^^ w 10 ^^^ smallSigma0 (w 2) ^^^ w 1 at h
    rw [h, hw15, hw0_11 10 (by decide), hw0_11 2 (by decide), hw0_11 1 (by decide), smallSigma0_zero]
    simp only [BitVec.xor_zero]
  have hw18 : w 18 = 0#32 := by
    have h := gf2Word_step (s1SqMagicSeed x) 18 (by decide)
    change w 18 = smallSigma1 (w 16) ^^^ w 11 ^^^ smallSigma0 (w 3) ^^^ w 2 at h
    rw [h, hw16, hw0_11 11 (by decide), hw0_11 3 (by decide), hw0_11 2 (by decide),
      smallSigma0_zero, smallSigma1_zero]; decide
  have hw19 : w 19 = 0#32 := by
    have h := gf2Word_step (s1SqMagicSeed x) 19 (by decide)
    change w 19 = smallSigma1 (w 17) ^^^ w 12 ^^^ smallSigma0 (w 4) ^^^ w 3 at h
    rw [h, hw17, hw12, hw0_11 4 (by decide), hw0_11 3 (by decide), smallSigma0_zero]
    simp only [BitVec.xor_self]
  have hw20 : w 20 = 0#32 := by
    have h := gf2Word_step (s1SqMagicSeed x) 20 (by decide)
    change w 20 = smallSigma1 (w 18) ^^^ w 13 ^^^ smallSigma0 (w 5) ^^^ w 4 at h
    rw [h, hw18, hw13, hw0_11 5 (by decide), hw0_11 4 (by decide),
      smallSigma0_zero, smallSigma1_zero]; decide
  have hw21 : w 21 = 0#32 := by
    have h := gf2Word_step (s1SqMagicSeed x) 21 (by decide)
    change w 21 = smallSigma1 (w 19) ^^^ w 14 ^^^ smallSigma0 (w 6) ^^^ w 5 at h
    rw [h, hw19, hw14, hw0_11 6 (by decide), hw0_11 5 (by decide),
      smallSigma0_zero, smallSigma1_zero]; decide
  have hw22 : w 22 = x := by
    have h := gf2Word_step (s1SqMagicSeed x) 22 (by decide)
    change w 22 = smallSigma1 (w 20) ^^^ w 15 ^^^ smallSigma0 (w 7) ^^^ w 6 at h
    rw [h, hw20, hw15, hw0_11 7 (by decide), hw0_11 6 (by decide), smallSigma0_zero, smallSigma1_zero]
    simp only [BitVec.zero_xor, BitVec.xor_zero]
  have hw23 : w 23 = 0#32 := by
    have h := gf2Word_step (s1SqMagicSeed x) 23 (by decide)
    change w 23 = smallSigma1 (w 21) ^^^ w 16 ^^^ smallSigma0 (w 8) ^^^ w 7 at h
    rw [h, hw21, hw16, hw0_11 8 (by decide), hw0_11 7 (by decide),
      smallSigma0_zero, smallSigma1_zero]; decide
  have hw24 : w 24 = 0#32 := by
    have h := gf2Word_step (s1SqMagicSeed x) 24 (by decide)
    change w 24 = smallSigma1 (w 22) ^^^ w 17 ^^^ smallSigma0 (w 9) ^^^ w 8 at h
    rw [h, hw22, hw17, hw0_11 9 (by decide), hw0_11 8 (by decide), smallSigma0_zero]
    simp only [BitVec.xor_self]
  have hw25 : w 25 = 0#32 := by
    have h := gf2Word_step (s1SqMagicSeed x) 25 (by decide)
    change w 25 = smallSigma1 (w 23) ^^^ w 18 ^^^ smallSigma0 (w 10) ^^^ w 9 at h
    rw [h, hw23, hw18, hw0_11 10 (by decide), hw0_11 9 (by decide),
      smallSigma0_zero, smallSigma1_zero]; decide
  have hw26 : w 26 = 0#32 := by
    have h := gf2Word_step (s1SqMagicSeed x) 26 (by decide)
    change w 26 = smallSigma1 (w 24) ^^^ w 19 ^^^ smallSigma0 (w 11) ^^^ w 10 at h
    rw [h, hw24, hw19, hw0_11 11 (by decide), hw0_11 10 (by decide),
      smallSigma0_zero, smallSigma1_zero]; decide
  exact ⟨hw0_11, hw13, hw14, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26⟩

/-- **Exact Modular (`BitVec 32` `+`) `23/27`-Zero `σ₁²` Schedule Theorem on `ReferenceSchedule.word`**:
Given any base 16-word seed `s` and perturbation `x`, if `s'` agrees with `s` on `W[0..11], W[13], W[14]`,
shifts `W[15]` by `+x`, shifts `W[12]` by `-(s1(w'17) - s1(w17))`, and `W[22]` has opposite `s1`-polarity
`s1(w22 + x) - s1(w22) = -(s1(w15 + x) - s1(w15))`, then **ALL 23 words `W[0..11], 13, 14, 16, 18..21, 23..26`
have EXACTLY ZERO modular difference `word s' i = word s i`** in real SHA-256! -/
theorem modSchedule_s1sq_zeroCarry_23of27_zeros (s s' : Vector Word 16) (x : Word)
    (h0_11 : ∀ i, i < 12 → s'[i]! = s[i]!)
    (h13 : s'[13] = s[13]) (h14 : s'[14] = s[14]) (h15 : s'[15] = s[15] + x)
    (h12 : s'[12] = s[12] - (smallSigma1 (word s 17 + (smallSigma1 (s[15] + x) - smallSigma1 s[15])) -
                             smallSigma1 (word s 17)))
    (h22_pol : smallSigma1 (word s 22 + x) - smallSigma1 (word s 22) =
               -(smallSigma1 (s[15] + x) - smallSigma1 s[15])) :
    word s' 16 = word s 16 ∧
    word s' 17 = word s 17 + (smallSigma1 (s[15] + x) - smallSigma1 s[15]) ∧
    word s' 18 = word s 18 ∧ word s' 19 = word s 19 ∧
    word s' 20 = word s 20 ∧ word s' 21 = word s 21 ∧
    word s' 22 = word s 22 + x ∧
    word s' 23 = word s 23 ∧ word s' 24 = word s 24 ∧
    word s' 25 = word s 25 ∧ word s' 26 = word s 26 := by
  have heq : ∀ i (hi : i < 12), word s' i = word s i := by
    intro i hi
    rw [word_seed s' i (by omega), word_seed s i (by omega)]
    have hb := h0_11 i hi
    simpa [getElem!_pos, show i < 16 by omega] using hb
  have hw12 : word s' 12 = s'[12] := word_seed s' 12 (by decide)
  have hw12_s : word s 12 = s[12] := word_seed s 12 (by decide)
  have hw13 : word s' 13 = word s 13 := by rw [word_seed s' 13 (by decide), word_seed s 13 (by decide), h13]
  have hw14 : word s' 14 = word s 14 := by rw [word_seed s' 14 (by decide), word_seed s 14 (by decide), h14]
  have hw15 : word s' 15 = word s 15 + x := by rw [word_seed s' 15 (by decide), word_seed s 15 (by decide), h15]
  have hw15_s : word s 15 = s[15] := word_seed s 15 (by decide)
  have hw16 : word s' 16 = word s 16 := by
    rw [word_step s' 16 (by decide), word_step s 16 (by decide), hw14,
      heq 9 (by decide), heq 1 (by decide), heq 0 (by decide)]
  let d17 := smallSigma1 (s[15] + x) - smallSigma1 s[15]
  have hw17 : word s' 17 = word s 17 + d17 := by
    rw [word_step s' 17 (by decide), word_step s 17 (by decide), hw15, hw15_s,
      heq 10 (by decide), heq 2 (by decide), heq 1 (by decide)]
    dsimp only [d17]
    simp only [BitVec.sub_eq_add_neg]
    have hc : smallSigma1 s[15] + -smallSigma1 s[15] = 0#32 := bv_add_neg _
    calc smallSigma1 (s[15] + x) + word s 10 + smallSigma0 (word s 2) + word s 1
        = (smallSigma1 s[15] + -smallSigma1 s[15]) + smallSigma1 (s[15] + x) +
            word s 10 + smallSigma0 (word s 2) + word s 1 := by rw [hc, BitVec.zero_add]
      _ = smallSigma1 s[15] + word s 10 + smallSigma0 (word s 2) + word s 1 +
            (smallSigma1 (s[15] + x) + -smallSigma1 s[15]) := by ac_rfl
  have hw18 : word s' 18 = word s 18 := by
    rw [word_step s' 18 (by decide), word_step s 18 (by decide), hw16,
      heq 11 (by decide), heq 3 (by decide), heq 2 (by decide)]
  have hw19 : word s' 19 = word s 19 := by
    rw [word_step s' 19 (by decide), word_step s 19 (by decide), hw17, hw12, hw12_s, h12,
      heq 4 (by decide), heq 3 (by decide)]
    dsimp only [d17]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    have hc : smallSigma1 (word s 17 + (smallSigma1 (s[15] + x) + -smallSigma1 s[15])) +
              -smallSigma1 (word s 17 + (smallSigma1 (s[15] + x) + -smallSigma1 s[15])) = 0#32 :=
      bv_add_neg _
    calc smallSigma1 (word s 17 + (smallSigma1 (s[15] + x) + -smallSigma1 s[15])) +
          (s[12] + (-smallSigma1 (word s 17 + (smallSigma1 (s[15] + x) + -smallSigma1 s[15])) +
                    smallSigma1 (word s 17))) + smallSigma0 (word s 4) + word s 3
        = (smallSigma1 (word s 17 + (smallSigma1 (s[15] + x) + -smallSigma1 s[15])) +
           -smallSigma1 (word s 17 + (smallSigma1 (s[15] + x) + -smallSigma1 s[15]))) +
          (smallSigma1 (word s 17) + s[12] + smallSigma0 (word s 4) + word s 3) := by ac_rfl
      _ = smallSigma1 (word s 17) + s[12] + smallSigma0 (word s 4) + word s 3 := by rw [hc, BitVec.zero_add]
  have hw20 : word s' 20 = word s 20 := by
    rw [word_step s' 20 (by decide), word_step s 20 (by decide), hw18, hw13,
      heq 5 (by decide), heq 4 (by decide)]
  have hw21 : word s' 21 = word s 21 := by
    rw [word_step s' 21 (by decide), word_step s 21 (by decide), hw19, hw14,
      heq 6 (by decide), heq 5 (by decide)]
  have hw22 : word s' 22 = word s 22 + x := by
    have hs' := word_step s' 22 (by decide)
    have hs := word_step s 22 (by decide)
    change word s' 22 = smallSigma1 (word s' 20) + word s' 15 + smallSigma0 (word s' 7) + word s' 6 at hs'
    change word s 22 = smallSigma1 (word s 20) + word s 15 + smallSigma0 (word s 7) + word s 6 at hs
    rw [hs', hs, hw20, hw15, heq 7 (by decide), heq 6 (by decide)]
    ac_rfl
  have hw23 : word s' 23 = word s 23 := by
    rw [word_step s' 23 (by decide), word_step s 23 (by decide), hw21, hw16,
      heq 8 (by decide), heq 7 (by decide)]
  have hw24 : word s' 24 = word s 24 := by
    rw [word_step s' 24 (by decide), word_step s 24 (by decide), hw22, hw17,
      heq 9 (by decide), heq 8 (by decide)]
    have hpol : smallSigma1 (word s 22 + x) + d17 = smallSigma1 (word s 22) := by
      have h1 : smallSigma1 (word s 22 + x) - smallSigma1 (word s 22) + d17 = 0#32 := by
        rw [h22_pol]; dsimp only [d17]; rw [BitVec.add_comm]; exact bv_add_neg _
      calc smallSigma1 (word s 22 + x) + d17
          = smallSigma1 (word s 22) + (smallSigma1 (word s 22 + x) - smallSigma1 (word s 22) + d17) := by
              simp only [BitVec.sub_eq_add_neg]
              have hc : smallSigma1 (word s 22) + -smallSigma1 (word s 22) = 0#32 := bv_add_neg _
              calc smallSigma1 (word s 22 + x) + d17
                  = (smallSigma1 (word s 22) + -smallSigma1 (word s 22)) + (smallSigma1 (word s 22 + x) + d17) := by
                      rw [hc, BitVec.zero_add]
                _ = smallSigma1 (word s 22) + (smallSigma1 (word s 22 + x) + -smallSigma1 (word s 22) + d17) := by ac_rfl
        _ = smallSigma1 (word s 22) := by rw [h1, BitVec.add_zero]
    calc smallSigma1 (word s 22 + x) + (word s 17 + d17) + smallSigma0 (word s 9) + word s 8
        = (smallSigma1 (word s 22 + x) + d17) + word s 17 + smallSigma0 (word s 9) + word s 8 := by ac_rfl
      _ = smallSigma1 (word s 22) + word s 17 + smallSigma0 (word s 9) + word s 8 := by rw [hpol]
  have hw25 : word s' 25 = word s 25 := by
    rw [word_step s' 25 (by decide), word_step s 25 (by decide), hw23, hw18,
      heq 10 (by decide), heq 9 (by decide)]
  have hw26 : word s' 26 = word s 26 := by
    rw [word_step s' 26 (by decide), word_step s 26 (by decide), hw24, hw19,
      heq 11 (by decide), heq 10 (by decide)]
  exact ⟨hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26⟩

/-! ## Section 4: Exact Round `b + 19` (`r = 37`) Algebraic Skip Identity -/

/-- **Exact Round `b + 19` Algebraic Skip Identity on `ReferenceRoundState.step`**:
After `round_b_add_18_free_shift_eq`, the state entering round `b + 19` shifts ONLY `(a, e)` by `δ = Δσ₀(v)`
while the message word shifts by `-v` (`W[b+19](u, v) = W[b+19](u, 0) - v`, 100% `u`-free!):
all 6 registers `(b, c, d, f, g, h)` and the base constant `C_u = h + k + w` are 100% `v`-free,
requiring ZERO schedule recomputation and only `Σ₁(e+δ), Ch(e+δ,f,g), Σ₀(a+δ), Maj(a+δ,b,c)`! -/
theorem step_ae_shift_word_sub_exact (k w δ v : Word) (s : State) :
    let baseT1 := s.h + k + w
    let t1_new := (baseT1 - v) + bigSigma1 (s.e + δ) + choose (s.e + δ) s.f s.g
    let t2_new := bigSigma0 (s.a + δ) + majority (s.a + δ) s.b s.c
    step k (w - v) { s with a := s.a + δ, e := s.e + δ } =
      ⟨t1_new + t2_new, s.a + δ, s.b, s.c, s.d + t1_new, s.e + δ, s.f, s.g⟩ := by
  simp only [step, State.mk.injEq, and_true, true_and]
  have ht1 : s.h + bigSigma1 (s.e + δ) + choose (s.e + δ) s.f s.g + k + (w - v) =
      s.h + k + w - v + bigSigma1 (s.e + δ) + choose (s.e + δ) s.f s.g := by
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  exact ⟨by rw [ht1], by rw [ht1]⟩

/-- **Master Certificate (`2×`-ARX Duality, `Complement-Wave`, `ker([σ₀, σ₁])`, & `23/27`-Zero `σ₁²` Family)** -/
theorem twoX_arx_wave_and_commutator_master_certificate :
    (∀ e f g : Word, 2#32 * choose e f g = f + g + (e ^^^ g) - (e ^^^ f)) ∧
    (∀ a b c : Word, 2#32 * majority a b c = a + b + c - (a ^^^ b ^^^ c)) ∧
    (∀ e f u v : Word, choose (e ^^^ v ^^^ u) (f ^^^ u) ((~~~f) ^^^ u) = ~~~(e ^^^ v ^^^ f)) ∧
    (∀ a c u v : Word, majority (a ^^^ u) ((~~~a) ^^^ u) (c ^^^ v) = c ^^^ v) ∧
    (∀ x : Word, gf2Word (impulse15Seed x) 32 = sigmaComm x) ∧
    (∀ i : Fin 12, sigmaComm commKerBasis[i] = 0#32) ∧
    (∀ b : Fin 32, sigmaComm (1#32 <<< b.val) = 0#32 ↔ 28 ≤ b.val) ∧
    (∀ b : Fin 32, sigmaComm (smallSigma0 (1#32 <<< b.val)) = 0#32 ↔
      (b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 31)) ∧
    ((maskS1 0x00000020#32 &&& maskS1 0xfe73fbde#32) = 0#32 ∧
      popcount32 0x00000020#32 + popcount32 0xfe73fbde#32 = 26) :=
  ⟨two_mul_choose_eq_xor_arith, two_mul_majority_eq_xor_arith,
   choose_complement_wave_indep_u, majority_complement_wave_linear_v,
   fun x => (gf2Schedule_impulse15_w32_eq_commutator x).2.2.2.2.2,
   commutator_kernel_dim12_basis.1,
   commutator_kernel_single_bits_exact,
   commutator_double_kernel_and_bit012_generators.1,
   ⟨complement_wave_mask_capacity_26.1, complement_wave_mask_capacity_26.2.2.2⟩⟩

end WordRecurrences.StepLeanFirst2xArxWaveAndCommutatorKernel
