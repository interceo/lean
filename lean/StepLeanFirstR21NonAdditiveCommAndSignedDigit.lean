import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import SwanBlockModel
import StepSatCarryElim
import Step20CrossSigmaAndLinearA6
import Step21FullSeparable
import Step22PartialPeelFold
import StepLeanFirstR21NonSepAudit

namespace WordRecurrences.StepLeanFirstR21NonAdditiveCommAndSignedDigit

open ReferenceRoundState (state step unstep step_unstep unstep_step)
open ReferenceSchedule (word word_seed word_step)
open SwanBlockModel (initial roundConstant)
open StepSatCarryElim (smallSigma0Inv smallSigma1Inv inv_smallSigma0 inv_smallSigma1
  bigSigma0Inv bigSigma1Inv inv_bigSigma0 inv_bigSigma1 bigSigma1_xor)
open Step20CrossSigmaAndLinearA6 (LinearA6_20 a9Free a11Free a12LinearA6)
open Step22PartialPeelFold (DualQ0LinearA6_21 ShiftedA7_21 choose_allOnes choose_zero
  majority_eq_left majority_comp_middle majority_comp_right)
open StepLeanFirstR21NonSepAudit (mixedDiff2 mixedDiff2_eq_zero_of_add_sep)

/-!
# Three Untouched Mathematical Frontiers on Fixed-IV Round-20 & Round-21 SHA-256

Pure `BitVec 32` & exact `Nat`/`Int` Lean-First formalization directly on exact definitions
(`Trajectory.impliedWord`, `ReferenceSchedule.word`, `ReferenceRoundState.step`/`unstep`,
`LinearA6_20`, `DualQ0LinearA6_21`, `ShiftedA7_21`, `Step21FullSeparable`) quantified over ALL
`2^256` initial states and ALL `2^256` targets (**zero `sorry`**, **zero `bv_decide`**,
**zero `native_decide`**, **zero `Lean.ofReduceBool`**, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`).
-/

/-! ## Section 0: Shared Bitwise, Rotation, and Modular Arithmetic Helpers -/

private def msb : Word := 0x80000000#32

private theorem sub_eq_zero_iff (a b : Word) : a - b = 0#32 ↔ a = b := by
  rw [BitVec.sub_eq_iff_eq_add, BitVec.zero_add]

private theorem rotateRight_getLsbD_mod (x : Word) (r i : Nat) (hi : i < 32) :
    (x.rotateRight r).getLsbD i = x.getLsbD ((i + r) % 32) := by
  rw [BitVec.getLsbD_rotateRight]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h : i < 32 - r % 32
  · simp only [h, ↓reduceIte]; congr 1; omega
  · simp only [h, ↓reduceIte]; congr 1; omega

private theorem msb_getLsbD_lt31 (i : Nat) (hi : i < 31) : msb.getLsbD i = false := by
  have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
  exact hall ⟨i, by omega⟩ hi

private theorem add_msb_eq_xor_msb (x : Word) : x + msb = (x ^^^ msb) := by
  have hcarry : ∀ n, n < 32 → BitVec.carry n x msb false = false := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [BitVec.carry_succ, ih (by omega), msb_getLsbD_lt31 k (by omega)]
      simp
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_add hi, hcarry i hi, BitVec.getLsbD_xor, Bool.xor_false]

private theorem sub_msb_eq_xor_msb (x : Word) : x - msb = (x ^^^ msb) := by
  have hneg : -msb = msb := by decide
  rw [BitVec.sub_eq_add_neg, hneg, add_msb_eq_xor_msb]

private theorem xor_msb_add (x y : Word) : (x ^^^ msb) + y = (x + y) ^^^ msb := by
  rw [← add_msb_eq_xor_msb x, ← add_msb_eq_xor_msb (x + y)]
  ac_rfl

private theorem add_xor_msb (x y : Word) : x + (y ^^^ msb) = (x + y) ^^^ msb := by
  rw [BitVec.add_comm, xor_msb_add, BitVec.add_comm]

private theorem xor_msb_sub (x y : Word) : (x ^^^ msb) - y = (x - y) ^^^ msb := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, xor_msb_add]

private theorem sub_xor_msb (x y : Word) : x - (y ^^^ msb) = (x - y) ^^^ msb := by
  have hneg : -(y ^^^ msb) = (-y) ^^^ msb := by
    rw [← add_msb_eq_xor_msb, BitVec.neg_add, sub_msb_eq_xor_msb]
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, hneg, add_xor_msb]

private theorem lowEq_carry {n : Nat} {a b c d : Word}
    (ha : ∀ i, i < n → a.getLsbD i = b.getLsbD i)
    (hc : ∀ i, i < n → c.getLsbD i = d.getLsbD i) :
    ∀ k, k ≤ n → BitVec.carry k a c false = BitVec.carry k b d false := by
  intro k hk
  induction k with
  | zero => simp
  | succ j ih =>
    rw [BitVec.carry_succ, BitVec.carry_succ, ih (by omega), ha j (by omega), hc j (by omega)]

private theorem lowEq_add {n : Nat} (hn : n ≤ 32) {a b c d : Word}
    (ha : ∀ i, i < n → a.getLsbD i = b.getLsbD i)
    (hc : ∀ i, i < n → c.getLsbD i = d.getLsbD i) :
    ∀ i, i < n → (a + c).getLsbD i = (b + d).getLsbD i := by
  intro i hi
  rw [BitVec.getLsbD_add (by omega), BitVec.getLsbD_add (by omega),
      ha i hi, hc i hi, lowEq_carry ha hc i (by omega)]

private theorem lowEq_neg {n : Nat} (hn : n ≤ 32) {a b : Word}
    (ha : ∀ i, i < n → a.getLsbD i = b.getLsbD i) :
    ∀ i, i < n → (-a).getLsbD i = (-b).getLsbD i := by
  have hnot : ∀ i, i < n → (~~~a).getLsbD i = (~~~b).getLsbD i := by
    intro i hi
    simp only [BitVec.getLsbD_not, show i < 32 by omega, decide_true, Bool.true_and, ha i hi]
  intro i hi
  rw [BitVec.neg_eq_not_add, BitVec.neg_eq_not_add]
  exact lowEq_add hn hnot (fun _ _ => rfl) i hi

private theorem lowEq_sub {n : Nat} (hn : n ≤ 32) {a b c d : Word}
    (ha : ∀ i, i < n → a.getLsbD i = b.getLsbD i)
    (hc : ∀ i, i < n → c.getLsbD i = d.getLsbD i) :
    ∀ i, i < n → (a - c).getLsbD i = (b - d).getLsbD i := by
  intro i hi
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
  exact lowEq_add hn ha (lowEq_neg hn hc) i hi

private theorem sub_lowEq_zero {n : Nat} (hn : n ≤ 32) {a b : Word}
    (h : ∀ i, i < n → a.getLsbD i = b.getLsbD i) :
    ∀ i, i < n → (a - b).getLsbD i = false := by
  intro i hi
  have h0 : (a - b).getLsbD i = (b - b).getLsbD i :=
    lowEq_sub hn h (c := b) (d := b) (fun _ _ => rfl) i hi
  rw [BitVec.sub_self, BitVec.getLsbD_zero] at h0
  exact h0

private theorem lowEq_xor_msb (x : Word) :
    ∀ i, i < 31 → (x ^^^ msb).getLsbD i = x.getLsbD i := by
  intro i hi
  rw [BitVec.getLsbD_xor, msb_getLsbD_lt31 i hi, Bool.xor_false]

private theorem choose_xor_msb_lowEq (e f g : Word) :
    ∀ i, i < 31 → (choose (e ^^^ msb) f g).getLsbD i = (choose e f g).getLsbD i := by
  intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    show i < 32 by omega, decide_true, Bool.true_and, lowEq_xor_msb e i hi]

private theorem choose_allOnes_eq_or (e g : Word) :
    choose e 0xffffffff#32 g = (e ||| g) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 : (0xffffffff#32 : Word).getLsbD i = true := by
    have hall : ∀ j : Fin 32, (0xffffffff#32 : Word).getLsbD j.val = true := by decide
    exact hall ⟨i, hi⟩
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_or, hi, decide_true, Bool.true_and, h1]
  cases e.getLsbD i <;> cases g.getLsbD i <;> rfl

private theorem a9Free_e9_cancel (c a6 : Word) :
    (~~~c) + (a9Free c - temp2 c c a6) = 0xffffffff#32 := by
  unfold a9Free temp2
  rw [majority_eq_left]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc (~~~c) + (0xffffffff#32 + (bigSigma0 c + c) + -(~~~c) + (-bigSigma0 c + -c))
      = ((~~~c) + -(~~~c)) + (bigSigma0 c + -bigSigma0 c) + (c + -c) + 0xffffffff#32 := by ac_rfl
    _ = 0xffffffff#32 := by simp only [BitVec.add_right_neg, BitVec.zero_add]

private theorem fin_inj_le {N M : Nat} (f : Fin N → Fin M) (hinj : Function.Injective f) :
    N ≤ M := by
  induction N generalizing M with
  | zero => exact Nat.zero_le M
  | succ n ih =>
    cases M with
    | zero => exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ n⟩)
    | succ m =>
      apply Nat.succ_le_succ
      let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      let y0 : Fin (m + 1) := f last
      have hne_last : ∀ i : Fin n, (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ y0.val := by
        intro i hv
        have heq := hinj (Fin.ext hv)
        have : i.val = n := congrArg Fin.val heq
        omega
      let g : Fin n → Fin m := fun i =>
        let y := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        if h : y.val < y0.val then ⟨y.val, by omega⟩
        else ⟨y.val - 1, by have := hne_last i; omega⟩
      apply ih g
      intro i j hij
      have hi_ne := hne_last i
      have hj_ne := hne_last j
      have hv : (g i).val = (g j).val := congrArg Fin.val hij
      have hval_eq : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val =
          (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val := by
        dsimp only [g] at hv
        split at hv <;> split at hv <;> simp only at hv <;> omega
      have hfeq : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) =
          ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := hinj (Fin.ext hval_eq)
      exact Fin.ext (by simpa using congrArg Fin.val hfeq)

/-!
## Section 1: Non-Additive 2-Party Separation (`Φ(L) = Ψ(R)`), Communication Complexity,
## Connected-Component & Fooling-Set Lower Bounds, and R=20 / R=21 Audits
-/

/-- Exact non-additive 2-party MITM separation of a relation `R`:
`∃ (T : Type) (Φ : α → T) (Ψ : β → T), ∀ x y, R x y ↔ Φ x = Ψ y`.
Strictly more general than additive separation `F x + G y = 0`. -/
def HasExactNonAddMITM {α β : Type} (R : α → β → Prop) : Prop :=
  ∃ (T : Type) (Φ : α → T) (Ψ : β → T), ∀ x y, R x y ↔ Φ x = Ψ y

/-- Necessary non-additive 2-party MITM match filter `R x y → Φ x = Ψ y`. -/
def HasNonAddMITMFilter {α β T : Type} (R : α → β → Prop) (Φ : α → T) (Ψ : β → T) : Prop :=
  ∀ x y, R x y → Φ x = Ψ y

/-- A bipartite relation `R` is `P₄`-free (disjoint union of bicliques) iff every 3-corner closes. -/
def IsP4Free {α β : Type} (R : α → β → Prop) : Prop :=
  ∀ x₀ x₁ y₀ y₁, R x₀ y₀ → R x₀ y₁ → R x₁ y₁ → R x₁ y₀

/-- **Exact Characterization of Non-Additive 2-Party MITM Separation**:
A relation `R : α → β → Prop` admits an exact non-additive MITM equality `R x y ↔ Φ x = Ψ y`
(for ANY target type `T : Type`, finite or infinite!) IF AND ONLY IF `R` is `P₄`-free. -/
theorem nonadditive_mitm_iff_P4Free {α β : Type} (R : α → β → Prop) :
    HasExactNonAddMITM R ↔ IsP4Free R := by
  constructor
  · rintro ⟨T, Φ, Ψ, h⟩ x₀ x₁ y₀ y₁ h00 h01 h11
    rw [h] at h00 h01 h11 ⊢
    exact (h11.trans h01.symm).trans h00
  · intro hp4
    classical
    let T := Sum (β → Prop) (Sum α β)
    let Φ : α → T := fun x =>
      if ∃ y, R x y then Sum.inl (R x) else Sum.inr (Sum.inl x)
    let Ψ : β → T := fun y =>
      if h : ∃ x, R x y then Sum.inl (R (Classical.choose h)) else Sum.inr (Sum.inr y)
    refine ⟨T, Φ, Ψ, fun x y => ?_⟩
    constructor
    · intro hxy
      have hx : ∃ y', R x y' := ⟨y, hxy⟩
      have hy : ∃ x', R x' y := ⟨x, hxy⟩
      simp only [Φ, Ψ, hx, hy, ↓reduceDIte, ↓reduceIte]
      congr 1
      funext y'
      apply propext
      have hcy : R (Classical.choose hy) y := Classical.choose_spec hy
      exact ⟨fun hxy' => hp4 x (Classical.choose hy) y' y hxy' hxy hcy,
             fun hcy' => hp4 (Classical.choose hy) x y' y hcy' hcy hxy⟩
    · intro heq
      by_cases hx : ∃ y', R x y'
      · by_cases hy : ∃ x', R x' y
        · simp only [Φ, Ψ, hx, hy, ↓reduceDIte, ↓reduceIte] at heq
          have heq' : R x = R (Classical.choose hy) := Sum.inl.inj heq
          have hcy : R (Classical.choose hy) y := Classical.choose_spec hy
          exact (congrFun heq' y).mpr hcy
        · simp only [Φ, Ψ, hx, hy, ↓reduceDIte, ↓reduceIte] at heq
          cases heq
      · by_cases hy : ∃ x', R x' y
        · simp only [Φ, Ψ, hx, hy, ↓reduceDIte, ↓reduceIte] at heq
          cases heq
        · simp only [Φ, Ψ, hx, hy, ↓reduceDIte, ↓reduceIte] at heq
          cases Sum.inr.inj heq

/-- Any 4-point `P₄` witness `(x₀, x₁, y₀, y₁)` unconditionally refutes EVERY exact non-additive
MITM separation `R x y ↔ Φ x = Ψ y` (into ANY type `T`). -/
theorem no_exact_nonadditive_mitm_of_P4 {α β : Type} {R : α → β → Prop}
    (x₀ x₁ : α) (y₀ y₁ : β) (h00 : R x₀ y₀) (h01 : R x₀ y₁) (h11 : R x₁ y₁) (h10 : ¬ R x₁ y₀) :
    ¬ HasExactNonAddMITM R := by
  rw [nonadditive_mitm_iff_P4Free]
  intro hp4
  exact h10 (hp4 x₀ x₁ y₀ y₁ h00 h01 h11)

/-- Bipartite path connectivity on the left side `α` of a relation `R : α → β → Prop`. -/
inductive BipConn {α β : Type} (R : α → β → Prop) : α → α → Prop
  | refl (x : α) : BipConn R x x
  | step {x x' x'' : α} {y : β} : R x y → R x' y → BipConn R x' x'' → BipConn R x x''

/-- Any non-additive necessary MITM filter `R x y → Φ x = Ψ y` must assign identical values
across every bipartite connected component. -/
theorem nonadditive_mitm_filter_eq_of_bipConn {α β T : Type} {R : α → β → Prop}
    {Φ : α → T} {Ψ : β → T} (hfilt : HasNonAddMITMFilter R Φ Ψ)
    {x x' : α} (hconn : BipConn R x x') :
    Φ x = Φ x' := by
  induction hconn with
  | refl _ => rfl
  | step hxy hx'y _ ih =>
    exact ((hfilt _ _ hxy).trans (hfilt _ _ hx'y).symm).trans ih

/-- **Universal Connected-Component Obstruction to Non-Additive MITM Filters**:
If the bipartite solution graph `R` is connected across `α`, then NO non-constant non-additive
MITM filter `R x y → Φ x = Ψ y` exists (even for 1-bit `Φ : α → Bool` or arbitrary `T`). -/
theorem no_nonadditive_mitm_filter_of_connected {α β T : Type} {R : α → β → Prop}
    (hconn : ∀ x x' : α, BipConn R x x')
    {Φ : α → T} {Ψ : β → T} (hfilt : HasNonAddMITMFilter R Φ Ψ) :
    ∀ x x' : α, Φ x = Φ x' :=
  fun x x' => nonadditive_mitm_filter_eq_of_bipConn hfilt (hconn x x')

/-- Communication-complexity **Fooling Set** of size `N` for a relation `R : α → β → Prop`. -/
def IsFoolingSet {α β : Type} (R : α → β → Prop) (N : Nat)
    (xs : Fin N → α) (ys : Fin N → β) : Prop :=
  (∀ i, R (xs i) (ys i)) ∧ (∀ i j, i ≠ j → ¬ R (xs i) (ys j) ∨ ¬ R (xs j) (ys i))

/-- Any exact non-additive MITM `R x y ↔ Φ x = Ψ y` must be injective on every Fooling Set. -/
theorem foolingSet_inj_nonadditive_mitm {α β T : Type} {R : α → β → Prop} {N : Nat}
    {xs : Fin N → α} {ys : Fin N → β} (hf : IsFoolingSet R N xs ys)
    {Φ : α → T} {Ψ : β → T} (hmitm : ∀ x y, R x y ↔ Φ x = Ψ y) :
    Function.Injective (fun i => Φ (xs i)) := by
  intro i j hij
  exact Classical.byContradiction fun hne => by
    have hii : Φ (xs i) = Ψ (ys i) := (hmitm _ _).mp (hf.1 i)
    have hjj : Φ (xs j) = Ψ (ys j) := (hmitm _ _).mp (hf.1 j)
    have hijR : R (xs i) (ys j) := (hmitm _ _).mpr (hij.trans hjj)
    have hjiR : R (xs j) (ys i) := (hmitm _ _).mpr (hij.symm.trans hii)
    rcases hf.2 i j hne with h | h
    · exact h hijR
    · exact h hjiR

/-- **Fooling-Set Communication-Complexity Lower Bound for `k`-Bit Non-Additive MITM**:
If `R` has a Fooling Set of size `N`, then ANY exact `k`-bit non-additive MITM
`R x y ↔ Φ x = Ψ y` (`Φ : α → BitVec k`) MUST satisfy `N ≤ 2 ^ k`. -/
theorem foolingSet_lower_bound_bitvec_mitm {α β : Type} {R : α → β → Prop} {N k : Nat}
    {xs : Fin N → α} {ys : Fin N → β} (hf : IsFoolingSet R N xs ys)
    {Φ : α → BitVec k} {Ψ : β → BitVec k} (hmitm : ∀ x y, R x y ↔ Φ x = Ψ y) :
    N ≤ 2 ^ k := by
  have hinj := foolingSet_inj_nonadditive_mitm hf hmitm
  apply fin_inj_le (fun i => (Φ (xs i)).toFin)
  intro i j hij
  apply hinj
  exact BitVec.eq_of_toNat_eq (congrArg Fin.val hij)

/-- **Fooling-Set Lower Bound for Arbitrary Nondeterministic Rectangle Covers**:
If `R` has a Fooling Set of size `N` and `R x y ↔ ∃ r : Fin M, A r x ∧ B r y` (covering
ALL 2-party protocols, multi-bucket MITM, and nondeterministic communication), then `N ≤ M`. -/
theorem foolingSet_lower_bound_rectangle_cover {α β : Type} {R : α → β → Prop} {N M : Nat}
    {xs : Fin N → α} {ys : Fin N → β} (hf : IsFoolingSet R N xs ys)
    {A : Fin M → α → Prop} {B : Fin M → β → Prop}
    (hcov : ∀ x y, R x y ↔ ∃ r : Fin M, A r x ∧ B r y) :
    N ≤ M := by
  classical
  have hex : ∀ i : Fin N, ∃ r : Fin M, A r (xs i) ∧ B r (ys i) :=
    fun i => (hcov _ _).mp (hf.1 i)
  let pick : Fin N → Fin M := fun i => Classical.choose (hex i)
  apply fin_inj_le pick
  intro i j hij
  exact Classical.byContradiction fun hne => by
    have hi := Classical.choose_spec (hex i)
    have hj := Classical.choose_spec (hex j)
    have hj' : A (pick i) (xs j) ∧ B (pick i) (ys j) := by
      change A (pick j) (xs j) ∧ B (pick j) (ys j) at hj
      rwa [hij]
    have hijR : R (xs i) (ys j) := (hcov _ _).mpr ⟨pick i, hi.1, hj'.2⟩
    have hjiR : R (xs j) (ys i) := (hcov _ _).mpr ⟨pick i, hj'.1, hi.2⟩
    rcases hf.2 i j hne with h | h
    · exact h hijR
    · exact h hjiR

/-- **Value-Level Non-Additive Factorization Row-Injectivity Bound**:
If `F x y = h (Φ x) (Ψ y)` (arbitrary non-additive functional factorization, strictly generalizing
additive `f x + g y`) and `F` has pairwise distinct rows (`∀ x₁ x₂, (∀ y, F x₁ y = F x₂ y) → x₁ = x₂`),
then `Φ` MUST be injective (`|Im Φ| = |α|`, ZERO compression possible!). -/
theorem functional_factor_inj_of_distinct_rows {α β γ T₁ T₂ : Type}
    {F : α → β → γ} {h : T₁ → T₂ → γ} {Φ : α → T₁} {Ψ : β → T₂}
    (hfac : ∀ x y, F x y = h (Φ x) (Ψ y))
    (hrows : ∀ x₁ x₂, (∀ y, F x₁ y = F x₂ y) → x₁ = x₂) :
    Function.Injective Φ := by
  intro x₁ x₂ hΦ
  apply hrows x₁ x₂
  intro y
  rw [hfac x₁ y, hfac x₂ y, hΦ]

/-! ### Section 1B: Positive Non-Additive Discovery on `LinearA6_20` `E17(a4, a10)` (Invisible to `mixedDiff2`) -/

/-- Exact bitwise-OR solvability characterization: `∃ v, (u ||| v) = t ↔ (u &&& ~~~t) = 0#32`. -/
theorem or_eq_solvable_iff (u t : Word) :
    (∃ v : Word, (u ||| v) = t) ↔ (u &&& ~~~t) = 0#32 := by
  constructor
  · rintro ⟨v, hv⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hvi := congrArg (fun w : Word => w.getLsbD i) hv
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
      BitVec.getLsbD_or, hi, decide_true, Bool.true_and] at hvi ⊢
    cases hu : u.getLsbD i <;> cases hv' : v.getLsbD i <;> simp_all
  · intro h0
    refine ⟨t, ?_⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h0i := congrArg (fun w : Word => w.getLsbD i) h0
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
      BitVec.getLsbD_or, hi, decide_true, Bool.true_and] at h0i ⊢
    cases hu : u.getLsbD i <;> cases ht : t.getLsbD i <;> simp_all

/-- Exact `LinearA6_20` `E17(a4, a10)` algebraic decomposition:
`a4` enters `E17` ONLY through `(u(a10) ||| (a4 + v0)) - majority a6 (~~~c) a4`. -/
theorem linearA6_e17_a4_exact_or_maj (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.localRes a1 a2 a4 a6 17 - s.localRes a1 a2 0#32 a6 17 =
      (((a6 + (s.a10 - temp2 s.a9 s.c s.c)) ||| (a4 + (s.c - temp2 s.c a6 (~~~s.c)))) -
        ((a6 + (s.a10 - temp2 s.a9 s.c s.c)) ||| (s.c - temp2 s.c a6 (~~~s.c)))) -
      (majority a6 (~~~s.c) a4 - majority a6 (~~~s.c) 0#32) := by
  have he9 : (~~~s.c) + (s.a9 - temp2 s.c s.c a6) = 0xffffffff#32 := a9Free_e9_cancel s.c a6
  have h17 : s.w a1 a2 a4 a6 17 = s.w a1 a2 0#32 a6 17 := rfl
  have h15 : s.w a1 a2 a4 a6 15 = s.w a1 a2 0#32 a6 15 := rfl
  have h2 : s.w a1 a2 a4 a6 2 = s.w a1 a2 0#32 a6 2 := rfl
  have h1 : s.w a1 a2 a4 a6 1 = s.w a1 a2 0#32 a6 1 := rfl
  change (s.w a1 a2 a4 a6 17 -
      (smallSigma1 (s.w a1 a2 a4 a6 15) + s.w a1 a2 a4 a6 10 +
        smallSigma0 (s.w a1 a2 a4 a6 2) + s.w a1 a2 a4 a6 1)) -
    (s.w a1 a2 0#32 a6 17 -
      (smallSigma1 (s.w a1 a2 0#32 a6 15) + s.w a1 a2 0#32 a6 10 +
        smallSigma0 (s.w a1 a2 0#32 a6 2) + s.w a1 a2 0#32 a6 1)) = _
  rw [h17, h15, h2, h1]
  have hw10_diff : s.w a1 a2 0#32 a6 10 - s.w a1 a2 a4 a6 10 =
      (((a6 + (s.a10 - temp2 s.a9 s.c s.c)) ||| (a4 + (s.c - temp2 s.c a6 (~~~s.c)))) -
        ((a6 + (s.a10 - temp2 s.a9 s.c s.c)) ||| (s.c - temp2 s.c a6 (~~~s.c)))) -
      (majority a6 (~~~s.c) a4 - majority a6 (~~~s.c) 0#32) := by
    have hsub : ∀ T A B C D K m1 m0 o1 o0 : Word,
        (T - ((A + (B - (C + m0))) + (D + o0 + K))) -
          (T - ((A + (B - (C + m1))) + (D + o1 + K))) =
          (o1 - o0) - (m1 - m0) := by
      intro T A B C D K m1 m0 o1 o0
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc (T + (-A + (-B + (C + m0)) + (-D + -o0 + -K))) +
            (-T + (A + (B + (-C + -m1)) + (D + o1 + K)))
          = (T + -T) + (A + -A) + (B + -B) + (C + -C) + (D + -D) + (K + -K) +
              ((o1 + -o0) + (-m1 + m0)) := by ac_rfl
        _ = (o1 + -o0) + (-m1 + m0) := by simp only [BitVec.add_right_neg, BitVec.zero_add]
    change (s.a11 - temp2 s.a10 s.a9 s.c -
        ((s.c + (s.c - (bigSigma0 a6 + majority a6 (~~~s.c) 0#32))) +
          (bigSigma1 (a6 + (s.a10 - temp2 s.a9 s.c s.c)) +
            choose (a6 + (s.a10 - temp2 s.a9 s.c s.c)) ((~~~s.c) + (s.a9 - temp2 s.c s.c a6))
              (0#32 + (s.c - temp2 s.c a6 (~~~s.c))) + s.coeff 10))) -
      (s.a11 - temp2 s.a10 s.a9 s.c -
        ((s.c + (s.c - (bigSigma0 a6 + majority a6 (~~~s.c) a4))) +
          (bigSigma1 (a6 + (s.a10 - temp2 s.a9 s.c s.c)) +
            choose (a6 + (s.a10 - temp2 s.a9 s.c s.c)) ((~~~s.c) + (s.a9 - temp2 s.c s.c a6))
              (a4 + (s.c - temp2 s.c a6 (~~~s.c))) + s.coeff 10))) = _
    rw [he9, choose_allOnes_eq_or, choose_allOnes_eq_or, BitVec.zero_add]
    exact hsub _ _ _ _ _ _ _ _ _ _
  calc (s.w a1 a2 0#32 a6 17 -
        (smallSigma1 (s.w a1 a2 0#32 a6 15) + s.w a1 a2 a4 a6 10 +
          smallSigma0 (s.w a1 a2 0#32 a6 2) + s.w a1 a2 0#32 a6 1)) -
      (s.w a1 a2 0#32 a6 17 -
        (smallSigma1 (s.w a1 a2 0#32 a6 15) + s.w a1 a2 0#32 a6 10 +
          smallSigma0 (s.w a1 a2 0#32 a6 2) + s.w a1 a2 0#32 a6 1))
      = s.w a1 a2 0#32 a6 10 - s.w a1 a2 a4 a6 10 := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        generalize s.w a1 a2 0#32 a6 17 = W17
        generalize smallSigma1 (s.w a1 a2 0#32 a6 15) = S15
        generalize s.w a1 a2 a4 a6 10 = W10a
        generalize s.w a1 a2 0#32 a6 10 = W10b
        generalize smallSigma0 (s.w a1 a2 0#32 a6 2) = S2
        generalize s.w a1 a2 0#32 a6 1 = W1
        calc (W17 + (-S15 + -W10a + -S2 + -W1)) + (-W17 + (S15 + W10b + S2 + W1))
            = (W17 + -W17) + (S15 + -S15) + (S2 + -S2) + (W1 + -W1) + (W10b + -W10a) := by ac_rfl
          _ = W10b + -W10a := by simp only [BitVec.add_right_neg, BitVec.zero_add]
    _ = _ := hw10_diff

/-- **Positive Non-Additive 1-Sided Filter Discovery on `LinearA6_20` `E17(a4, a10)` (`a6 = ~~~c`)**:
Across ALL `2^256` IVs and ALL `2^256` targets, even though `E17(a4, a10)` is NOT additively
separable (`mixedDiff2 ≠ 0`), on `a6 = ~~~c` the `Maj` term collapses to constant `~~~c` and
solvability in `a4` is EXACTLY equivalent to the 1-sided bitwise dominance filter
`(u &&& ~~~T) = 0#32` (killing `1 - (3/4)^32 ≈ 99.984%` of `a10` without enumerating `a4`!). -/
theorem linearA6_e17_a6_comp_c_exact_1sided_filter (s : LinearA6_20) (a1 a2 : Word) :
    let u : Word := (~~~s.c) + (s.a10 - temp2 s.a9 s.c s.c)
    let v0 : Word := s.c - temp2 s.c (~~~s.c) (~~~s.c)
    let T : Word := -s.localRes a1 a2 0#32 (~~~s.c) 17 + (u ||| v0)
    (∃ a4 : Word, s.localRes a1 a2 a4 (~~~s.c) 17 = 0#32) ↔ (u &&& ~~~T) = 0#32 := by
  intro u v0 T
  have heq : ∀ a4 : Word,
      s.localRes a1 a2 a4 (~~~s.c) 17 = 0#32 ↔ (u ||| (a4 + v0)) = T := by
    intro a4
    have hdiff := linearA6_e17_a4_exact_or_maj s a1 a2 a4 (~~~s.c)
    rw [majority_eq_left, majority_eq_left, BitVec.sub_self, BitVec.sub_zero] at hdiff
    constructor
    · intro hz
      rw [hz, BitVec.zero_sub] at hdiff
      change -s.localRes a1 a2 0#32 (~~~s.c) 17 = (u ||| (a4 + v0)) - (u ||| v0) at hdiff
      calc (u ||| (a4 + v0)) = ((u ||| (a4 + v0)) - (u ||| v0)) + (u ||| v0) :=
            (BitVec.sub_add_cancel _ _).symm
        _ = T := by rw [← hdiff]
    · intro hor
      have h1 : s.localRes a1 a2 a4 (~~~s.c) 17 =
          ((u ||| (a4 + v0)) - (u ||| v0)) + s.localRes a1 a2 0#32 (~~~s.c) 17 := by
        calc s.localRes a1 a2 a4 (~~~s.c) 17
            = (s.localRes a1 a2 a4 (~~~s.c) 17 - s.localRes a1 a2 0#32 (~~~s.c) 17) +
                s.localRes a1 a2 0#32 (~~~s.c) 17 := (BitVec.sub_add_cancel _ _).symm
          _ = _ := by rw [hdiff]
      rw [h1, hor]
      simp only [T, BitVec.sub_eq_add_neg]
      calc (-s.localRes a1 a2 0#32 (~~~s.c) 17 + (u ||| v0) + -(u ||| v0)) +
            s.localRes a1 a2 0#32 (~~~s.c) 17
          = (s.localRes a1 a2 0#32 (~~~s.c) 17 + -s.localRes a1 a2 0#32 (~~~s.c) 17) +
              ((u ||| v0) + -(u ||| v0)) := by ac_rfl
        _ = 0#32 := by simp only [BitVec.add_right_neg, BitVec.add_zero]
  rw [← or_eq_solvable_iff u T]
  constructor
  · rintro ⟨a4, h4⟩
    exact ⟨a4 + v0, (heq a4).mp h4⟩
  · rintro ⟨v, hv⟩
    refine ⟨v - v0, (heq (v - v0)).mpr ?_⟩
    rwa [BitVec.sub_add_cancel]

/-- On `a6 = ~~~c`, `E17(a4, a10)` is STILL NOT additively separable (`mixedDiff2 ≠ 0`), proving
that our 1-sided bitwise dominance filter lives strictly outside additive separation! -/
theorem linearA6_e17_a6_comp_c_not_add_sep (coeff : Nat → Word) (initial target : State)
    (c a1 a2 : Word) :
    ¬ ∃ f g : Word → Word, ∀ a4 a10 : Word,
        (LinearA6_20.mk coeff initial target c a10).localRes a1 a2 a4 (~~~c) 17 = f a4 + g a10 := by
  intro hsep
  let a9c : Word := a9Free c
  let t10 : Word := temp2 a9c c c
  let v0 : Word := c - temp2 c (~~~c) (~~~c)
  let a4_0 : Word := -v0
  let a4_1 : Word := 1#32 - v0
  let a10_0 : Word := t10 - (~~~c)
  let a10_1 : Word := 1#32 + t10 - (~~~c)
  have hzero := mixedDiff2_eq_zero_of_add_sep hsep a4_0 a4_1 a10_0 a10_1
  have hdiff : ∀ a4 a10 : Word,
      (LinearA6_20.mk coeff initial target c a10).localRes a1 a2 a4 (~~~c) 17 -
        (LinearA6_20.mk coeff initial target c a10).localRes a1 a2 0#32 (~~~c) 17 =
        (((~~~c) + (a10 - t10)) ||| (a4 + v0)) - (((~~~c) + (a10 - t10)) ||| v0) := by
    intro a4 a10
    have h := linearA6_e17_a4_exact_or_maj (LinearA6_20.mk coeff initial target c a10) a1 a2 a4 (~~~c)
    rw [majority_eq_left, majority_eq_left, BitVec.sub_self, BitVec.sub_zero] at h
    exact h
  have hsub_cancel : ∀ A B V : Word, (B - V) - (A - V) = B - A := by
    intro A B V
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc (B + -V) + (-A + V) = (V + -V) + (B + -A) := by ac_rfl
      _ = B + -A := by simp only [BitVec.add_right_neg, BitVec.zero_add]
  have hred : ∀ a4_a a4_b a10 : Word,
      (LinearA6_20.mk coeff initial target c a10).localRes a1 a2 a4_b (~~~c) 17 -
        (LinearA6_20.mk coeff initial target c a10).localRes a1 a2 a4_a (~~~c) 17 =
        (((~~~c) + (a10 - t10)) ||| (a4_b + v0)) - (((~~~c) + (a10 - t10)) ||| (a4_a + v0)) := by
    intro a4_a a4_b a10
    rw [← hsub_cancel _ _ ((LinearA6_20.mk coeff initial target c a10).localRes a1 a2 0#32 (~~~c) 17),
        hdiff a4_b a10, hdiff a4_a a10, hsub_cancel]
  have hm : mixedDiff2 (fun a4 a10 =>
      (LinearA6_20.mk coeff initial target c a10).localRes a1 a2 a4 (~~~c) 17)
      a4_0 a4_1 a10_0 a10_1 =
      (((~~~c) + (a10_1 - t10)) ||| (a4_1 + v0)) - (((~~~c) + (a10_1 - t10)) ||| (a4_0 + v0)) -
      ((((~~~c) + (a10_0 - t10)) ||| (a4_1 + v0)) - (((~~~c) + (a10_0 - t10)) ||| (a4_0 + v0))) := by
    have hrearr : ∀ p q r s : Word, p - q - r + s = (p - r) - (q - s) := by
      intro p q r s; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    unfold mixedDiff2
    rw [hrearr, hred a4_0 a4_1 a10_1, hred a4_0 a4_1 a10_0]
  rw [hm] at hzero
  have hu0 : (~~~c) + (a10_0 - t10) = 0#32 := by
    simp only [a10_0, BitVec.sub_eq_add_neg]
    calc (~~~c) + (t10 + -(~~~c) + -t10) = ((~~~c) + -(~~~c)) + (t10 + -t10) := by ac_rfl
      _ = 0#32 := by simp only [BitVec.add_right_neg, BitVec.add_zero]
  have hu1 : (~~~c) + (a10_1 - t10) = 1#32 := by
    simp only [a10_1, BitVec.sub_eq_add_neg]
    calc (~~~c) + (1#32 + t10 + -(~~~c) + -t10) = ((~~~c) + -(~~~c)) + (t10 + -t10) + 1#32 := by ac_rfl
      _ = 1#32 := by simp only [BitVec.add_right_neg, BitVec.zero_add]
  have hv0 : a4_0 + v0 = 0#32 := BitVec.add_left_neg v0
  have hv1 : a4_1 + v0 = 1#32 := BitVec.sub_add_cancel 1#32 v0
  rw [hu0, hu1, hv0, hv1] at hzero
  exact absurd hzero (by decide)

/-! ### Section 1C: Concrete Universal Non-Additive Obstructions on ARX Primitives & R=20 / R=21 -/

/-- **Exact Bitwise-OR `P₄` Characterization**:
`(u ||| v) = t` admits an exact non-additive MITM `Φ u = Ψ v` IF AND ONLY IF `t = 0#32`! -/
theorem or_zero_set_exact_nonadditive_mitm_iff (t : Word) :
    HasExactNonAddMITM (fun u v : Word => (u ||| v) = t) ↔ t = 0#32 := by
  constructor
  · intro hmitm
    exact Classical.byContradiction fun ht => by
      apply no_exact_nonadditive_mitm_of_P4 (R := fun u v : Word => (u ||| v) = t) t 0#32 0#32 t
      · simp [BitVec.or_zero]
      · simp [BitVec.or_self]
      · simp [BitVec.zero_or]
      · rw [BitVec.zero_or]; exact fun h => ht h.symm
      exact hmitm
  · intro ht
    subst ht
    rw [nonadditive_mitm_iff_P4Free]
    intro x₀ x₁ y₀ y₁ h00 _ h11
    have hx1 : x₁ = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      have hi := congrArg (fun w : Word => w.getLsbD i) h11
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at hi ⊢
      cases hx : x₁.getLsbD i <;> simp_all
    have hy0 : y₀ = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      have hi := congrArg (fun w : Word => w.getLsbD i) h00
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at hi ⊢
      cases hy : y₀.getLsbD i <;> simp_all
    rw [hx1, hy0, BitVec.zero_or]

/-- **Bitwise-OR Bit-0 Kernel Connectedness**: On `R u v := (((u ||| v) + u + v).getLsbD 0 = false)`,
the bipartite zero-set is CONNECTED across ALL `2^32` words (diameter 2 via `y = 0`), so
NO non-constant non-additive MITM filter `Φ(u) = Ψ(v)` exists! -/
theorem or_add_bit0_connected :
    ∀ x x' : Word, BipConn (fun u v : Word => ((u ||| v) + u + v).getLsbD 0 = false) x x' := by
  intro x x'
  have h0 : ∀ u : Word, ((u ||| 0#32) + u + 0#32).getLsbD 0 = false := by
    intro u
    rw [BitVec.or_zero, BitVec.add_zero, BitVec.getLsbD_add (by decide)]
    have hc : BitVec.carry 0 u u false = false := by simp
    rw [hc, Bool.xor_false, Bool.xor_self]
  exact BipConn.step (y := 0#32) (h0 x) (h0 x') (BipConn.refl x')

theorem or_add_bit0_no_nonadditive_filter {T : Type} {Φ Ψ : Word → T}
    (hfilt : HasNonAddMITMFilter (fun u v : Word => ((u ||| v) + u + v).getLsbD 0 = false) Φ Ψ) :
    ∀ x x' : Word, Φ x = Φ x' :=
  no_nonadditive_mitm_filter_of_connected or_add_bit0_connected hfilt

/-- **Exact `choose` `P₄` Characterization**:
`choose e f g = t` (in `(e, f)`) admits an exact non-additive MITM `Φ e = Ψ f` IF AND ONLY IF
`g = ~~~t` (the unique degenerate singleton case `{(0xffffffff, t)}`)! -/
theorem choose_zero_set_exact_nonadditive_mitm_iff (g t : Word) :
    HasExactNonAddMITM (fun e f : Word => choose e f g = t) ↔ g = ~~~t := by
  constructor
  · intro hmitm
    exact Classical.byContradiction fun hne => by
      let m : Word := g ^^^ t
      have hnm : ~~~m ≠ 0#32 := by
        intro hz
        apply hne
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hzi := congrArg (fun w : Word => w.getLsbD i) hz
        simp only [m, BitVec.getLsbD_not, BitVec.getLsbD_xor, BitVec.getLsbD_zero,
          hi, decide_true, Bool.true_and] at hzi ⊢
        cases hg : g.getLsbD i <;> cases ht : t.getLsbD i <;> simp_all
      have h00 : choose m (t ^^^ ~~~m) g = t := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [choose, m, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
          hi, decide_true, Bool.true_and]
        cases hg : g.getLsbD i <;> cases ht : t.getLsbD i <;> rfl
      have h01 : choose m t g = t := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [choose, m, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
          hi, decide_true, Bool.true_and]
        cases hg : g.getLsbD i <;> cases ht : t.getLsbD i <;> rfl
      have h11 : choose 0xffffffff#32 t g = t := choose_allOnes t g
      have h10 : choose 0xffffffff#32 (t ^^^ ~~~m) g ≠ t := by
        rw [choose_allOnes]
        intro heq
        apply hnm
        apply BitVec.eq_of_getLsbD_eq; intro i _
        have hi := congrArg (fun w : Word => w.getLsbD i) heq
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi ⊢
        cases ht : t.getLsbD i <;> cases hn : (~~~m).getLsbD i <;> simp_all
      exact no_exact_nonadditive_mitm_of_P4 m 0xffffffff#32 (t ^^^ ~~~m) t h00 h01 h11 h10 hmitm
  · intro hgt
    subst hgt
    rw [nonadditive_mitm_iff_P4Free]
    have huniq : ∀ e f : Word, choose e f (~~~t) = t → e = 0xffffffff#32 ∧ f = t := by
      intro e f h
      have he : e = 0xffffffff#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have h1 : (0xffffffff#32 : Word).getLsbD i = true := by
          have hall : ∀ j : Fin 32, (0xffffffff#32 : Word).getLsbD j.val = true := by decide
          exact hall ⟨i, hi⟩
        have hch := congrArg (fun w : Word => w.getLsbD i) h
        simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
          hi, decide_true, Bool.true_and, h1] at hch ⊢
        cases he' : e.getLsbD i <;> cases hf' : f.getLsbD i <;> cases ht' : t.getLsbD i <;> simp_all
      rw [he, choose_allOnes] at h
      exact ⟨he, h⟩
    intro x₀ x₁ y₀ y₁ h00 _ h11
    have ⟨_, hy0⟩ := huniq x₀ y₀ h00
    have ⟨hx1, _⟩ := huniq x₁ y₁ h11
    rw [hx1, hy0, choose_allOnes]

/-! ### Section 1D: Exact `2^32`-Element Fooling Sets on Modular Addition & `smallSigma1 (x + y)` -/

/-- **Full `2^32`-Element Fooling Set for Modular Addition `x + y = t`**:
Every exact non-additive MITM or nondeterministic rectangle cover of `x + y = t` requires
`≥ 2^32` rectangles (`k ≥ 32` bits, ZERO compression). -/
theorem add_foolingSet_full (t : Word) :
    IsFoolingSet (fun x y : Word => x + y = t) (2 ^ 32)
      (fun i => BitVec.ofFin i) (fun i => t - BitVec.ofFin i) := by
  constructor
  · intro i
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  · intro i j hij
    left
    intro h
    have heq : BitVec.ofFin i = BitVec.ofFin j := by
      have h1 : BitVec.ofFin i + (t - BitVec.ofFin j) = BitVec.ofFin j + (t - BitVec.ofFin j) := by
        rw [h, BitVec.add_comm (BitVec.ofFin j), BitVec.sub_add_cancel]
      calc BitVec.ofFin i
          = (BitVec.ofFin i + (t - BitVec.ofFin j)) - (t - BitVec.ofFin j) :=
            (BitVec.add_sub_cancel _ _).symm
        _ = (BitVec.ofFin j + (t - BitVec.ofFin j)) - (t - BitVec.ofFin j) := by rw [h1]
        _ = BitVec.ofFin j := BitVec.add_sub_cancel _ _
    exact hij (Fin.ext (by simpa using congrArg BitVec.toNat heq))

/-- **Full `2^32`-Element Fooling Set for `smallSigma1 (x + y) = t`**:
Using exact `GF(2)` invertibility `smallSigma1Inv`, every exact non-additive MITM or
nondeterministic rectangle cover of `smallSigma1 (x + y) = t` requires `≥ 2^32` rectangles! -/
theorem smallSigma1_add_foolingSet_full (t : Word) :
    IsFoolingSet (fun x y : Word => smallSigma1 (x + y) = t) (2 ^ 32)
      (fun i => BitVec.ofFin i) (fun i => smallSigma1Inv t - BitVec.ofFin i) := by
  constructor
  · intro i
    rw [BitVec.add_comm, BitVec.sub_add_cancel, StepSatCarryElim.smallSigma1_inv]
  · intro i j hij
    left
    intro h
    have hsum : BitVec.ofFin i + (smallSigma1Inv t - BitVec.ofFin j) = smallSigma1Inv t := by
      have := congrArg smallSigma1Inv h
      rwa [inv_smallSigma1] at this
    have heq : BitVec.ofFin i = BitVec.ofFin j := by
      calc BitVec.ofFin i
          = (BitVec.ofFin i + (smallSigma1Inv t - BitVec.ofFin j)) -
              (smallSigma1Inv t - BitVec.ofFin j) := (BitVec.add_sub_cancel _ _).symm
        _ = smallSigma1Inv t - (smallSigma1Inv t - BitVec.ofFin j) := by rw [hsum]
        _ = BitVec.ofFin j := by
              simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
              calc smallSigma1Inv t + (-smallSigma1Inv t + BitVec.ofFin j)
                  = (smallSigma1Inv t + -smallSigma1Inv t) + BitVec.ofFin j := by ac_rfl
                _ = BitVec.ofFin j := by rw [BitVec.add_right_neg, BitVec.zero_add]
    exact hij (Fin.ext (by simpa using congrArg BitVec.toNat heq))

theorem smallSigma1_add_rectangle_lower_bound (t : Word) {M : Nat}
    {A B : Fin M → Word → Prop}
    (hcov : ∀ x y, smallSigma1 (x + y) = t ↔ ∃ r : Fin M, A r x ∧ B r y) :
    2 ^ 32 ≤ M :=
  foolingSet_lower_bound_rectangle_cover (smallSigma1_add_foolingSet_full t) hcov

/-! ### Section 1E: Universal Row-Injectivity (`|Im Φ| = 2^32`) of `bigSigma1 + choose` Across ALL `2^256` Backgrounds! -/

private theorem shiftLeft_succ_eq_add (x : Word) (m : Nat) :
    x <<< (m + 1) = (x <<< m) + (x <<< m) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add]
  have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, hpow, ← Nat.mul_assoc, Nat.mul_two, Nat.add_mod]

private theorem exists_lsb_true_aux (x : Word) :
    ∀ n, n ≤ 32 → (∃ k, k < n ∧ x.getLsbD k = true) →
      ∃ k, k < n ∧ x.getLsbD k = true ∧ ∀ j, j < k → x.getLsbD j = false
  | 0, _, ⟨k, hk, _⟩ => absurd hk (Nat.not_lt_zero k)
  | n + 1, hn, hex => by
    by_cases hprev : ∃ k, k < n ∧ x.getLsbD k = true
    · rcases exists_lsb_true_aux x n (by omega) hprev with ⟨k, hkn, hkt, hmin⟩
      exact ⟨k, by omega, hkt, hmin⟩
    · rcases hex with ⟨k, hkn, hkt⟩
      have hkeq : k = n := by
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hkn) with
        | inl hlt => exact False.elim (hprev ⟨k, hlt, hkt⟩)
        | inr heq => exact heq
      subst hkeq
      refine ⟨k, hkn, hkt, fun j hj => ?_⟩
      cases hb : x.getLsbD j with
      | false => rfl
      | true => exact False.elim (hprev ⟨j, hj, hb⟩)

private theorem exists_lsb_true (x : Word) (hx : x ≠ 0#32) :
    ∃ k : Nat, k < 32 ∧ x.getLsbD k = true ∧ ∀ j, j < k → x.getLsbD j = false := by
  apply exists_lsb_true_aux x 32 (Nat.le_refl 32)
  exact Classical.byContradiction fun h => by
    apply hx
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_zero]
    cases hb : x.getLsbD i with
    | false => rfl
    | true => exact False.elim (h ⟨i, hi, hb⟩)

private theorem exists_shiftLeft_eq_msb (Δ : Word) (hΔ : Δ ≠ 0#32) :
    ∃ m : Nat, (Δ <<< m) = msb := by
  rcases exists_lsb_true Δ hΔ with ⟨k, hk, hkt, hmin⟩
  refine ⟨31 - k, ?_⟩
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_shiftLeft]
  by_cases h31 : i = 31
  · subst h31
    have hge : ¬ (31 < 31 - k) := by omega
    have hsub : 31 - (31 - k) = k := by omega
    simp only [hge, decide_false, Bool.not_false, hsub, hkt]
    decide
  · rw [msb_getLsbD_lt31 i (by omega)]
    by_cases hlt : i < 31 - k
    · simp [hlt]
    · have hlt_k : i - (31 - k) < k := by omega
      simp [hlt, hmin (i - (31 - k)) hlt_k]

/-- **Universal `ℤ/2^32ℤ` Period-Subgroup Lemma for `bigSigma1` Bit 6**:
If `(bigSigma1 (u + Δ)).getLsbD 6 = (bigSigma1 u).getLsbD 6` for ALL `u : Word`, then `Δ = 0#32`! -/
theorem bigSigma1_bit6_period_zero (Δ : Word)
    (hper : ∀ u : Word, (bigSigma1 (u + Δ)).getLsbD 6 = (bigSigma1 u).getLsbD 6) :
    Δ = 0#32 := by
  exact Classical.byContradiction fun hne => by
    have hpow : ∀ m : Nat, ∀ u : Word,
        (bigSigma1 (u + (Δ <<< m))).getLsbD 6 = (bigSigma1 u).getLsbD 6 := by
      intro m
      induction m with
      | zero =>
        intro u
        simpa using hper u
      | succ m ih =>
        intro u
        rw [shiftLeft_succ_eq_add, ← BitVec.add_assoc, ih (u + (Δ <<< m)), ih u]
    rcases exists_shiftLeft_eq_msb Δ hne with ⟨m, hm⟩
    have h0 := hpow m 0#32
    rw [hm, BitVec.zero_add] at h0
    exact absurd h0 (by decide)

private theorem nat_xor_64_clean (w : Nat) (hw : w < 256) :
    w ^^^ 64 = if Nat.testBit w 6 then w - 64 else w + 64 := by
  let lo := w % 64
  have hb6 : Nat.testBit w 6 = decide ((w / 64) % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, show 2 ^ 6 = 64 by decide]
  have hxor_bit : ∀ x y : Nat, x < 64 → (x + 64 * y) ^^^ 64 = x + 64 * (y ^^^ 1) := by
    intro x y hx
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor]
    have h64 : ∀ j, Nat.testBit 64 j = decide (j = 6) := by
      intro j
      rw [show (64 : Nat) = 2 ^ 6 by decide, Nat.testBit_two_pow]
      by_cases hj : j = 6 <;> simp [hj, eq_comm]
    have hadd : ∀ z, x < 64 → Nat.testBit (x + 64 * z) i =
        if i < 6 then Nat.testBit x i else Nat.testBit z (i - 6) := by
      intro z hx'
      rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases hlt : i < 6
      · simp only [hlt, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ i ∣ 64 := by
          have : 64 = 2 ^ i * 2 ^ (6 - i) := by
            rw [← Nat.pow_add, show i + (6 - i) = 6 by omega]
          exact ⟨2 ^ (6 - i), this⟩
        rcases hpow with ⟨q, hq⟩
        have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
        have hdiv : (x + 64 * z) / 2 ^ i = x / 2 ^ i + q * z := by
          rw [hq, Nat.mul_assoc, Nat.add_mul_div_left _ _ hpos]
        have heven : q % 2 = 0 := by
          have : 2 ∣ 2 ^ (6 - i) := by
            have : 2 ^ (6 - i) = 2 * 2 ^ (6 - i - 1) := by
              rw [← Nat.pow_succ', show (6 - i - 1).succ = 6 - i by omega]
            exact ⟨2 ^ (6 - i - 1), this⟩
          have hqeq : q = 2 ^ (6 - i) := by
            have h1 : 2 ^ i * q = 2 ^ i * 2 ^ (6 - i) := by
              rw [← hq, ← Nat.pow_add, show i + (6 - i) = 6 by omega]
            exact Nat.eq_of_mul_eq_mul_left hpos h1
          rw [hqeq]; exact Nat.mod_eq_zero_of_dvd this
        rw [hdiv]
        have hmod : (x / 2 ^ i + q * z) % 2 = (x / 2 ^ i) % 2 := by
          rw [Nat.add_mod, Nat.mul_mod, heven]; simp
        rw [hmod]
      · simp only [hlt, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ i = 64 * 2 ^ (i - 6) := by
          rw [show (64 : Nat) = 2 ^ 6 by decide, ← Nat.pow_add, show 6 + (i - 6) = i by omega]
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < 64),
            Nat.div_eq_of_lt hx', Nat.zero_add]
    rw [hadd y hx, hadd (y ^^^ 1) hx, h64 i]
    by_cases hlt : i < 6
    · have hne : i ≠ 6 := by omega
      simp [hlt, hne]
    · simp only [hlt, ↓reduceIte, Nat.testBit_xor]
      by_cases h6 : i = 6
      · subst h6; simp
      · have h1 : Nat.testBit 1 (i - 6) = false := by
          rw [show (1 : Nat) = 2 ^ 0 by decide, Nat.testBit_two_pow]
          simp [show 0 ≠ i - 6 by omega]
        simp [h6, h1]
  have hw_eq : w = lo + 64 * (w / 64) := by omega
  have hdiv_xor : (w / 64) ^^^ 1 = if (w / 64) % 2 = 1 then w / 64 - 1 else w / 64 + 1 := by
    have hlt4 : w / 64 < 4 := by omega
    have hfin : ∀ q : Fin 4, (q.val ^^^ 1) = if q.val % 2 = 1 then q.val - 1 else q.val + 1 := by
      decide
    exact hfin ⟨w / 64, hlt4⟩
  rw [hb6]
  calc w ^^^ 64 = (lo + 64 * (w / 64)) ^^^ 64 := by rw [← hw_eq]
    _ = lo + 64 * ((w / 64) ^^^ 1) := hxor_bit lo (w / 64) (Nat.mod_lt w (by decide))
    _ = lo + 64 * (if (w / 64) % 2 = 1 then w / 64 - 1 else w / 64 + 1) := by rw [hdiv_xor]
    _ = if decide ((w / 64) % 2 = 1) = true then w - 64 else w + 64 := by
          by_cases hodd : (w / 64) % 2 = 1 <;> simp [hodd] <;> omega

private theorem bigSigma1_xor_msb_sub_bit7 (y : Word) :
    ((bigSigma1 (y ^^^ msb) - bigSigma1 y).getLsbD 7) = (bigSigma1 y).getLsbD 6 := by
  rw [bigSigma1_xor]
  generalize bigSigma1 y = z
  have hm : bigSigma1 msb = 0x02100040#32 := by decide
  rw [hm]
  have hmod : ((z ^^^ 0x02100040#32) - z).toNat % 256 =
      if z.getLsbD 6 then 192 else 64 := by
    let z8 : Nat := z.toNat % 256
    have hz8_lt : z8 < 256 := Nat.mod_lt _ (by decide)
    have ha8 : (z ^^^ 0x02100040#32).toNat % 256 = z8 ^^^ 64 := by
      rw [BitVec.toNat_xor, Nat.xor_mod_two_pow (n := 8)]
      rfl
    have hsub8 : ((z ^^^ 0x02100040#32) - z).toNat % 256 =
        ((z8 ^^^ 64) + 256 - z8) % 256 := by
      rw [BitVec.toNat_sub]
      have hzl : z.toNat < 2 ^ 32 := z.isLt
      have h1 : (2 ^ 32 - z.toNat + (z ^^^ 0x02100040#32).toNat) % 256 =
          ((z ^^^ 0x02100040#32).toNat % 256 + 256 - z.toNat % 256) % 256 := by omega
      rw [Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 2 ^ 32), h1, ha8]
    rw [hsub8, nat_xor_64_clean z8 hz8_lt]
    have hbit6 : z.getLsbD 6 = Nat.testBit z8 6 := by
      rw [BitVec.getLsbD, show z8 = z.toNat % 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]
      simp
    rw [hbit6]
    cases hb : Nat.testBit z8 6 with
    | true =>
      have hge : 64 ≤ z8 := by
        rw [Nat.testBit_eq_decide_div_mod_eq, show 2 ^ 6 = 64 by decide] at hb
        have hodd : (z8 / 64) % 2 = 1 := of_decide_eq_true hb
        omega
      simp only [↓reduceIte]; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
  have hbit7 : ((z ^^^ 0x02100040#32) - z).getLsbD 7 =
      Nat.testBit (((z ^^^ 0x02100040#32) - z).toNat % 256) 7 := by
    rw [BitVec.getLsbD, show (256 : Nat) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow]
    simp
  rw [hbit7, hmod]
  cases z.getLsbD 6 <;> decide

/-- **Universal Core ARX Row-Injectivity Lemma (`bigSigma1 + choose`)**:
For ANY `(f₁, g₁, f₂, g₂, C)` and ANY offset `Δ : Word`, if
`∀ u, (bigSigma1 u + choose u f₁ g₁) - (bigSigma1 (u + Δ) + choose (u + Δ) f₂ g₂) = C`,
then `Δ = 0#32`! -/
theorem bigSigma1_choose_diff_const_imp_zero (Δ f₁ g₁ f₂ g₂ C : Word)
    (hconst : ∀ u : Word,
      (bigSigma1 u + choose u f₁ g₁) - (bigSigma1 (u + Δ) + choose (u + Δ) f₂ g₂) = C) :
    Δ = 0#32 := by
  apply bigSigma1_bit6_period_zero Δ
  intro u
  have h1 := hconst u
  have h2 := hconst (u ^^^ msb)
  have heq : (bigSigma1 (u ^^^ msb) - bigSigma1 u) +
      (choose (u ^^^ msb) f₁ g₁ - choose u f₁ g₁) =
      (bigSigma1 ((u + Δ) ^^^ msb) - bigSigma1 (u + Δ)) +
      (choose ((u + Δ) ^^^ msb) f₂ g₂ - choose (u + Δ) f₂ g₂) := by
    have hsub : ((bigSigma1 (u ^^^ msb) + choose (u ^^^ msb) f₁ g₁) -
        (bigSigma1 ((u ^^^ msb) + Δ) + choose ((u ^^^ msb) + Δ) f₂ g₂)) -
      ((bigSigma1 u + choose u f₁ g₁) -
        (bigSigma1 (u + Δ) + choose (u + Δ) f₂ g₂)) = 0#32 := by
      rw [h2, h1, BitVec.sub_self]
    rw [xor_msb_add] at hsub
    have hrearr : ∀ a1 b1 a2 b2 c1 d1 c2 d2 : Word,
        ((a1 + b1) - (c1 + d1)) - ((a2 + b2) - (c2 + d2)) = 0#32 →
        (a1 - a2) + (b1 - b2) = (c1 - c2) + (d1 - d2) := by
      intro a1 b1 a2 b2 c1 d1 c2 d2 h
      rw [← sub_eq_zero_iff]
      rw [← h]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      ac_rfl
    exact hrearr _ _ _ _ _ _ _ _ hsub
  have hc1 : ∀ i, i < 8 → (choose (u ^^^ msb) f₁ g₁ - choose u f₁ g₁).getLsbD i = (0#32 : Word).getLsbD i := by
    intro i hi
    rw [BitVec.getLsbD_zero]
    exact sub_lowEq_zero (by decide) (fun j hj => choose_xor_msb_lowEq u f₁ g₁ j (by omega)) i hi
  have hc2 : ∀ i, i < 8 → (choose ((u + Δ) ^^^ msb) f₂ g₂ - choose (u + Δ) f₂ g₂).getLsbD i = (0#32 : Word).getLsbD i := by
    intro i hi
    rw [BitVec.getLsbD_zero]
    exact sub_lowEq_zero (by decide) (fun j hj => choose_xor_msb_lowEq (u + Δ) f₂ g₂ j (by omega)) i hi
  have h7L : ((bigSigma1 (u ^^^ msb) - bigSigma1 u) +
      (choose (u ^^^ msb) f₁ g₁ - choose u f₁ g₁)).getLsbD 7 =
      (bigSigma1 (u ^^^ msb) - bigSigma1 u).getLsbD 7 := by
    have := lowEq_add (n := 8) (by decide)
      (a := bigSigma1 (u ^^^ msb) - bigSigma1 u) (b := bigSigma1 (u ^^^ msb) - bigSigma1 u)
      (fun _ _ => rfl) hc1 7 (by decide)
    simpa [BitVec.add_zero] using this
  have h7R : ((bigSigma1 ((u + Δ) ^^^ msb) - bigSigma1 (u + Δ)) +
      (choose ((u + Δ) ^^^ msb) f₂ g₂ - choose (u + Δ) f₂ g₂)).getLsbD 7 =
      (bigSigma1 ((u + Δ) ^^^ msb) - bigSigma1 (u + Δ)).getLsbD 7 := by
    have := lowEq_add (n := 8) (by decide)
      (a := bigSigma1 ((u + Δ) ^^^ msb) - bigSigma1 (u + Δ))
      (b := bigSigma1 ((u + Δ) ^^^ msb) - bigSigma1 (u + Δ))
      (fun _ _ => rfl) hc2 7 (by decide)
    simpa [BitVec.add_zero] using this
  have hbit7 := congrArg (fun w : Word => w.getLsbD 7) heq
  rw [h7L, h7R, bigSigma1_xor_msb_sub_bit7, bigSigma1_xor_msb_sub_bit7] at hbit7
  exact hbit7.symm

private theorem cancel_w_diff (T A B C D K : Word)
    (h : T - (A + (B + K)) = T - (C + (D + K))) : B - D = C - A := by
  have h0 : (T - (A + (B + K))) - (T - (C + (D + K))) = 0#32 := by rw [h, BitVec.sub_self]
  rw [← sub_eq_zero_iff]
  have h1 : -(B - D - (C - A)) = 0#32 := by
    rw [← h0]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc (-B + D) + (C + -A)
        = (T + -T) + (K + -K) + ((-B + D) + (C + -A)) := by
            simp only [BitVec.add_right_neg, BitVec.zero_add]
      _ = (T + (-A + (-B + -K))) + (-T + (C + (D + K))) := by ac_rfl
  have h2 := congrArg Neg.neg h1
  simpa [BitVec.neg_neg] using h2

private theorem cancel_res_mid (A B C D X Y : Word)
    (h : A - (B + X + C + D) = A - (B + Y + C + D)) : X = Y := by
  have h0 : (A - (B + X + C + D)) - (A - (B + Y + C + D)) = 0#32 := by rw [h, BitVec.sub_self]
  rw [← sub_eq_zero_iff]
  have h1 : -(X - Y) = 0#32 := by
    rw [← h0]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc -X + Y
        = (A + -A) + (B + -B) + (C + -C) + (D + -D) + (-X + Y) := by
            simp only [BitVec.add_right_neg, BitVec.zero_add]
      _ = (A + (-B + -X + -C + -D)) + (-A + (B + Y + C + D)) := by ac_rfl
  have h2 := congrArg Neg.neg h1
  simpa [BitVec.neg_neg] using h2

/-- **Universal Non-Additive Compression Obstruction on Core `impliedWord` (`W[j](x0, x4)`)**:
Across ALL `2^256` histories and round constants `k`, `W[j](x0, x4)` is 100% row-injective in `x4`:
NO non-additive factorization `W[j](x0, x4) = h (Φ x4) (Ψ x0)` can compress `x4` by even 1 bit! -/
theorem impliedWord_x4_row_inj (k x1 x2 x3 x5 x6 x7 nxt : Word) :
    ∀ x4₁ x4₂ : Word,
      (∀ x0 : Word,
        impliedWord k ⟨x0, x1, x2, x3, x4₁, x5, x6, x7⟩ nxt =
        impliedWord k ⟨x0, x1, x2, x3, x4₂, x5, x6, x7⟩ nxt) →
      x4₁ = x4₂ := by
  intro x4₁ x4₂ hrow
  let t : Word := temp2 x1 x2 x3
  let f₁ : Word := x5 + (x1 - temp2 x2 x3 x4₁)
  let g₁ : Word := x6 + (x2 - temp2 x3 x4₁ x5)
  let h₁ : Word := x7 + (x3 - temp2 x4₁ x5 x6)
  let f₂ : Word := x5 + (x1 - temp2 x2 x3 x4₂)
  let g₂ : Word := x6 + (x2 - temp2 x3 x4₂ x5)
  let h₂ : Word := x7 + (x3 - temp2 x4₂ x5 x6)
  have hconst : ∀ u : Word,
      (bigSigma1 u + choose u f₁ g₁) - (bigSigma1 (u + (x4₂ - x4₁)) + choose (u + (x4₂ - x4₁)) f₂ g₂) =
        h₂ - h₁ := by
    intro u
    let x0 := u + t - x4₁
    have hu1 : x4₁ + (x0 - t) = u := by
      simp only [x0, BitVec.sub_eq_add_neg]
      calc x4₁ + (u + t + -x4₁ + -t) = (x4₁ + -x4₁) + (t + -t) + u := by ac_rfl
        _ = u := by simp only [BitVec.add_right_neg, BitVec.zero_add]
    have hu2 : x4₂ + (x0 - t) = u + (x4₂ - x4₁) := by
      simp only [x0, BitVec.sub_eq_add_neg]
      calc x4₂ + (u + t + -x4₁ + -t) = (t + -t) + (u + (x4₂ + -x4₁)) := by ac_rfl
        _ = u + (x4₂ + -x4₁) := by simp only [BitVec.add_right_neg, BitVec.zero_add]
    have hr := hrow x0
    change nxt - temp2 x0 x1 x2 - (h₁ + (bigSigma1 (x4₁ + (x0 - t)) + choose (x4₁ + (x0 - t)) f₁ g₁ + k)) =
      nxt - temp2 x0 x1 x2 - (h₂ + (bigSigma1 (x4₂ + (x0 - t)) + choose (x4₂ + (x0 - t)) f₂ g₂ + k)) at hr
    rw [hu1, hu2] at hr
    exact cancel_w_diff _ _ _ _ _ _ hr
  have hΔ := bigSigma1_choose_diff_const_imp_zero (x4₂ - x4₁) f₁ g₁ f₂ g₂ (h₂ - h₁) hconst
  exact (sub_eq_zero_iff x4₂ x4₁ |>.mp hΔ).symm

theorem impliedWord_x4_no_nonadditive_compression (k x1 x2 x3 x5 x6 x7 nxt : Word)
    {T₁ T₂ : Type} {h : T₁ → T₂ → Word} {Φ : Word → T₁} {Ψ : Word → T₂}
    (hfac : ∀ x4 x0 : Word,
      impliedWord k ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ nxt = h (Φ x4) (Ψ x0)) :
    Function.Injective Φ :=
  functional_factor_inj_of_distinct_rows hfac (impliedWord_x4_row_inj k x1 x2 x3 x5 x6 x7 nxt)

/-- **Universal Non-Additive Compression Obstruction on Round-20 `LinearA6_20` `E17(a6, a10)`**:
Across ALL `2^256` IVs, ALL `2^256` targets, ALL `coeff`, and ALL `(c, a1, a2, a4)`,
`E17(a6, a10)` is 100% row-injective in `a6`! Hence NO arbitrary non-additive factorization
`E17(a6, a10) = h (Φ a6) (Ψ a10)` can compress `a6` by even 1 bit (`|Im Φ| = 2^32`). -/
theorem linearA6_e17_a6_row_inj (coeff : Nat → Word) (initial target : State)
    (c a1 a2 a4 : Word) :
    ∀ a6₁ a6₂ : Word,
      (∀ a10 : Word,
        (LinearA6_20.mk coeff initial target c a10).localRes a1 a2 a4 a6₁ 17 =
        (LinearA6_20.mk coeff initial target c a10).localRes a1 a2 a4 a6₂ 17) →
      a6₁ = a6₂ := by
  intro a6₁ a6₂ hrow
  let a9c := a9Free c
  let t10 := temp2 a9c c c
  let g₁ := a4 + (c - temp2 c a6₁ (~~~c))
  let g₂ := a4 + (c - temp2 c a6₂ (~~~c))
  let h₁ := c + (c - temp2 a6₁ (~~~c) a4)
  let h₂ := c + (c - temp2 a6₂ (~~~c) a4)
  have hconst : ∀ u : Word,
      (bigSigma1 u + choose u 0xffffffff#32 g₁) -
        (bigSigma1 (u + (a6₂ - a6₁)) + choose (u + (a6₂ - a6₁)) 0xffffffff#32 g₂) =
        h₂ - h₁ := by
    intro u
    let a10 := u + t10 - a6₁
    let s := LinearA6_20.mk coeff initial target c a10
    have he9_1 : (~~~c) + (a9c - temp2 c c a6₁) = 0xffffffff#32 := a9Free_e9_cancel c a6₁
    have he9_2 : (~~~c) + (a9c - temp2 c c a6₂) = 0xffffffff#32 := a9Free_e9_cancel c a6₂
    have hu1 : a6₁ + (a10 - t10) = u := by
      simp only [a10, BitVec.sub_eq_add_neg]
      calc a6₁ + (u + t10 + -a6₁ + -t10) = (a6₁ + -a6₁) + (t10 + -t10) + u := by ac_rfl
        _ = u := by simp only [BitVec.add_right_neg, BitVec.zero_add]
    have hu2 : a6₂ + (a10 - t10) = u + (a6₂ - a6₁) := by
      simp only [a10, BitVec.sub_eq_add_neg]
      calc a6₂ + (u + t10 + -a6₁ + -t10) = (t10 + -t10) + (u + (a6₂ + -a6₁)) := by ac_rfl
        _ = u + (a6₂ + -a6₁) := by simp only [BitVec.add_right_neg, BitVec.zero_add]
    have hr := hrow a10
    have h17 : s.w a1 a2 a4 a6₁ 17 = s.w a1 a2 a4 a6₂ 17 := rfl
    have h15 : s.w a1 a2 a4 a6₁ 15 = s.w a1 a2 a4 a6₂ 15 := rfl
    have h2' : s.w a1 a2 a4 a6₁ 2 = s.w a1 a2 a4 a6₂ 2 := rfl
    have h1' : s.w a1 a2 a4 a6₁ 1 = s.w a1 a2 a4 a6₂ 1 := rfl
    have hw10 : s.w a1 a2 a4 a6₁ 10 = s.w a1 a2 a4 a6₂ 10 := by
      change s.w a1 a2 a4 a6₁ 17 - (smallSigma1 (s.w a1 a2 a4 a6₁ 15) + s.w a1 a2 a4 a6₁ 10 +
          smallSigma0 (s.w a1 a2 a4 a6₁ 2) + s.w a1 a2 a4 a6₁ 1) =
        s.w a1 a2 a4 a6₂ 17 - (smallSigma1 (s.w a1 a2 a4 a6₂ 15) + s.w a1 a2 a4 a6₂ 10 +
          smallSigma0 (s.w a1 a2 a4 a6₂ 2) + s.w a1 a2 a4 a6₂ 1) at hr
      rw [h17, h15, h2', h1'] at hr
      exact cancel_res_mid _ _ _ _ _ _ hr
    change s.a11 - temp2 a10 a9c c -
        (h₁ + (bigSigma1 (a6₁ + (a10 - t10)) +
          choose (a6₁ + (a10 - t10)) ((~~~c) + (a9c - temp2 c c a6₁)) g₁ + coeff 10)) =
      s.a11 - temp2 a10 a9c c -
        (h₂ + (bigSigma1 (a6₂ + (a10 - t10)) +
          choose (a6₂ + (a10 - t10)) ((~~~c) + (a9c - temp2 c c a6₂)) g₂ + coeff 10)) at hw10
    rw [he9_1, he9_2, hu1, hu2] at hw10
    exact cancel_w_diff _ _ _ _ _ _ hw10
  have hΔ := bigSigma1_choose_diff_const_imp_zero (a6₂ - a6₁) 0xffffffff#32 g₁ 0xffffffff#32 g₂ (h₂ - h₁) hconst
  exact (sub_eq_zero_iff a6₂ a6₁ |>.mp hΔ).symm

theorem linearA6_e17_no_nonadditive_compression (coeff : Nat → Word) (initial target : State)
    (c a1 a2 a4 : Word) {T₁ T₂ : Type} {h : T₁ → T₂ → Word} {Φ : Word → T₁} {Ψ : Word → T₂}
    (hfac : ∀ a6 a10 : Word,
      (LinearA6_20.mk coeff initial target c a10).localRes a1 a2 a4 a6 17 = h (Φ a6) (Ψ a10)) :
    Function.Injective Φ :=
  functional_factor_inj_of_distinct_rows hfac (linearA6_e17_a6_row_inj coeff initial target c a1 a2 a4)

/-- **Universal Non-Additive Compression Obstruction on Round-21 `DualQ0LinearA6_21` `E17(a6, a10)`**:
Across ALL `2^256` IVs, ALL `2^256` targets, ALL `coeff`, and ALL `(c, a1, a2, a4, a13)`,
`E17(a6, a10)` is 100% row-injective in `a6` (`|Im Φ| = 2^32`, ZERO non-additive compression). -/
theorem dualQ0_e17_a6_row_inj (coeff : Nat → Word) (initial target : State)
    (c a1 a2 a4 a13 : Word) :
    ∀ a6₁ a6₂ : Word,
      (∀ a10 : Word,
        (DualQ0LinearA6_21.mk coeff initial target c a1 a10 a13).localRes a2 a4 a6₁ 17 =
        (DualQ0LinearA6_21.mk coeff initial target c a1 a10 a13).localRes a2 a4 a6₂ 17) →
      a6₁ = a6₂ := by
  intro a6₁ a6₂ hrow
  let a9c : Word := 0xffffffff#32 + (bigSigma0 c + c) - (~~~c)
  let t10 := temp2 a9c c c
  let g₁ := a4 + (c - temp2 c a6₁ (~~~c))
  let g₂ := a4 + (c - temp2 c a6₂ (~~~c))
  let h₁ := c + (c - temp2 a6₁ (~~~c) a4)
  let h₂ := c + (c - temp2 a6₂ (~~~c) a4)
  have hconst : ∀ u : Word,
      (bigSigma1 u + choose u 0xffffffff#32 g₁) -
        (bigSigma1 (u + (a6₂ - a6₁)) + choose (u + (a6₂ - a6₁)) 0xffffffff#32 g₂) =
        h₂ - h₁ := by
    intro u
    let a10 := u + t10 - a6₁
    let p : DualQ0LinearA6_21 := ⟨coeff, initial, target, c, a1, a10, a13⟩
    have he9_1 : (~~~c) + (a9c - temp2 c c a6₁) = 0xffffffff#32 := p.e9_eq_allOnes a2 a4 a6₁
    have he9_2 : (~~~c) + (a9c - temp2 c c a6₂) = 0xffffffff#32 := p.e9_eq_allOnes a2 a4 a6₂
    have hu1 : a6₁ + (a10 - t10) = u := by
      simp only [a10, BitVec.sub_eq_add_neg]
      calc a6₁ + (u + t10 + -a6₁ + -t10) = (a6₁ + -a6₁) + (t10 + -t10) + u := by ac_rfl
        _ = u := by simp only [BitVec.add_right_neg, BitVec.zero_add]
    have hu2 : a6₂ + (a10 - t10) = u + (a6₂ - a6₁) := by
      simp only [a10, BitVec.sub_eq_add_neg]
      calc a6₂ + (u + t10 + -a6₁ + -t10) = (t10 + -t10) + (u + (a6₂ + -a6₁)) := by ac_rfl
        _ = u + (a6₂ + -a6₁) := by simp only [BitVec.add_right_neg, BitVec.zero_add]
    have hr := hrow a10
    have h17 : p.w a2 a4 a6₁ 17 = p.w a2 a4 a6₂ 17 := rfl
    have h15 : p.w a2 a4 a6₁ 15 = p.w a2 a4 a6₂ 15 := rfl
    have h2' : p.w a2 a4 a6₁ 2 = p.w a2 a4 a6₂ 2 := rfl
    have h1' : p.w a2 a4 a6₁ 1 = p.w a2 a4 a6₂ 1 := rfl
    have hw10 : p.w a2 a4 a6₁ 10 = p.w a2 a4 a6₂ 10 := by
      change p.w a2 a4 a6₁ 17 - (smallSigma1 (p.w a2 a4 a6₁ 15) + p.w a2 a4 a6₁ 10 +
          smallSigma0 (p.w a2 a4 a6₁ 2) + p.w a2 a4 a6₁ 1) =
        p.w a2 a4 a6₂ 17 - (smallSigma1 (p.w a2 a4 a6₂ 15) + p.w a2 a4 a6₂ 10 +
          smallSigma0 (p.w a2 a4 a6₂ 2) + p.w a2 a4 a6₂ 1) at hr
      rw [h17, h15, h2', h1'] at hr
      exact cancel_res_mid _ _ _ _ _ _ hr
    change p.a11 - temp2 a10 a9c c -
        (h₁ + (bigSigma1 (a6₁ + (a10 - t10)) +
          choose (a6₁ + (a10 - t10)) ((~~~c) + (a9c - temp2 c c a6₁)) g₁ + coeff 10)) =
      p.a11 - temp2 a10 a9c c -
        (h₂ + (bigSigma1 (a6₂ + (a10 - t10)) +
          choose (a6₂ + (a10 - t10)) ((~~~c) + (a9c - temp2 c c a6₂)) g₂ + coeff 10)) at hw10
    rw [he9_1, he9_2, hu1, hu2] at hw10
    exact cancel_w_diff _ _ _ _ _ _ hw10
  have hΔ := bigSigma1_choose_diff_const_imp_zero (a6₂ - a6₁) 0xffffffff#32 g₁ 0xffffffff#32 g₂ (h₂ - h₁) hconst
  exact (sub_eq_zero_iff a6₂ a6₁ |>.mp hΔ).symm

theorem dualQ0_e17_no_nonadditive_compression (coeff : Nat → Word) (initial target : State)
    (c a1 a2 a4 a13 : Word) {T₁ T₂ : Type} {h : T₁ → T₂ → Word} {Φ : Word → T₁} {Ψ : Word → T₂}
    (hfac : ∀ a6 a10 : Word,
      (DualQ0LinearA6_21.mk coeff initial target c a1 a10 a13).localRes a2 a4 a6 17 = h (Φ a6) (Ψ a10)) :
    Function.Injective Φ :=
  functional_factor_inj_of_distinct_rows hfac (dualQ0_e17_a6_row_inj coeff initial target c a1 a2 a4 a13)

/-- **Universal Non-Additive Compression Obstruction on Round-21 `ShiftedA7_21` `E18(a7, a11)`**:
Across ALL `2^256` IVs, ALL `2^256` targets, ALL `coeff`, and ALL `(c, a1, a2, a3, a5)`,
`E18(a7, a11)` is 100% row-injective in `a7`! Hence NO arbitrary non-additive factorization
`E18(a7, a11) = h (Φ a7) (Ψ a11)` can compress `a7` by even 1 bit (`|Im Φ| = 2^32`). -/
theorem shiftedA7_e18_a7_row_inj (coeff : Nat → Word) (initial target : State)
    (c a1 a2 a3 a5 : Word) :
    ∀ a7₁ a7₂ : Word,
      (∀ a11 : Word,
        (ShiftedA7_21.mk coeff initial target c a1 a2 a11).localRes a3 a5 a7₁ 18 =
        (ShiftedA7_21.mk coeff initial target c a1 a2 a11).localRes a3 a5 a7₂ 18) →
      a7₁ = a7₂ := by
  intro a7₁ a7₂ hrow
  let a10c : Word := 0xffffffff#32 + (bigSigma0 c + c) - (~~~c)
  let t11 : Word := temp2 a10c c c
  let g₁ := a5 + (c - temp2 c a7₁ (~~~c))
  let g₂ := a5 + (c - temp2 c a7₂ (~~~c))
  let h₁ := c + (c - temp2 a7₁ (~~~c) a5)
  let h₂ := c + (c - temp2 a7₂ (~~~c) a5)
  have hconst : ∀ u : Word,
      (bigSigma1 u + choose u 0xffffffff#32 g₁) -
        (bigSigma1 (u + (a7₂ - a7₁)) + choose (u + (a7₂ - a7₁)) 0xffffffff#32 g₂) =
        h₂ - h₁ := by
    intro u
    let a11 := u + t11 - a7₁
    let p : ShiftedA7_21 := ⟨coeff, initial, target, c, a1, a2, a11⟩
    have he10_1 : (~~~c) + (a10c - temp2 c c a7₁) = 0xffffffff#32 := p.e10_eq_allOnes a3 a5 a7₁
    have he10_2 : (~~~c) + (a10c - temp2 c c a7₂) = 0xffffffff#32 := p.e10_eq_allOnes a3 a5 a7₂
    have hu1 : a7₁ + (a11 - t11) = u := by
      simp only [a11, BitVec.sub_eq_add_neg]
      calc a7₁ + (u + t11 + -a7₁ + -t11) = (a7₁ + -a7₁) + (t11 + -t11) + u := by ac_rfl
        _ = u := by simp only [BitVec.add_right_neg, BitVec.zero_add]
    have hu2 : a7₂ + (a11 - t11) = u + (a7₂ - a7₁) := by
      simp only [a11, BitVec.sub_eq_add_neg]
      calc a7₂ + (u + t11 + -a7₁ + -t11) = (t11 + -t11) + (u + (a7₂ + -a7₁)) := by ac_rfl
        _ = u + (a7₂ + -a7₁) := by simp only [BitVec.add_right_neg, BitVec.zero_add]
    have hr := hrow a11
    have h18 : p.w a3 a5 a7₁ 18 = p.w a3 a5 a7₂ 18 := rfl
    have h16 : p.w a3 a5 a7₁ 16 = p.w a3 a5 a7₂ 16 := rfl
    have h3' : p.w a3 a5 a7₁ 3 = p.w a3 a5 a7₂ 3 := rfl
    have h2' : p.w a3 a5 a7₁ 2 = p.w a3 a5 a7₂ 2 := rfl
    have hw11 : p.w a3 a5 a7₁ 11 = p.w a3 a5 a7₂ 11 := by
      change p.w a3 a5 a7₁ 18 - (smallSigma1 (p.w a3 a5 a7₁ 16) + p.w a3 a5 a7₁ 11 +
          smallSigma0 (p.w a3 a5 a7₁ 3) + p.w a3 a5 a7₁ 2) =
        p.w a3 a5 a7₂ 18 - (smallSigma1 (p.w a3 a5 a7₂ 16) + p.w a3 a5 a7₂ 11 +
          smallSigma0 (p.w a3 a5 a7₂ 3) + p.w a3 a5 a7₂ 2) at hr
      rw [h18, h16, h3', h2'] at hr
      exact cancel_res_mid _ _ _ _ _ _ hr
    change p.a12 - temp2 a11 a10c c -
        (h₁ + (bigSigma1 (a7₁ + (a11 - t11)) +
          choose (a7₁ + (a11 - t11)) ((~~~c) + (a10c - temp2 c c a7₁)) g₁ + coeff 11)) =
      p.a12 - temp2 a11 a10c c -
        (h₂ + (bigSigma1 (a7₂ + (a11 - t11)) +
          choose (a7₂ + (a11 - t11)) ((~~~c) + (a10c - temp2 c c a7₂)) g₂ + coeff 11)) at hw11
    rw [he10_1, he10_2, hu1, hu2] at hw11
    exact cancel_w_diff _ _ _ _ _ _ hw11
  have hΔ := bigSigma1_choose_diff_const_imp_zero (a7₂ - a7₁) 0xffffffff#32 g₁ 0xffffffff#32 g₂ (h₂ - h₁) hconst
  exact (sub_eq_zero_iff a7₂ a7₁ |>.mp hΔ).symm

theorem shiftedA7_e18_no_nonadditive_compression (coeff : Nat → Word) (initial target : State)
    (c a1 a2 a3 a5 : Word) {T₁ T₂ : Type} {h : T₁ → T₂ → Word} {Φ : Word → T₁} {Ψ : Word → T₂}
    (hfac : ∀ a7 a11 : Word,
      (ShiftedA7_21.mk coeff initial target c a1 a2 a11).localRes a3 a5 a7 18 = h (Φ a7) (Ψ a11)) :
    Function.Injective Φ :=
  functional_factor_inj_of_distinct_rows hfac (shiftedA7_e18_a7_row_inj coeff initial target c a1 a2 a3 a5)

/-!
## Section 2: Avizienis Signed-Digit (`{-1, 0, +1}`) Carry-Free Arithmetic, Canonical `NAF`,
## and Redundant Carry-Save (`CSA`) Duality of SHA-256
-/

/-- 32-digit signed-digit representation (`d i ∈ {-1, 0, +1}`). -/
abbrev SD32 := Fin 32 → Int

/-- Valid signed-digit predicate: every digit lies in `{-1, 0, +1}`. -/
def IsSD (d : SD32) : Prop :=
  ∀ i : Fin 32, d i = -1 ∨ d i = 0 ∨ d i = 1

/-- Partial integer evaluation of the low `n` signed digits `∑_{i < n} d_i · 2^i`. -/
def sdIntAux (d : SD32) : Nat → Int
  | 0 => 0
  | n + 1 => sdIntAux d n + if h : n < 32 then d ⟨n, h⟩ * (2 : Int) ^ n else 0

/-- Exact integer value of a 32-digit signed-digit vector. -/
def sdInt (d : SD32) : Int := sdIntAux d 32

/-- Evaluation of a 32-digit signed-digit vector into `BitVec 32` (`mod 2^32`). -/
def sdEval (d : SD32) : Word := BitVec.ofInt 32 (sdInt d)

/-- Base-2 Avizienis / Chow–Robertson lookahead predicate: `1 ≤ a_{i-1} + b_{i-1}`. -/
def avizienisPrevPos (a b : SD32) (i : Nat) : Bool :=
  if h : 0 < i ∧ i - 1 < 32 then decide (1 ≤ a ⟨i - 1, h.2⟩ + b ⟨i - 1, h.2⟩) else false

/-- Base-2 Avizienis carry-free transfer digit `t_i ∈ {-1, 0, +1}` (depends ONLY on bits `i, i-1`). -/
def avizienisTransfer (a b : SD32) (i : Nat) : Int :=
  if h : i < 32 then
    let s := a ⟨i, h⟩ + b ⟨i, h⟩
    if s = 2 then 1
    else if s = -2 then -1
    else if s = 1 then if avizienisPrevPos a b i then 1 else 0
    else if s = -1 then if avizienisPrevPos a b i then 0 else -1
    else 0
  else 0

/-- Base-2 Avizienis interim sum digit `w_i = a_i + b_i - 2 · t_i ∈ {-1, 0, +1}`. -/
def avizienisInterim (a b : SD32) (i : Nat) : Int :=
  if h : i < 32 then a ⟨i, h⟩ + b ⟨i, h⟩ - 2 * avizienisTransfer a b i else 0

/-- **Exact `O(1)` Depth-2 Carry-Free Avizienis Signed-Digit Addition**:
`c_i = w_i + t_{i-1}` has ZERO carry propagation beyond 2 adjacent bit positions! -/
def avizienisAdd (a b : SD32) : SD32 :=
  fun i => avizienisInterim a b i.val + if i.val = 0 then 0 else avizienisTransfer a b (i.val - 1)

private theorem avizienisTransfer_range (a b : SD32) (ha : IsSD a) (hb : IsSD b) (i : Nat) :
    (avizienisTransfer a b i = -1 ∨ avizienisTransfer a b i = 0 ∨ avizienisTransfer a b i = 1) ∧
    (∀ h : i < 32, 1 ≤ a ⟨i, h⟩ + b ⟨i, h⟩ → 0 ≤ avizienisTransfer a b i) ∧
    (∀ h : i < 32, a ⟨i, h⟩ + b ⟨i, h⟩ ≤ 0 → avizienisTransfer a b i ≤ 0) := by
  unfold avizienisTransfer
  by_cases hi : i < 32
  · simp only [hi, ↓reduceDIte]
    have hai := ha ⟨i, hi⟩
    have hbi := hb ⟨i, hi⟩
    rcases hai with ha1 | ha1 | ha1 <;> rcases hbi with hb1 | hb1 | hb1 <;>
      cases hp : avizienisPrevPos a b i <;> simp [ha1, hb1]
  · simp [hi]

/-- **Avizienis Signed-Digit Closure**: Adding two valid `SD32` vectors produces a valid `SD32` vector
(`c_i ∈ {-1, 0, +1}`) with ZERO carry propagation! -/
theorem avizienisAdd_isSD (a b : SD32) (ha : IsSD a) (hb : IsSD b) :
    IsSD (avizienisAdd a b) := by
  intro i
  unfold avizienisAdd avizienisInterim
  have hi : i.val < 32 := i.isLt
  simp only [hi, ↓reduceDIte]
  have hai := ha i
  have hbi := hb i
  have hidx : (⟨i.val, hi⟩ : Fin 32) = i := rfl
  rw [hidx]
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceIte, Int.add_zero]
    have hpp : avizienisPrevPos a b 0 = false := by simp [avizienisPrevPos]
    have h0eq : (⟨0, by decide⟩ : Fin 32) = i := Fin.ext h0.symm
    unfold avizienisTransfer
    simp only [Nat.zero_lt_succ, ↓reduceDIte, hpp, h0eq]
    rcases hai with ha1 | ha1 | ha1 <;> rcases hbi with hb1 | hb1 | hb1 <;>
      simp [ha1, hb1]
  · simp only [h0, ↓reduceIte]
    have hpos : 0 < i.val := Nat.pos_of_ne_zero h0
    have hprev_lt : i.val - 1 < 32 := by omega
    have ⟨ht_rng, ht_ge, ht_le⟩ := avizienisTransfer_range a b ha hb (i.val - 1)
    have hge := ht_ge hprev_lt
    have hle := ht_le hprev_lt
    by_cases hp : 1 ≤ a ⟨i.val - 1, hprev_lt⟩ + b ⟨i.val - 1, hprev_lt⟩
    · have hpp : avizienisPrevPos a b i.val = true := by
        simp [avizienisPrevPos, hpos, hprev_lt, hp]
      have ht01 : avizienisTransfer a b (i.val - 1) = 0 ∨ avizienisTransfer a b (i.val - 1) = 1 := by
        have := hge hp; rcases ht_rng with h | h | h <;> omega
      generalize avizienisTransfer a b (i.val - 1) = tp at ht01 ⊢
      unfold avizienisTransfer
      simp only [hi, ↓reduceDIte, hidx, hpp]
      rcases hai with ha1 | ha1 | ha1 <;> rcases hbi with hb1 | hb1 | hb1 <;>
        rcases ht01 with ht | ht <;> simp [ha1, hb1, ht]
    · have hpp : avizienisPrevPos a b i.val = false := by
        simp [avizienisPrevPos, hpos, hprev_lt, hp]
      have ht01 : avizienisTransfer a b (i.val - 1) = -1 ∨ avizienisTransfer a b (i.val - 1) = 0 := by
        have := hle (by omega); rcases ht_rng with h | h | h <;> omega
      generalize avizienisTransfer a b (i.val - 1) = tp at ht01 ⊢
      unfold avizienisTransfer
      simp only [hi, ↓reduceDIte, hidx, hpp]
      rcases hai with ha1 | ha1 | ha1 <;> rcases hbi with hb1 | hb1 | hb1 <;>
        rcases ht01 with ht | ht <;> simp [ha1, hb1, ht]

/-- **Exact Depth-2 Carry-Free Locality of `avizienisAdd`**:
Digit `i` of `avizienisAdd a b` depends ONLY on digits `j ∈ {i - 2, i - 1, i}` of `a` and `b`
(changing ALL digits below `i - 2` or above `i` has ZERO effect on digit `i`!). -/
theorem avizienisAdd_local (a₁ b₁ a₂ b₂ : SD32) (i : Fin 32)
    (h0 : a₁ i = a₂ i ∧ b₁ i = b₂ i)
    (h1 : ∀ h : 0 < i.val, a₁ ⟨i.val - 1, by omega⟩ = a₂ ⟨i.val - 1, by omega⟩ ∧
                           b₁ ⟨i.val - 1, by omega⟩ = b₂ ⟨i.val - 1, by omega⟩)
    (h2 : ∀ h : 1 < i.val, a₁ ⟨i.val - 2, by omega⟩ = a₂ ⟨i.val - 2, by omega⟩ ∧
                           b₁ ⟨i.val - 2, by omega⟩ = b₂ ⟨i.val - 2, by omega⟩) :
    avizienisAdd a₁ b₁ i = avizienisAdd a₂ b₂ i := by
  have hpp_i : avizienisPrevPos a₁ b₁ i.val = avizienisPrevPos a₂ b₂ i.val := by
    unfold avizienisPrevPos
    by_cases hp : 0 < i.val
    · have hlt : i.val - 1 < 32 := by omega
      have ⟨ha1, hb1⟩ := h1 hp
      simp [hp, hlt, ha1, hb1]
    · simp [hp]
  have ht_i : avizienisTransfer a₁ b₁ i.val = avizienisTransfer a₂ b₂ i.val := by
    unfold avizienisTransfer
    simp [i.isLt, h0.1, h0.2, hpp_i]
  have hw_i : avizienisInterim a₁ b₁ i.val = avizienisInterim a₂ b₂ i.val := by
    unfold avizienisInterim
    simp [i.isLt, h0.1, h0.2, ht_i]
  unfold avizienisAdd
  rw [hw_i]
  by_cases hz : i.val = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte]
    have hp : 0 < i.val := Nat.pos_of_ne_zero hz
    have hlt : i.val - 1 < 32 := by omega
    have ⟨ha1, hb1⟩ := h1 hp
    have hpp_prev : avizienisPrevPos a₁ b₁ (i.val - 1) = avizienisPrevPos a₂ b₂ (i.val - 1) := by
      unfold avizienisPrevPos
      by_cases hp2 : 0 < i.val - 1
      · have hlt2 : i.val - 1 - 1 < 32 := by omega
        have hgt1 : 1 < i.val := by omega
        have ⟨ha2, hb2⟩ := h2 hgt1
        have hidx : (⟨i.val - 1 - 1, hlt2⟩ : Fin 32) = ⟨i.val - 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simp only [hp2, hlt2, and_self, ↓reduceDIte, hidx, ha2, hb2]
      · simp [hp2]
    congr 1
    unfold avizienisTransfer
    simp [hlt, ha1, hb1, hpp_prev]

private theorem avizienisAdd_int_telescope (a b : SD32) :
    ∀ n : Nat, n ≤ 32 →
      sdIntAux (avizienisAdd a b) n +
        (if n = 0 then 0 else avizienisTransfer a b (n - 1) * (2 : Int) ^ n) =
      sdIntAux a n + sdIntAux b n := by
  intro n hn
  induction n with
  | zero => simp [sdIntAux]
  | succ k ih =>
    have hk : k < 32 := by omega
    have hprev := ih (by omega)
    simp only [sdIntAux, hk, ↓reduceDIte, show k + 1 ≠ 0 by omega, ↓reduceIte,
      Nat.add_sub_cancel]
    have hstep : avizienisAdd a b ⟨k, hk⟩ =
        (a ⟨k, hk⟩ + b ⟨k, hk⟩ - 2 * avizienisTransfer a b k) +
        (if k = 0 then 0 else avizienisTransfer a b (k - 1)) := by
      simp [avizienisAdd, avizienisInterim, hk]
    rw [hstep]
    have hpow : (2 : Int) ^ (k + 1) = 2 * (2 : Int) ^ k := by
      rw [Int.pow_succ, Int.mul_comm]
    rw [hpow]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, Int.add_zero] at hprev ⊢
      have h1 : (2 : Int) ^ 0 = 1 := rfl
      rw [h1]
      omega
    · simp only [hk0, ↓reduceIte] at hprev ⊢
      have hexp :
          ((a ⟨k, hk⟩ + b ⟨k, hk⟩ - 2 * avizienisTransfer a b k) +
            avizienisTransfer a b (k - 1)) * (2 : Int) ^ k +
            avizienisTransfer a b k * (2 * (2 : Int) ^ k) =
          a ⟨k, hk⟩ * (2 : Int) ^ k + b ⟨k, hk⟩ * (2 : Int) ^ k +
            avizienisTransfer a b (k - 1) * (2 : Int) ^ k := by
        have hmul1 : avizienisTransfer a b k * (2 * (2 : Int) ^ k) =
            (2 * avizienisTransfer a b k) * (2 : Int) ^ k := by
          rw [← Int.mul_assoc, Int.mul_comm (avizienisTransfer a b k) 2]
        rw [hmul1]
        simp only [Int.add_mul, Int.sub_mul]
        omega
      omega

/-- **Exactness of Carry-Free Avizienis Addition (`mod 2^32`)**:
For ALL `a b : SD32`, `sdEval (avizienisAdd a b) = sdEval a + sdEval b`! -/
theorem avizienisAdd_exact (a b : SD32) :
    sdEval (avizienisAdd a b) = sdEval a + sdEval b := by
  have htel := avizienisAdd_int_telescope a b 32 (Nat.le_refl 32)
  simp only [show (32 : Nat) ≠ 0 by decide, ↓reduceIte, show (32 : Nat) - 1 = 31 by decide] at htel
  have hdiff : sdInt (avizienisAdd a b) =
      (sdInt a + sdInt b) - avizienisTransfer a b 31 * (2 : Int) ^ 32 := by
    unfold sdInt; omega
  unfold sdEval
  rw [hdiff, ← BitVec.ofInt_add]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  have hmod : ((sdInt a + sdInt b) - avizienisTransfer a b 31 * (2 : Int) ^ 32) % ((2 ^ 32 : Nat) : Int) =
      (sdInt a + sdInt b) % ((2 ^ 32 : Nat) : Int) := by
    have h232 : ((2 ^ 32 : Nat) : Int) = (2 : Int) ^ 32 := by decide
    rw [h232, Int.sub_eq_add_neg, ← Int.neg_mul, Int.add_mul_emod_self_right]
  simp only [Int.bmod]
  rw [hmod]

/-! ### Section 2B: Exact Carry-Save Adder (`CSA`) & SHA-256 `temp1` Depth-3 Carry-Free Tree -/

/-- Bitwise 3-to-2 Carry-Save sum word `x ⊕ y ⊕ z`. -/
def csaSum (x y z : Word) : Word := x ^^^ y ^^^ z

/-- Bitwise 3-to-2 Carry-Save shifted carry word `Maj(x, y, z) <<< 1`. -/
def csaCarry (x y z : Word) : Word := (majority x y z) <<< 1

private theorem nat_csa_identity (n : Nat) :
    ∀ x y z : Nat, x < 2 ^ n → y < 2 ^ n → z < 2 ^ n →
      (x ^^^ y ^^^ z) + 2 * ((x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)) = x + y + z := by
  induction n with
  | zero =>
    intro x y z hx hy hz
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    have hz0 : z = 0 := by omega
    subst hx0; subst hy0; subst hz0; rfl
  | succ k ih =>
    intro x y z hx hy hz
    let x0 := x % 2; let x1 := x / 2
    let y0 := y % 2; let y1 := y / 2
    let z0 := z % 2; let z1 := z / 2
    have hx_dec : x = 2 * x1 + x0 := by omega
    have hy_dec : y = 2 * y1 + y0 := by omega
    have hz_dec : z = 2 * z1 + z0 := by omega
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hih := ih x1 y1 z1 (by omega) (by omega) (by omega)
    have hxor_div : (x ^^^ y ^^^ z) / 2 = x1 ^^^ y1 ^^^ z1 := by
      rw [Nat.xor_div_two, Nat.xor_div_two]
    have hxor_mod : (x ^^^ y ^^^ z) % 2 = x0 ^^^ y0 ^^^ z0 := by
      have h1 : ∀ a b : Nat, (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := fun a b =>
        Nat.xor_mod_two_pow (n := 1) (a := a) (b := b)
      rw [h1, h1]
    have hmaj_div : ((x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)) / 2 =
        (x1 &&& y1) ^^^ (x1 &&& z1) ^^^ (y1 &&& z1) := by
      rw [Nat.xor_div_two, Nat.xor_div_two, Nat.and_div_two, Nat.and_div_two, Nat.and_div_two]
    have hmaj_mod : ((x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)) % 2 =
        (x0 &&& y0) ^^^ (x0 &&& z0) ^^^ (y0 &&& z0) := by
      have h1 : ∀ a b : Nat, (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := fun a b =>
        Nat.xor_mod_two_pow (n := 1) (a := a) (b := b)
      have h2 : ∀ a b : Nat, (a &&& b) % 2 = (a % 2) &&& (b % 2) := fun a b =>
        Nat.and_mod_two_pow (n := 1) (a := a) (b := b)
      rw [h1, h1, h2, h2, h2]
    have hbit0 : (x0 ^^^ y0 ^^^ z0) + 2 * ((x0 &&& y0) ^^^ (x0 &&& z0) ^^^ (y0 &&& z0)) =
        x0 + y0 + z0 := by
      have hx0_lt : x0 < 2 := Nat.mod_lt x (by decide)
      have hy0_lt : y0 < 2 := Nat.mod_lt y (by decide)
      have hz0_lt : z0 < 2 := Nat.mod_lt z (by decide)
      have hfin : ∀ a b c : Fin 2,
          (a.val ^^^ b.val ^^^ c.val) + 2 * ((a.val &&& b.val) ^^^ (a.val &&& c.val) ^^^ (b.val &&& c.val)) =
          a.val + b.val + c.val := by decide
      exact hfin ⟨x0, hx0_lt⟩ ⟨y0, hy0_lt⟩ ⟨z0, hz0_lt⟩
    have h1 : (x ^^^ y ^^^ z) = 2 * (x1 ^^^ y1 ^^^ z1) + (x0 ^^^ y0 ^^^ z0) := by
      rw [← hxor_div, ← hxor_mod]; omega
    have h2 : ((x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)) =
        2 * ((x1 &&& y1) ^^^ (x1 &&& z1) ^^^ (y1 &&& z1)) +
        ((x0 &&& y0) ^^^ (x0 &&& z0) ^^^ (y0 &&& z0)) := by
      rw [← hmaj_div, ← hmaj_mod]; omega
    omega

/-- **Exact 3-to-2 Carry-Save Adder Identity (`BitVec 32`)**:
`(x ⊕ y ⊕ z) + (Maj(x, y, z) <<< 1) = x + y + z` with ZERO carry propagation! -/
theorem csa_exact (x y z : Word) :
    csaSum x y z + csaCarry x y z = x + y + z := by
  apply BitVec.eq_of_toNat_eq
  simp only [csaSum, csaCarry, majority, BitVec.toNat_add, BitVec.toNat_xor,
    BitVec.toNat_and, BitVec.toNat_shiftLeft]
  rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm _ 2]
  have hid := nat_csa_identity 32 x.toNat y.toNat z.toNat x.isLt y.isLt z.isLt
  have hmod : ((x.toNat ^^^ y.toNat ^^^ z.toNat) +
      2 * ((x.toNat &&& y.toNat) ^^^ (x.toNat &&& z.toNat) ^^^ (y.toNat &&& z.toNat)) % 2 ^ 32) % 2 ^ 32 =
      ((x.toNat ^^^ y.toNat ^^^ z.toNat) +
      2 * ((x.toNat &&& y.toNat) ^^^ (x.toNat &&& z.toNat) ^^^ (y.toNat &&& z.toNat))) % 2 ^ 32 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hmod, hid, Nat.add_mod (x.toNat + y.toNat) z.toNat]
  rw [Nat.mod_eq_of_lt z.isLt]

/-- **Depth-3 Carry-Free SHA-256 `temp1` 5-to-2 Carry-Save Reduction**:
All 5 summands `h + bigSigma1 e + choose e f g + k + w` collapse in 3 bitwise CSA layers
(ZERO carry propagation) to a single redundant pair `(S₃, C₃)` with `S₃ + C₃ = temp1`. -/
def temp1CSAPair (h e f g k w : Word) : Word × Word :=
  let s1 := csaSum h (bigSigma1 e) (choose e f g)
  let c1 := csaCarry h (bigSigma1 e) (choose e f g)
  let s2 := csaSum s1 c1 k
  let c2 := csaCarry s1 c1 k
  (csaSum s2 c2 w, csaCarry s2 c2 w)

theorem sha256_temp1_csa_depth3 (h e f g k w : Word) :
    (temp1CSAPair h e f g k w).1 + (temp1CSAPair h e f g k w).2 =
      h + bigSigma1 e + choose e f g + k + w := by
  simp only [temp1CSAPair, csa_exact]

/-! ### Section 2C: Exact Canonical `NAF` (Non-Adjacent Form) Existence, Uniqueness, & Exact Count -/

/-- Constructive canonical Non-Adjacent Form (`NAF`) encoder for any natural number `n`. -/
def toNAF (n : Nat) : List Int :=
  if h0 : n = 0 then []
  else if h2 : n % 2 = 0 then
    0 :: toNAF (n / 2)
  else if n % 4 = 1 then
    1 :: toNAF ((n - 1) / 2)
  else
    (-1) :: toNAF ((n + 1) / 2)
termination_by n
decreasing_by
  · omega
  · omega
  · have : n ≥ 3 := by omega
    omega

/-- Integer evaluation of a little-endian signed-digit list. -/
def nafListEval : List Int → Int
  | [] => 0
  | d :: ds => d + 2 * nafListEval ds

/-- Valid Non-Adjacent Form predicate on a signed-digit list:
every digit lies in `{-1, 0, +1}` and no two adjacent digits are both nonzero. -/
def IsNAFList : List Int → Prop
  | [] => True
  | [d] => d = -1 ∨ d = 0 ∨ d = 1
  | d₁ :: d₂ :: ds => (d₁ = -1 ∨ d₁ = 0 ∨ d₁ = 1) ∧ d₁ * d₂ = 0 ∧ IsNAFList (d₂ :: ds)

/-- Canonical NAF predicate: valid NAF with no trailing `0` digit. -/
def IsCanonicalNAF (l : List Int) : Prop :=
  IsNAFList l ∧ l.getLast? ≠ some 0

private theorem isNAFList_zero_cons {l : List Int} (hl : IsNAFList l) : IsNAFList (0 :: l) := by
  cases l with
  | nil => simp [IsNAFList]
  | cons d ds => exact ⟨Or.inr (Or.inl rfl), by simp, hl⟩

private theorem isNAFList_nonzero_zero_cons {d : Int} (hd : d = -1 ∨ d = 0 ∨ d = 1)
    {l : List Int} (hl : IsNAFList l) : IsNAFList (d :: 0 :: l) :=
  ⟨hd, by simp, isNAFList_zero_cons hl⟩

private theorem toNAF_zero : toNAF 0 = [] := by
  rw [toNAF]; simp

private theorem toNAF_even {n : Nat} (hn : n ≠ 0) (he : n % 2 = 0) :
    toNAF n = 0 :: toNAF (n / 2) := by
  rw [toNAF]; simp [hn, he]

private theorem toNAF_mod4_one {n : Nat} (h4 : n % 4 = 1) :
    toNAF n = 1 :: toNAF ((n - 1) / 2) := by
  have hn : n ≠ 0 := by omega
  have h2 : n % 2 ≠ 0 := by omega
  rw [toNAF]; simp [hn, h2, h4]

private theorem toNAF_mod4_three {n : Nat} (h4 : n % 4 = 3) :
    toNAF n = (-1) :: toNAF ((n + 1) / 2) := by
  have hn : n ≠ 0 := by omega
  have h2 : n % 2 ≠ 0 := by omega
  have h1 : n % 4 ≠ 1 := by omega
  rw [toNAF]; simp [hn, h2, h1]

/-- **Exactness of Canonical `NAF` Encoding**: `nafListEval (toNAF n) = n` for ALL `n : Nat`. -/
theorem toNAF_eval_exact (n : Nat) : nafListEval (toNAF n) = (n : Int) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [toNAF_zero, nafListEval]
    · by_cases h2 : n % 2 = 0
      · rw [toNAF_even h0 h2, nafListEval, ih (n / 2) (by omega)]; omega
      · by_cases h4 : n % 4 = 1
        · rw [toNAF_mod4_one h4, nafListEval, ih ((n - 1) / 2) (by omega)]; omega
        · have h43 : n % 4 = 3 := by omega
          have hlt : (n + 1) / 2 < n := by omega
          rw [toNAF_mod4_three h43, nafListEval, ih ((n + 1) / 2) hlt]; omega

private theorem toNAF_head_zero_of_even (n : Nat) (he : n % 2 = 0) :
    toNAF n = [] ∨ ∃ rest, toNAF n = 0 :: rest := by
  by_cases h0 : n = 0
  · left; rw [h0, toNAF_zero]
  · right; exact ⟨toNAF (n / 2), toNAF_even h0 he⟩

/-- **Validity & Non-Adjacency of `toNAF`**: Every `toNAF n` is a canonical NAF
(`d_i ∈ {-1, 0, +1}`, `d_i · d_{i+1} = 0`, no trailing zero). -/
theorem toNAF_isCanonicalNAF (n : Nat) : IsCanonicalNAF (toNAF n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [IsCanonicalNAF, toNAF_zero, IsNAFList]
    · by_cases h2 : n % 2 = 0
      · have hih := ih (n / 2) (by omega)
        rw [toNAF_even h0 h2]
        constructor
        · exact isNAFList_zero_cons hih.1
        · cases hq : toNAF (n / 2) with
          | nil =>
            have hev := toNAF_eval_exact (n / 2)
            rw [hq, nafListEval] at hev
            omega
          | cons d ds =>
            have hlast : (0 :: d :: ds).getLast? = (d :: ds).getLast? := rfl
            rw [hlast, ← hq]
            exact hih.2
      · by_cases h4 : n % 4 = 1
        · have hih := ih ((n - 1) / 2) (by omega)
          have heven : ((n - 1) / 2) % 2 = 0 := by omega
          rw [toNAF_mod4_one h4]
          constructor
          · rcases toNAF_head_zero_of_even ((n - 1) / 2) heven with hnil | ⟨rest, hcons⟩
            · rw [hnil]; simp [IsNAFList]
            · rw [hcons] at hih ⊢
              exact ⟨Or.inr (Or.inr rfl), by simp, hih.1⟩
          · cases hq : toNAF ((n - 1) / 2) with
            | nil => simp
            | cons d ds =>
              have hlast : (1 :: d :: ds).getLast? = (d :: ds).getLast? := rfl
              rw [hlast, ← hq]
              exact hih.2
        · have h43 : n % 4 = 3 := by omega
          have hlt : (n + 1) / 2 < n := by omega
          have hih := ih ((n + 1) / 2) hlt
          have heven : ((n + 1) / 2) % 2 = 0 := by omega
          rw [toNAF_mod4_three h43]
          constructor
          · rcases toNAF_head_zero_of_even ((n + 1) / 2) heven with hnil | ⟨rest, hcons⟩
            · rw [hnil]; simp [IsNAFList]
            · rw [hcons] at hih ⊢
              exact ⟨Or.inl rfl, by simp, hih.1⟩
          · cases hq : toNAF ((n + 1) / 2) with
            | nil => simp
            | cons d ds =>
              have hlast : ((-1) :: d :: ds).getLast? = (d :: ds).getLast? := rfl
              rw [hlast, ← hq]
              exact hih.2

private theorem isCanonicalNAF_tail {d : Int} {ds : List Int} (h : IsCanonicalNAF (d :: ds)) :
    IsCanonicalNAF ds := by
  constructor
  · cases ds with
    | nil => trivial
    | cons d₂ ds' => exact h.1.2.2
  · cases ds with
    | nil => simp
    | cons d₂ ds' => exact h.2

private theorem isNAFList_head_range {d : Int} {ds : List Int} (h : IsNAFList (d :: ds)) :
    d = -1 ∨ d = 0 ∨ d = 1 := by
  cases ds with
  | nil => exact h
  | cons _ _ => exact h.1

private theorem isNAFList_next_zero_of_ne_zero {d : Int} {ds : List Int}
    (h : IsNAFList (d :: ds)) (hd : d ≠ 0) :
    (nafListEval ds) % 2 = 0 := by
  cases ds with
  | nil => simp [nafListEval]
  | cons d₂ ds' =>
    have hmul : d * d₂ = 0 := h.2.1
    have hd₂ : d₂ = 0 := by
      rcases h.1 with rfl | rfl | rfl
      · omega
      · exact absurd rfl hd
      · omega
    subst hd₂
    simp [nafListEval]

private theorem canonicalNAF_nil_of_eval_zero {l : List Int} (h : IsCanonicalNAF l)
    (hz : nafListEval l = 0) : l = [] := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    have hdr := isNAFList_head_range h.1
    simp only [nafListEval] at hz
    have hd0 : d = 0 := by rcases hdr with rfl | rfl | rfl <;> omega
    subst hd0
    have hds0 : nafListEval ds = 0 := by omega
    have hnil := ih (isCanonicalNAF_tail h) hds0
    subst hnil
    exact absurd rfl h.2

/-- **Uniqueness of Canonical `NAF` Representation**:
If two canonical NAF lists evaluate to the same integer, they are IDENTICAL! -/
theorem naf_unique : ∀ l₁ l₂ : List Int,
    IsCanonicalNAF l₁ → IsCanonicalNAF l₂ → nafListEval l₁ = nafListEval l₂ → l₁ = l₂
  | [], l₂, _, h₂, hev => (canonicalNAF_nil_of_eval_zero h₂ hev.symm).symm
  | l₁, [], h₁, _, hev => canonicalNAF_nil_of_eval_zero h₁ hev
  | d₁ :: ds₁, d₂ :: ds₂, h₁, h₂, hev => by
    have hr₁ := isNAFList_head_range h₁.1
    have hr₂ := isNAFList_head_range h₂.1
    simp only [nafListEval] at hev
    have hd_eq : d₁ = d₂ := by
      by_cases h1z : d₁ = 0
      · subst h1z
        rcases hr₂ with rfl | rfl | rfl <;> omega
      · have h2z : d₂ ≠ 0 := by
          intro hz; subst hz
          rcases hr₁ with rfl | rfl | rfl <;> omega
        have he1 := isNAFList_next_zero_of_ne_zero h₁.1 h1z
        have he2 := isNAFList_next_zero_of_ne_zero h₂.1 h2z
        rcases hr₁ with rfl | rfl | rfl <;> rcases hr₂ with rfl | rfl | rfl <;> omega
    subst hd_eq
    have htail : nafListEval ds₁ = nafListEval ds₂ := by omega
    congr 1
    exact naf_unique ds₁ ds₂ (isCanonicalNAF_tail h₁) (isCanonicalNAF_tail h₂) htail

/-- Exact count of `n`-digit signed NAF vectors `{d : Fin n → {-1,0,1} | ∀ i, d_i · d_{i+1} = 0}`:
satisfies the Jacobsthal recurrence `J(0) = 1, J(1) = 3, J(n + 2) = J(n + 1) + 2 · J(n)`. -/
def nafCount : Nat → Nat
  | 0 => 1
  | 1 => 3
  | n + 2 => nafCount (n + 1) + 2 * nafCount n

/-- **Exact Closed Form of `n`-Digit Signed NAF Count**:
`3 * nafCount n = 2^(n + 2) - (-1)^n` for ALL `n : Nat`. -/
theorem nafCount_closed_form (n : Nat) :
    3 * (nafCount n : Int) = (2 : Int) ^ (n + 2) - (-1 : Int) ^ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      simp only [nafCount]
      have hcast : ((nafCount (k + 1) + 2 * nafCount k : Nat) : Int) =
          (nafCount (k + 1) : Int) + 2 * (nafCount k : Int) := by omega
      rw [hcast]
      have hpow2 : (2 : Int) ^ (k + 2 + 2) = (2 : Int) ^ (k + 1 + 2) + 2 * (2 : Int) ^ (k + 2) := by
        have hp1 : (2 : Int) ^ (k + 1 + 2) = 2 * (2 : Int) ^ (k + 2) := by
          rw [show k + 1 + 2 = (k + 2) + 1 by omega, Int.pow_succ, Int.mul_comm]
        have hp2 : (2 : Int) ^ (k + 2 + 2) = 2 * (2 : Int) ^ (k + 1 + 2) := by
          rw [show k + 2 + 2 = (k + 1 + 2) + 1 by omega, Int.pow_succ, Int.mul_comm]
        omega
      have hsign : (-1 : Int) ^ (k + 2) = (-1 : Int) ^ (k + 1) + 2 * (-1 : Int) ^ k := by
        have hs1 : (-1 : Int) ^ (k + 1) = -((-1 : Int) ^ k) := by
          rw [Int.pow_succ]; omega
        have hs2 : (-1 : Int) ^ (k + 2) = -((-1 : Int) ^ (k + 1)) := by
          rw [Int.pow_succ]; omega
        omega
      omega

/-- Exact 32-digit signed NAF cardinality: `nafCount 32 = 5726623061 > 2^32 = 4294967296`
(exact `4/3` redundancy factor over canonical 32-bit binary words). -/
theorem naf32_exact_count : nafCount 32 = 5726623061 ∧ 2 ^ 32 < nafCount 32 := by
  decide

/-! ### Section 2D: Exact Signed-Digit / Binary Canonicalization Carry-Chain Obstruction for SHA-256 -/

/-- The all-zero `SD32` vector (`sdEval = 0#32`). -/
def sdZero : SD32 := fun _ => 0

/-- The `-1` at bit 0 `SD32` vector (`sdEval = 0xffffffff#32`). -/
def sdNegOne : SD32 := fun i => if i.val = 0 then -1 else 0

private theorem sdIntAux_sdZero (n : Nat) : sdIntAux sdZero n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [sdIntAux, sdZero, ih]

private theorem sdIntAux_sdNegOne (n : Nat) (hn : 1 ≤ n) : sdIntAux sdNegOne n = -1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [sdIntAux, sdNegOne]
    | succ m =>
      have hih := ih (by omega)
      rw [sdIntAux, hih]
      by_cases hlt : m + 1 < 32
      · simp [sdNegOne, hlt]
      · simp [hlt]

theorem sdEval_sdZero : sdEval sdZero = 0#32 := by
  simp [sdEval, sdInt, sdIntAux_sdZero]

theorem sdEval_sdNegOne : sdEval sdNegOne = 0xffffffff#32 := by
  have h : sdInt sdNegOne = -1 := sdIntAux_sdNegOne 32 (by decide)
  rw [sdEval, h]; decide

/-- **Exact Signed-Digit / Binary Canonicalization Carry-Chain Obstruction for SHA-256**:
Even though `avizienisAdd` is `O(1)` depth-2 local on `SD32`, converting back to canonical binary
for `XOR`, `ROTR`, `bigSigma0`, or `smallSigma0` has FULL 32-bit global carry propagation:
`sdZero` and `sdNegOne` agree on ALL 31 digits `1..31` and differ ONLY at digit `0`, yet their
canonical evaluations differ at bit `31` of `sdEval`, `sdEval ^^^ y` (for ALL `y`),
`bigSigma0 (sdEval)`, AND `smallSigma0 (sdEval)`! -/
theorem sd_to_binary_full_carry_chain :
    IsSD sdZero ∧ IsSD sdNegOne ∧
    (∀ i : Fin 32, 0 < i.val → sdZero i = sdNegOne i) ∧
    (sdEval sdZero).getLsbD 31 ≠ (sdEval sdNegOne).getLsbD 31 ∧
    (bigSigma0 (sdEval sdZero)).getLsbD 31 ≠ (bigSigma0 (sdEval sdNegOne)).getLsbD 31 ∧
    (smallSigma0 (sdEval sdZero)).getLsbD 28 ≠ (smallSigma0 (sdEval sdNegOne)).getLsbD 28 ∧
    (∀ y : Word, (sdEval sdZero ^^^ y).getLsbD 31 ≠ (sdEval sdNegOne ^^^ y).getLsbD 31) := by
  refine ⟨fun _ => Or.inr (Or.inl rfl), fun i => by unfold sdNegOne; split <;> simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp [sdZero, sdNegOne, show i.val ≠ 0 by omega]
  · rw [sdEval_sdZero, sdEval_sdNegOne]; decide
  · rw [sdEval_sdZero, sdEval_sdNegOne]; decide
  · rw [sdEval_sdZero, sdEval_sdNegOne]; decide
  · intro y
    rw [sdEval_sdZero, sdEval_sdNegOne]
    have h0 : (0#32 : Word).getLsbD 31 = false := by decide
    have h1 : (0xffffffff#32 : Word).getLsbD 31 = true := by decide
    simp only [BitVec.getLsbD_xor, h0, h1, Bool.false_xor, Bool.true_xor]
    cases y.getLsbD 31 <;> decide

/-- **Negative NAF-Digit Carry Explosion vs Positive Binary Weight-1 (`x + bigSigma0 x`)**:
Both `+1#32` and `-1#32` have canonical NAF weight `1`, yet `+1#32` has ZERO carries in
`x + bigSigma0 x`, whereas `-1#32` triggers a carry at EVERY bit position `1 ≤ i ≤ 32`! -/
theorem naf_neg_vs_pos_carry_explosion :
    (1#32 &&& bigSigma0 1#32) = 0#32 ∧
    (∀ i : Nat, i ≤ 32 → BitVec.carry i 1#32 (bigSigma0 1#32) false = false) ∧
    ((-1#32) &&& bigSigma0 (-1#32)) = 0xffffffff#32 ∧
    (∀ i : Nat, 1 ≤ i → i ≤ 32 → BitVec.carry i (-1#32) (bigSigma0 (-1#32)) false = true) := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · intro i hi
    have h0 : (1#32 &&& bigSigma0 1#32) = 0#32 := by decide
    induction i with
    | zero => simp
    | succ k ih =>
      rw [BitVec.carry_succ, ih (by omega)]
      have hbit := congrArg (fun w : Word => w.getLsbD k) h0
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hbit
      cases ha : (1#32 : Word).getLsbD k <;> cases hb : (bigSigma0 1#32).getLsbD k <;> simp_all
  · intro i h1 hi
    have h1s : (-1#32 : Word) = 0xffffffff#32 := by decide
    have hs1 : bigSigma0 (-1#32) = 0xffffffff#32 := by decide
    rw [hs1, h1s]
    cases i with
    | zero => omega
    | succ k =>
      have hk : k < 32 := by omega
      have hall : ∀ j : Fin 32, (0xffffffff#32 : Word).getLsbD j.val = true := by decide
      rw [BitVec.carry_succ, hall ⟨k, hk⟩]
      simp

/-!
## Section 3: Exact `DLCT` (Differential-Linear Connectivity), `BCT` (Boomerang Connectivity),
## and Zero-Correlation Linear Cryptanalysis of ARX Primitives, 1-Round `step`, & `E16..E20`
-/

/-! ### Section 3A: Exact Closed-Form `n`-Bit Modular Addition `DLCT` for ALL `n, k, m` -/

/-- Sign map `false ↦ +1, true ↦ -1` for exact integer correlation / `DLCT` sums. -/
def pm1 (b : Bool) : Int := if b then -1 else 1

/-- Finite sum `∑_{i < N} f i` over `Int`. -/
def sumFin : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n f + f n

private theorem sumFin_congr {N : Nat} {f g : Nat → Int} (h : ∀ i, i < N → f i = g i) :
    sumFin N f = sumFin N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih (fun i hi => h i (by omega)), h n (Nat.lt_succ_self n)]

private theorem sumFin_const (N : Nat) (c : Int) : sumFin N (fun _ => c) = (N : Int) * c := by
  induction N with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih]
    have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]

private theorem sumFin_add (N : Nat) (f g : Nat → Int) :
    sumFin N (fun i => f i + g i) = sumFin N f + sumFin N g := by
  induction N with
  | zero => simp [sumFin]
  | succ n ih => simp only [sumFin, ih]; omega

private theorem sumFin_mul_left (N : Nat) (c : Int) (f : Nat → Int) :
    sumFin N (fun i => c * f i) = c * sumFin N f := by
  induction N with
  | zero => simp [sumFin]
  | succ n ih => simp only [sumFin, ih, Int.mul_add]

private theorem sumFin_add_split (a b : Nat) (f : Nat → Int) :
    sumFin (a + b) f = sumFin a f + sumFin b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumFin]
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by omega, sumFin, sumFin, ih]
    omega

private theorem sumFin_pow2_succ (r : Nat) (f : Nat → Int) :
    sumFin (2 ^ (r + 1)) f = sumFin (2 ^ r) (fun i => f i + f (2 ^ r + i)) := by
  rw [Nat.pow_succ, Nat.mul_two, sumFin_add_split, sumFin_add]

private theorem ofNat_getLsbD_eq (n x i : Nat) (hi : i < n) :
    (BitVec.ofNat n x).getLsbD i = Nat.testBit x i := by
  rw [BitVec.getLsbD_ofNat]
  simp [hi]

private theorem nat_xor_two_pow_testBit (x k i : Nat) :
    Nat.testBit (x ^^^ 2 ^ k) i = (Nat.testBit x i != decide (i = k)) := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases h : i = k
  · subst h; simp
  · have h' : k ≠ i := fun heq => h heq.symm
    simp [h, h']

private theorem nat_add_two_pow_testBit_lt {r u i : Nat} (_hu : u < 2 ^ r) (hi : i < r) :
    Nat.testBit (2 ^ r + u) i = Nat.testBit u i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ r = 2 ^ i * 2 ^ (r - i) := by
    rw [← Nat.pow_add, show i + (r - i) = r by omega]
  have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
  have hdiv : (2 ^ r + u) / 2 ^ i = 2 ^ (r - i) + u / 2 ^ i := by
    rw [hpow, Nat.add_comm, Nat.mul_comm (2 ^ i), Nat.add_mul_div_right _ _ hpos, Nat.add_comm]
  have heven : 2 ^ (r - i) % 2 = 0 := by
    have : 2 ^ (r - i) = 2 * 2 ^ (r - i - 1) := by
      rw [← Nat.pow_succ', show (r - i - 1).succ = r - i by omega]
    rw [this]; omega
  rw [hdiv]
  have : (2 ^ (r - i) + u / 2 ^ i) % 2 = (u / 2 ^ i) % 2 := by
    rw [Nat.add_mod, heven]; simp
  rw [this]

private theorem nat_add_two_pow_testBit_eq {r u : Nat} (hu : u < 2 ^ r) :
    Nat.testBit (2 ^ r + u) r = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
  have hdiv : (2 ^ r + u) / 2 ^ r = 1 := by
    rw [Nat.add_comm, Nat.add_div_right _ hpos, Nat.div_eq_of_lt hu]
  rw [hdiv]; rfl

private theorem nat_lt_two_pow_testBit_eq {r u : Nat} (hu : u < 2 ^ r) :
    Nat.testBit u r = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hu]; rfl

private theorem nat_add_two_pow_xor_low {r u k : Nat} (hu : u < 2 ^ r) (hk : k < r) :
    (2 ^ r + u) ^^^ 2 ^ k = 2 ^ r + (u ^^^ 2 ^ k) := by
  have hux : u ^^^ 2 ^ k < 2 ^ r := by
    apply Nat.lt_of_lt_of_le (Nat.xor_lt_two_pow hu (Nat.pow_lt_pow_right (by decide) hk)) (Nat.le_refl _)
  apply Nat.eq_of_testBit_eq; intro i
  rw [nat_xor_two_pow_testBit]
  by_cases hlt : i < r
  · rw [nat_add_two_pow_testBit_lt hu hlt, nat_add_two_pow_testBit_lt hux hlt, nat_xor_two_pow_testBit]
  · by_cases heq : i = r
    · subst heq
      rw [nat_add_two_pow_testBit_eq hu, nat_add_two_pow_testBit_eq hux]
      simp [show i ≠ k by omega]
    · have h1 : 2 ^ r + u < 2 ^ i := by
        have h2 : 2 ^ (r + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.pow_succ, Nat.mul_two] at h2; omega
      have h2 : 2 ^ r + (u ^^^ 2 ^ k) < 2 ^ i := by
        have h3 : 2 ^ (r + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.pow_succ, Nat.mul_two] at h3; omega
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h1,
          Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h2]
      simp [show i ≠ k by omega]

private theorem carry_ofNat_eq_of_testBit {n₁ n₂ x₁ y₁ x₂ y₂ : Nat} :
    ∀ m, m ≤ n₁ → m ≤ n₂ →
      (∀ j, j < m → Nat.testBit x₁ j = Nat.testBit x₂ j) →
      (∀ j, j < m → Nat.testBit y₁ j = Nat.testBit y₂ j) →
      BitVec.carry m (BitVec.ofNat n₁ x₁) (BitVec.ofNat n₁ y₁) false =
      BitVec.carry m (BitVec.ofNat n₂ x₂) (BitVec.ofNat n₂ y₂) false
  | 0, _, _, _, _ => by simp
  | m + 1, hm1, hm2, hx, hy => by
    rw [BitVec.carry_succ, BitVec.carry_succ,
        carry_ofNat_eq_of_testBit (n₁ := n₁) (n₂ := n₂) m (by omega) (by omega)
          (fun j hj => hx j (by omega)) (fun j hj => hy j (by omega)),
        ofNat_getLsbD_eq n₁ x₁ m (by omega), ofNat_getLsbD_eq n₂ x₂ m (by omega),
        ofNat_getLsbD_eq n₁ y₁ m (by omega), ofNat_getLsbD_eq n₂ y₂ m (by omega),
        hx m (Nat.lt_succ_self m), hy m (Nat.lt_succ_self m)]

/-- Exact integer `DLCT` sum for `n`-bit modular addition `(x, y) ↦ x + y` at single-bit input
difference `Δ_x = 2^k, Δ_y = 0` and single-bit output mask `Γ = 2^m`. -/
def addDLCTSum (n k m : Nat) : Int :=
  sumFin (2 ^ n) fun x =>
    sumFin (2 ^ n) fun y =>
      pm1 (((BitVec.ofNat n x + BitVec.ofNat n y) ^^^
        (BitVec.ofNat n (x ^^^ 2 ^ k) + BitVec.ofNat n y)).getLsbD m)

/-- Exact integer `DLCT` sum for `n`-bit modular addition `(x, y) ↦ x + y` at symmetric two-input
single-bit difference `Δ_x = Δ_y = 2^k` and single-bit output mask `Γ = 2^m`. -/
def addDLCTBothSum (n k m : Nat) : Int :=
  sumFin (2 ^ n) fun x =>
    sumFin (2 ^ n) fun y =>
      pm1 (((BitVec.ofNat n x + BitVec.ofNat n y) ^^^
        (BitVec.ofNat n (x ^^^ 2 ^ k) + BitVec.ofNat n (y ^^^ 2 ^ k))).getLsbD m)

/-- Carry-difference correlation sum at bit `m` for single-input flip `Δ_x = 2^k`. -/
def carryFlipSum (m k : Nat) : Int :=
  sumFin (2 ^ m) fun x =>
    sumFin (2 ^ m) fun y =>
      pm1 (BitVec.carry m (BitVec.ofNat m x) (BitVec.ofNat m y) false !=
        BitVec.carry m (BitVec.ofNat m (x ^^^ 2 ^ k)) (BitVec.ofNat m y) false)

/-- Carry-difference correlation sum at bit `m` for symmetric two-input flip `Δ_x = Δ_y = 2^k`. -/
def carryFlipBothSum (m k : Nat) : Int :=
  sumFin (2 ^ m) fun x =>
    sumFin (2 ^ m) fun y =>
      pm1 (BitVec.carry m (BitVec.ofNat m x) (BitVec.ofNat m y) false !=
        BitVec.carry m (BitVec.ofNat m (x ^^^ 2 ^ k)) (BitVec.ofNat m (y ^^^ 2 ^ k)) false)

private theorem int_natCast_pow2 (n : Nat) : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]; rfl

private theorem carry_flip_base_zero (k : Nat) : carryFlipSum (k + 1) k = 0 := by
  unfold carryFlipSum
  rw [sumFin_pow2_succ]
  have hkk : decide (k = k) = true := by simp
  have hzero_x : ∀ x, x < 2 ^ k →
      (sumFin (2 ^ (k + 1)) fun y =>
        pm1 (BitVec.carry (k + 1) (BitVec.ofNat (k + 1) x) (BitVec.ofNat (k + 1) y) false !=
          BitVec.carry (k + 1) (BitVec.ofNat (k + 1) (x ^^^ 2 ^ k)) (BitVec.ofNat (k + 1) y) false)) = 0 := by
    intro x hx
    rw [sumFin_pow2_succ]
    have hpair : ∀ y, y < 2 ^ k →
        pm1 (BitVec.carry (k + 1) (BitVec.ofNat (k + 1) x) (BitVec.ofNat (k + 1) y) false !=
          BitVec.carry (k + 1) (BitVec.ofNat (k + 1) (x ^^^ 2 ^ k)) (BitVec.ofNat (k + 1) y) false) +
        pm1 (BitVec.carry (k + 1) (BitVec.ofNat (k + 1) x) (BitVec.ofNat (k + 1) (2 ^ k + y)) false !=
          BitVec.carry (k + 1) (BitVec.ofNat (k + 1) (x ^^^ 2 ^ k)) (BitVec.ofNat (k + 1) (2 ^ k + y)) false) = 0 := by
      intro y hy
      have hc1 : BitVec.carry k (BitVec.ofNat (k + 1) (x ^^^ 2 ^ k)) (BitVec.ofNat (k + 1) y) false =
          BitVec.carry k (BitVec.ofNat (k + 1) x) (BitVec.ofNat (k + 1) y) false := by
        apply carry_ofNat_eq_of_testBit k (by omega) (by omega)
        · intro j hj; rw [nat_xor_two_pow_testBit]; simp [show j ≠ k by omega]
        · intro _ _; rfl
      have hc2 : BitVec.carry k (BitVec.ofNat (k + 1) x) (BitVec.ofNat (k + 1) (2 ^ k + y)) false =
          BitVec.carry k (BitVec.ofNat (k + 1) x) (BitVec.ofNat (k + 1) y) false := by
        apply carry_ofNat_eq_of_testBit k (by omega) (by omega)
        · intro _ _; rfl
        · intro j hj; exact nat_add_two_pow_testBit_lt hy hj
      have hc3 : BitVec.carry k (BitVec.ofNat (k + 1) (x ^^^ 2 ^ k)) (BitVec.ofNat (k + 1) (2 ^ k + y)) false =
          BitVec.carry k (BitVec.ofNat (k + 1) x) (BitVec.ofNat (k + 1) y) false := by
        apply carry_ofNat_eq_of_testBit k (by omega) (by omega)
        · intro j hj; rw [nat_xor_two_pow_testBit]; simp [show j ≠ k by omega]
        · intro j hj; exact nat_add_two_pow_testBit_lt hy hj
      rw [BitVec.carry_succ, BitVec.carry_succ, BitVec.carry_succ, BitVec.carry_succ,
          hc1, hc2, hc3,
          ofNat_getLsbD_eq (k + 1) x k (Nat.lt_succ_self k),
          ofNat_getLsbD_eq (k + 1) (x ^^^ 2 ^ k) k (Nat.lt_succ_self k),
          ofNat_getLsbD_eq (k + 1) y k (Nat.lt_succ_self k),
          ofNat_getLsbD_eq (k + 1) (2 ^ k + y) k (Nat.lt_succ_self k),
          nat_xor_two_pow_testBit, nat_lt_two_pow_testBit_eq hx,
          nat_lt_two_pow_testBit_eq hy, nat_add_two_pow_testBit_eq hy, hkk]
      cases BitVec.carry k (BitVec.ofNat (k + 1) x) (BitVec.ofNat (k + 1) y) false <;> rfl
    rw [sumFin_congr hpair, sumFin_const]; simp
  have hzero_x2 : ∀ x, x < 2 ^ k →
      (sumFin (2 ^ (k + 1)) fun y =>
        pm1 (BitVec.carry (k + 1) (BitVec.ofNat (k + 1) (2 ^ k + x)) (BitVec.ofNat (k + 1) y) false !=
          BitVec.carry (k + 1) (BitVec.ofNat (k + 1) ((2 ^ k + x) ^^^ 2 ^ k)) (BitVec.ofNat (k + 1) y) false)) = 0 := by
    intro x hx
    rw [sumFin_pow2_succ]
    have hpair : ∀ y, y < 2 ^ k →
        pm1 (BitVec.carry (k + 1) (BitVec.ofNat (k + 1) (2 ^ k + x)) (BitVec.ofNat (k + 1) y) false !=
          BitVec.carry (k + 1) (BitVec.ofNat (k + 1) ((2 ^ k + x) ^^^ 2 ^ k)) (BitVec.ofNat (k + 1) y) false) +
        pm1 (BitVec.carry (k + 1) (BitVec.ofNat (k + 1) (2 ^ k + x)) (BitVec.ofNat (k + 1) (2 ^ k + y)) false !=
          BitVec.carry (k + 1) (BitVec.ofNat (k + 1) ((2 ^ k + x) ^^^ 2 ^ k)) (BitVec.ofNat (k + 1) (2 ^ k + y)) false) = 0 := by
      intro y hy
      have hc1 : BitVec.carry k (BitVec.ofNat (k + 1) ((2 ^ k + x) ^^^ 2 ^ k)) (BitVec.ofNat (k + 1) y) false =
          BitVec.carry k (BitVec.ofNat (k + 1) (2 ^ k + x)) (BitVec.ofNat (k + 1) y) false := by
        apply carry_ofNat_eq_of_testBit k (by omega) (by omega)
        · intro j hj; rw [nat_xor_two_pow_testBit]; simp [show j ≠ k by omega]
        · intro _ _; rfl
      have hc2 : BitVec.carry k (BitVec.ofNat (k + 1) (2 ^ k + x)) (BitVec.ofNat (k + 1) (2 ^ k + y)) false =
          BitVec.carry k (BitVec.ofNat (k + 1) (2 ^ k + x)) (BitVec.ofNat (k + 1) y) false := by
        apply carry_ofNat_eq_of_testBit k (by omega) (by omega)
        · intro _ _; rfl
        · intro j hj; exact nat_add_two_pow_testBit_lt hy hj
      have hc3 : BitVec.carry k (BitVec.ofNat (k + 1) ((2 ^ k + x) ^^^ 2 ^ k)) (BitVec.ofNat (k + 1) (2 ^ k + y)) false =
          BitVec.carry k (BitVec.ofNat (k + 1) (2 ^ k + x)) (BitVec.ofNat (k + 1) y) false := by
        apply carry_ofNat_eq_of_testBit k (by omega) (by omega)
        · intro j hj; rw [nat_xor_two_pow_testBit]; simp [show j ≠ k by omega]
        · intro j hj; exact nat_add_two_pow_testBit_lt hy hj
      rw [BitVec.carry_succ, BitVec.carry_succ, BitVec.carry_succ, BitVec.carry_succ,
          hc1, hc2, hc3,
          ofNat_getLsbD_eq (k + 1) (2 ^ k + x) k (Nat.lt_succ_self k),
          ofNat_getLsbD_eq (k + 1) ((2 ^ k + x) ^^^ 2 ^ k) k (Nat.lt_succ_self k),
          ofNat_getLsbD_eq (k + 1) y k (Nat.lt_succ_self k),
          ofNat_getLsbD_eq (k + 1) (2 ^ k + y) k (Nat.lt_succ_self k),
          nat_xor_two_pow_testBit, nat_add_two_pow_testBit_eq hx,
          nat_lt_two_pow_testBit_eq hy, nat_add_two_pow_testBit_eq hy, hkk]
      cases BitVec.carry k (BitVec.ofNat (k + 1) (2 ^ k + x)) (BitVec.ofNat (k + 1) y) false <;> rfl
    rw [sumFin_congr hpair, sumFin_const]; simp
  rw [sumFin_congr (fun x hx => by rw [hzero_x x hx, hzero_x2 x hx]), sumFin_const]
  simp

private theorem carry_flip_step {m k : Nat} (hkm : k < m) :
    carryFlipSum (m + 1) k = 2 * (2 : Int) ^ (2 * m) + 2 * carryFlipSum m k := by
  unfold carryFlipSum
  rw [sumFin_pow2_succ]
  have hinner : ∀ x, x < 2 ^ m →
      (sumFin (2 ^ (m + 1)) fun y =>
        pm1 (BitVec.carry (m + 1) (BitVec.ofNat (m + 1) x) (BitVec.ofNat (m + 1) y) false !=
          BitVec.carry (m + 1) (BitVec.ofNat (m + 1) (x ^^^ 2 ^ k)) (BitVec.ofNat (m + 1) y) false)) +
      (sumFin (2 ^ (m + 1)) fun y =>
        pm1 (BitVec.carry (m + 1) (BitVec.ofNat (m + 1) (2 ^ m + x)) (BitVec.ofNat (m + 1) y) false !=
          BitVec.carry (m + 1) (BitVec.ofNat (m + 1) ((2 ^ m + x) ^^^ 2 ^ k)) (BitVec.ofNat (m + 1) y) false)) =
      sumFin (2 ^ m) fun y =>
        2 + 2 * pm1 (BitVec.carry m (BitVec.ofNat m x) (BitVec.ofNat m y) false !=
          BitVec.carry m (BitVec.ofNat m (x ^^^ 2 ^ k)) (BitVec.ofNat m y) false) := by
    intro x hx
    rw [sumFin_pow2_succ, sumFin_pow2_succ, ← sumFin_add]
    apply sumFin_congr; intro y hy
    have hux : x ^^^ 2 ^ k < 2 ^ m :=
      Nat.lt_of_lt_of_le (Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) hkm)) (Nat.le_refl _)
    have hxor_hi : (2 ^ m + x) ^^^ 2 ^ k = 2 ^ m + (x ^^^ 2 ^ k) := nat_add_two_pow_xor_low hx hkm
    rw [hxor_hi]
    have hc_base : ∀ a b, (∀ j, j < m → Nat.testBit a j = Nat.testBit x j) →
        (∀ j, j < m → Nat.testBit b j = Nat.testBit y j) →
        BitVec.carry m (BitVec.ofNat (m + 1) a) (BitVec.ofNat (m + 1) b) false =
        BitVec.carry m (BitVec.ofNat m x) (BitVec.ofNat m y) false := fun a b ha hb =>
      carry_ofNat_eq_of_testBit m (by omega) (Nat.le_refl m) ha hb
    have hc_flip : ∀ a b, (∀ j, j < m → Nat.testBit a j = Nat.testBit (x ^^^ 2 ^ k) j) →
        (∀ j, j < m → Nat.testBit b j = Nat.testBit y j) →
        BitVec.carry m (BitVec.ofNat (m + 1) a) (BitVec.ofNat (m + 1) b) false =
        BitVec.carry m (BitVec.ofNat m (x ^^^ 2 ^ k)) (BitVec.ofNat m y) false := fun a b ha hb =>
      carry_ofNat_eq_of_testBit m (by omega) (Nat.le_refl m) ha hb
    rw [BitVec.carry_succ, BitVec.carry_succ, BitVec.carry_succ, BitVec.carry_succ,
        BitVec.carry_succ, BitVec.carry_succ, BitVec.carry_succ, BitVec.carry_succ,
        hc_base x y (fun _ _ => rfl) (fun _ _ => rfl),
        hc_flip (x ^^^ 2 ^ k) y (fun _ _ => rfl) (fun _ _ => rfl),
        hc_base x (2 ^ m + y) (fun _ _ => rfl) (fun j hj => nat_add_two_pow_testBit_lt hy hj),
        hc_flip (x ^^^ 2 ^ k) (2 ^ m + y) (fun _ _ => rfl) (fun j hj => nat_add_two_pow_testBit_lt hy hj),
        hc_base (2 ^ m + x) y (fun j hj => nat_add_two_pow_testBit_lt hx hj) (fun _ _ => rfl),
        hc_flip (2 ^ m + (x ^^^ 2 ^ k)) y (fun j hj => nat_add_two_pow_testBit_lt hux hj) (fun _ _ => rfl),
        hc_base (2 ^ m + x) (2 ^ m + y) (fun j hj => nat_add_two_pow_testBit_lt hx hj) (fun j hj => nat_add_two_pow_testBit_lt hy hj),
        hc_flip (2 ^ m + (x ^^^ 2 ^ k)) (2 ^ m + y) (fun j hj => nat_add_two_pow_testBit_lt hux hj) (fun j hj => nat_add_two_pow_testBit_lt hy hj),
        ofNat_getLsbD_eq (m + 1) x m (Nat.lt_succ_self m),
        ofNat_getLsbD_eq (m + 1) (x ^^^ 2 ^ k) m (Nat.lt_succ_self m),
        ofNat_getLsbD_eq (m + 1) y m (Nat.lt_succ_self m),
        ofNat_getLsbD_eq (m + 1) (2 ^ m + x) m (Nat.lt_succ_self m),
        ofNat_getLsbD_eq (m + 1) (2 ^ m + (x ^^^ 2 ^ k)) m (Nat.lt_succ_self m),
        ofNat_getLsbD_eq (m + 1) (2 ^ m + y) m (Nat.lt_succ_self m),
        nat_lt_two_pow_testBit_eq hx, nat_lt_two_pow_testBit_eq hux, nat_lt_two_pow_testBit_eq hy,
        nat_add_two_pow_testBit_eq hx, nat_add_two_pow_testBit_eq hux, nat_add_two_pow_testBit_eq hy]
    cases BitVec.carry m (BitVec.ofNat m x) (BitVec.ofNat m y) false <;>
      cases BitVec.carry m (BitVec.ofNat m (x ^^^ 2 ^ k)) (BitVec.ofNat m y) false <;> rfl
  rw [sumFin_congr hinner]
  have hsum : (sumFin (2 ^ m) fun x => sumFin (2 ^ m) fun y =>
        2 + 2 * pm1 (BitVec.carry m (BitVec.ofNat m x) (BitVec.ofNat m y) false !=
          BitVec.carry m (BitVec.ofNat m (x ^^^ 2 ^ k)) (BitVec.ofNat m y) false)) =
      (sumFin (2 ^ m) fun _ => sumFin (2 ^ m) fun _ => (2 : Int)) +
      2 * (sumFin (2 ^ m) fun x => sumFin (2 ^ m) fun y =>
        pm1 (BitVec.carry m (BitVec.ofNat m x) (BitVec.ofNat m y) false !=
          BitVec.carry m (BitVec.ofNat m (x ^^^ 2 ^ k)) (BitVec.ofNat m y) false)) := by
    rw [← sumFin_mul_left, ← sumFin_add]
    apply sumFin_congr; intro x _
    rw [← sumFin_mul_left, ← sumFin_add]
  rw [hsum, sumFin_const, sumFin_const]
  have hpow : ((2 ^ m : Nat) : Int) * (((2 ^ m : Nat) : Int) * 2) = 2 * (2 : Int) ^ (2 * m) := by
    rw [int_natCast_pow2 m, show 2 * m = m + m by omega, Int.pow_add]
    ac_rfl
  rw [hpow]

private theorem carryFlipSum_closed (m k : Nat) (hkm : k < m) :
    carryFlipSum m k = (2 : Int) ^ (2 * m) - (2 : Int) ^ (m + k + 1) := by
  induction m with
  | zero => omega
  | succ r ih =>
    by_cases heq : r = k
    · subst heq
      rw [carry_flip_base_zero, show 2 * (r + 1) = r + 1 + r + 1 by omega]
      omega
    · have hkr : k < r := by omega
      rw [carry_flip_step hkr, ih hkr]
      have h1 : (2 : Int) ^ (2 * (r + 1)) = 4 * (2 : Int) ^ (2 * r) := by
        rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, Int.pow_succ, Int.pow_succ]; omega
      have h2 : (2 : Int) ^ (r + 1 + k + 1) = 2 * (2 : Int) ^ (r + k + 1) := by
        rw [show r + 1 + k + 1 = (r + k + 1) + 1 by omega, Int.pow_succ]; omega
      omega

private theorem addDLCTSum_lift {r k m : Nat} (hkr : k < r) (hmr : m < r) :
    addDLCTSum (r + 1) k m = 4 * addDLCTSum r k m := by
  unfold addDLCTSum
  rw [sumFin_pow2_succ]
  have hrow : ∀ x, x < 2 ^ r →
      (sumFin (2 ^ (r + 1)) fun y =>
        pm1 (((BitVec.ofNat (r + 1) x + BitVec.ofNat (r + 1) y) ^^^
          (BitVec.ofNat (r + 1) (x ^^^ 2 ^ k) + BitVec.ofNat (r + 1) y)).getLsbD m)) +
      (sumFin (2 ^ (r + 1)) fun y =>
        pm1 (((BitVec.ofNat (r + 1) (2 ^ r + x) + BitVec.ofNat (r + 1) y) ^^^
          (BitVec.ofNat (r + 1) ((2 ^ r + x) ^^^ 2 ^ k) + BitVec.ofNat (r + 1) y)).getLsbD m)) =
      4 * (sumFin (2 ^ r) fun y =>
        pm1 (((BitVec.ofNat r x + BitVec.ofNat r y) ^^^
          (BitVec.ofNat r (x ^^^ 2 ^ k) + BitVec.ofNat r y)).getLsbD m)) := by
    intro x hx
    rw [sumFin_pow2_succ, sumFin_pow2_succ, ← sumFin_add, ← sumFin_mul_left]
    apply sumFin_congr; intro y hy
    have hux : x ^^^ 2 ^ k < 2 ^ r :=
      Nat.lt_of_lt_of_le (Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) hkr)) (Nat.le_refl _)
    rw [nat_add_two_pow_xor_low hx hkr]
    have hbit : ∀ a b, (∀ j, j ≤ m → Nat.testBit a j = Nat.testBit x j) →
        (∀ j, j ≤ m → Nat.testBit b j = Nat.testBit y j) →
        (BitVec.ofNat (r + 1) a + BitVec.ofNat (r + 1) b).getLsbD m =
        (BitVec.ofNat r x + BitVec.ofNat r y).getLsbD m := by
      intro a b ha hb
      rw [BitVec.getLsbD_add (by omega), BitVec.getLsbD_add hmr,
          ofNat_getLsbD_eq (r + 1) a m (by omega), ofNat_getLsbD_eq r x m hmr,
          ofNat_getLsbD_eq (r + 1) b m (by omega), ofNat_getLsbD_eq r y m hmr,
          ha m (Nat.le_refl m), hb m (Nat.le_refl m),
          carry_ofNat_eq_of_testBit (n₁ := r + 1) (n₂ := r) m (by omega) (by omega)
            (fun j hj => ha j (by omega)) (fun j hj => hb j (by omega))]
    have hbitF : ∀ a b, (∀ j, j ≤ m → Nat.testBit a j = Nat.testBit (x ^^^ 2 ^ k) j) →
        (∀ j, j ≤ m → Nat.testBit b j = Nat.testBit y j) →
        (BitVec.ofNat (r + 1) a + BitVec.ofNat (r + 1) b).getLsbD m =
        (BitVec.ofNat r (x ^^^ 2 ^ k) + BitVec.ofNat r y).getLsbD m := by
      intro a b ha hb
      rw [BitVec.getLsbD_add (by omega), BitVec.getLsbD_add hmr,
          ofNat_getLsbD_eq (r + 1) a m (by omega), ofNat_getLsbD_eq r (x ^^^ 2 ^ k) m hmr,
          ofNat_getLsbD_eq (r + 1) b m (by omega), ofNat_getLsbD_eq r y m hmr,
          ha m (Nat.le_refl m), hb m (Nat.le_refl m),
          carry_ofNat_eq_of_testBit (n₁ := r + 1) (n₂ := r) m (by omega) (by omega)
            (fun j hj => ha j (by omega)) (fun j hj => hb j (by omega))]
    simp only [BitVec.getLsbD_xor,
      hbit x y (fun _ _ => rfl) (fun _ _ => rfl),
      hbitF (x ^^^ 2 ^ k) y (fun _ _ => rfl) (fun _ _ => rfl),
      hbit x (2 ^ r + y) (fun _ _ => rfl) (fun j hj => nat_add_two_pow_testBit_lt hy (by omega)),
      hbitF (x ^^^ 2 ^ k) (2 ^ r + y) (fun _ _ => rfl) (fun j hj => nat_add_two_pow_testBit_lt hy (by omega)),
      hbit (2 ^ r + x) y (fun j hj => nat_add_two_pow_testBit_lt hx (by omega)) (fun _ _ => rfl),
      hbitF (2 ^ r + (x ^^^ 2 ^ k)) y (fun j hj => nat_add_two_pow_testBit_lt hux (by omega)) (fun _ _ => rfl),
      hbit (2 ^ r + x) (2 ^ r + y) (fun j hj => nat_add_two_pow_testBit_lt hx (by omega))
        (fun j hj => nat_add_two_pow_testBit_lt hy (by omega)),
      hbitF (2 ^ r + (x ^^^ 2 ^ k)) (2 ^ r + y) (fun j hj => nat_add_two_pow_testBit_lt hux (by omega))
        (fun j hj => nat_add_two_pow_testBit_lt hy (by omega))]
    omega
  rw [sumFin_congr hrow, sumFin_mul_left]

private theorem addDLCTSum_eq_four_carryFlip {k m : Nat} (hkm : k < m) :
    addDLCTSum (m + 1) k m = 4 * carryFlipSum m k := by
  unfold addDLCTSum carryFlipSum
  rw [sumFin_pow2_succ]
  have hrow : ∀ x, x < 2 ^ m →
      (sumFin (2 ^ (m + 1)) fun y =>
        pm1 (((BitVec.ofNat (m + 1) x + BitVec.ofNat (m + 1) y) ^^^
          (BitVec.ofNat (m + 1) (x ^^^ 2 ^ k) + BitVec.ofNat (m + 1) y)).getLsbD m)) +
      (sumFin (2 ^ (m + 1)) fun y =>
        pm1 (((BitVec.ofNat (m + 1) (2 ^ m + x) + BitVec.ofNat (m + 1) y) ^^^
          (BitVec.ofNat (m + 1) ((2 ^ m + x) ^^^ 2 ^ k) + BitVec.ofNat (m + 1) y)).getLsbD m)) =
      4 * (sumFin (2 ^ m) fun y =>
        pm1 (BitVec.carry m (BitVec.ofNat m x) (BitVec.ofNat m y) false !=
          BitVec.carry m (BitVec.ofNat m (x ^^^ 2 ^ k)) (BitVec.ofNat m y) false)) := by
    intro x hx
    rw [sumFin_pow2_succ, sumFin_pow2_succ, ← sumFin_add, ← sumFin_mul_left]
    apply sumFin_congr; intro y hy
    have hux : x ^^^ 2 ^ k < 2 ^ m :=
      Nat.lt_of_lt_of_le (Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) hkm)) (Nat.le_refl _)
    have hbit_eq : ∀ a b,
        ((BitVec.ofNat (m + 1) a + BitVec.ofNat (m + 1) b) ^^^
          (BitVec.ofNat (m + 1) (a ^^^ 2 ^ k) + BitVec.ofNat (m + 1) b)).getLsbD m =
        (BitVec.carry m (BitVec.ofNat (m + 1) a) (BitVec.ofNat (m + 1) b) false !=
          BitVec.carry m (BitVec.ofNat (m + 1) (a ^^^ 2 ^ k)) (BitVec.ofNat (m + 1) b) false) := by
      intro a b
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_add (Nat.lt_succ_self m),
          BitVec.getLsbD_add (Nat.lt_succ_self m),
          ofNat_getLsbD_eq (m + 1) a m (Nat.lt_succ_self m),
          ofNat_getLsbD_eq (m + 1) (a ^^^ 2 ^ k) m (Nat.lt_succ_self m),
          nat_xor_two_pow_testBit, show decide (m = k) = false by simp [show m ≠ k by omega]]
      cases Nat.testBit a m <;> cases (BitVec.ofNat (m + 1) b).getLsbD m <;>
        cases BitVec.carry m (BitVec.ofNat (m + 1) a) (BitVec.ofNat (m + 1) b) false <;>
        cases BitVec.carry m (BitVec.ofNat (m + 1) (a ^^^ 2 ^ k)) (BitVec.ofNat (m + 1) b) false <;> rfl
    rw [hbit_eq x y, hbit_eq x (2 ^ m + y), hbit_eq (2 ^ m + x) y, hbit_eq (2 ^ m + x) (2 ^ m + y),
        nat_add_two_pow_xor_low hx hkm]
    have hc_base : ∀ a b, (∀ j, j < m → Nat.testBit a j = Nat.testBit x j) →
        (∀ j, j < m → Nat.testBit b j = Nat.testBit y j) →
        BitVec.carry m (BitVec.ofNat (m + 1) a) (BitVec.ofNat (m + 1) b) false =
        BitVec.carry m (BitVec.ofNat m x) (BitVec.ofNat m y) false := fun a b ha hb =>
      carry_ofNat_eq_of_testBit m (by omega) (Nat.le_refl m) ha hb
    have hc_flip : ∀ a b, (∀ j, j < m → Nat.testBit a j = Nat.testBit (x ^^^ 2 ^ k) j) →
        (∀ j, j < m → Nat.testBit b j = Nat.testBit y j) →
        BitVec.carry m (BitVec.ofNat (m + 1) a) (BitVec.ofNat (m + 1) b) false =
        BitVec.carry m (BitVec.ofNat m (x ^^^ 2 ^ k)) (BitVec.ofNat m y) false := fun a b ha hb =>
      carry_ofNat_eq_of_testBit m (by omega) (Nat.le_refl m) ha hb
    rw [hc_base x y (fun _ _ => rfl) (fun _ _ => rfl),
        hc_flip (x ^^^ 2 ^ k) y (fun _ _ => rfl) (fun _ _ => rfl),
        hc_base x (2 ^ m + y) (fun _ _ => rfl) (fun j hj => nat_add_two_pow_testBit_lt hy hj),
        hc_flip (x ^^^ 2 ^ k) (2 ^ m + y) (fun _ _ => rfl) (fun j hj => nat_add_two_pow_testBit_lt hy hj),
        hc_base (2 ^ m + x) y (fun j hj => nat_add_two_pow_testBit_lt hx hj) (fun _ _ => rfl),
        hc_flip (2 ^ m + (x ^^^ 2 ^ k)) y (fun j hj => nat_add_two_pow_testBit_lt hux hj) (fun _ _ => rfl),
        hc_base (2 ^ m + x) (2 ^ m + y) (fun j hj => nat_add_two_pow_testBit_lt hx hj)
          (fun j hj => nat_add_two_pow_testBit_lt hy hj),
        hc_flip (2 ^ m + (x ^^^ 2 ^ k)) (2 ^ m + y) (fun j hj => nat_add_two_pow_testBit_lt hux hj)
          (fun j hj => nat_add_two_pow_testBit_lt hy hj)]
    omega
  rw [sumFin_congr hrow, sumFin_mul_left]

/-- **EXACT CLOSED-FORM `DLCT` OF `n`-BIT MODULAR ADDITION (ALL `n, k, m`, INCLUDING `n = 32`!)**:
For single-bit input difference `Δ_x = 2^k` and output mask `Γ = 2^m`:
1. `m < k` $\implies$ `addDLCTSum n k m = +(2^(2n))` (`DLCT = +1`, 100% deterministic preservation);
2. `m = k` $\implies$ `addDLCTSum n k k = -(2^(2n))` (`DLCT = -1`, 100% deterministic flip);
3. `m = k + 1` $\implies$ **`addDLCTSum n k (k + 1) = 0`** (**EXACT ZERO-CORRELATION!**);
4. `k < m < n` $\implies$ `addDLCTSum n k m = 2^(2n) - 2^(2n + k + 1 - m)` (exact `DLCT = 1 - 2^{-(m - k - 1)}`)! -/
theorem add_dlct_exact (n k m : Nat) (hk : k < n) (hm : m < n) :
    (m < k → addDLCTSum n k m = (2 : Int) ^ (2 * n)) ∧
    (m = k → addDLCTSum n k m = -((2 : Int) ^ (2 * n))) ∧
    (m = k + 1 → addDLCTSum n k m = 0) ∧
    (k < m → addDLCTSum n k m = (2 : Int) ^ (2 * n) - (2 : Int) ^ (2 * n + k + 1 - m)) := by
  have hlow : ∀ (hm_lt : m < k), addDLCTSum n k m = (2 : Int) ^ (2 * n) := by
    intro hm_lt
    unfold addDLCTSum
    have hterm : ∀ x, x < 2 ^ n → (sumFin (2 ^ n) fun y =>
        pm1 (((BitVec.ofNat n x + BitVec.ofNat n y) ^^^
          (BitVec.ofNat n (x ^^^ 2 ^ k) + BitVec.ofNat n y)).getLsbD m)) = (2 : Int) ^ n := by
      intro x _
      have hy : ∀ y, y < 2 ^ n →
          pm1 (((BitVec.ofNat n x + BitVec.ofNat n y) ^^^
            (BitVec.ofNat n (x ^^^ 2 ^ k) + BitVec.ofNat n y)).getLsbD m) = 1 := by
        intro y _
        have hc : BitVec.carry m (BitVec.ofNat n (x ^^^ 2 ^ k)) (BitVec.ofNat n y) false =
            BitVec.carry m (BitVec.ofNat n x) (BitVec.ofNat n y) false := by
          apply carry_ofNat_eq_of_testBit m (by omega) (by omega)
          · intro j hj; rw [nat_xor_two_pow_testBit]; simp [show j ≠ k by omega]
          · intro _ _; rfl
        rw [BitVec.getLsbD_xor, BitVec.getLsbD_add hm, BitVec.getLsbD_add hm, hc,
            ofNat_getLsbD_eq n x m hm, ofNat_getLsbD_eq n (x ^^^ 2 ^ k) m hm,
            nat_xor_two_pow_testBit, show decide (m = k) = false by simp [show m ≠ k by omega]]
        simp [pm1]
      rw [sumFin_congr hy, sumFin_const, Int.mul_one, int_natCast_pow2]
    rw [sumFin_congr hterm, sumFin_const, int_natCast_pow2, show 2 * n = n + n by omega, Int.pow_add]
  have heq : ∀ (hm_eq : m = k), addDLCTSum n k m = -((2 : Int) ^ (2 * n)) := by
    intro hm_eq
    subst hm_eq
    unfold addDLCTSum
    have hmm : decide (m = m) = true := by simp
    have hterm : ∀ x, x < 2 ^ n → (sumFin (2 ^ n) fun y =>
        pm1 (((BitVec.ofNat n x + BitVec.ofNat n y) ^^^
          (BitVec.ofNat n (x ^^^ 2 ^ m) + BitVec.ofNat n y)).getLsbD m)) = -((2 : Int) ^ n) := by
      intro x _
      have hy : ∀ y, y < 2 ^ n →
          pm1 (((BitVec.ofNat n x + BitVec.ofNat n y) ^^^
            (BitVec.ofNat n (x ^^^ 2 ^ m) + BitVec.ofNat n y)).getLsbD m) = -1 := by
        intro y _
        have hc : BitVec.carry m (BitVec.ofNat n (x ^^^ 2 ^ m)) (BitVec.ofNat n y) false =
            BitVec.carry m (BitVec.ofNat n x) (BitVec.ofNat n y) false := by
          apply carry_ofNat_eq_of_testBit m (by omega) (by omega)
          · intro j hj; rw [nat_xor_two_pow_testBit]; simp [show j ≠ m by omega]
          · intro _ _; rfl
        rw [BitVec.getLsbD_xor, BitVec.getLsbD_add hm, BitVec.getLsbD_add hm, hc,
            ofNat_getLsbD_eq n x m hm, ofNat_getLsbD_eq n (x ^^^ 2 ^ m) m hm,
            nat_xor_two_pow_testBit, hmm]
        cases Nat.testBit x m <;> cases (BitVec.ofNat n y).getLsbD m <;>
          cases BitVec.carry m (BitVec.ofNat n x) (BitVec.ofNat n y) false <;> rfl
      rw [sumFin_congr hy, sumFin_const, int_natCast_pow2]; omega
    rw [sumFin_congr hterm, sumFin_const, int_natCast_pow2, Int.mul_neg,
        show 2 * n = n + n by omega, Int.pow_add]
  have hgt : ∀ (hkm : k < m), addDLCTSum n k m = (2 : Int) ^ (2 * n) - (2 : Int) ^ (2 * n + k + 1 - m) := by
    intro hkm
    have hind : ∀ d : Nat, addDLCTSum (m + 1 + d) k m =
        (2 : Int) ^ (2 * (m + 1 + d)) - (2 : Int) ^ (2 * (m + 1 + d) + k + 1 - m) := by
      intro d
      induction d with
      | zero =>
        rw [Nat.add_zero, addDLCTSum_eq_four_carryFlip hkm, carryFlipSum_closed m k hkm]
        have h1 : (2 : Int) ^ (2 * (m + 1)) = 4 * (2 : Int) ^ (2 * m) := by
          rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Int.pow_succ, Int.pow_succ]; omega
        have h2 : (2 : Int) ^ (2 * (m + 1) + k + 1 - m) = 4 * (2 : Int) ^ (m + k + 1) := by
          rw [show 2 * (m + 1) + k + 1 - m = (m + k + 1) + 1 + 1 by omega, Int.pow_succ, Int.pow_succ]; omega
        omega
      | succ d ih =>
        rw [show m + 1 + (d + 1) = (m + 1 + d) + 1 by omega,
            addDLCTSum_lift (by omega) (by omega), ih]
        have h1 : (2 : Int) ^ (2 * (m + 1 + d + 1)) = 4 * (2 : Int) ^ (2 * (m + 1 + d)) := by
          rw [show 2 * (m + 1 + d + 1) = 2 * (m + 1 + d) + 1 + 1 by omega, Int.pow_succ, Int.pow_succ]; omega
        have h2 : (2 : Int) ^ (2 * (m + 1 + d + 1) + k + 1 - m) =
            4 * (2 : Int) ^ (2 * (m + 1 + d) + k + 1 - m) := by
          rw [show 2 * (m + 1 + d + 1) + k + 1 - m = (2 * (m + 1 + d) + k + 1 - m) + 1 + 1 by omega,
              Int.pow_succ, Int.pow_succ]; omega
        omega
    have hnd : n = m + 1 + (n - (m + 1)) := by omega
    rw [hnd]
    exact hind (n - (m + 1))
  refine ⟨hlow, heq, ?_, hgt⟩
  intro hm1
  have h := hgt (by omega)
  rw [hm1] at h ⊢
  rw [show 2 * n + k + 1 - (k + 1) = 2 * n by omega] at h
  omega

/-- Exact 32-bit SHA-256 specialization of `add_dlct_exact` (`n = 32`). -/
theorem add_dlct_32_zero_corr (k : Nat) (hk : k < 31) :
    addDLCTSum 32 k (k + 1) = 0 :=
  (add_dlct_exact 32 k (k + 1) (by omega) (by omega)).2.2.1 rfl

private theorem carryFlipBoth_base_zero (k : Nat) : carryFlipBothSum (k + 1) k = 0 := by
  unfold carryFlipBothSum
  rw [sumFin_pow2_succ]
  have hkk : decide (k = k) = true := by simp
  have hzero_x : ∀ x, x < 2 ^ k →
      (sumFin (2 ^ (k + 1)) fun y =>
        pm1 (BitVec.carry (k + 1) (BitVec.ofNat (k + 1) x) (BitVec.ofNat (k + 1) y) false !=
          BitVec.carry (k + 1) (BitVec.ofNat (k + 1) (x ^^^ 2 ^ k)) (BitVec.ofNat (k + 1) (y ^^^ 2 ^ k)) false)) = 0 := by
    intro x hx
    rw [sumFin_pow2_succ]
    have hpair : ∀ y, y < 2 ^ k →
        pm1 (BitVec.carry (k + 1) (BitVec.ofNat (k + 1) x) (BitVec.ofNat (k + 1) y) false !=
          BitVec.carry (k + 1) (BitVec.ofNat (k + 1) (x ^^^ 2 ^ k)) (BitVec.ofNat (k + 1) (y ^^^ 2 ^ k)) false) +
        pm1 (BitVec.carry (k + 1) (BitVec.ofNat (k + 1) x) (BitVec.ofNat (k + 1) (2 ^ k + y)) false !=
          BitVec.carry (k + 1) (BitVec.ofNat (k + 1) (x ^^^ 2 ^ k)) (BitVec.ofNat (k + 1) ((2 ^ k + y) ^^^ 2 ^ k)) false) = 0 := by
      intro y hy
      have hc1 : BitVec.carry k (BitVec.ofNat (k + 1) (x ^^^ 2 ^ k)) (BitVec.ofNat (k + 1) (y ^^^ 2 ^ k)) false =
          BitVec.carry k (BitVec.ofNat (k + 1) x) (BitVec.ofNat (k + 1) y) false := by
        apply carry_ofNat_eq_of_testBit k (by omega) (by omega)
        · intro j hj; rw [nat_xor_two_pow_testBit]; simp [show j ≠ k by omega]
        · intro j hj; rw [nat_xor_two_pow_testBit]; simp [show j ≠ k by omega]
      have hc2 : BitVec.carry k (BitVec.ofNat (k + 1) x) (BitVec.ofNat (k + 1) (2 ^ k + y)) false =
          BitVec.carry k (BitVec.ofNat (k + 1) x) (BitVec.ofNat (k + 1) y) false := by
        apply carry_ofNat_eq_of_testBit k (by omega) (by omega)
        · intro _ _; rfl
        · intro j hj; exact nat_add_two_pow_testBit_lt hy hj
      have hc3 : BitVec.carry k (BitVec.ofNat (k + 1) (x ^^^ 2 ^ k)) (BitVec.ofNat (k + 1) ((2 ^ k + y) ^^^ 2 ^ k)) false =
          BitVec.carry k (BitVec.ofNat (k + 1) x) (BitVec.ofNat (k + 1) y) false := by
        apply carry_ofNat_eq_of_testBit k (by omega) (by omega)
        · intro j hj; rw [nat_xor_two_pow_testBit]; simp [show j ≠ k by omega]
        · intro j hj; rw [nat_xor_two_pow_testBit, nat_add_two_pow_testBit_lt hy hj]; simp [show j ≠ k by omega]
      rw [BitVec.carry_succ, BitVec.carry_succ, BitVec.carry_succ, BitVec.carry_succ,
          hc1, hc2, hc3,
          ofNat_getLsbD_eq (k + 1) x k (Nat.lt_succ_self k),
          ofNat_getLsbD_eq (k + 1) (x ^^^ 2 ^ k) k (Nat.lt_succ_self k),
          ofNat_getLsbD_eq (k + 1) y k (Nat.lt_succ_self k),
          ofNat_getLsbD_eq (k + 1) (y ^^^ 2 ^ k) k (Nat.lt_succ_self k),
          ofNat_getLsbD_eq (k + 1) (2 ^ k + y) k (Nat.lt_succ_self k),
          ofNat_getLsbD_eq (k + 1) ((2 ^ k + y) ^^^ 2 ^ k) k (Nat.lt_succ_self k),
          nat_xor_two_pow_testBit, nat_xor_two_pow_testBit, nat_xor_two_pow_testBit,
          nat_lt_two_pow_testBit_eq hx, nat_lt_two_pow_testBit_eq hy,
          nat_add_two_pow_testBit_eq hy, hkk]
      cases BitVec.carry k (BitVec.ofNat (k + 1) x) (BitVec.ofNat (k + 1) y) false <;> rfl
    rw [sumFin_congr hpair, sumFin_const]; simp
  have hzero_x2 : ∀ x, x < 2 ^ k →
      (sumFin (2 ^ (k + 1)) fun y =>
        pm1 (BitVec.carry (k + 1) (BitVec.ofNat (k + 1) (2 ^ k + x)) (BitVec.ofNat (k + 1) y) false !=
          BitVec.carry (k + 1) (BitVec.ofNat (k + 1) ((2 ^ k + x) ^^^ 2 ^ k)) (BitVec.ofNat (k + 1) (y ^^^ 2 ^ k)) false)) = 0 := by
    intro x hx
    rw [sumFin_pow2_succ]
    have hpair : ∀ y, y < 2 ^ k →
        pm1 (BitVec.carry (k + 1) (BitVec.ofNat (k + 1) (2 ^ k + x)) (BitVec.ofNat (k + 1) y) false !=
          BitVec.carry (k + 1) (BitVec.ofNat (k + 1) ((2 ^ k + x) ^^^ 2 ^ k)) (BitVec.ofNat (k + 1) (y ^^^ 2 ^ k)) false) +
        pm1 (BitVec.carry (k + 1) (BitVec.ofNat (k + 1) (2 ^ k + x)) (BitVec.ofNat (k + 1) (2 ^ k + y)) false !=
          BitVec.carry (k + 1) (BitVec.ofNat (k + 1) ((2 ^ k + x) ^^^ 2 ^ k)) (BitVec.ofNat (k + 1) ((2 ^ k + y) ^^^ 2 ^ k)) false) = 0 := by
      intro y hy
      have hc1 : BitVec.carry k (BitVec.ofNat (k + 1) ((2 ^ k + x) ^^^ 2 ^ k)) (BitVec.ofNat (k + 1) (y ^^^ 2 ^ k)) false =
          BitVec.carry k (BitVec.ofNat (k + 1) (2 ^ k + x)) (BitVec.ofNat (k + 1) y) false := by
        apply carry_ofNat_eq_of_testBit k (by omega) (by omega)
        · intro j hj; rw [nat_xor_two_pow_testBit]; simp [show j ≠ k by omega]
        · intro j hj; rw [nat_xor_two_pow_testBit]; simp [show j ≠ k by omega]
      have hc2 : BitVec.carry k (BitVec.ofNat (k + 1) (2 ^ k + x)) (BitVec.ofNat (k + 1) (2 ^ k + y)) false =
          BitVec.carry k (BitVec.ofNat (k + 1) (2 ^ k + x)) (BitVec.ofNat (k + 1) y) false := by
        apply carry_ofNat_eq_of_testBit k (by omega) (by omega)
        · intro _ _; rfl
        · intro j hj; exact nat_add_two_pow_testBit_lt hy hj
      have hc3 : BitVec.carry k (BitVec.ofNat (k + 1) ((2 ^ k + x) ^^^ 2 ^ k)) (BitVec.ofNat (k + 1) ((2 ^ k + y) ^^^ 2 ^ k)) false =
          BitVec.carry k (BitVec.ofNat (k + 1) (2 ^ k + x)) (BitVec.ofNat (k + 1) y) false := by
        apply carry_ofNat_eq_of_testBit k (by omega) (by omega)
        · intro j hj; rw [nat_xor_two_pow_testBit]; simp [show j ≠ k by omega]
        · intro j hj; rw [nat_xor_two_pow_testBit, nat_add_two_pow_testBit_lt hy hj]; simp [show j ≠ k by omega]
      rw [BitVec.carry_succ, BitVec.carry_succ, BitVec.carry_succ, BitVec.carry_succ,
          hc1, hc2, hc3,
          ofNat_getLsbD_eq (k + 1) (2 ^ k + x) k (Nat.lt_succ_self k),
          ofNat_getLsbD_eq (k + 1) ((2 ^ k + x) ^^^ 2 ^ k) k (Nat.lt_succ_self k),
          ofNat_getLsbD_eq (k + 1) y k (Nat.lt_succ_self k),
          ofNat_getLsbD_eq (k + 1) (y ^^^ 2 ^ k) k (Nat.lt_succ_self k),
          ofNat_getLsbD_eq (k + 1) (2 ^ k + y) k (Nat.lt_succ_self k),
          ofNat_getLsbD_eq (k + 1) ((2 ^ k + y) ^^^ 2 ^ k) k (Nat.lt_succ_self k),
          nat_xor_two_pow_testBit, nat_xor_two_pow_testBit, nat_xor_two_pow_testBit,
          nat_add_two_pow_testBit_eq hx, nat_lt_two_pow_testBit_eq hy,
          nat_add_two_pow_testBit_eq hy, hkk]
      cases BitVec.carry k (BitVec.ofNat (k + 1) (2 ^ k + x)) (BitVec.ofNat (k + 1) y) false <;> rfl
    rw [sumFin_congr hpair, sumFin_const]; simp
  rw [sumFin_congr (fun x hx => by rw [hzero_x x hx, hzero_x2 x hx]), sumFin_const]
  simp

private theorem carryFlipBoth_step {m k : Nat} (hkm : k < m) :
    carryFlipBothSum (m + 1) k = 2 * (2 : Int) ^ (2 * m) + 2 * carryFlipBothSum m k := by
  unfold carryFlipBothSum
  rw [sumFin_pow2_succ]
  have hinner : ∀ x, x < 2 ^ m →
      (sumFin (2 ^ (m + 1)) fun y =>
        pm1 (BitVec.carry (m + 1) (BitVec.ofNat (m + 1) x) (BitVec.ofNat (m + 1) y) false !=
          BitVec.carry (m + 1) (BitVec.ofNat (m + 1) (x ^^^ 2 ^ k)) (BitVec.ofNat (m + 1) (y ^^^ 2 ^ k)) false)) +
      (sumFin (2 ^ (m + 1)) fun y =>
        pm1 (BitVec.carry (m + 1) (BitVec.ofNat (m + 1) (2 ^ m + x)) (BitVec.ofNat (m + 1) y) false !=
          BitVec.carry (m + 1) (BitVec.ofNat (m + 1) ((2 ^ m + x) ^^^ 2 ^ k)) (BitVec.ofNat (m + 1) (y ^^^ 2 ^ k)) false)) =
      sumFin (2 ^ m) fun y =>
        2 + 2 * pm1 (BitVec.carry m (BitVec.ofNat m x) (BitVec.ofNat m y) false !=
          BitVec.carry m (BitVec.ofNat m (x ^^^ 2 ^ k)) (BitVec.ofNat m (y ^^^ 2 ^ k)) false) := by
    intro x hx
    rw [sumFin_pow2_succ, sumFin_pow2_succ, ← sumFin_add]
    apply sumFin_congr; intro y hy
    have hux : x ^^^ 2 ^ k < 2 ^ m :=
      Nat.lt_of_lt_of_le (Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) hkm)) (Nat.le_refl _)
    have huy : y ^^^ 2 ^ k < 2 ^ m :=
      Nat.lt_of_lt_of_le (Nat.xor_lt_two_pow hy (Nat.pow_lt_pow_right (by decide) hkm)) (Nat.le_refl _)
    rw [nat_add_two_pow_xor_low hx hkm, nat_add_two_pow_xor_low hy hkm]
    have hc_base : ∀ a b, (∀ j, j < m → Nat.testBit a j = Nat.testBit x j) →
        (∀ j, j < m → Nat.testBit b j = Nat.testBit y j) →
        BitVec.carry m (BitVec.ofNat (m + 1) a) (BitVec.ofNat (m + 1) b) false =
        BitVec.carry m (BitVec.ofNat m x) (BitVec.ofNat m y) false := fun a b ha hb =>
      carry_ofNat_eq_of_testBit m (by omega) (Nat.le_refl m) ha hb
    have hc_flip : ∀ a b, (∀ j, j < m → Nat.testBit a j = Nat.testBit (x ^^^ 2 ^ k) j) →
        (∀ j, j < m → Nat.testBit b j = Nat.testBit (y ^^^ 2 ^ k) j) →
        BitVec.carry m (BitVec.ofNat (m + 1) a) (BitVec.ofNat (m + 1) b) false =
        BitVec.carry m (BitVec.ofNat m (x ^^^ 2 ^ k)) (BitVec.ofNat m (y ^^^ 2 ^ k)) false := fun a b ha hb =>
      carry_ofNat_eq_of_testBit m (by omega) (Nat.le_refl m) ha hb
    rw [BitVec.carry_succ, BitVec.carry_succ, BitVec.carry_succ, BitVec.carry_succ,
        BitVec.carry_succ, BitVec.carry_succ, BitVec.carry_succ, BitVec.carry_succ,
        hc_base x y (fun _ _ => rfl) (fun _ _ => rfl),
        hc_flip (x ^^^ 2 ^ k) (y ^^^ 2 ^ k) (fun _ _ => rfl) (fun _ _ => rfl),
        hc_base x (2 ^ m + y) (fun _ _ => rfl) (fun j hj => nat_add_two_pow_testBit_lt hy hj),
        hc_flip (x ^^^ 2 ^ k) (2 ^ m + (y ^^^ 2 ^ k)) (fun _ _ => rfl) (fun j hj => nat_add_two_pow_testBit_lt huy hj),
        hc_base (2 ^ m + x) y (fun j hj => nat_add_two_pow_testBit_lt hx hj) (fun _ _ => rfl),
        hc_flip (2 ^ m + (x ^^^ 2 ^ k)) (y ^^^ 2 ^ k) (fun j hj => nat_add_two_pow_testBit_lt hux hj) (fun _ _ => rfl),
        hc_base (2 ^ m + x) (2 ^ m + y) (fun j hj => nat_add_two_pow_testBit_lt hx hj) (fun j hj => nat_add_two_pow_testBit_lt hy hj),
        hc_flip (2 ^ m + (x ^^^ 2 ^ k)) (2 ^ m + (y ^^^ 2 ^ k))
          (fun j hj => nat_add_two_pow_testBit_lt hux hj) (fun j hj => nat_add_two_pow_testBit_lt huy hj),
        ofNat_getLsbD_eq (m + 1) x m (Nat.lt_succ_self m),
        ofNat_getLsbD_eq (m + 1) (x ^^^ 2 ^ k) m (Nat.lt_succ_self m),
        ofNat_getLsbD_eq (m + 1) y m (Nat.lt_succ_self m),
        ofNat_getLsbD_eq (m + 1) (y ^^^ 2 ^ k) m (Nat.lt_succ_self m),
        ofNat_getLsbD_eq (m + 1) (2 ^ m + x) m (Nat.lt_succ_self m),
        ofNat_getLsbD_eq (m + 1) (2 ^ m + (x ^^^ 2 ^ k)) m (Nat.lt_succ_self m),
        ofNat_getLsbD_eq (m + 1) (2 ^ m + y) m (Nat.lt_succ_self m),
        ofNat_getLsbD_eq (m + 1) (2 ^ m + (y ^^^ 2 ^ k)) m (Nat.lt_succ_self m),
        nat_lt_two_pow_testBit_eq hx, nat_lt_two_pow_testBit_eq hux,
        nat_lt_two_pow_testBit_eq hy, nat_lt_two_pow_testBit_eq huy,
        nat_add_two_pow_testBit_eq hx, nat_add_two_pow_testBit_eq hux,
        nat_add_two_pow_testBit_eq hy, nat_add_two_pow_testBit_eq huy]
    cases BitVec.carry m (BitVec.ofNat m x) (BitVec.ofNat m y) false <;>
      cases BitVec.carry m (BitVec.ofNat m (x ^^^ 2 ^ k)) (BitVec.ofNat m (y ^^^ 2 ^ k)) false <;> rfl
  rw [sumFin_congr hinner]
  have hsum : (sumFin (2 ^ m) fun x => sumFin (2 ^ m) fun y =>
        2 + 2 * pm1 (BitVec.carry m (BitVec.ofNat m x) (BitVec.ofNat m y) false !=
          BitVec.carry m (BitVec.ofNat m (x ^^^ 2 ^ k)) (BitVec.ofNat m (y ^^^ 2 ^ k)) false)) =
      (sumFin (2 ^ m) fun _ => sumFin (2 ^ m) fun _ => (2 : Int)) +
      2 * (sumFin (2 ^ m) fun x => sumFin (2 ^ m) fun y =>
        pm1 (BitVec.carry m (BitVec.ofNat m x) (BitVec.ofNat m y) false !=
          BitVec.carry m (BitVec.ofNat m (x ^^^ 2 ^ k)) (BitVec.ofNat m (y ^^^ 2 ^ k)) false)) := by
    rw [← sumFin_mul_left, ← sumFin_add]
    apply sumFin_congr; intro x _
    rw [← sumFin_mul_left, ← sumFin_add]
  rw [hsum, sumFin_const, sumFin_const]
  have hpow : ((2 ^ m : Nat) : Int) * (((2 ^ m : Nat) : Int) * 2) = 2 * (2 : Int) ^ (2 * m) := by
    rw [int_natCast_pow2 m, show 2 * m = m + m by omega, Int.pow_add]; ac_rfl
  rw [hpow]

private theorem carryFlipBothSum_closed (m k : Nat) (hkm : k < m) :
    carryFlipBothSum m k = (2 : Int) ^ (2 * m) - (2 : Int) ^ (m + k + 1) := by
  induction m with
  | zero => omega
  | succ r ih =>
    by_cases heq : r = k
    · subst heq
      rw [carryFlipBoth_base_zero, show 2 * (r + 1) = r + 1 + r + 1 by omega]; omega
    · have hkr : k < r := by omega
      rw [carryFlipBoth_step hkr, ih hkr]
      have h1 : (2 : Int) ^ (2 * (r + 1)) = 4 * (2 : Int) ^ (2 * r) := by
        rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, Int.pow_succ, Int.pow_succ]; omega
      have h2 : (2 : Int) ^ (r + 1 + k + 1) = 2 * (2 : Int) ^ (r + k + 1) := by
        rw [show r + 1 + k + 1 = (r + k + 1) + 1 by omega, Int.pow_succ]; omega
      omega

private theorem addDLCTBothSum_lift {r k m : Nat} (hkr : k < r) (hmr : m < r) :
    addDLCTBothSum (r + 1) k m = 4 * addDLCTBothSum r k m := by
  unfold addDLCTBothSum
  rw [sumFin_pow2_succ]
  have hrow : ∀ x, x < 2 ^ r →
      (sumFin (2 ^ (r + 1)) fun y =>
        pm1 (((BitVec.ofNat (r + 1) x + BitVec.ofNat (r + 1) y) ^^^
          (BitVec.ofNat (r + 1) (x ^^^ 2 ^ k) + BitVec.ofNat (r + 1) (y ^^^ 2 ^ k))).getLsbD m)) +
      (sumFin (2 ^ (r + 1)) fun y =>
        pm1 (((BitVec.ofNat (r + 1) (2 ^ r + x) + BitVec.ofNat (r + 1) y) ^^^
          (BitVec.ofNat (r + 1) ((2 ^ r + x) ^^^ 2 ^ k) + BitVec.ofNat (r + 1) (y ^^^ 2 ^ k))).getLsbD m)) =
      4 * (sumFin (2 ^ r) fun y =>
        pm1 (((BitVec.ofNat r x + BitVec.ofNat r y) ^^^
          (BitVec.ofNat r (x ^^^ 2 ^ k) + BitVec.ofNat r (y ^^^ 2 ^ k))).getLsbD m)) := by
    intro x hx
    rw [sumFin_pow2_succ, sumFin_pow2_succ, ← sumFin_add, ← sumFin_mul_left]
    apply sumFin_congr; intro y hy
    have hux : x ^^^ 2 ^ k < 2 ^ r :=
      Nat.lt_of_lt_of_le (Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) hkr)) (Nat.le_refl _)
    have huy : y ^^^ 2 ^ k < 2 ^ r :=
      Nat.lt_of_lt_of_le (Nat.xor_lt_two_pow hy (Nat.pow_lt_pow_right (by decide) hkr)) (Nat.le_refl _)
    rw [nat_add_two_pow_xor_low hx hkr, nat_add_two_pow_xor_low hy hkr]
    have hbit : ∀ a b, (∀ j, j ≤ m → Nat.testBit a j = Nat.testBit x j) →
        (∀ j, j ≤ m → Nat.testBit b j = Nat.testBit y j) →
        (BitVec.ofNat (r + 1) a + BitVec.ofNat (r + 1) b).getLsbD m =
        (BitVec.ofNat r x + BitVec.ofNat r y).getLsbD m := by
      intro a b ha hb
      rw [BitVec.getLsbD_add (by omega), BitVec.getLsbD_add hmr,
          ofNat_getLsbD_eq (r + 1) a m (by omega), ofNat_getLsbD_eq r x m hmr,
          ofNat_getLsbD_eq (r + 1) b m (by omega), ofNat_getLsbD_eq r y m hmr,
          ha m (Nat.le_refl m), hb m (Nat.le_refl m),
          carry_ofNat_eq_of_testBit (n₁ := r + 1) (n₂ := r) m (by omega) (by omega)
            (fun j hj => ha j (by omega)) (fun j hj => hb j (by omega))]
    have hbitF : ∀ a b, (∀ j, j ≤ m → Nat.testBit a j = Nat.testBit (x ^^^ 2 ^ k) j) →
        (∀ j, j ≤ m → Nat.testBit b j = Nat.testBit (y ^^^ 2 ^ k) j) →
        (BitVec.ofNat (r + 1) a + BitVec.ofNat (r + 1) b).getLsbD m =
        (BitVec.ofNat r (x ^^^ 2 ^ k) + BitVec.ofNat r (y ^^^ 2 ^ k)).getLsbD m := by
      intro a b ha hb
      rw [BitVec.getLsbD_add (by omega), BitVec.getLsbD_add hmr,
          ofNat_getLsbD_eq (r + 1) a m (by omega), ofNat_getLsbD_eq r (x ^^^ 2 ^ k) m hmr,
          ofNat_getLsbD_eq (r + 1) b m (by omega), ofNat_getLsbD_eq r (y ^^^ 2 ^ k) m hmr,
          ha m (Nat.le_refl m), hb m (Nat.le_refl m),
          carry_ofNat_eq_of_testBit (n₁ := r + 1) (n₂ := r) m (by omega) (by omega)
            (fun j hj => ha j (by omega)) (fun j hj => hb j (by omega))]
    simp only [BitVec.getLsbD_xor,
      hbit x y (fun _ _ => rfl) (fun _ _ => rfl),
      hbitF (x ^^^ 2 ^ k) (y ^^^ 2 ^ k) (fun _ _ => rfl) (fun _ _ => rfl),
      hbit x (2 ^ r + y) (fun _ _ => rfl) (fun j hj => nat_add_two_pow_testBit_lt hy (by omega)),
      hbitF (x ^^^ 2 ^ k) (2 ^ r + (y ^^^ 2 ^ k)) (fun _ _ => rfl) (fun j hj => nat_add_two_pow_testBit_lt huy (by omega)),
      hbit (2 ^ r + x) y (fun j hj => nat_add_two_pow_testBit_lt hx (by omega)) (fun _ _ => rfl),
      hbitF (2 ^ r + (x ^^^ 2 ^ k)) (y ^^^ 2 ^ k) (fun j hj => nat_add_two_pow_testBit_lt hux (by omega)) (fun _ _ => rfl),
      hbit (2 ^ r + x) (2 ^ r + y) (fun j hj => nat_add_two_pow_testBit_lt hx (by omega))
        (fun j hj => nat_add_two_pow_testBit_lt hy (by omega)),
      hbitF (2 ^ r + (x ^^^ 2 ^ k)) (2 ^ r + (y ^^^ 2 ^ k))
        (fun j hj => nat_add_two_pow_testBit_lt hux (by omega))
        (fun j hj => nat_add_two_pow_testBit_lt huy (by omega))]
    omega
  rw [sumFin_congr hrow, sumFin_mul_left]

private theorem addDLCTBothSum_eq_four_carryFlip {k m : Nat} (hkm : k < m) :
    addDLCTBothSum (m + 1) k m = 4 * carryFlipBothSum m k := by
  unfold addDLCTBothSum carryFlipBothSum
  rw [sumFin_pow2_succ]
  have hrow : ∀ x, x < 2 ^ m →
      (sumFin (2 ^ (m + 1)) fun y =>
        pm1 (((BitVec.ofNat (m + 1) x + BitVec.ofNat (m + 1) y) ^^^
          (BitVec.ofNat (m + 1) (x ^^^ 2 ^ k) + BitVec.ofNat (m + 1) (y ^^^ 2 ^ k))).getLsbD m)) +
      (sumFin (2 ^ (m + 1)) fun y =>
        pm1 (((BitVec.ofNat (m + 1) (2 ^ m + x) + BitVec.ofNat (m + 1) y) ^^^
          (BitVec.ofNat (m + 1) ((2 ^ m + x) ^^^ 2 ^ k) + BitVec.ofNat (m + 1) (y ^^^ 2 ^ k))).getLsbD m)) =
      4 * (sumFin (2 ^ m) fun y =>
        pm1 (BitVec.carry m (BitVec.ofNat m x) (BitVec.ofNat m y) false !=
          BitVec.carry m (BitVec.ofNat m (x ^^^ 2 ^ k)) (BitVec.ofNat m (y ^^^ 2 ^ k)) false)) := by
    intro x hx
    rw [sumFin_pow2_succ, sumFin_pow2_succ, ← sumFin_add, ← sumFin_mul_left]
    apply sumFin_congr; intro y hy
    have hux : x ^^^ 2 ^ k < 2 ^ m :=
      Nat.lt_of_lt_of_le (Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) hkm)) (Nat.le_refl _)
    have huy : y ^^^ 2 ^ k < 2 ^ m :=
      Nat.lt_of_lt_of_le (Nat.xor_lt_two_pow hy (Nat.pow_lt_pow_right (by decide) hkm)) (Nat.le_refl _)
    have hbit_eq : ∀ a b,
        ((BitVec.ofNat (m + 1) a + BitVec.ofNat (m + 1) b) ^^^
          (BitVec.ofNat (m + 1) (a ^^^ 2 ^ k) + BitVec.ofNat (m + 1) (b ^^^ 2 ^ k))).getLsbD m =
        (BitVec.carry m (BitVec.ofNat (m + 1) a) (BitVec.ofNat (m + 1) b) false !=
          BitVec.carry m (BitVec.ofNat (m + 1) (a ^^^ 2 ^ k)) (BitVec.ofNat (m + 1) (b ^^^ 2 ^ k)) false) := by
      intro a b
      have hmk : decide (m = k) = false := by simp [show m ≠ k by omega]
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_add (Nat.lt_succ_self m),
          BitVec.getLsbD_add (Nat.lt_succ_self m),
          ofNat_getLsbD_eq (m + 1) a m (Nat.lt_succ_self m),
          ofNat_getLsbD_eq (m + 1) (a ^^^ 2 ^ k) m (Nat.lt_succ_self m),
          ofNat_getLsbD_eq (m + 1) b m (Nat.lt_succ_self m),
          ofNat_getLsbD_eq (m + 1) (b ^^^ 2 ^ k) m (Nat.lt_succ_self m),
          nat_xor_two_pow_testBit, nat_xor_two_pow_testBit, hmk]
      cases Nat.testBit a m <;> cases Nat.testBit b m <;>
        cases BitVec.carry m (BitVec.ofNat (m + 1) a) (BitVec.ofNat (m + 1) b) false <;>
        cases BitVec.carry m (BitVec.ofNat (m + 1) (a ^^^ 2 ^ k)) (BitVec.ofNat (m + 1) (b ^^^ 2 ^ k)) false <;> rfl
    rw [hbit_eq x y, hbit_eq x (2 ^ m + y), hbit_eq (2 ^ m + x) y, hbit_eq (2 ^ m + x) (2 ^ m + y),
        nat_add_two_pow_xor_low hx hkm, nat_add_two_pow_xor_low hy hkm]
    have hc_base : ∀ a b, (∀ j, j < m → Nat.testBit a j = Nat.testBit x j) →
        (∀ j, j < m → Nat.testBit b j = Nat.testBit y j) →
        BitVec.carry m (BitVec.ofNat (m + 1) a) (BitVec.ofNat (m + 1) b) false =
        BitVec.carry m (BitVec.ofNat m x) (BitVec.ofNat m y) false := fun a b ha hb =>
      carry_ofNat_eq_of_testBit m (by omega) (Nat.le_refl m) ha hb
    have hc_flip : ∀ a b, (∀ j, j < m → Nat.testBit a j = Nat.testBit (x ^^^ 2 ^ k) j) →
        (∀ j, j < m → Nat.testBit b j = Nat.testBit (y ^^^ 2 ^ k) j) →
        BitVec.carry m (BitVec.ofNat (m + 1) a) (BitVec.ofNat (m + 1) b) false =
        BitVec.carry m (BitVec.ofNat m (x ^^^ 2 ^ k)) (BitVec.ofNat m (y ^^^ 2 ^ k)) false := fun a b ha hb =>
      carry_ofNat_eq_of_testBit m (by omega) (Nat.le_refl m) ha hb
    rw [hc_base x y (fun _ _ => rfl) (fun _ _ => rfl),
        hc_flip (x ^^^ 2 ^ k) (y ^^^ 2 ^ k) (fun _ _ => rfl) (fun _ _ => rfl),
        hc_base x (2 ^ m + y) (fun _ _ => rfl) (fun j hj => nat_add_two_pow_testBit_lt hy hj),
        hc_flip (x ^^^ 2 ^ k) (2 ^ m + (y ^^^ 2 ^ k)) (fun _ _ => rfl) (fun j hj => nat_add_two_pow_testBit_lt huy hj),
        hc_base (2 ^ m + x) y (fun j hj => nat_add_two_pow_testBit_lt hx hj) (fun _ _ => rfl),
        hc_flip (2 ^ m + (x ^^^ 2 ^ k)) (y ^^^ 2 ^ k) (fun j hj => nat_add_two_pow_testBit_lt hux hj) (fun _ _ => rfl),
        hc_base (2 ^ m + x) (2 ^ m + y) (fun j hj => nat_add_two_pow_testBit_lt hx hj)
          (fun j hj => nat_add_two_pow_testBit_lt hy hj),
        hc_flip (2 ^ m + (x ^^^ 2 ^ k)) (2 ^ m + (y ^^^ 2 ^ k))
          (fun j hj => nat_add_two_pow_testBit_lt hux hj) (fun j hj => nat_add_two_pow_testBit_lt huy hj)]
    omega
  rw [sumFin_congr hrow, sumFin_mul_left]

/-- **EXACT CLOSED-FORM SYMMETRIC TWO-INPUT `DLCT` OF `n`-BIT MODULAR ADDITION**:
For `Δ_x = Δ_y = 2^k` and output mask `Γ = 2^m`:
1. `m ≤ k` $\implies$ `addDLCTBothSum n k m = +(2^(2n))` (`DLCT = +1`, even bit `k` is preserved!);
2. `m = k + 1` $\implies$ **`addDLCTBothSum n k (k + 1) = 0`** (**EXACT ZERO-CORRELATION!**);
3. `k < m < n` $\implies$ `addDLCTBothSum n k m = 2^(2n) - 2^(2n + k + 1 - m)` (`DLCT = 1 - 2^{-(m - k - 1)}`)! -/
theorem add_dlct_both_exact (n k m : Nat) (_hk : k < n) (hm : m < n) :
    (m ≤ k → addDLCTBothSum n k m = (2 : Int) ^ (2 * n)) ∧
    (m = k + 1 → addDLCTBothSum n k m = 0) ∧
    (k < m → addDLCTBothSum n k m = (2 : Int) ^ (2 * n) - (2 : Int) ^ (2 * n + k + 1 - m)) := by
  have hle : ∀ (hm_le : m ≤ k), addDLCTBothSum n k m = (2 : Int) ^ (2 * n) := by
    intro hm_le
    unfold addDLCTBothSum
    have hterm : ∀ x, x < 2 ^ n → (sumFin (2 ^ n) fun y =>
        pm1 (((BitVec.ofNat n x + BitVec.ofNat n y) ^^^
          (BitVec.ofNat n (x ^^^ 2 ^ k) + BitVec.ofNat n (y ^^^ 2 ^ k))).getLsbD m)) = (2 : Int) ^ n := by
      intro x _
      have hy : ∀ y, y < 2 ^ n →
          pm1 (((BitVec.ofNat n x + BitVec.ofNat n y) ^^^
            (BitVec.ofNat n (x ^^^ 2 ^ k) + BitVec.ofNat n (y ^^^ 2 ^ k))).getLsbD m) = 1 := by
        intro y _
        have hc : BitVec.carry m (BitVec.ofNat n (x ^^^ 2 ^ k)) (BitVec.ofNat n (y ^^^ 2 ^ k)) false =
            BitVec.carry m (BitVec.ofNat n x) (BitVec.ofNat n y) false := by
          apply carry_ofNat_eq_of_testBit m (by omega) (by omega)
          · intro j hj; rw [nat_xor_two_pow_testBit]; simp [show j ≠ k by omega]
          · intro j hj; rw [nat_xor_two_pow_testBit]; simp [show j ≠ k by omega]
        rw [BitVec.getLsbD_xor, BitVec.getLsbD_add hm, BitVec.getLsbD_add hm, hc,
            ofNat_getLsbD_eq n x m hm, ofNat_getLsbD_eq n (x ^^^ 2 ^ k) m hm,
            ofNat_getLsbD_eq n y m hm, ofNat_getLsbD_eq n (y ^^^ 2 ^ k) m hm,
            nat_xor_two_pow_testBit, nat_xor_two_pow_testBit]
        cases Nat.testBit x m <;> cases Nat.testBit y m <;> cases decide (m = k) <;>
          cases BitVec.carry m (BitVec.ofNat n x) (BitVec.ofNat n y) false <;> rfl
      rw [sumFin_congr hy, sumFin_const, Int.mul_one, int_natCast_pow2]
    rw [sumFin_congr hterm, sumFin_const, int_natCast_pow2, show 2 * n = n + n by omega, Int.pow_add]
  have hgt : ∀ (hkm : k < m), addDLCTBothSum n k m = (2 : Int) ^ (2 * n) - (2 : Int) ^ (2 * n + k + 1 - m) := by
    intro hkm
    have hind : ∀ d : Nat, addDLCTBothSum (m + 1 + d) k m =
        (2 : Int) ^ (2 * (m + 1 + d)) - (2 : Int) ^ (2 * (m + 1 + d) + k + 1 - m) := by
      intro d
      induction d with
      | zero =>
        rw [Nat.add_zero, addDLCTBothSum_eq_four_carryFlip hkm, carryFlipBothSum_closed m k hkm]
        have h1 : (2 : Int) ^ (2 * (m + 1)) = 4 * (2 : Int) ^ (2 * m) := by
          rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Int.pow_succ, Int.pow_succ]; omega
        have h2 : (2 : Int) ^ (2 * (m + 1) + k + 1 - m) = 4 * (2 : Int) ^ (m + k + 1) := by
          rw [show 2 * (m + 1) + k + 1 - m = (m + k + 1) + 1 + 1 by omega, Int.pow_succ, Int.pow_succ]; omega
        omega
      | succ d ih =>
        rw [show m + 1 + (d + 1) = (m + 1 + d) + 1 by omega,
            addDLCTBothSum_lift (by omega) (by omega), ih]
        have h1 : (2 : Int) ^ (2 * (m + 1 + d + 1)) = 4 * (2 : Int) ^ (2 * (m + 1 + d)) := by
          rw [show 2 * (m + 1 + d + 1) = 2 * (m + 1 + d) + 1 + 1 by omega, Int.pow_succ, Int.pow_succ]; omega
        have h2 : (2 : Int) ^ (2 * (m + 1 + d + 1) + k + 1 - m) =
            4 * (2 : Int) ^ (2 * (m + 1 + d) + k + 1 - m) := by
          rw [show 2 * (m + 1 + d + 1) + k + 1 - m = (2 * (m + 1 + d) + k + 1 - m) + 1 + 1 by omega,
              Int.pow_succ, Int.pow_succ]; omega
        omega
    have hnd : n = m + 1 + (n - (m + 1)) := by omega
    rw [hnd]
    exact hind (n - (m + 1))
  refine ⟨hle, ?_, hgt⟩
  intro hm1
  have h := hgt (by omega)
  rw [hm1] at h ⊢
  rw [show 2 * n + k + 1 - (k + 1) = 2 * n by omega] at h
  omega

/-! ### Section 3B: Exact `Ch` & `Maj` `DLCT` and `BCT` (Boomerang / Second-Order) Tables -/

/-- Exact 1-bit `Ch(e, f, g)` `DLCT` sum (scaled by 8) at input difference `(de, df, dg)`. -/
def chDLCT1 (de df dg : Bool) : Int :=
  (List.finRange 8).foldl (fun acc (s : Fin 8) =>
    let e := Nat.testBit s.val 2
    let f := Nat.testBit s.val 1
    let g := Nat.testBit s.val 0
    let y1 := (e && f) ^^ ((!e) && g)
    let y2 := ((e ^^ de) && (f ^^ df)) ^^ ((!(e ^^ de)) && (g ^^ dg))
    acc + pm1 (y1 ^^ y2)) 0

/-- Exact 1-bit `Maj(a, b, c)` `DLCT` sum (scaled by 8) at input difference `(da, db, dc)`. -/
def majDLCT1 (da db dc : Bool) : Int :=
  (List.finRange 8).foldl (fun acc (s : Fin 8) =>
    let a := Nat.testBit s.val 2
    let b := Nat.testBit s.val 1
    let c := Nat.testBit s.val 0
    let y1 := (a && b) ^^ (a && c) ^^ (b && c)
    let y2 := ((a ^^ da) && (b ^^ db)) ^^ ((a ^^ da) && (c ^^ dc)) ^^ ((b ^^ db) && (c ^^ dc))
    acc + pm1 (y1 ^^ y2)) 0

/-- **Exact `Ch` `DLCT` Table**: `+8` at `(0,0,0)`, `-8` at `(0,1,1)`, and **EXACT ZERO-CORRELATION (`0`)**
at ALL 6 other nonzero differences! -/
theorem ch_dlct_table_exact (de df dg : Bool) :
    chDLCT1 de df dg =
      if de = false ∧ df = false ∧ dg = false then 8
      else if de = false ∧ df = true ∧ dg = true then -8
      else 0 := by
  cases de <;> cases df <;> cases dg <;> decide

/-- **Exact `Maj` `DLCT` Table**: `+8` at `(0,0,0)`, `-8` at `(1,1,1)`, and **EXACT ZERO-CORRELATION (`0`)**
at ALL 6 other nonzero differences! -/
theorem maj_dlct_table_exact (da db dc : Bool) :
    majDLCT1 da db dc =
      if da = false ∧ db = false ∧ dc = false then 8
      else if da = true ∧ db = true ∧ dc = true then -8
      else 0 := by
  cases da <;> cases db <;> cases dc <;> decide

/-- **Exact 32-Bit `Ch` Deterministic Flip (`DLCT = -1`)**: `Ch(e, ~f, ~g) = ~Ch(e, f, g)`. -/
theorem choose_not_fg (e f g : Word) : choose e (~~~f) (~~~g) = ~~~(choose e f g) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases e.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;> rfl

/-- **Exact 32-Bit `Maj` Deterministic Flip (`DLCT = -1`)**: `Maj(~a, ~b, ~c) = ~Maj(a, b, c)`. -/
theorem majority_not_all (a b c : Word) : majority (~~~a) (~~~b) (~~~c) = ~~~(majority a b c) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

/-- **Exact 32-Bit `Ch` Boomerang / Second-Order Derivative Constant Law (`BCT ∈ {0, 1}`)**:
The 2nd derivative of `choose` is completely INDEPENDENT of `(e, f, g)`, equal to the exact
bilinear form `(de₁ & (df₂ ⊕ dg₂)) ⊕ (de₂ & (df₁ ⊕ dg₁))`! -/
theorem choose_second_deriv_const (e f g de₁ df₁ dg₁ de₂ df₂ dg₂ : Word) :
    choose e f g ^^^ choose (e ^^^ de₁) (f ^^^ df₁) (g ^^^ dg₁) ^^^
      choose (e ^^^ de₂) (f ^^^ df₂) (g ^^^ dg₂) ^^^
      choose (e ^^^ de₁ ^^^ de₂) (f ^^^ df₁ ^^^ df₂) (g ^^^ dg₁ ^^^ dg₂) =
    (de₁ &&& (df₂ ^^^ dg₂)) ^^^ (de₂ &&& (df₁ ^^^ dg₁)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases e.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;>
    cases de₁.getLsbD i <;> cases df₁.getLsbD i <;> cases dg₁.getLsbD i <;>
    cases de₂.getLsbD i <;> cases df₂.getLsbD i <;> cases dg₂.getLsbD i <;> rfl

/-- **Exact 32-Bit `Maj` Boomerang / Second-Order Derivative Constant Law (`BCT ∈ {0, 1}`)**:
The 2nd derivative of `majority` is completely INDEPENDENT of `(a, b, c)`, equal to
`(da₁ & (db₂ ⊕ dc₂)) ⊕ (db₁ & (da₂ ⊕ dc₂)) ⊕ (dc₁ & (da₂ ⊕ db₂))`! -/
theorem majority_second_deriv_const (a b c da₁ db₁ dc₁ da₂ db₂ dc₂ : Word) :
    majority a b c ^^^ majority (a ^^^ da₁) (b ^^^ db₁) (c ^^^ dc₁) ^^^
      majority (a ^^^ da₂) (b ^^^ db₂) (c ^^^ dc₂) ^^^
      majority (a ^^^ da₁ ^^^ da₂) (b ^^^ db₁ ^^^ db₂) (c ^^^ dc₁ ^^^ dc₂) =
    (da₁ &&& (db₂ ^^^ dc₂)) ^^^ (db₁ &&& (da₂ ^^^ dc₂)) ^^^ (dc₁ &&& (da₂ ^^^ db₂)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;>
    cases da₁.getLsbD i <;> cases db₁.getLsbD i <;> cases dc₁.getLsbD i <;>
    cases da₂.getLsbD i <;> cases db₂.getLsbD i <;> cases dc₂.getLsbD i <;> rfl

/-! ### Section 3C: Exact 1-Round SHA-256 `step` Boomerang (`BCT = 1`) & Zero-Correlation Laws -/

/-- Flipping bit 31 of `s.h` propagates with probability 1 through `ReferenceRoundState.step`,
flipping ONLY bit 31 of `a'` and `e'`. -/
theorem step_xor_msb_h (k w : Word) (s : State) :
    step k w { s with h := s.h ^^^ msb } =
      let t := step k w s
      { t with a := t.a ^^^ msb, e := t.e ^^^ msb } := by
  simp only [step]
  congr 1
  · simp only [← add_msb_eq_xor_msb]; ac_rfl
  · simp only [← add_msb_eq_xor_msb]; ac_rfl

/-- **Exact Probability-1 1-Round SHA-256 `step` Boomerang Theorem (`BCT = 1`)**:
Across ALL `2^256` states `s`, ALL round constants `k`, ALL message words `w`, and ALL `2^32`
input differences `Δh`, applying the MSB boomerang output difference `∇ = (msb, 0, 0, 0, msb, 0, 0, 0)`
and inverting via `unstep` returns the EXACT input difference `(0, 0, 0, 0, 0, 0, 0, Δh)` with
probability `1`! -/
theorem step_bct_msb_prob1 (k w Δh : Word) (s : State) :
    let s₂ : State := { s with h := s.h ^^^ Δh }
    let t₁ : State := step k w s
    let t₂ : State := step k w s₂
    let z₁ : State := unstep k w { t₁ with a := t₁.a ^^^ msb, e := t₁.e ^^^ msb }
    let z₂ : State := unstep k w { t₂ with a := t₂.a ^^^ msb, e := t₂.e ^^^ msb }
    z₁ = { s with h := s.h ^^^ msb } ∧
    z₂ = { s₂ with h := s₂.h ^^^ msb } ∧
    z₁.h ^^^ z₂.h = Δh := by
  intro s₂ t₁ t₂ z₁ z₂
  have hz1 : z₁ = { s with h := s.h ^^^ msb } := by
    change unstep k w { step k w s with a := (step k w s).a ^^^ msb, e := (step k w s).e ^^^ msb } = _
    rw [← step_xor_msb_h k w s, unstep_step]
  have hz2 : z₂ = { s₂ with h := s₂.h ^^^ msb } := by
    change unstep k w { step k w s₂ with a := (step k w s₂).a ^^^ msb, e := (step k w s₂).e ^^^ msb } = _
    rw [← step_xor_msb_h k w s₂, unstep_step]
  refine ⟨hz1, hz2, ?_⟩
  rw [hz1, hz2]
  show (s.h ^^^ msb) ^^^ ((s.h ^^^ Δh) ^^^ msb) = Δh
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor]
  cases s.h.getLsbD i <;> cases msb.getLsbD i <;> cases Δh.getLsbD i <;> rfl

/-- Exact bit-inner-product `⟨α, x⟩ mod 2` (`Bool`). -/
def bitInnerAux (n : Nat) (α x : Word) : Bool :=
  match n with
  | 0 => false
  | m + 1 => bitInnerAux m α x ^^ (α.getLsbD m && x.getLsbD m)

def bitInner (α x : Word) : Bool := bitInnerAux 32 α x

private theorem bitInnerAux_xor_one (α x : Word) (j : Nat) :
    ∀ n, n ≤ 32 →
      bitInnerAux n α (x ^^^ (1#32 <<< j)) =
        if j < n then bitInnerAux n α x ^^ α.getLsbD j else bitInnerAux n α x := by
  intro n hn
  induction n with
  | zero => simp [bitInnerAux]
  | succ m ih =>
    rw [bitInnerAux, bitInnerAux, ih (by omega)]
    have hbit : (x ^^^ (1#32 <<< j)).getLsbD m = (x.getLsbD m ^^ decide (m = j)) := by
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
      by_cases hmj : m = j
      · subst hmj; simp [show m < 32 by omega]
      · by_cases hlt : m < j
        · simp [hlt, hmj]
        · have h0 : (1#32 : Word).getLsbD (m - j) = false := by
            cases hsub : m - j with
            | zero => omega
            | succ r => rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_succ]
          simp [hlt, hmj, h0]
    rw [hbit]
    by_cases hltm : j < m
    · have hltm1 : j < m + 1 := by omega
      have hne : m ≠ j := by omega
      simp only [hltm, hltm1, hne, decide_false, Bool.xor_false, ↓reduceIte]
      cases bitInnerAux m α x <;> cases α.getLsbD j <;> cases α.getLsbD m <;> cases x.getLsbD m <;> rfl
    · by_cases heq : j = m
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self, decide_true]
        cases bitInnerAux j α x <;> cases α.getLsbD j <;> cases x.getLsbD j <;> rfl
      · have hnot : ¬ (j < m + 1) := by omega
        have hne : m ≠ j := by omega
        simp [hltm, hnot, hne]

/-- **Exact Zero-Correlation Linear Approximation of 1-Round SHA-256 `step`**:
For ANY nonzero mask `α ≠ 0#32` on `s.h` and ANY predicate/mask `outBit` depending ONLY on the
6 shifted output words `(b', c', d', f', g', h')`, there exists a fixed-point-free involution
`h ↦ h ^^^ (1#32 <<< j)` pairing every `h` with a partner of OPPOSITE linear parity and
IDENTICAL shifted output `(b', c', d', f', g', h')` (hence **EXACT ZERO CORRELATION**)! -/
theorem step_zero_corr_involution_h (k w α : Word) (hα : α ≠ 0#32) (s : State) :
    ∃ δ : Word,
      (∀ h : Word, bitInner α (h ^^^ δ) = !(bitInner α h)) ∧
      (∀ h : Word,
        let t₁ := step k w { s with h := h }
        let t₂ := step k w { s with h := h ^^^ δ }
        t₁.b = t₂.b ∧ t₁.c = t₂.c ∧ t₁.d = t₂.d ∧ t₁.f = t₂.f ∧ t₁.g = t₂.g ∧ t₁.h = t₂.h) := by
  rcases exists_lsb_true α hα with ⟨j, hj, hjt, _⟩
  refine ⟨1#32 <<< j, ?_, ?_⟩
  · intro h
    unfold bitInner
    rw [bitInnerAux_xor_one α h j 32 (Nat.le_refl 32), ite_eq_left hj, hjt]
    cases bitInnerAux 32 α h <;> rfl
  · intro h
    simp [step]

private theorem sumFin_shift_mod (N c : Nat) (hc : c < N) (f : Nat → Int)
    (hper : ∀ i, f (i % N) = f i) :
    sumFin N (fun i => f (c + i)) = sumFin N f := by
  have hsplit1 : sumFin N (fun i => f (c + i)) =
      sumFin (N - c) (fun i => f (c + i)) + sumFin c (fun i => f (c + (N - c + i))) := by
    have h := sumFin_add_split (N - c) c (fun i => f (c + i))
    rwa [show N - c + c = N by omega] at h
  have h2 : sumFin c (fun i => f (c + (N - c + i))) = sumFin c f := by
    apply sumFin_congr; intro i hi
    have hmod : (c + (N - c + i)) % N = i % N := by
      rw [show c + (N - c + i) = N + i by omega, Nat.add_mod_left]
    rw [← hper (c + (N - c + i)), hmod, hper i]
  have hsplit2 : sumFin N f = sumFin c f + sumFin (N - c) (fun i => f (c + i)) := by
    have h := sumFin_add_split c (N - c) f
    rwa [show c + (N - c) = N by omega] at h
  rw [hsplit1, h2, hsplit2]
  omega

private theorem sumFin_rev (N : Nat) (f : Nat → Int) :
    sumFin N (fun i => f (N - 1 - i)) = sumFin N f := by
  induction N generalizing f with
  | zero => simp [sumFin]
  | succ n ih =>
    have hsplit : sumFin (n + 1) (fun i => f (n - i)) =
        sumFin n (fun i => f (n - i)) + f 0 := by
      simp [sumFin]
    have hshift : sumFin (n + 1) f = f 0 + sumFin n (fun i => f (1 + i)) := by
      have := sumFin_add_split 1 n f
      rw [Nat.add_comm 1 n] at this
      simpa [sumFin] using this
    have hih := ih (fun i => f (1 + i))
    have hcongr : sumFin n (fun i => f (n - i)) = sumFin n (fun i => f (1 + (n - 1 - i))) := by
      apply sumFin_congr; intro i hi
      congr 1; omega
    have hsimp : sumFin (n + 1) (fun i => f (n + 1 - 1 - i)) = sumFin (n + 1) (fun i => f (n - i)) := by
      apply sumFin_congr; intro i _; congr 1
    rw [hsimp, hsplit, hcongr, hih, hshift]
    omega

private theorem sumFin_neg_mod (N : Nat) (hN : 0 < N) (f : Nat → Int)
    (hper : ∀ i, f (i % N) = f i) :
    sumFin N (fun i => f (N - i)) = sumFin N f := by
  have hL : sumFin N (fun i => f (N - i)) = f N + sumFin (N - 1) (fun i => f (N - (1 + i))) := by
    have h := sumFin_add_split 1 (N - 1) (fun i => f (N - i))
    rw [show 1 + (N - 1) = N by omega] at h
    simpa [sumFin] using h
  have hR : sumFin N f = f 0 + sumFin (N - 1) (fun i => f (1 + i)) := by
    have h := sumFin_add_split 1 (N - 1) f
    rw [show 1 + (N - 1) = N by omega] at h
    simpa [sumFin] using h
  have hfN : f N = f 0 := by
    rw [← hper N, Nat.mod_self]
  have hrev := sumFin_rev (N - 1) (fun i => f (1 + i))
  have hcongr : sumFin (N - 1) (fun i => f (N - (1 + i))) =
      sumFin (N - 1) (fun i => f (1 + (N - 1 - 1 - i))) := by
    apply sumFin_congr; intro i hi
    congr 1; omega
  rw [hL, hfN, hcongr, hrev, hR]

/-- **Exact `DLCT = 0` Zero-Correlation Law on `Trajectory.impliedWord` (`W[i]`)**:
For ANY round constant `k`, ANY history words `x0..x6`, and ANY bit position `b < 31`,
flipping bit `b` of `nextA` produces EXACT ZERO-CORRELATION at bit `b + 1` of `W[i]` over
uniform `(nextA, x7)`! -/
theorem impliedWord_nextA_zero_corr (k x0 x1 x2 x3 x4 x5 x6 : Word) (b : Nat) (hb : b < 31) :
    sumFin (2 ^ 32) (fun na =>
      sumFin (2 ^ 32) (fun x7 =>
        pm1 (((impliedWord k ⟨x0, x1, x2, x3, x4, x5, x6, BitVec.ofNat 32 x7⟩ (BitVec.ofNat 32 na)) ^^^
          (impliedWord k ⟨x0, x1, x2, x3, x4, x5, x6, BitVec.ofNat 32 x7⟩ (BitVec.ofNat 32 (na ^^^ 2 ^ b)))).getLsbD (b + 1)))) = 0 := by
  let rest : Word :=
    -(temp2 x0 x1 x2 + ((x3 - temp2 x4 x5 x6) +
      (bigSigma1 (x4 + (x0 - temp2 x1 x2 x3)) +
        choose (x4 + (x0 - temp2 x1 x2 x3)) (x5 + (x1 - temp2 x2 x3 x4)) (x6 + (x2 - temp2 x3 x4 x5)) + k)))
  have hsimp : ∀ na x7 : Word,
      impliedWord k ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ na = na + (-x7 + rest) := by
    intro na x7
    have hrearr : ∀ A B C D E : Word,
        A - B - ((C + D) + E) = A + (-C + -(B + (D + E))) := by
      intro A B C D E
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]
      congr 1
      rw [← BitVec.add_assoc (-B), BitVec.add_comm (-B) (-C), BitVec.add_assoc]
    exact hrearr na (temp2 x0 x1 x2) x7 (x3 - temp2 x4 x5 x6)
      (bigSigma1 (x4 + (x0 - temp2 x1 x2 x3)) +
        choose (x4 + (x0 - temp2 x1 x2 x3)) (x5 + (x1 - temp2 x2 x3 x4)) (x6 + (x2 - temp2 x3 x4 x5)) + k)
  have hbij : ∀ na : Nat,
      (sumFin (2 ^ 32) fun x7 =>
        pm1 (((impliedWord k ⟨x0, x1, x2, x3, x4, x5, x6, BitVec.ofNat 32 x7⟩ (BitVec.ofNat 32 na)) ^^^
          (impliedWord k ⟨x0, x1, x2, x3, x4, x5, x6, BitVec.ofNat 32 x7⟩ (BitVec.ofNat 32 (na ^^^ 2 ^ b)))).getLsbD (b + 1))) =
      (sumFin (2 ^ 32) fun y =>
        pm1 (((BitVec.ofNat 32 na + BitVec.ofNat 32 y) ^^^
          (BitVec.ofNat 32 (na ^^^ 2 ^ b) + BitVec.ofNat 32 y)).getLsbD (b + 1))) := by
    intro na
    let g : Nat → Int := fun y =>
      pm1 (((BitVec.ofNat 32 na + BitVec.ofNat 32 y) ^^^
        (BitVec.ofNat 32 (na ^^^ 2 ^ b) + BitVec.ofNat 32 y)).getLsbD (b + 1))
    have hper : ∀ i, g (i % 2 ^ 32) = g i := by
      intro i
      have hof : BitVec.ofNat 32 (i % 2 ^ 32) = BitVec.ofNat 32 i := by
        apply BitVec.eq_of_toNat_eq; simp
      simp only [g, hof]
    have hstep1 : (sumFin (2 ^ 32) fun x7 =>
        pm1 (((impliedWord k ⟨x0, x1, x2, x3, x4, x5, x6, BitVec.ofNat 32 x7⟩ (BitVec.ofNat 32 na)) ^^^
          (impliedWord k ⟨x0, x1, x2, x3, x4, x5, x6, BitVec.ofNat 32 x7⟩ (BitVec.ofNat 32 (na ^^^ 2 ^ b)))).getLsbD (b + 1))) =
        sumFin (2 ^ 32) (fun x7 => g (rest.toNat + (2 ^ 32 - x7))) := by
      apply sumFin_congr; intro x7 hx7
      rw [hsimp, hsimp]
      have harg : -BitVec.ofNat 32 x7 + rest = BitVec.ofNat 32 (rest.toNat + (2 ^ 32 - x7)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx7]
        rw [Nat.add_comm, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      simp only [g, harg]
    rw [hstep1]
    have hshift_eq : sumFin (2 ^ 32) (fun x7 => g (rest.toNat + (2 ^ 32 - x7))) =
        sumFin (2 ^ 32) (fun i => g (rest.toNat + i)) := by
      have hper2 : ∀ i, (fun z => g (rest.toNat + z)) (i % 2 ^ 32) = g (rest.toNat + i) := by
        intro i
        dsimp only
        rw [← hper (rest.toNat + i % 2 ^ 32), ← hper (rest.toNat + i),
            Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      exact sumFin_neg_mod (2 ^ 32) (by decide) (fun z => g (rest.toNat + z)) hper2
    rw [hshift_eq, sumFin_shift_mod (2 ^ 32) rest.toNat rest.isLt g hper]
  rw [sumFin_congr (fun na _ => hbij na)]
  exact add_dlct_32_zero_corr b hb

/-! ### Section 3D: Exact Universal Deterministic `|DLCT| = 1` Laws on `LinearA6_20` `E16..E19` -/

/-- **Exact Universal `|DLCT| = 1` (31-Bit Invariance) of `LinearA6_20` `E17` under `a4 ^= msb`**:
Across ALL `2^256` IVs, ALL `2^256` targets, ALL `coeff`, and ALL `(c, a1, a2, a4, a6, a10)`,
flipping bit 31 of `a4` leaves ALL 31 low bits `0..30` of `E17` 100% INVARIANT (and all 32 bits
of `E16` invariant)! -/
theorem linearA6_e17_a4_msb_low31_inv (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    (s.localRes a1 a2 (a4 ^^^ msb) a6 16 = s.localRes a1 a2 a4 a6 16) ∧
    (∀ i : Nat, i < 31 →
      (s.localRes a1 a2 (a4 ^^^ msb) a6 17).getLsbD i = (s.localRes a1 a2 a4 a6 17).getLsbD i) := by
  constructor
  · rw [Step20CrossSigmaAndLinearA6.e16_indep_a4_a6 s a1 a2 (a4 ^^^ msb) a6,
        Step20CrossSigmaAndLinearA6.e16_indep_a4_a6 s a1 a2 a4 a6]
  · intro i hi
    have h1 := linearA6_e17_a4_exact_or_maj s a1 a2 (a4 ^^^ msb) a6
    have h2 := linearA6_e17_a4_exact_or_maj s a1 a2 a4 a6
    have heq1 : s.localRes a1 a2 (a4 ^^^ msb) a6 17 =
        (s.localRes a1 a2 (a4 ^^^ msb) a6 17 - s.localRes a1 a2 0#32 a6 17) +
          s.localRes a1 a2 0#32 a6 17 := (BitVec.sub_add_cancel _ _).symm
    have heq2 : s.localRes a1 a2 a4 a6 17 =
        (s.localRes a1 a2 a4 a6 17 - s.localRes a1 a2 0#32 a6 17) +
          s.localRes a1 a2 0#32 a6 17 := (BitVec.sub_add_cancel _ _).symm
    rw [heq1, heq2, h1, h2]
    apply lowEq_add (n := 31) (by decide) _ (fun _ _ => rfl) i hi
    apply lowEq_sub (n := 31) (by decide)
    · apply lowEq_sub (n := 31) (by decide) _ (fun _ _ => rfl)
      intro j hj
      rw [xor_msb_add, BitVec.getLsbD_or, BitVec.getLsbD_or, lowEq_xor_msb _ j hj]
    · apply lowEq_sub (n := 31) (by decide) _ (fun _ _ => rfl)
      intro j hj
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, lowEq_xor_msb a4 j hj]

/-- **Exact Universal `|DLCT| = 1` Law of `LinearA6_20` `E17` under `a6 ^= msb`**:
Across ALL `2^256` IVs, ALL `2^256` targets, ALL `coeff`, and ALL `(c, a1, a2, a4, a6, a10)`,
flipping bit 31 of `a6` leaves bits `0..5` of `E17` 100% INVARIANT (`DLCT = +1`) AND
100% DETERMINISTICALLY FLIPS bit `6` of `E17` (`DLCT = -1`)! -/
theorem linearA6_e17_a6_msb_low6_inv_bit6_flip (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    (∀ i : Nat, i < 6 →
      (s.localRes a1 a2 a4 (a6 ^^^ msb) 17).getLsbD i = (s.localRes a1 a2 a4 a6 17).getLsbD i) ∧
    ((s.localRes a1 a2 a4 (a6 ^^^ msb) 17).getLsbD 6 = !(s.localRes a1 a2 a4 a6 17).getLsbD 6) := by
  let a9c := s.a9
  let t10 := temp2 a9c s.c s.c
  have he9_1 : (~~~s.c) + (a9c - temp2 s.c s.c (a6 ^^^ msb)) = 0xffffffff#32 :=
    a9Free_e9_cancel s.c (a6 ^^^ msb)
  have he9_2 : (~~~s.c) + (a9c - temp2 s.c s.c a6) = 0xffffffff#32 :=
    a9Free_e9_cancel s.c a6
  have h17 : s.w a1 a2 a4 (a6 ^^^ msb) 17 = s.w a1 a2 a4 a6 17 := rfl
  have h15 : s.w a1 a2 a4 (a6 ^^^ msb) 15 = s.w a1 a2 a4 a6 15 := rfl
  have h2' : s.w a1 a2 a4 (a6 ^^^ msb) 2 = s.w a1 a2 a4 a6 2 := rfl
  have h1' : s.w a1 a2 a4 (a6 ^^^ msb) 1 = s.w a1 a2 a4 a6 1 := rfl
  have hdiff : s.localRes a1 a2 a4 (a6 ^^^ msb) 17 - s.localRes a1 a2 a4 a6 17 =
      s.w a1 a2 a4 a6 10 - s.w a1 a2 a4 (a6 ^^^ msb) 10 := by
    change (s.w a1 a2 a4 (a6 ^^^ msb) 17 -
        (smallSigma1 (s.w a1 a2 a4 (a6 ^^^ msb) 15) + s.w a1 a2 a4 (a6 ^^^ msb) 10 +
          smallSigma0 (s.w a1 a2 a4 (a6 ^^^ msb) 2) + s.w a1 a2 a4 (a6 ^^^ msb) 1)) -
      (s.w a1 a2 a4 a6 17 -
        (smallSigma1 (s.w a1 a2 a4 a6 15) + s.w a1 a2 a4 a6 10 +
          smallSigma0 (s.w a1 a2 a4 a6 2) + s.w a1 a2 a4 a6 1)) = _
    rw [h17, h15, h2', h1']
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    generalize s.w a1 a2 a4 a6 17 = W17
    generalize smallSigma1 (s.w a1 a2 a4 a6 15) = S15
    generalize s.w a1 a2 a4 (a6 ^^^ msb) 10 = W10a
    generalize s.w a1 a2 a4 a6 10 = W10b
    generalize smallSigma0 (s.w a1 a2 a4 a6 2) = S2
    generalize s.w a1 a2 a4 a6 1 = W1
    calc (W17 + (-S15 + -W10a + -S2 + -W1)) + (-W17 + (S15 + W10b + S2 + W1))
        = (W17 + -W17) + (S15 + -S15) + (S2 + -S2) + (W1 + -W1) + (W10b + -W10a) := by ac_rfl
      _ = W10b + -W10a := by simp only [BitVec.add_right_neg, BitVec.zero_add]
  -- Evaluate W10(a6) - W10(a6 ^^^ msb) on bits 0..6:
  -- bigSigma0 (a6 ^^^ msb) = bigSigma0 a6 ^^^ 0x20040200 (zero on bits 0..8!)
  -- majority (a6 ^^^ msb) (~c) a4 agrees with majority a6 (~c) a4 on bits 0..30!
  -- temp2 c (a6 ^^^ msb) (~c) agrees with temp2 c a6 (~c) on bits 0..30!
  -- bigSigma1 ((a6 ^^^ msb) + (a10 - t10)) = bigSigma1 (u ^^^ msb) = bigSigma1 u ^^^ 0x02100040 (bit 6 flips, bits 0..5 invariant!)
  -- choose (u ^^^ msb) (-1) g' agrees with choose u (-1) g on bits 0..30!
  let u := a6 + (s.a10 - t10)
  have hS0_low : ∀ j, j < 7 → (bigSigma0 (a6 ^^^ msb)).getLsbD j = (bigSigma0 a6).getLsbD j := by
    intro j hj
    have hxor : bigSigma0 (a6 ^^^ msb) = bigSigma0 a6 ^^^ bigSigma0 msb := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [bigSigma0, BitVec.getLsbD_xor, rotateRight_getLsbD_mod _ _ _ hk]
      cases a6.getLsbD ((k + 2) % 32) <;> cases a6.getLsbD ((k + 13) % 32) <;>
        cases a6.getLsbD ((k + 22) % 32) <;> cases msb.getLsbD ((k + 2) % 32) <;>
        cases msb.getLsbD ((k + 13) % 32) <;> cases msb.getLsbD ((k + 22) % 32) <;> rfl
    rw [hxor, BitVec.getLsbD_xor]
    have h0 : (bigSigma0 msb).getLsbD j = false := by
      have hall : ∀ k : Fin 32, k.val < 7 → (bigSigma0 msb).getLsbD k.val = false := by decide
      exact hall ⟨j, by omega⟩ hj
    rw [h0, Bool.xor_false]
  have ht2_1_low : ∀ j, j < 7 →
      (temp2 (a6 ^^^ msb) (~~~s.c) a4).getLsbD j = (temp2 a6 (~~~s.c) a4).getLsbD j := by
    intro j hj
    apply lowEq_add (n := 7) (by decide) hS0_low _ j hj
    intro k hk
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, lowEq_xor_msb a6 k (by omega)]
  have ht2_2_low : ∀ j, j < 7 →
      (temp2 s.c (a6 ^^^ msb) (~~~s.c)).getLsbD j = (temp2 s.c a6 (~~~s.c)).getLsbD j := by
    intro j hj
    apply lowEq_add (n := 7) (by decide) (fun _ _ => rfl) _ j hj
    intro k hk
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, lowEq_xor_msb a6 k (by omega)]
  have hch_low : ∀ j, j < 7 →
      (choose (u ^^^ msb) 0xffffffff#32 (a4 + (s.c - temp2 s.c (a6 ^^^ msb) (~~~s.c)))).getLsbD j =
      (choose u 0xffffffff#32 (a4 + (s.c - temp2 s.c a6 (~~~s.c)))).getLsbD j := by
    intro j hj
    rw [choose_allOnes_eq_or, choose_allOnes_eq_or, BitVec.getLsbD_or, BitVec.getLsbD_or,
        lowEq_xor_msb u j (by omega)]
    congr 1
    apply lowEq_add (n := 7) (by decide) (fun _ _ => rfl) _ j hj
    exact lowEq_sub (n := 7) (by decide) (fun _ _ => rfl) ht2_2_low
  have hw10_diff_low : ∀ j, j < 7 →
      (s.w a1 a2 a4 a6 10 - s.w a1 a2 a4 (a6 ^^^ msb) 10).getLsbD j =
      (bigSigma1 (u ^^^ msb) - bigSigma1 u).getLsbD j := by
    intro j hj
    have hw_eq : s.w a1 a2 a4 a6 10 - s.w a1 a2 a4 (a6 ^^^ msb) 10 =
        ((bigSigma1 (u ^^^ msb) - bigSigma1 u) +
          (choose (u ^^^ msb) 0xffffffff#32 (a4 + (s.c - temp2 s.c (a6 ^^^ msb) (~~~s.c))) -
           choose u 0xffffffff#32 (a4 + (s.c - temp2 s.c a6 (~~~s.c))))) -
        (temp2 (a6 ^^^ msb) (~~~s.c) a4 - temp2 a6 (~~~s.c) a4) := by
      have hrearr : ∀ T A B K m1 m0 s1 s0 c1 c0 : Word,
          (T - ((A + (B - m0)) + (s0 + c0 + K))) -
          (T - ((A + (B - m1)) + (s1 + c1 + K))) =
          ((s1 - s0) + (c1 - c0)) - (m1 - m0) := by
        intro T A B K m1 m0 s1 s0 c1 c0
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc (T + (-A + (-B + m0) + (-s0 + -c0 + -K))) + (-T + (A + (B + -m1) + (s1 + c1 + K)))
            = (T + -T) + (A + -A) + (B + -B) + (K + -K) + ((s1 + -s0) + (c1 + -c0) + (-m1 + m0)) := by ac_rfl
          _ = (s1 + -s0) + (c1 + -c0) + (-m1 + m0) := by simp only [BitVec.add_right_neg, BitVec.zero_add]
      change (s.a11 - temp2 s.a10 a9c s.c -
          ((s.c + (s.c - temp2 a6 (~~~s.c) a4)) +
            (bigSigma1 u + choose u ((~~~s.c) + (a9c - temp2 s.c s.c a6))
              (a4 + (s.c - temp2 s.c a6 (~~~s.c))) + s.coeff 10))) -
        (s.a11 - temp2 s.a10 a9c s.c -
          ((s.c + (s.c - temp2 (a6 ^^^ msb) (~~~s.c) a4)) +
            (bigSigma1 ((a6 ^^^ msb) + (s.a10 - t10)) +
              choose ((a6 ^^^ msb) + (s.a10 - t10)) ((~~~s.c) + (a9c - temp2 s.c s.c (a6 ^^^ msb)))
                (a4 + (s.c - temp2 s.c (a6 ^^^ msb) (~~~s.c))) + s.coeff 10))) = _
      rw [he9_1, he9_2, xor_msb_add]
      exact hrearr _ _ _ _ _ _ _ _ _ _
    rw [hw_eq]
    have hc0 : ∀ k, k < 7 →
        (choose (u ^^^ msb) 0xffffffff#32 (a4 + (s.c - temp2 s.c (a6 ^^^ msb) (~~~s.c))) -
         choose u 0xffffffff#32 (a4 + (s.c - temp2 s.c a6 (~~~s.c)))).getLsbD k = (0#32 : Word).getLsbD k := by
      intro k hk; rw [BitVec.getLsbD_zero]; exact sub_lowEq_zero (by decide) hch_low k hk
    have hm0 : ∀ k, k < 7 →
        (temp2 (a6 ^^^ msb) (~~~s.c) a4 - temp2 a6 (~~~s.c) a4).getLsbD k = (0#32 : Word).getLsbD k := by
      intro k hk; rw [BitVec.getLsbD_zero]; exact sub_lowEq_zero (by decide) ht2_1_low k hk
    have h1 := lowEq_sub (n := 7) (by decide)
      (lowEq_add (n := 7) (by decide) (a := bigSigma1 (u ^^^ msb) - bigSigma1 u)
        (b := bigSigma1 (u ^^^ msb) - bigSigma1 u) (fun _ _ => rfl) hc0) hm0 j hj
    simpa [BitVec.add_zero, BitVec.sub_zero] using h1
  have hS1_diff : ∀ j, j < 7 → (bigSigma1 (u ^^^ msb) - bigSigma1 u).getLsbD j = decide (j = 6) := by
    intro j hj
    rw [bigSigma1_xor, show bigSigma1 msb = 0x02100040#32 by decide]
    have hlow6 : ∀ k, k < 6 → (bigSigma1 u ^^^ 0x02100040#32).getLsbD k = (bigSigma1 u).getLsbD k := by
      intro k hk
      have h0 : (0x02100040#32 : Word).getLsbD k = false := by
        have hall : ∀ r : Fin 32, r.val < 6 → (0x02100040#32 : Word).getLsbD r.val = false := by decide
        exact hall ⟨k, by omega⟩ hk
      rw [BitVec.getLsbD_xor, h0, Bool.xor_false]
    by_cases h6 : j < 6
    · rw [sub_lowEq_zero (n := 6) (by decide) hlow6 j h6]
      simp [show j ≠ 6 by omega]
    · have hj6 : j = 6 := by omega
      subst hj6
      have hmod : ((bigSigma1 u ^^^ 0x02100040#32) - bigSigma1 u).toNat % 256 =
          if (bigSigma1 u).getLsbD 6 then 192 else 64 := by
        let z := bigSigma1 u
        let z8 := z.toNat % 256
        have hz8_lt : z8 < 256 := Nat.mod_lt _ (by decide)
        have ha8 : (z ^^^ 0x02100040#32).toNat % 256 = z8 ^^^ 64 := by
          rw [BitVec.toNat_xor, Nat.xor_mod_two_pow (n := 8)]; rfl
        have hsub8 : ((z ^^^ 0x02100040#32) - z).toNat % 256 = ((z8 ^^^ 64) + 256 - z8) % 256 := by
          rw [BitVec.toNat_sub]
          have hzl : z.toNat < 2 ^ 32 := z.isLt
          have h1 : (2 ^ 32 - z.toNat + (z ^^^ 0x02100040#32).toNat) % 256 =
              ((z ^^^ 0x02100040#32).toNat % 256 + 256 - z.toNat % 256) % 256 := by omega
          rw [Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 2 ^ 32), h1, ha8]
        rw [hsub8, nat_xor_64_clean z8 hz8_lt]
        have hbit6 : z.getLsbD 6 = Nat.testBit z8 6 := by
          rw [BitVec.getLsbD, show z8 = z.toNat % 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]; simp
        rw [hbit6]
        cases hb : Nat.testBit z8 6 with
        | true =>
          have hge : 64 ≤ z8 := by
            rw [Nat.testBit_eq_decide_div_mod_eq, show 2 ^ 6 = 64 by decide] at hb
            have hodd : (z8 / 64) % 2 = 1 := of_decide_eq_true hb
            omega
          simp only [↓reduceIte]; omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
      have hbit6 : ((bigSigma1 u ^^^ 0x02100040#32) - bigSigma1 u).getLsbD 6 =
          Nat.testBit (((bigSigma1 u ^^^ 0x02100040#32) - bigSigma1 u).toNat % 256) 6 := by
        rw [BitVec.getLsbD, show (256 : Nat) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow]; simp
      rw [hbit6, hmod]
      cases (bigSigma1 u).getLsbD 6 <;> decide
  have hres_diff : ∀ j, j < 7 →
      (s.localRes a1 a2 a4 (a6 ^^^ msb) 17 - s.localRes a1 a2 a4 a6 17).getLsbD j = decide (j = 6) := by
    intro j hj
    rw [hdiff, hw10_diff_low j hj, hS1_diff j hj]
  have hadd_eq : s.localRes a1 a2 a4 (a6 ^^^ msb) 17 =
      s.localRes a1 a2 a4 a6 17 + (s.localRes a1 a2 a4 (a6 ^^^ msb) 17 - s.localRes a1 a2 a4 a6 17) := by
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have hcarry0 : ∀ k, k ≤ 6 →
      BitVec.carry k (s.localRes a1 a2 a4 a6 17)
        (s.localRes a1 a2 a4 (a6 ^^^ msb) 17 - s.localRes a1 a2 a4 a6 17) false = false := by
    intro k hk
    induction k with
    | zero => simp
    | succ r ih =>
      rw [BitVec.carry_succ, ih (by omega), hres_diff r (by omega),
          show decide (r = 6) = false by simp [show r ≠ 6 by omega]]
      simp
  constructor
  · intro i hi
    rw [hadd_eq, BitVec.getLsbD_add (by omega), hcarry0 i (by omega), hres_diff i (by omega),
        show decide (i = 6) = false by simp [show i ≠ 6 by omega]]
    simp
  · rw [hadd_eq, BitVec.getLsbD_add (by decide), hcarry0 6 (Nat.le_refl 6), hres_diff 6 (by decide)]
    simp

/-- **Exact Universal `|DLCT| = 1` Law of `LinearA6_20` `E19` under `a6 ^= msb`**:
Because `E19` is affine `+a6`, flipping bit 31 of `a6` flips ONLY bit 31 of `E19` across ALL `2^256`
IVs and targets (`DLCT = +1` on bits `0..30`, `DLCT = -1` on bit `31`)! -/
theorem linearA6_e19_a6_msb_flip_bit31 (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.localRes a1 a2 a4 (a6 ^^^ msb) 19 = s.localRes a1 a2 a4 a6 19 ^^^ msb := by
  rw [Step20CrossSigmaAndLinearA6.e19_linear_a6 s a1 a2 a4 (a6 ^^^ msb),
      Step20CrossSigmaAndLinearA6.e19_linear_a6 s a1 a2 a4 a6, add_xor_msb]

/-- **Exact Universal `|DLCT| = 1` Law of `LinearA6_20` `E16` under `a2 ^= msb`**:
Across ALL `2^256` IVs and ALL `2^256` targets, flipping bit 31 of `a2` leaves bits `0..12` of
`E16` 100% INVARIANT (`DLCT = +1`) AND 100% DETERMINISTICALLY FLIPS bit `13` of `E16` (`DLCT = -1`)! -/
theorem linearA6_e16_a2_msb_low13_inv_bit13_flip (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    (∀ i : Nat, i < 13 →
      (s.localRes a1 (a2 ^^^ msb) a4 a6 16).getLsbD i = (s.localRes a1 a2 a4 a6 16).getLsbD i) ∧
    ((s.localRes a1 (a2 ^^^ msb) a4 a6 16).getLsbD 13 = !(s.localRes a1 a2 a4 a6 16).getLsbD 13) := by
  rw [Step20CrossSigmaAndLinearA6.e16_indep_a4_a6 s a1 (a2 ^^^ msb) a4 a6,
      Step20CrossSigmaAndLinearA6.e16_indep_a4_a6 s a1 a2 a4 a6]
  have hw1 : ∀ x : Word, s.w a1 x 0 0 1 = x + s.b1 a1 := by
    intro x
    change impliedWord (s.coeff 1) (s.historyAt a1 0 0 0 1) x =
      x + impliedWord (s.coeff 1) (s.historyAt a1 0 0 0 1) 0#32
    simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]
  have hw9 : ∀ x : Word, s.w a1 x 0 0 9 = s.w a1 0 0 0 9 - x := by
    intro x
    exact impliedWord_oldest (s.coeff 9) (s.historyAt a1 0 0 0 9) s.a10 x
  have hform : ∀ x : Word,
      s.localRes a1 x 0 0 16 =
        (s.w a1 0 0 0 16 - smallSigma1 (s.w a1 0 0 0 14) - s.w a1 0 0 0 9 - s.w a1 0 0 0 0) -
          (smallSigma0 (x + s.b1 a1) - x) := by
    intro x
    change s.w a1 0 0 0 16 - (smallSigma1 (s.w a1 0 0 0 14) + s.w a1 x 0 0 9 +
        smallSigma0 (s.w a1 x 0 0 1) + s.w a1 0 0 0 0) = _
    rw [hw1 x, hw9 x]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    ac_rfl
  rw [hform (a2 ^^^ msb), hform a2, xor_msb_add]
  let R := s.w a1 0 0 0 16 - smallSigma1 (s.w a1 0 0 0 14) - s.w a1 0 0 0 9 - s.w a1 0 0 0 0
  change (∀ i : Nat, i < 13 →
      (R - (smallSigma0 ((a2 + s.b1 a1) ^^^ msb) - (a2 ^^^ msb))).getLsbD i =
      (R - (smallSigma0 (a2 + s.b1 a1) - a2)).getLsbD i) ∧
    ((R - (smallSigma0 ((a2 + s.b1 a1) ^^^ msb) - (a2 ^^^ msb))).getLsbD 13 =
     !(R - (smallSigma0 (a2 + s.b1 a1) - a2)).getLsbD 13)
  let u := a2 + s.b1 a1
  have hs0_xor : smallSigma0 (u ^^^ msb) = smallSigma0 u ^^^ smallSigma0 msb := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [smallSigma0, BitVec.getLsbD_xor, rotateRight_getLsbD_mod _ _ _ hk,
      BitVec.getLsbD_ushiftRight]
    cases u.getLsbD ((k + 7) % 32) <;> cases u.getLsbD ((k + 18) % 32) <;>
      cases msb.getLsbD ((k + 7) % 32) <;> cases msb.getLsbD ((k + 18) % 32) <;>
      cases u.getLsbD (3 + k) <;> cases msb.getLsbD (3 + k) <;> rfl
  have hs0_msb : smallSigma0 msb = 0x11002000#32 := by decide
  have hlow13_s0 : ∀ j, j < 13 → (smallSigma0 (u ^^^ msb)).getLsbD j = (smallSigma0 u).getLsbD j := by
    intro j hj
    rw [hs0_xor, hs0_msb, BitVec.getLsbD_xor]
    have h0 : (0x11002000#32 : Word).getLsbD j = false := by
      have hall : ∀ r : Fin 32, r.val < 13 → (0x11002000#32 : Word).getLsbD r.val = false := by decide
      exact hall ⟨j, by omega⟩ hj
    rw [h0, Bool.xor_false]
  have hq0_low13 : ∀ k, k < 13 →
      (smallSigma0 (u ^^^ msb) - (a2 ^^^ msb)).getLsbD k = (smallSigma0 u - a2).getLsbD k :=
    lowEq_sub (n := 13) (by decide) hlow13_s0 (fun j hj => lowEq_xor_msb a2 j (by omega))
  constructor
  · intro i hi
    exact lowEq_sub (n := 13) (by decide) (fun _ _ => rfl) hq0_low13 i hi
  · have hbit13_s0 : (smallSigma0 (u ^^^ msb)).getLsbD 13 = !(smallSigma0 u).getLsbD 13 := by
      rw [hs0_xor, hs0_msb, BitVec.getLsbD_xor]
      have h1 : (0x11002000#32 : Word).getLsbD 13 = true := by decide
      rw [h1, Bool.xor_true]
    have hrearr : ∀ R₀ S A : Word, R₀ - (S - A) = (R₀ + A) - S := by
      intro R₀ S A; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    rw [hrearr, hrearr, add_xor_msb]
    have hlow13_neg : ∀ j, j < 13 → (-smallSigma0 (u ^^^ msb)).getLsbD j = (-smallSigma0 u).getLsbD j :=
      lowEq_neg (n := 13) (by decide) hlow13_s0
    have hbit13_neg : (-smallSigma0 (u ^^^ msb)).getLsbD 13 = !(-smallSigma0 u).getLsbD 13 := by
      rw [BitVec.neg_eq_not_add, BitVec.neg_eq_not_add,
          BitVec.getLsbD_add (by decide), BitVec.getLsbD_add (by decide)]
      have hc : BitVec.carry 13 (~~~smallSigma0 (u ^^^ msb)) 1#32 false =
          BitVec.carry 13 (~~~smallSigma0 u) 1#32 false := by
        apply lowEq_carry _ (fun _ _ => rfl) 13 (Nat.le_refl 13)
        intro j hj
        simp only [BitVec.getLsbD_not, show j < 32 by omega, decide_true, Bool.true_and,
          hlow13_s0 j hj]
      simp only [hc, BitVec.getLsbD_not, show (13 : Nat) < 32 by decide, decide_true,
        Bool.true_and, hbit13_s0]
      cases (smallSigma0 u).getLsbD 13 <;> cases (1#32 : Word).getLsbD 13 <;>
        cases BitVec.carry 13 (~~~smallSigma0 u) 1#32 false <;> rfl
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
        BitVec.getLsbD_add (by decide), BitVec.getLsbD_add (by decide)]
    have hc2 : BitVec.carry 13 ((R + a2) ^^^ msb) (-smallSigma0 (u ^^^ msb)) false =
        BitVec.carry 13 (R + a2) (-smallSigma0 u) false :=
      lowEq_carry (fun j hj => lowEq_xor_msb _ j (by omega)) hlow13_neg 13 (Nat.le_refl 13)
    rw [hc2, lowEq_xor_msb _ 13 (by decide), hbit13_neg]
    cases (R + a2).getLsbD 13 <;> cases (-smallSigma0 u).getLsbD 13 <;>
      cases BitVec.carry 13 (R + a2) (-smallSigma0 u) false <;> rfl

end WordRecurrences.StepLeanFirstR21NonAdditiveCommAndSignedDigit
