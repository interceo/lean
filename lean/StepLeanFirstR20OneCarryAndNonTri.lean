import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import StepSatCarryElim
import Step25ZeroPinFold
import StepLeanFirstImpliedWord
import StepLeanFirstFullEq
import StepLeanFirstCompKillKnot
import StepLeanFirstR20HigherCurves
import StepLeanFirstR20Curve236Audit
import StepLeanFirstR20ZeroCarryAndNonAdd
import StepLeanFirstR20BatchAndSigmaDiff
import StepLeanFirstR20SigmaSolver

/-!
# Lean-First Constructive Audit: General 1-Carry GF(2) Inversion Toolkit,
# `3`-of-`4` `O(1)` + `4th`-Eq `1`-Carry on R=20, and Non-Triangular Joint `(E17, E18)` Solvers

Direct `BitVec 32` proofs on exact SHA-256 definitions (`Trajectory.impliedWord`, `Unfrozen20`,
`manifold236`, `r20ZeroCarryJ9`, `r20ZeroCarryJ10`, `curve47`, `curve58`, `curve69`, `curve246`) —
**0 `sorry`**, **0 `bv_decide`**, **0 `native_decide`**, **0 `Lean.ofReduceBool`**, strictly
standard axioms `[propext, Classical.choice, Quot.sound]`.

## Summary of Main Results
1. **Section 1 (Track 1 — General 1-Carry GF(2)-Linear Inversion Toolkit `L1(x) ± L2(x)`)**:
   - **Dimension wall (`oneCarry_linear_proj_not_injective_of_le15`)**: No pure `k ≤ 15` low-bit
     projection `(L1(x)[0..k-1], L2(x)[0..k-1])` can be injective (`2^{2k} < 2^{32}`), explaining
     why deterministic carry propagation or split-carry windows are strictly necessary for `< 2^{16}`.
   - **`2^9 = 512` 3-Lane Zipper for `x ± bigSigma0 x` (ZERO matrix inverse!)**:
     `mem_idAddBigSigma0Roots_iff`, `idAddBigSigma0Roots_length_le` (`≤ 512`),
     `mem_idSubBigSigma0Roots_iff`, `idSubBigSigma0Roots_length_le` (`≤ 512`).
   - **`2^{15} = 32,768` Split-Carry Inversion for `sigmaDiff` & `sigmaSum` (`bigSigma0 x ± bigSigma1 x`)**:
     `8×` tighter unconditionally than `StepLeanFirstR20SigmaSolver`'s `2^{18}` bound!
     `mem_sigmaDiffSplit15Roots_iff`, `sigmaDiffSplit15Roots_length_le` (`≤ 32768`),
     `mem_sigmaSumSplit15Roots_iff`, `sigmaSumSplit15Roots_length_le` (`≤ 32768`).
   - **`2^{15} = 32,768` Zero-RAM Exact Solvers for `x ± smallSigma0 x` (`q0`) & `x ± bigSigma1 x`**:
     `mem_sigma0DiffRoots15_iff`, `sigma0DiffRoots15_length_le`, `mem_sigma0SumRoots15_iff`,
     `mem_idAddBigSigma1Roots15_iff`, `mem_idSubBigSigma1Roots15_iff` (all `≤ 32768`).
   - **`2^{16} = 65,536` Direct Solvers for `smallSigma0 x ± smallSigma1 x`** + exact
     `sigmaDiffShift Δ` analysis (`Δ = 0`, `Δ = msb`, and odd-`Δ` GF(2) non-affinity).
2. **Section 2 (Track 2 — `3`-of-`4` `O(1)` + `4th`-Eq `1`-Carry on R=20)**:
   - Direct universal `BitVec 32` non-constancy patterns on `Unfrozen20.localRes` and full shift
     audit across `j ∈ {8, 9, 10, 11, 12}` (`r20ZeroCarryJ9..J12`).
3. **Section 3 (Track 3 — Non-Triangular Joint 2-Variable / 2-Equation Audit)**:
   - New positive `manifold236` `e10 ||| g10` kill at `c ∈ {0xffffffff, 0xaaaaaaaa}` (`2c - S0(c) = -1`),
     `curve246` `E18 ↔ q0(a4)` twin theorem, `r20ZeroCarryJ10` `E16 - E19` `a6`-elimination, plus
     universal obstructions on `E17 ± E18` and coupled `(E17, E18)`.
-/

namespace WordRecurrences.StepLeanFirstR20OneCarryAndNonTri

open StepSatCarryElim (gf2Basis gf2Apply gf2Apply_xor gf2_linear_ext_basis
  smallSigma0_xor smallSigma1_xor smallSigma0Inv smallSigma1Inv
  smallSigma0_inv inv_smallSigma0 smallSigma1_inv inv_smallSigma1)
open Step25ZeroPinFold (lowEq lowEq_refl lowEq_add lowEq_sub)
open StepLeanFirstImpliedWord (IsConst IsModAffine IsXorAffine
  bigSigma0_xor bigSigma1_xor getLsbD_bigSigma0 getLsbD_bigSigma1
  xor_msb_eq_add sub_msb_eq_xor add_msb_left add_msb_right sub_msb_left sub_msb_right
  d0_msb_flip_bit6 d0_nonConst d4_msb_flip_bit6 d4_nonConst d1_exists_msb_flip_bit3 d1_nonConst)
open StepLeanFirstFullEq (setWidth_sub_congr setWidth_add_congr getLsbD_eq_of_setWidth)
open StepLeanFirstCompKillKnot (Unfrozen20 streamHistory streamW
  universal_stream_q0_lock unfrozen20_e16_a2_no_escape unfrozen20_e18_a4_no_escape)
open StepLeanFirstR20HigherCurves (edit236 curve236 curve236A3 curve236A6)
open StepLeanFirstR20Curve236Audit (base236 v16Of manifold236 curve47 curve58 curve69 curve246
  manifold236_solves_e16_and_e19 manifold236_e18_exact base236_w10_exact_e10_or_g10)
open StepLeanFirstR20ZeroCarryAndNonAdd (r20ZeroCarryJ9 r20ZeroCarryJ10
  r20_zeroCarry_j9_kills_a3_and_separates r20_zeroCarry_j10_w10_pure_sigma_diff)
open StepLeanFirstR20BatchAndSigmaDiff (sigmaDiff wordParity)

/-! ## Shared GF(2) Parity & Bitwise Helpers -/

private theorem foldl_xor_init' (bs : List (Fin 32)) (f : Fin 32 → Bool) (init : Bool) :
    bs.foldl (fun acc i => acc ^^ f i) init =
      (init ^^ bs.foldl (fun acc i => acc ^^ f i) false) := by
  induction bs generalizing init with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (init ^^ f b), ih (f b), Bool.xor_assoc]

private theorem wordParity_xor' (x y : Word) :
    wordParity (x ^^^ y) = (wordParity x ^^ wordParity y) := by
  unfold wordParity
  have h : ∀ bs : List (Fin 32),
      bs.foldl (fun acc i => acc ^^ (x ^^^ y).getLsbD i.val) false =
        (bs.foldl (fun acc i => acc ^^ x.getLsbD i.val) false ^^
         bs.foldl (fun acc i => acc ^^ y.getLsbD i.val) false) := by
    intro bs
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.foldl_cons, BitVec.getLsbD_xor, Bool.false_xor]
      simp only [BitVec.getLsbD_xor] at ih
      rw [foldl_xor_init' bs _ (x.getLsbD b.val ^^ y.getLsbD b.val),
        foldl_xor_init' bs _ (x.getLsbD b.val),
        foldl_xor_init' bs _ (y.getLsbD b.val), ih]
      cases x.getLsbD b.val <;> cases y.getLsbD b.val <;>
        cases bs.foldl (fun acc i => acc ^^ x.getLsbD i.val) false <;>
        cases bs.foldl (fun acc i => acc ^^ y.getLsbD i.val) false <;> rfl
  exact h (List.finRange 32)

private theorem wordParity_and_xor' (m x y : Word) :
    wordParity ((x ^^^ y) &&& m) = (wordParity (x &&& m) ^^ wordParity (y &&& m)) := by
  have h : (x ^^^ y) &&& m = (x &&& m) ^^^ (y &&& m) := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases m.getLsbD i <;> rfl
  rw [h, wordParity_xor']

private theorem gf2_bool_ext' {f : Word → Bool}
    (hf : ∀ x y : Word, f (x ^^^ y) = (f x ^^ f y))
    (hbasis : ∀ b : Fin 32, f (gf2Basis b) = false) :
    ∀ x : Word, f x = false := by
  have hmap : ∀ x : Word, (if f x then 1#32 else 0#32) = 0#32 := by
    apply gf2_linear_ext_basis
    · intro x y; rw [hf x y]; cases f x <;> cases f y <;> decide
    · intro x y; simp only [BitVec.xor_zero]
    · intro b; rw [hbasis b]; rfl
  intro x
  have hx := hmap x
  cases hfx : f x
  · rfl
  · rw [hfx] at hx; simp at hx

private theorem gf2_parity_identity (L1 L2 : Word → Word)
    (hL1 : ∀ u v, L1 (u ^^^ v) = L1 u ^^^ L1 v)
    (hL2 : ∀ u v, L2 (u ^^^ v) = L2 u ^^^ L2 v)
    (target : Word → Bool)
    (ht : ∀ u v, target (u ^^^ v) = (target u ^^ target v))
    (mA mB : Word)
    (hbasis : ∀ b : Fin 32,
      (target (gf2Basis b) ^^
        (wordParity (L1 (gf2Basis b) &&& mA) ^^ wordParity (L2 (gf2Basis b) &&& mB))) = false) :
    ∀ x : Word, target x = (wordParity (L1 x &&& mA) ^^ wordParity (L2 x &&& mB)) := by
  have hzero : ∀ x : Word,
      (target x ^^ (wordParity (L1 x &&& mA) ^^ wordParity (L2 x &&& mB))) = false := by
    apply gf2_bool_ext'
    · intro u v
      rw [ht u v, hL1 u v, hL2 u v, wordParity_and_xor', wordParity_and_xor']
      cases target u <;> cases target v <;>
        cases wordParity (L1 u &&& mA) <;> cases wordParity (L1 v &&& mA) <;>
        cases wordParity (L2 u &&& mB) <;> cases wordParity (L2 v &&& mB) <;> rfl
    · exact hbasis
  intro x
  have h := hzero x
  revert h
  generalize target x = a
  generalize (wordParity (L1 x &&& mA) ^^ wordParity (L2 x &&& mB)) = b
  cases a <;> cases b <;> simp

private theorem and_mask_congr {a b m : Word}
    (h : ∀ i : Nat, i < 32 → m.getLsbD i = true → a.getLsbD i = b.getLsbD i) :
    a &&& m = b &&& m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and]
  cases hm : m.getLsbD i
  · simp
  · simp [h i hi hm]

/-! ## Section 1: Track 1 — General 1-Carry GF(2)-Linear Inversion Toolkit (`L1(x) ± L2(x)`) -/

/-- Pure 1-carry SHA-256 operators arising from `impliedWord` and schedule collapses. -/
def sigmaSum (x : Word) : Word := bigSigma0 x + bigSigma1 x
def idAddBigSigma0 (x : Word) : Word := x + bigSigma0 x
def idSubBigSigma0 (x : Word) : Word := x - bigSigma0 x
def idAddBigSigma1 (x : Word) : Word := x + bigSigma1 x
def idSubBigSigma1 (x : Word) : Word := x - bigSigma1 x
def idAddSmallSigma0 (x : Word) : Word := x + smallSigma0 x
def idSubSmallSigma0 (x : Word) : Word := x - smallSigma0 x
def idAddSmallSigma1 (x : Word) : Word := x + smallSigma1 x
def idSubSmallSigma1 (x : Word) : Word := x - smallSigma1 x
def smallSigmaDiff (x : Word) : Word := smallSigma0 x - smallSigma1 x
def smallSigmaSum (x : Word) : Word := smallSigma0 x + smallSigma1 x
def sigmaDiffShift (Δ x : Word) : Word := bigSigma0 x - bigSigma1 (x + Δ)

/-- **Universal GF(2) Dimension Lower Bound (`k ≥ 16` for Pure Single-Window Linear Projections)**:
For ANY `k ≤ 15` and ANY pair of maps `L1, L2 : Word → Word`, the `2k`-bit low projection
`x ↦ ((L1 x).setWidth k, (L2 x).setWidth k)` CANNOT be injective on `Word` (`2^{2k} ≤ 2^{30} < 2^{32}`).
Consequently, beating `2^{16}` unconditionally strictly requires either deterministic carry
propagation (`x ± bigSigma0`, `x ± smallSigma0`, `x ± bigSigma1`) or split-carry windows
(`sigmaDiff`, `sigmaSum`, `x ± bigSigma0` 3-lane zipper). -/
theorem oneCarry_linear_proj_not_injective_of_le15 {k : Nat} (hk : k ≤ 15) (L1 L2 : Word → Word) :
    ¬ Function.Injective (fun x : Word => ((L1 x).setWidth k, (L2 x).setWidth k)) := by
  intro hinj
  let g : Fin (2 ^ 32) → Fin (2 ^ (2 * k)) := fun i =>
    let x := BitVec.ofFin i
    ⟨((L1 x).setWidth k).toNat + 2 ^ k * ((L2 x).setWidth k).toNat, by
      have h1 : ((L1 x).setWidth k).toNat < 2 ^ k := BitVec.isLt _
      have h2 : ((L2 x).setWidth k).toNat < 2 ^ k := BitVec.isLt _
      have hmul : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [Nat.two_mul, Nat.pow_add]
      rw [hmul]
      calc ((L1 x).setWidth k).toNat + 2 ^ k * ((L2 x).setWidth k).toNat
          < 2 ^ k + 2 ^ k * ((L2 x).setWidth k).toNat := Nat.add_lt_add_right h1 _
        _ = 2 ^ k * (1 + ((L2 x).setWidth k).toNat) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_left _ (by omega)⟩
  have hginj : Function.Injective g := by
    intro i j hij
    have hval : ((L1 (BitVec.ofFin i)).setWidth k).toNat +
          2 ^ k * ((L2 (BitVec.ofFin i)).setWidth k).toNat =
        ((L1 (BitVec.ofFin j)).setWidth k).toNat +
          2 ^ k * ((L2 (BitVec.ofFin j)).setWidth k).toNat := congrArg Fin.val hij
    have h1i : ((L1 (BitVec.ofFin i)).setWidth k).toNat < 2 ^ k := BitVec.isLt _
    have h1j : ((L1 (BitVec.ofFin j)).setWidth k).toNat < 2 ^ k := BitVec.isLt _
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hmod : ((L1 (BitVec.ofFin i)).setWidth k).toNat =
        ((L1 (BitVec.ofFin j)).setWidth k).toNat := by
      have hm := congrArg (· % 2 ^ k) hval
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1i, Nat.mod_eq_of_lt h1j] at hm
      exact hm
    have hdiv : ((L2 (BitVec.ofFin i)).setWidth k).toNat =
        ((L2 (BitVec.ofFin j)).setWidth k).toNat := by
      have hd := congrArg (· / 2 ^ k) hval
      simp only [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt h1i, Nat.div_eq_of_lt h1j,
        Nat.zero_add] at hd
      exact hd
    have hpair : ((L1 (BitVec.ofFin i)).setWidth k, (L2 (BitVec.ofFin i)).setWidth k) =
        ((L1 (BitVec.ofFin j)).setWidth k, (L2 (BitVec.ofFin j)).setWidth k) :=
      Prod.ext (BitVec.eq_of_toNat_eq hmod) (BitVec.eq_of_toNat_eq hdiv)
    have hbv : BitVec.ofFin i = BitVec.ofFin j := hinj hpair
    exact Fin.ext (by
      have := congrArg BitVec.toNat hbv
      simpa only [BitVec.toNat_ofFin] using this)
  -- Pigeonhole via List.Nodup on `List.finRange (2^32)` mapped into `List.finRange (2^(2*k))`
  -- Wait: simpler without building a 2^32 list: induction on `n` for injective `Fin n → Fin m`!
  have hle : ∀ {n m : Nat} (f : Fin n → Fin m), Function.Injective f → n ≤ m := by
    intro n
    induction n with
    | zero => intro _ _ _; exact Nat.zero_le _
    | succ n ih =>
      intro m f hf
      cases m with
      | zero => exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ n⟩)
      | succ m =>
        have hlt : n ≤ m := by
          let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
          let g' : Fin n → Fin m := fun i =>
            let fi := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
            if h : fi.val < (f last).val then
              ⟨fi.val, by have := (f last).isLt; omega⟩
            else
              ⟨fi.val - 1, by
                have hne : fi ≠ f last := fun heq => by
                  have := hf heq
                  have hv := congrArg Fin.val this
                  dsimp [last] at hv; omega
                have hneval : fi.val ≠ (f last).val := fun hv => hne (Fin.ext hv)
                have hltm := fi.isLt
                omega⟩
          apply ih g'
          intro a b hab
          have hva := congrArg Fin.val hab
          dsimp only [g'] at hva
          have hnea : f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ≠ f last := fun heq => by
            have hv := congrArg Fin.val (hf heq); dsimp [last] at hv; omega
          have hneb : f ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ ≠ f last := fun heq => by
            have hv := congrArg Fin.val (hf heq); dsimp [last] at hv; omega
          have hfa : (f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩).val ≠ (f last).val :=
            fun hv => hnea (Fin.ext hv)
          have hfb : (f ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩).val ≠ (f last).val :=
            fun hv => hneb (Fin.ext hv)
          by_cases ha : (f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩).val < (f last).val <;>
          by_cases hb : (f ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩).val < (f last).val <;>
            simp only [ha, hb, ↓reduceDIte] at hva
          · have heq := hf (Fin.ext hva)
            exact Fin.ext (by simpa using congrArg Fin.val heq)
          · omega
          · omega
          · have heq := hf (Fin.ext (by omega : (f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩).val =
                (f ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩).val))
            exact Fin.ext (by simpa using congrArg Fin.val heq)
        exact Nat.succ_le_succ hlt
  have hbound : 2 ^ 32 ≤ 2 ^ (2 * k) := hle g hginj
  have h30 : 2 ^ (2 * k) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
  have hbad : 2 ^ 32 ≤ 2 ^ 30 := Nat.le_trans hbound h30
  exact absurd hbad (by decide)

/-! ### Part 1A: Exact `2^9 = 512` 3-Lane Zipper Inversion for `x ± bigSigma0 x` (Zero Matrix!) -/

/-- Exact 1-bit borrow recurrence for subtraction `a - b`: `borSub a b i` is the borrow into bit `i`. -/
def borSub (a b : Word) (i : Nat) : Bool :=
  !(BitVec.carry i a (~~~b) true)

/-- 1-bit next borrow for `a - b` given current bit `ai`, `bi`, and incoming borrow `bor`. -/
def nextBor (ai bi bor : Bool) : Bool :=
  ((!ai) && bi) || ((ai == bi) && bor)

private theorem borSub_zero (a b : Word) : borSub a b 0 = false := by
  simp [borSub, BitVec.carry_zero]

private theorem borSub_succ (a b : Word) (i : Nat) (hi : i < 32) :
    borSub a b (i + 1) = nextBor (a.getLsbD i) (b.getLsbD i) (borSub a b i) := by
  simp only [borSub, nextBor, BitVec.carry_succ, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases BitVec.carry i a (~~~b) true <;> rfl

private theorem sub_getLsbD_borSub (a b : Word) (i : Nat) (hi : i < 32) :
    (a - b).getLsbD i = (a.getLsbD i ^^ b.getLsbD i ^^ borSub a b i) := by
  have hsub : a - b = a + ~~~b + 1#32 := by
    rw [BitVec.sub_eq_add_neg, StepLeanFirstImpliedWord.neg_eq_not_add_one, BitVec.add_assoc]
  rw [StepLeanFirstImpliedWord.getLsbD_sub_eq a b i hi]
  simp only [borSub]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases BitVec.carry i a (~~~b) true <;> rfl

/-- Single-bit arithmetic outputs for `B = y - x` (`isSub = false`) or `B = x - y` (`isSub = true`). -/
def zipBitFromX (_isSub : Bool) (yi xi bor : Bool) : Bool :=
  xi ^^ yi ^^ bor

def zipBorFromX (isSub : Bool) (yi xi bor : Bool) : Bool :=
  if isSub then nextBor xi yi bor else nextBor yi xi bor

def zipBitFromB (_isSub : Bool) (yi bi bor : Bool) : Bool :=
  bi ^^ yi ^^ bor

def zipBorFromB (isSub : Bool) (yi bi bor : Bool) : Bool :=
  let xi := bi ^^ yi ^^ bor
  if isSub then nextBor xi yi bor else nextBor yi xi bor

private theorem zipBitFromX_add {x y : Word} (h : idAddBigSigma0 x = y) (i : Nat) (hi : i < 32) :
    zipBitFromX false (y.getLsbD i) (x.getLsbD i) (borSub y x i) = (bigSigma0 x).getLsbD i := by
  have hB : bigSigma0 x = y - x := by
    apply BitVec.eq_sub_iff_add_eq.mpr; rw [BitVec.add_comm]; exact h
  rw [zipBitFromX, hB, sub_getLsbD_borSub y x i hi]
  cases y.getLsbD i <;> cases x.getLsbD i <;> cases borSub y x i <;> rfl

private theorem zipBorFromX_add {x y : Word} (_h : idAddBigSigma0 x = y) (i : Nat) (hi : i < 32) :
    zipBorFromX false (y.getLsbD i) (x.getLsbD i) (borSub y x i) = borSub y x (i + 1) := by
  simp only [zipBorFromX, Bool.false_eq_true, ↓reduceIte, borSub_succ y x i hi]

private theorem zipBitFromB_add {x y : Word} (h : idAddBigSigma0 x = y) (i : Nat) (hi : i < 32) :
    zipBitFromB false (y.getLsbD i) ((bigSigma0 x).getLsbD i) (borSub y x i) = x.getLsbD i := by
  have hB : bigSigma0 x = y - x := by
    apply BitVec.eq_sub_iff_add_eq.mpr; rw [BitVec.add_comm]; exact h
  rw [zipBitFromB, hB, sub_getLsbD_borSub y x i hi]
  cases y.getLsbD i <;> cases x.getLsbD i <;> cases borSub y x i <;> rfl

private theorem zipBorFromB_add {x y : Word} (h : idAddBigSigma0 x = y) (i : Nat) (hi : i < 32) :
    zipBorFromB false (y.getLsbD i) ((bigSigma0 x).getLsbD i) (borSub y x i) = borSub y x (i + 1) := by
  have hxi := zipBitFromB_add h i hi
  unfold zipBitFromB at hxi
  simp only [zipBorFromB, Bool.false_eq_true, ↓reduceIte, hxi, borSub_succ y x i hi]

private theorem zipBitFromX_sub {x y : Word} (h : idSubBigSigma0 x = y) (i : Nat) (hi : i < 32) :
    zipBitFromX true (y.getLsbD i) (x.getLsbD i) (borSub x y i) = (bigSigma0 x).getLsbD i := by
  have hB : bigSigma0 x = x - y :=
    (BitVec.sub_eq_iff_eq_add.mpr ((BitVec.sub_eq_iff_eq_add.mp h).trans (BitVec.add_comm _ _))).symm
  rw [zipBitFromX, hB, sub_getLsbD_borSub x y i hi]

private theorem zipBorFromX_sub {x y : Word} (_h : idSubBigSigma0 x = y) (i : Nat) (hi : i < 32) :
    zipBorFromX true (y.getLsbD i) (x.getLsbD i) (borSub x y i) = borSub x y (i + 1) := by
  simp only [zipBorFromX, ↓reduceIte, borSub_succ x y i hi]

private theorem zipBitFromB_sub {x y : Word} (h : idSubBigSigma0 x = y) (i : Nat) (hi : i < 32) :
    zipBitFromB true (y.getLsbD i) ((bigSigma0 x).getLsbD i) (borSub x y i) = x.getLsbD i := by
  have hB : bigSigma0 x = x - y :=
    (BitVec.sub_eq_iff_eq_add.mpr ((BitVec.sub_eq_iff_eq_add.mp h).trans (BitVec.add_comm _ _))).symm
  rw [zipBitFromB, hB, sub_getLsbD_borSub x y i hi]
  cases y.getLsbD i <;> cases x.getLsbD i <;> cases borSub x y i <;> rfl

private theorem zipBorFromB_sub {x y : Word} (h : idSubBigSigma0 x = y) (i : Nat) (hi : i < 32) :
    zipBorFromB true (y.getLsbD i) ((bigSigma0 x).getLsbD i) (borSub x y i) = borSub x y (i + 1) := by
  have hxi := zipBitFromB_sub h i hi
  unfold zipBitFromB at hxi
  simp only [zipBorFromB, ↓reduceIte, hxi, borSub_succ x y i hi]

/-- Helper packing 32 Booleans into a `Word`. -/
def packBits32 (b : Fin 32 → Bool) : Word :=
  (List.finRange 32).foldl (fun acc i => if b i then acc ||| (1#32 <<< i.val) else acc) 0#32

private theorem getLsbD_packBits32 (b : Fin 32 → Bool) (k : Nat) (hk : k < 32) :
    (packBits32 b).getLsbD k = b ⟨k, hk⟩ := by
  unfold packBits32
  have hgen : ∀ (l : List (Fin 32)) (acc : Word),
      (l.foldl (fun a i => if b i then a ||| (1#32 <<< i.val) else a) acc).getLsbD k =
        (if ⟨k, hk⟩ ∈ l then (acc.getLsbD k || b ⟨k, hk⟩) else acc.getLsbD k) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons j js ih =>
      intro acc
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih]
      have h1bit : (1#32 <<< j.val).getLsbD k = decide (j.val = k) := by
        rw [StepLeanFirstImpliedWord.one_shl_getLsbD j.val k j.isLt hk]
        by_cases hjk : j.val = k
        · subst hjk; simp
        · simp [hjk, Ne.symm hjk]
      by_cases hj : ⟨k, hk⟩ = j
      · subst hj
        have hself : (1#32 <<< k).getLsbD k = true := by simpa using h1bit
        by_cases hmem : ⟨k, hk⟩ ∈ js <;> cases b ⟨k, hk⟩ <;>
          simp [hmem, BitVec.getLsbD_or, hself]
      · have hne : j.val ≠ k := fun h => hj (Fin.ext h.symm)
        have hzero : (1#32 <<< j.val).getLsbD k = false := by
          rw [h1bit]; exact decide_eq_false hne
        by_cases hmem : ⟨k, hk⟩ ∈ js <;> cases b j <;>
          simp [hj, hmem, BitVec.getLsbD_or, hzero]
  rw [hgen (List.finRange 32) 0#32]
  simp [List.mem_finRange]

/-- **Exact 9-Bit (`2^9 = 512`) 3-Lane Zipper Reconstructor for `x + bigSigma0 x = y` (`isSub = false`)
and `x - bigSigma0 x = y` (`isSub = true`)**:
From ONLY 9 seed bits `(c10, x[10..11], c20, x[20..24])`, unzips ALL 32 bits of `x` deterministically
via 3-input XORs and 1-bit borrows with ZERO matrix inverse! -/
def zipperXBigSigma0 (isSub : Bool) (y : Word) (seed : BitVec 9) : Word :=
  let c10 := seed.getLsbD 0
  let x10 := seed.getLsbD 1
  let x11 := seed.getLsbD 2
  let c20 := seed.getLsbD 3
  let x20 := seed.getLsbD 4
  let x21 := seed.getLsbD 5
  let x22 := seed.getLsbD 6
  let x23 := seed.getLsbD 7
  let x24 := seed.getLsbD 8
  let b10   := zipBitFromX isSub (y.getLsbD 10) x10 c10
  let bor11 := zipBorFromX isSub (y.getLsbD 10) x10 c10
  let b11   := zipBitFromX isSub (y.getLsbD 11) x11 bor11
  let bor12 := zipBorFromX isSub (y.getLsbD 11) x11 bor11
  let b20   := zipBitFromX isSub (y.getLsbD 20) x20 c20
  let bor21 := zipBorFromX isSub (y.getLsbD 20) x20 c20
  let b21   := zipBitFromX isSub (y.getLsbD 21) x21 bor21
  let bor22 := zipBorFromX isSub (y.getLsbD 21) x21 bor21
  let b22   := zipBitFromX isSub (y.getLsbD 22) x22 bor22
  let bor23 := zipBorFromX isSub (y.getLsbD 22) x22 bor22
  let b23   := zipBitFromX isSub (y.getLsbD 23) x23 bor23
  let bor24 := zipBorFromX isSub (y.getLsbD 23) x23 bor23
  let b24   := zipBitFromX isSub (y.getLsbD 24) x24 bor24
  let bor25 := zipBorFromX isSub (y.getLsbD 24) x24 bor24
  let x1    := b20 ^^ x22 ^^ x10
  let x2    := b21 ^^ x23 ^^ x11
  let x13   := b11 ^^ x24 ^^ x1
  let b0    := x2 ^^ x13 ^^ x22
  let x0    := zipBitFromB isSub (y.getLsbD 0) b0 false
  let bor1  := zipBorFromB isSub (y.getLsbD 0) b0 false
  let x12   := b10 ^^ x23 ^^ x0
  let b12   := zipBitFromX isSub (y.getLsbD 12) x12 bor12
  let bor13 := zipBorFromX isSub (y.getLsbD 12) x12 bor12
  let b1    := zipBitFromX isSub (y.getLsbD 1)  x1  bor1
  let bor2  := zipBorFromX isSub (y.getLsbD 1)  x1  bor1
  let b13   := zipBitFromX isSub (y.getLsbD 13) x13 bor13
  let bor14 := zipBorFromX isSub (y.getLsbD 13) x13 bor13
  let x3    := b22 ^^ x24 ^^ x12
  let x14   := b1  ^^ x3  ^^ x23
  let x25   := b12 ^^ x14 ^^ x2
  let b2    := zipBitFromX isSub (y.getLsbD 2)  x2  bor2
  let bor3  := zipBorFromX isSub (y.getLsbD 2)  x2  bor2
  let b14   := zipBitFromX isSub (y.getLsbD 14) x14 bor14
  let bor15 := zipBorFromX isSub (y.getLsbD 14) x14 bor14
  let b25   := zipBitFromX isSub (y.getLsbD 25) x25 bor25
  let bor26 := zipBorFromX isSub (y.getLsbD 25) x25 bor25
  let x4    := b23 ^^ x25 ^^ x13
  let x15   := b2  ^^ x4  ^^ x24
  let x26   := b13 ^^ x15 ^^ x3
  let b3    := zipBitFromX isSub (y.getLsbD 3)  x3  bor3
  let bor4  := zipBorFromX isSub (y.getLsbD 3)  x3  bor3
  let b15   := zipBitFromX isSub (y.getLsbD 15) x15 bor15
  let bor16 := zipBorFromX isSub (y.getLsbD 15) x15 bor15
  let b26   := zipBitFromX isSub (y.getLsbD 26) x26 bor26
  let bor27 := zipBorFromX isSub (y.getLsbD 26) x26 bor26
  let x5    := b24 ^^ x26 ^^ x14
  let x16   := b3  ^^ x5  ^^ x25
  let x27   := b14 ^^ x16 ^^ x4
  let b4    := zipBitFromX isSub (y.getLsbD 4)  x4  bor4
  let bor5  := zipBorFromX isSub (y.getLsbD 4)  x4  bor4
  let b16   := zipBitFromX isSub (y.getLsbD 16) x16 bor16
  let bor17 := zipBorFromX isSub (y.getLsbD 16) x16 bor16
  let b27   := zipBitFromX isSub (y.getLsbD 27) x27 bor27
  let bor28 := zipBorFromX isSub (y.getLsbD 27) x27 bor27
  let x6    := b25 ^^ x27 ^^ x15
  let x17   := b4  ^^ x6  ^^ x26
  let x28   := b15 ^^ x17 ^^ x5
  let b5    := zipBitFromX isSub (y.getLsbD 5)  x5  bor5
  let bor6  := zipBorFromX isSub (y.getLsbD 5)  x5  bor5
  let b17   := zipBitFromX isSub (y.getLsbD 17) x17 bor17
  let bor18 := zipBorFromX isSub (y.getLsbD 17) x17 bor17
  let b28   := zipBitFromX isSub (y.getLsbD 28) x28 bor28
  let bor29 := zipBorFromX isSub (y.getLsbD 28) x28 bor28
  let x7    := b26 ^^ x28 ^^ x16
  let x18   := b5  ^^ x7  ^^ x27
  let x29   := b16 ^^ x18 ^^ x6
  let b6    := zipBitFromX isSub (y.getLsbD 6)  x6  bor6
  let bor7  := zipBorFromX isSub (y.getLsbD 6)  x6  bor6
  let b18   := zipBitFromX isSub (y.getLsbD 18) x18 bor18
  let bor30 := zipBorFromX isSub (y.getLsbD 29) x29 bor29
  let x8    := b27 ^^ x29 ^^ x17
  let x19   := b6  ^^ x8  ^^ x28
  let x30   := b17 ^^ x19 ^^ x7
  let b7    := zipBitFromX isSub (y.getLsbD 7)  x7  bor7
  let b30   := zipBitFromX isSub (y.getLsbD 30) x30 bor30
  let x9    := b28 ^^ x30 ^^ x18
  let x20'  := b7  ^^ x9  ^^ x29
  let x31   := b18 ^^ x20' ^^ x8
  let _ := b30
  packBits32 fun i => match i.val with
    | 0 => x0   | 1 => x1   | 2 => x2   | 3 => x3
    | 4 => x4   | 5 => x5   | 6 => x6   | 7 => x7
    | 8 => x8   | 9 => x9   | 10 => x10 | 11 => x11
    | 12 => x12 | 13 => x13 | 14 => x14 | 15 => x15
    | 16 => x16 | 17 => x17 | 18 => x18 | 19 => x19
    | 20 => x20 | 21 => x21 | 22 => x22 | 23 => x23
    | 24 => x24 | 25 => x25 | 26 => x26 | 27 => x27
    | 28 => x28 | 29 => x29 | 30 => x30 | _ => x31

private def bit9 (b : Bool) (sh : Nat) : BitVec 9 :=
  if b then (1#9 <<< sh) else 0#9

private theorem bit9_getLsbD_eq (b : Bool) (sh k : Nat) (hsh : sh < 9) :
    (bit9 b sh).getLsbD k = (b && decide (sh = k)) := by
  unfold bit9
  cases b
  · simp
  · by_cases hk : k < 9
    · have hall : ∀ (j m : Fin 9), (1#9 <<< j.val).getLsbD m.val = decide (j.val = m.val) := by decide
      simpa using hall ⟨sh, hsh⟩ ⟨k, hk⟩
    · simp only [↓reduceIte, Bool.true_and, BitVec.getLsbD_shiftLeft, show ¬ k < 9 by omega,
        decide_false, Bool.false_and]
      exact (decide_eq_false (by omega)).symm

/-- True 9-bit seed of `x` for `x + bigSigma0 x = y` (`isSub = false`) or `x - bigSigma0 x = y` (`isSub = true`). -/
def zipperSeed (isSub : Bool) (x y : Word) : BitVec 9 :=
  let c10 := if isSub then borSub x y 10 else borSub y x 10
  let c20 := if isSub then borSub x y 20 else borSub y x 20
  bit9 c10 0 ||| bit9 (x.getLsbD 10) 1 ||| bit9 (x.getLsbD 11) 2 |||
  bit9 c20 3 ||| bit9 (x.getLsbD 20) 4 ||| bit9 (x.getLsbD 21) 5 |||
  bit9 (x.getLsbD 22) 6 ||| bit9 (x.getLsbD 23) 7 ||| bit9 (x.getLsbD 24) 8

private theorem zipperSeed_getLsbD (isSub : Bool) (x y : Word) :
    (zipperSeed isSub x y).getLsbD 0 = (if isSub then borSub x y 10 else borSub y x 10) ∧
    (zipperSeed isSub x y).getLsbD 1 = x.getLsbD 10 ∧
    (zipperSeed isSub x y).getLsbD 2 = x.getLsbD 11 ∧
    (zipperSeed isSub x y).getLsbD 3 = (if isSub then borSub x y 20 else borSub y x 20) ∧
    (zipperSeed isSub x y).getLsbD 4 = x.getLsbD 20 ∧
    (zipperSeed isSub x y).getLsbD 5 = x.getLsbD 21 ∧
    (zipperSeed isSub x y).getLsbD 6 = x.getLsbD 22 ∧
    (zipperSeed isSub x y).getLsbD 7 = x.getLsbD 23 ∧
    (zipperSeed isSub x y).getLsbD 8 = x.getLsbD 24 := by
  unfold zipperSeed
  have h0 := fun b k => bit9_getLsbD_eq b 0 k (by decide)
  have h1 := fun b k => bit9_getLsbD_eq b 1 k (by decide)
  have h2 := fun b k => bit9_getLsbD_eq b 2 k (by decide)
  have h3 := fun b k => bit9_getLsbD_eq b 3 k (by decide)
  have h4 := fun b k => bit9_getLsbD_eq b 4 k (by decide)
  have h5 := fun b k => bit9_getLsbD_eq b 5 k (by decide)
  have h6 := fun b k => bit9_getLsbD_eq b 6 k (by decide)
  have h7 := fun b k => bit9_getLsbD_eq b 7 k (by decide)
  have h8 := fun b k => bit9_getLsbD_eq b 8 k (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [BitVec.getLsbD_or, h0, h1, h2, h3, h4, h5, h6, h7, h8] <;>
    simp

private theorem s0_solve_left (x : Word) (i : Nat) (hi : i < 32) :
    ((bigSigma0 x).getLsbD i ^^ x.getLsbD ((i + 13) % 32) ^^ x.getLsbD ((i + 22) % 32)) =
      x.getLsbD ((i + 2) % 32) := by
  rw [getLsbD_bigSigma0 x i hi]
  cases x.getLsbD ((i + 2) % 32) <;> cases x.getLsbD ((i + 13) % 32) <;>
    cases x.getLsbD ((i + 22) % 32) <;> rfl

private theorem s0_solve_mid (x : Word) (i : Nat) (hi : i < 32) :
    ((bigSigma0 x).getLsbD i ^^ x.getLsbD ((i + 2) % 32) ^^ x.getLsbD ((i + 22) % 32)) =
      x.getLsbD ((i + 13) % 32) := by
  rw [getLsbD_bigSigma0 x i hi]
  cases x.getLsbD ((i + 2) % 32) <;> cases x.getLsbD ((i + 13) % 32) <;>
    cases x.getLsbD ((i + 22) % 32) <;> rfl

private theorem zipperXBigSigma0_of_steps (isSub : Bool) (x y : Word) (bor : Nat → Bool)
    (hbor0 : bor 0 = false)
    (hbor10 : (if isSub then borSub x y 10 else borSub y x 10) = bor 10)
    (hbor20 : (if isSub then borSub x y 20 else borSub y x 20) = bor 20)
    (hbitX : ∀ i, i < 32 → zipBitFromX isSub (y.getLsbD i) (x.getLsbD i) (bor i) =
      (bigSigma0 x).getLsbD i)
    (hborX : ∀ i, i < 32 → zipBorFromX isSub (y.getLsbD i) (x.getLsbD i) (bor i) = bor (i + 1))
    (hbitB : ∀ i, i < 32 → zipBitFromB isSub (y.getLsbD i) ((bigSigma0 x).getLsbD i) (bor i) =
      x.getLsbD i)
    (hborB : ∀ i, i < 32 → zipBorFromB isSub (y.getLsbD i) ((bigSigma0 x).getLsbD i) (bor i) =
      bor (i + 1)) :
    zipperXBigSigma0 isSub y (zipperSeed isSub x y) = x := by
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩ := zipperSeed_getLsbD isSub x y
  have hx1  : ((bigSigma0 x).getLsbD 20 ^^ x.getLsbD 22 ^^ x.getLsbD 10) = x.getLsbD 1 :=
    s0_solve_mid x 20 (by decide)
  have hx2  : ((bigSigma0 x).getLsbD 21 ^^ x.getLsbD 23 ^^ x.getLsbD 11) = x.getLsbD 2 :=
    s0_solve_mid x 21 (by decide)
  have hx13 : ((bigSigma0 x).getLsbD 11 ^^ x.getLsbD 24 ^^ x.getLsbD 1) = x.getLsbD 13 :=
    s0_solve_left x 11 (by decide)
  have hb0  : (x.getLsbD 2 ^^ x.getLsbD 13 ^^ x.getLsbD 22) = (bigSigma0 x).getLsbD 0 :=
    (getLsbD_bigSigma0 x 0 (by decide)).symm
  have hx12 : ((bigSigma0 x).getLsbD 10 ^^ x.getLsbD 23 ^^ x.getLsbD 0) = x.getLsbD 12 :=
    s0_solve_left x 10 (by decide)
  have hx3  : ((bigSigma0 x).getLsbD 22 ^^ x.getLsbD 24 ^^ x.getLsbD 12) = x.getLsbD 3 :=
    s0_solve_mid x 22 (by decide)
  have hx14 : ((bigSigma0 x).getLsbD 1 ^^ x.getLsbD 3 ^^ x.getLsbD 23) = x.getLsbD 14 :=
    s0_solve_mid x 1 (by decide)
  have hx25 : ((bigSigma0 x).getLsbD 12 ^^ x.getLsbD 14 ^^ x.getLsbD 2) = x.getLsbD 25 :=
    s0_solve_mid x 12 (by decide)
  have hx4  : ((bigSigma0 x).getLsbD 23 ^^ x.getLsbD 25 ^^ x.getLsbD 13) = x.getLsbD 4 :=
    s0_solve_mid x 23 (by decide)
  have hx15 : ((bigSigma0 x).getLsbD 2 ^^ x.getLsbD 4 ^^ x.getLsbD 24) = x.getLsbD 15 :=
    s0_solve_mid x 2 (by decide)
  have hx26 : ((bigSigma0 x).getLsbD 13 ^^ x.getLsbD 15 ^^ x.getLsbD 3) = x.getLsbD 26 :=
    s0_solve_mid x 13 (by decide)
  have hx5  : ((bigSigma0 x).getLsbD 24 ^^ x.getLsbD 26 ^^ x.getLsbD 14) = x.getLsbD 5 :=
    s0_solve_mid x 24 (by decide)
  have hx16 : ((bigSigma0 x).getLsbD 3 ^^ x.getLsbD 5 ^^ x.getLsbD 25) = x.getLsbD 16 :=
    s0_solve_mid x 3 (by decide)
  have hx27 : ((bigSigma0 x).getLsbD 14 ^^ x.getLsbD 16 ^^ x.getLsbD 4) = x.getLsbD 27 :=
    s0_solve_mid x 14 (by decide)
  have hx6  : ((bigSigma0 x).getLsbD 25 ^^ x.getLsbD 27 ^^ x.getLsbD 15) = x.getLsbD 6 :=
    s0_solve_mid x 25 (by decide)
  have hx17 : ((bigSigma0 x).getLsbD 4 ^^ x.getLsbD 6 ^^ x.getLsbD 26) = x.getLsbD 17 :=
    s0_solve_mid x 4 (by decide)
  have hx28 : ((bigSigma0 x).getLsbD 15 ^^ x.getLsbD 17 ^^ x.getLsbD 5) = x.getLsbD 28 :=
    s0_solve_mid x 15 (by decide)
  have hx7  : ((bigSigma0 x).getLsbD 26 ^^ x.getLsbD 28 ^^ x.getLsbD 16) = x.getLsbD 7 :=
    s0_solve_mid x 26 (by decide)
  have hx18 : ((bigSigma0 x).getLsbD 5 ^^ x.getLsbD 7 ^^ x.getLsbD 27) = x.getLsbD 18 :=
    s0_solve_mid x 5 (by decide)
  have hx29 : ((bigSigma0 x).getLsbD 16 ^^ x.getLsbD 18 ^^ x.getLsbD 6) = x.getLsbD 29 :=
    s0_solve_mid x 16 (by decide)
  have hx8  : ((bigSigma0 x).getLsbD 27 ^^ x.getLsbD 29 ^^ x.getLsbD 17) = x.getLsbD 8 :=
    s0_solve_mid x 27 (by decide)
  have hx19 : ((bigSigma0 x).getLsbD 6 ^^ x.getLsbD 8 ^^ x.getLsbD 28) = x.getLsbD 19 :=
    s0_solve_mid x 6 (by decide)
  have hx30 : ((bigSigma0 x).getLsbD 17 ^^ x.getLsbD 19 ^^ x.getLsbD 7) = x.getLsbD 30 :=
    s0_solve_mid x 17 (by decide)
  have hx9  : ((bigSigma0 x).getLsbD 28 ^^ x.getLsbD 30 ^^ x.getLsbD 18) = x.getLsbD 9 :=
    s0_solve_mid x 28 (by decide)
  have hx20' : ((bigSigma0 x).getLsbD 7 ^^ x.getLsbD 9 ^^ x.getLsbD 29) = x.getLsbD 20 :=
    s0_solve_mid x 7 (by decide)
  have hx31 : ((bigSigma0 x).getLsbD 18 ^^ x.getLsbD 20 ^^ x.getLsbD 8) = x.getLsbD 31 :=
    s0_solve_mid x 18 (by decide)
  have hbit0 : zipBitFromB isSub (y.getLsbD 0) ((bigSigma0 x).getLsbD 0) false = x.getLsbD 0 := by
    rw [← hbor0]; exact hbitB 0 (by decide)
  have hbor1 : zipBorFromB isSub (y.getLsbD 0) ((bigSigma0 x).getLsbD 0) false = bor 1 := by
    rw [← hbor0]; exact hborB 0 (by decide)
  -- Bottom-up single-pass linear reduction (no pairs, no match, zero blowup!)
  simp only [zipperXBigSigma0, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hbor10, hbor20,
    hbitX 10 (by decide), hborX 10 (by decide), hbitX 11 (by decide), hborX 11 (by decide),
    hbitX 20 (by decide), hborX 20 (by decide), hbitX 21 (by decide), hborX 21 (by decide),
    hbitX 22 (by decide), hborX 22 (by decide), hbitX 23 (by decide), hborX 23 (by decide),
    hbitX 24 (by decide), hborX 24 (by decide),
    hx1, hx2, hx13, hb0, hbit0, hbor1, hx12,
    hbitX 12 (by decide), hborX 12 (by decide), hbitX 1 (by decide), hborX 1 (by decide),
    hbitX 13 (by decide), hborX 13 (by decide),
    hx3, hx14, hx25, hbitX 2 (by decide), hborX 2 (by decide),
    hbitX 14 (by decide), hborX 14 (by decide), hbitX 25 (by decide), hborX 25 (by decide),
    hx4, hx15, hx26, hbitX 3 (by decide), hborX 3 (by decide),
    hbitX 15 (by decide), hborX 15 (by decide), hbitX 26 (by decide), hborX 26 (by decide),
    hx5, hx16, hx27, hbitX 4 (by decide), hborX 4 (by decide),
    hbitX 16 (by decide), hborX 16 (by decide), hbitX 27 (by decide), hborX 27 (by decide),
    hx6, hx17, hx28, hbitX 5 (by decide), hborX 5 (by decide),
    hbitX 17 (by decide), hborX 17 (by decide), hbitX 28 (by decide),
    hx7, hx18, hx29, hbitX 6 (by decide), hborX 6 (by decide),
    hbitX 18 (by decide),
    hx8, hx19, hx30, hbitX 7 (by decide),
    hx9, hx20', hx31]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_packBits32 _ i hi]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _
  | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
  | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ => rfl
  | _ + 32, hi => omega

/-- Exact 9-bit reconstruction theorem for `x + bigSigma0 x = y`. -/
theorem zipperXBigSigma0_add_of_root (x y : Word) (h : idAddBigSigma0 x = y) :
    zipperXBigSigma0 false y (zipperSeed false x y) = x :=
  zipperXBigSigma0_of_steps false x y (borSub y x) (borSub_zero y x) rfl rfl
    (zipBitFromX_add h) (zipBorFromX_add h) (zipBitFromB_add h) (zipBorFromB_add h)

/-- Exact 9-bit reconstruction theorem for `x - bigSigma0 x = y`. -/
theorem zipperXBigSigma0_sub_of_root (x y : Word) (h : idSubBigSigma0 x = y) :
    zipperXBigSigma0 true y (zipperSeed true x y) = x :=
  zipperXBigSigma0_of_steps true x y (borSub x y) (borSub_zero x y) rfl rfl
    (zipBitFromX_sub h) (zipBorFromX_sub h) (zipBitFromB_sub h) (zipBorFromB_sub h)

/-- Complete executable finite root solver for `x + bigSigma0 x = y` (`≤ 2^9 = 512` evaluations!). -/
def idAddBigSigma0Roots (y : Word) : List Word :=
  ((List.finRange (2 ^ 9)).map (fun i => zipperXBigSigma0 false y (BitVec.ofFin i))).filter
    (fun x => idAddBigSigma0 x == y)

/-- Complete executable finite root solver for `x - bigSigma0 x = y` (`≤ 2^9 = 512` evaluations!). -/
def idSubBigSigma0Roots (y : Word) : List Word :=
  ((List.finRange (2 ^ 9)).map (fun i => zipperXBigSigma0 true y (BitVec.ofFin i))).filter
    (fun x => idSubBigSigma0 x == y)

theorem mem_idAddBigSigma0Roots_iff (x y : Word) :
    x ∈ idAddBigSigma0Roots y ↔ idAddBigSigma0 x = y := by
  simp only [idAddBigSigma0Roots, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
    beq_iff_eq]
  exact ⟨fun h => h.2, fun h => ⟨⟨(zipperSeed false x y).toFin,
    by rw [BitVec.ofFin_toFin]; exact zipperXBigSigma0_add_of_root x y h⟩, h⟩⟩

theorem idAddBigSigma0Roots_length_le (y : Word) : (idAddBigSigma0Roots y).length ≤ 512 := by
  have h1 := List.length_filter_le (fun x => idAddBigSigma0 x == y)
    ((List.finRange (2 ^ 9)).map (fun i => zipperXBigSigma0 false y (BitVec.ofFin i)))
  simpa only [idAddBigSigma0Roots, List.length_map, List.length_finRange] using h1

theorem mem_idSubBigSigma0Roots_iff (x y : Word) :
    x ∈ idSubBigSigma0Roots y ↔ idSubBigSigma0 x = y := by
  simp only [idSubBigSigma0Roots, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
    beq_iff_eq]
  exact ⟨fun h => h.2, fun h => ⟨⟨(zipperSeed true x y).toFin,
    by rw [BitVec.ofFin_toFin]; exact zipperXBigSigma0_sub_of_root x y h⟩, h⟩⟩

theorem idSubBigSigma0Roots_length_le (y : Word) : (idSubBigSigma0Roots y).length ≤ 512 := by
  have h1 := List.length_filter_le (fun x => idSubBigSigma0 x == y)
    ((List.finRange (2 ^ 9)).map (fun i => zipperXBigSigma0 true y (BitVec.ofFin i)))
  simpa only [idSubBigSigma0Roots, List.length_map, List.length_finRange] using h1

/-! ### Part 1B: Exact `2^{15} = 32,768` Split-Carry Inversion for `sigmaDiff` & `sigmaSum` (`8×` Improvement!) -/

/-- 32-bit GF(2)-linear projection packing `(bigSigma0 x)[4..17]` (bits 0..13),
`(bigSigma1 x)[4..17]` (bits 14..27), and `(bigSigma1 x)[0..3]` (bits 28..31). -/
def sigmaSplitProj (x : Word) : Word :=
  (((bigSigma0 x) >>> 4) &&& 0x00003fff#32) ^^^
  ((((bigSigma1 x) >>> 4) &&& 0x00003fff#32) <<< 14) ^^^
  (((bigSigma1 x) &&& 0x0000000f#32) <<< 28)

/-- Explicit 32-column GF(2) inverse matrix for `sigmaSplitProj`. -/
def sigmaSplitInvCols : Vector Word 32 :=
  ⟨#[0x2141ca5e#32, 0xbfd0d172#32, 0x7fa1a2e5#32, 0xde028f94#32,
     0x41565ae7#32, 0xa3ed7f90#32, 0x47daff21#32, 0x53a771d2#32,
     0x7b5c6c34#32, 0x2aaa57f8#32, 0x5554aff0#32, 0x57fa1a2e#32,
     0xaff4345c#32, 0x7ea9a2e7#32, 0x51f6bbc8#32, 0x7ffff800#32,
     0x23ed7f90#32, 0x47daff20#32, 0x53a771d0#32, 0x7b5c6c30#32,
     0x2aaa57f0#32, 0x5554afe0#32, 0x57fa1a0e#32, 0x52a771d2#32,
     0xa54ee3a4#32, 0x6bdc0d17#32, 0xf6f9d070#32, 0x10a0e52f#32,
     0xdc128f90#32, 0x643790b1#32, 0x147daef2#32, 0x28fb5de4#32], rfl⟩

/-- Left inverse of `sigmaSplitProj`. -/
def sigmaSplitInv (y : Word) : Word :=
  gf2Apply sigmaSplitInvCols y

private theorem xor_and_dist (a b m : Word) : (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases m.getLsbD i <;> rfl

private theorem xor_shl_dist (a b : Word) (n : Nat) : (a ^^^ b) <<< n = (a <<< n) ^^^ (b <<< n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases h : i < n <;> simp [h]

private theorem xor_ushr_dist (a b : Word) (n : Nat) : (a ^^^ b) >>> n = (a >>> n) ^^^ (b >>> n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]

private theorem xor4_rearr (a1 a2 b1 b2 : Word) :
    (a1 ^^^ a2) ^^^ (b1 ^^^ b2) = (a1 ^^^ b1) ^^^ (a2 ^^^ b2) := by ac_rfl

private theorem xor6_rearr (a1 a2 b1 b2 c1 c2 : Word) :
    (a1 ^^^ a2) ^^^ (b1 ^^^ b2) ^^^ (c1 ^^^ c2) = (a1 ^^^ b1 ^^^ c1) ^^^ (a2 ^^^ b2 ^^^ c2) := by ac_rfl

private theorem sigmaSplitProj_xor (x y : Word) :
    sigmaSplitProj (x ^^^ y) = sigmaSplitProj x ^^^ sigmaSplitProj y := by
  unfold sigmaSplitProj
  simp only [bigSigma0_xor, bigSigma1_xor, xor_ushr_dist, xor_and_dist, xor_shl_dist]
  exact xor6_rearr ..

/-- Exact GF(2) inversion of `sigmaSplitProj` across ALL `2^{32}` words. -/
theorem sigmaSplitInv_left (x : Word) : sigmaSplitInv (sigmaSplitProj x) = x := by
  apply gf2_linear_ext_basis (f := fun z => sigmaSplitInv (sigmaSplitProj z)) (g := id)
  · intro u v; unfold sigmaSplitInv; rw [sigmaSplitProj_xor, gf2Apply_xor]
  · intro u v; rfl
  · decide

/-- All four low bits `(bigSigma0 x)[0..3]` are 100% GF(2)-determined by bits `4..17` of
`(bigSigma0 x, bigSigma1 x)` alone (ZERO dependence on bits `0..3`!). -/
theorem sigmaSplit_a0_parity (x : Word) :
    (bigSigma0 x).getLsbD 0 =
      (wordParity (bigSigma0 x &&& 0x000118a0#32) ^^ wordParity (bigSigma1 x &&& 0x00016100#32)) :=
  gf2_parity_identity bigSigma0 bigSigma1 bigSigma0_xor bigSigma1_xor
    (fun z => (bigSigma0 z).getLsbD 0) (fun u v => by simp [bigSigma0_xor])
    0x000118a0#32 0x00016100#32 (by decide) x

theorem sigmaSplit_a1_parity (x : Word) :
    (bigSigma0 x).getLsbD 1 =
      (wordParity (bigSigma0 x &&& 0x00023140#32) ^^ wordParity (bigSigma1 x &&& 0x0002c200#32)) :=
  gf2_parity_identity bigSigma0 bigSigma1 bigSigma0_xor bigSigma1_xor
    (fun z => (bigSigma0 z).getLsbD 1) (fun u v => by simp [bigSigma0_xor])
    0x00023140#32 0x0002c200#32 (by decide) x

theorem sigmaSplit_a2_parity (x : Word) :
    (bigSigma0 x).getLsbD 2 =
      (wordParity (bigSigma0 x &&& 0x0002e130#32) ^^ wordParity (bigSigma1 x &&& 0x00023400#32)) :=
  gf2_parity_identity bigSigma0 bigSigma1 bigSigma0_xor bigSigma1_xor
    (fun z => (bigSigma0 z).getLsbD 2) (fun u v => by simp [bigSigma0_xor])
    0x0002e130#32 0x00023400#32 (by decide) x

theorem sigmaSplit_a3_parity (x : Word) :
    (bigSigma0 x).getLsbD 3 =
      (wordParity (bigSigma0 x &&& 0x000341d0#32) ^^ wordParity (bigSigma1 x &&& 0x0003d800#32)) :=
  gf2_parity_identity bigSigma0 bigSigma1 bigSigma0_xor bigSigma1_xor
    (fun z => (bigSigma0 z).getLsbD 3) (fun u v => by simp [bigSigma0_xor])
    0x000341d0#32 0x0003d800#32 (by decide) x

/-- Pack 4 Booleans into low 4 bits of a `Word`. -/
private def packLow4 (b0 b1 b2 b3 : Bool) : Word :=
  (if b0 then 1#32 else 0#32) ||| (if b1 then 2#32 else 0#32) |||
  (if b2 then 4#32 else 0#32) ||| (if b3 then 8#32 else 0#32)

/-- Split-carry 15-bit reconstructor for `sigmaDiff` (`isAdd = false`) and `sigmaSum` (`isAdd = true`):
input `seed : BitVec 15` encodes `(c4 : Bool, a_mid : BitVec 14)` where `a_mid = (bigSigma0 x)[4..17]`
and `c4` is the borrow into bit 4 of `B = A - y` (for `sigmaDiff`) or `B = y - A` (for `sigmaSum`). -/
def sigmaSplit15Reconstruct (isAdd : Bool) (y : Word) (seed : BitVec 15) : Word :=
  let c4 : Word := if seed.getLsbD 14 then 1#32 else 0#32
  let aMid : Word := (seed.setWidth 32) &&& 0x00003fff#32
  let yMid : Word := (y >>> 4) &&& 0x00003fff#32
  let bMid : Word := (if isAdd then yMid - aMid - c4 else aMid - yMid - c4) &&& 0x00003fff#32
  let aSh : Word := aMid <<< 4
  let bSh : Word := bMid <<< 4
  let a0 := wordParity (aSh &&& 0x000118a0#32) ^^ wordParity (bSh &&& 0x00016100#32)
  let a1 := wordParity (aSh &&& 0x00023140#32) ^^ wordParity (bSh &&& 0x0002c200#32)
  let a2 := wordParity (aSh &&& 0x0002e130#32) ^^ wordParity (bSh &&& 0x00023400#32)
  let a3 := wordParity (aSh &&& 0x000341d0#32) ^^ wordParity (bSh &&& 0x0003d800#32)
  let aLo : Word := packLow4 a0 a1 a2 a3
  let bLo : Word := (if isAdd then y - aLo else aLo - y) &&& 0x0000000f#32
  sigmaSplitInv (aMid ^^^ (bMid <<< 14) ^^^ (bLo <<< 28))

/-- True 15-bit split-carry seed of `x` for `sigmaDiff` (`isAdd = false`) or `sigmaSum` (`isAdd = true`). -/
def sigmaSplit15Seed (isAdd : Bool) (x y : Word) : BitVec 15 :=
  let aMid : BitVec 15 := ((bigSigma0 x) >>> 4).setWidth 15 &&& 0x3fff#15
  let c4 : Bool := if isAdd then borSub y (bigSigma0 x) 4 else borSub (bigSigma0 x) y 4
  if c4 then aMid ||| 0x4000#15 else aMid

private theorem sub_low_and_congr {k : Nat} (hk : k ≤ 32) {m : Word}
    (hm : ∀ i : Fin 32, m.getLsbD i.val = decide (i.val < k))
    (a b : Word) :
    ((a &&& m) - b) &&& m = (a - b) &&& m ∧ (b - (a &&& m)) &&& m = (b - a) &&& m := by
  have hsw : (a &&& m).setWidth k = a.setWidth k := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, decide_true, Bool.true_and,
      hm ⟨i, by omega⟩, Bool.and_true]
  have h1 := setWidth_sub_congr hk hsw (rfl : b.setWidth k = b.setWidth k)
  have h2 := setWidth_sub_congr hk (rfl : b.setWidth k = b.setWidth k) hsw
  constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_and, hm ⟨i, hi⟩]; by_cases hlt : i < k)
  · simp only [hlt, decide_true, Bool.and_true]; exact getLsbD_eq_of_setWidth hlt h1
  · simp [hlt]
  · simp only [hlt, decide_true, Bool.and_true]; exact getLsbD_eq_of_setWidth hlt h2
  · simp [hlt]

private theorem sub_hi2_of_low17_congr (a b : Word) :
    ((((a &&& 0x0001ffff#32) - b) >>> 15) &&& 0x00000003#32) = (((a - b) >>> 15) &&& 0x00000003#32) ∧
    (((b - (a &&& 0x0001ffff#32)) >>> 15) &&& 0x00000003#32) = (((b - a) >>> 15) &&& 0x00000003#32) := by
  have hm17 : ∀ i : Fin 32, (0x0001ffff#32 : Word).getLsbD i.val = decide (i.val < 17) := by decide
  have hm2 : ∀ i : Fin 32, (0x00000003#32 : Word).getLsbD i.val = decide (i.val < 2) := by decide
  have hsw : (a &&& 0x0001ffff#32).setWidth 17 = a.setWidth 17 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, decide_true, Bool.true_and,
      hm17 ⟨i, by omega⟩, Bool.and_true]
  have h1 := setWidth_sub_congr (by decide : 17 ≤ 32) hsw (rfl : b.setWidth 17 = b.setWidth 17)
  have h2 := setWidth_sub_congr (by decide : 17 ≤ 32) (rfl : b.setWidth 17 = b.setWidth 17) hsw
  constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hm2 ⟨i, hi⟩]; by_cases hlt : i < 2)
  · simp only [hlt, decide_true, Bool.and_true]
    exact getLsbD_eq_of_setWidth (by omega : 15 + i < 17) h1
  · simp [hlt]
  · simp only [hlt, decide_true, Bool.and_true]
    exact getLsbD_eq_of_setWidth (by omega : 15 + i < 17) h2
  · simp [hlt]

private theorem borSub_eq_of_low_eq : ∀ (n : Nat) (a a' b b' : Word),
    (∀ i, i < n → a.getLsbD i = a'.getLsbD i) →
    (∀ i, i < n → b.getLsbD i = b'.getLsbD i) →
    n ≤ 32 → borSub a b n = borSub a' b' n
  | 0, _, _, _, _, _, _, _ => by simp [borSub_zero]
  | n + 1, a, a', b, b', ha, hb, hn => by
    rw [borSub_succ a b n (by omega), borSub_succ a' b' n (by omega),
      ha n (by omega), hb n (by omega),
      borSub_eq_of_low_eq n a a' b b' (fun i hi => ha i (by omega)) (fun i hi => hb i (by omega)) (by omega)]

private theorem borSub4_eq_decide (a b : Word) :
    borSub a b 4 = decide (a.toNat % 16 < b.toNat % 16) := by
  have hall : ∀ (u v : BitVec 4), borSub (u.setWidth 32) (v.setWidth 32) 4 = decide (u.toNat < v.toNat) := by
    decide
  have h1 := borSub_eq_of_low_eq 4 a ((a.setWidth 4).setWidth 32) b ((b.setWidth 4).setWidth 32)
    (fun i hi => by simp [hi, show i < 32 by omega])
    (fun i hi => by simp [hi, show i < 32 by omega])
    (by decide)
  rw [h1, hall (a.setWidth 4) (b.setWidth 4)]
  simp [BitVec.toNat_setWidth]

private theorem sub_mid14_eq (a b : Word) :
    ((((a >>> 4) &&& 0x00003fff#32) - ((b >>> 4) &&& 0x00003fff#32) -
        (if borSub a b 4 then 1#32 else 0#32)) &&& 0x00003fff#32) =
      (((a - b) >>> 4) &&& 0x00003fff#32) := by
  rw [borSub4_eq_decide]
  apply BitVec.eq_of_toNat_eq
  have hmask : ∀ w : Word, (w &&& 0x00003fff#32).toNat = w.toNat % 16384 := fun w => by
    rw [show (0x00003fff#32 : Word) = BitVec.ofNat 32 (2 ^ 14 - 1) by decide,
      BitVec.toNat_and, BitVec.toNat_ofNat]
    have hmod : (2 ^ 14 - 1) % 2 ^ 32 = 2 ^ 14 - 1 := by decide
    rw [hmod, Nat.and_two_pow_sub_one_eq_mod]
  simp only [hmask, BitVec.toNat_ushiftRight, BitVec.toNat_sub, Nat.shiftRight_eq_div_pow]
  let al := a.toNat % 16
  let ah := a.toNat / 16
  let bl := b.toNat % 16
  let bh := b.toNat / 16
  have ha_eq : a.toNat = 16 * ah + al := by omega
  have hb_eq : b.toNat = 16 * bh + bl := by omega
  have ha_lt : a.toNat < 2 ^ 32 := a.isLt
  have hb_lt : b.toNat < 2 ^ 32 := b.isLt
  have hal : al < 16 := Nat.mod_lt _ (by decide)
  have hbl : bl < 16 := Nat.mod_lt _ (by decide)
  have hah : ah < 2 ^ 28 := by omega
  have hbh : bh < 2 ^ 28 := by omega
  have hdiff_div : ((2 ^ 32 - b.toNat + a.toNat) % 2 ^ 32) / 16 =
      (2 ^ 28 - bh + ah - (if al < bl then 1 else 0)) % 2 ^ 28 := by
    rw [ha_eq, hb_eq]
    by_cases hlt : al < bl <;> simp only [hlt, ↓reduceIte] <;> omega
  have h28 : ∀ n : Nat, (n % 2 ^ 28) % 16384 = n % 16384 := fun n => by
    have : 2 ^ 28 = 16384 * 16384 := by decide
    rw [this, Nat.mod_mul_right_mod]
  have h32 : ∀ n : Nat, (n % 2 ^ 32) % 16384 = n % 16384 := fun n => by
    have : 2 ^ 32 = 16384 * 262144 := by decide
    rw [this, Nat.mod_mul_right_mod]
  change (2 ^ 32 - (if decide (al < bl) = true then 1#32 else 0#32).toNat +
          (2 ^ 32 - bh % 16384 + ah % 16384) % 2 ^ 32) % 2 ^ 32 % 16384 =
      (2 ^ 32 - b.toNat + a.toNat) % 2 ^ 32 / 16 % 16384
  rw [hdiff_div, h28, h32]
  let ahq := ah / 16384
  let ahr := ah % 16384
  let bhq := bh / 16384
  let bhr := bh % 16384
  have hah_eq : ah = 16384 * ahq + ahr := by omega
  have hbh_eq : bh = 16384 * bhq + bhr := by omega
  have hahr : ahr < 16384 := Nat.mod_lt _ (by decide)
  have hbhr : bhr < 16384 := Nat.mod_lt _ (by decide)
  by_cases hlt : al < bl <;> simp only [hlt, decide_true, decide_false, ↓reduceIte, BitVec.toNat_ofNat]
  · have h1 : (2 ^ 32 - 1 % 2 ^ 32 + (2 ^ 32 - bhr + ahr) % 2 ^ 32) % 16384 =
        (32768 - bhr + ahr - 1) % 16384 := by omega
    have h2 : (2 ^ 28 - bh + ah - 1) % 16384 = (32768 - bhr + ahr - 1) % 16384 := by
      rw [hah_eq, hbh_eq]; omega
    exact h1.trans h2.symm
  · have h1 : (2 ^ 32 - 0 % 2 ^ 32 + (2 ^ 32 - bhr + ahr) % 2 ^ 32) % 16384 =
        (32768 - bhr + ahr) % 16384 := by omega
    have h2 : (2 ^ 28 - bh + ah - 0) % 16384 = (32768 - bhr + ahr) % 16384 := by
      rw [hah_eq, hbh_eq]; omega
    exact h1.trans h2.symm

private theorem sigmaSplit15Reconstruct_of_root (isAdd : Bool) (x y : Word)
    (hB : bigSigma1 x = if isAdd then y - bigSigma0 x else bigSigma0 x - y) :
    sigmaSplit15Reconstruct isAdd y (sigmaSplit15Seed isAdd x y) = x := by
  let A := bigSigma0 x
  let B := bigSigma1 x
  have hseed14 : (sigmaSplit15Seed isAdd x y).getLsbD 14 =
      (if isAdd then borSub y A 4 else borSub A y 4) := by
    unfold sigmaSplit15Seed
    dsimp only [A]
    cases (if isAdd then borSub y (bigSigma0 x) 4 else borSub (bigSigma0 x) y 4)
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_and]
      have h0 : (0x3fff#15 : BitVec 15).getLsbD 14 = false := by decide
      rw [h0, Bool.and_false]
    · simp only [↓reduceIte, BitVec.getLsbD_or]
      have h1 : (0x4000#15 : BitVec 15).getLsbD 14 = true := by decide
      rw [h1, Bool.or_true]
  have haMid : ((sigmaSplit15Seed isAdd x y).setWidth 32 &&& 0x00003fff#32) =
      ((A >>> 4) &&& 0x00003fff#32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [sigmaSplit15Seed, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, A]
    by_cases h14 : i < 14
    · have hm32 : (0x00003fff#32 : Word).getLsbD i = true := by
        have hall : ∀ j : Fin 14, (0x00003fff#32 : Word).getLsbD j.val = true := by decide
        exact hall ⟨i, h14⟩
      have hm15 : (0x3fff#15 : BitVec 15).getLsbD i = true := by
        have hall : ∀ j : Fin 14, (0x3fff#15 : BitVec 15).getLsbD j.val = true := by decide
        exact hall ⟨i, h14⟩
      have h40 : (0x4000#15 : BitVec 15).getLsbD i = false := by
        have hall : ∀ j : Fin 14, (0x4000#15 : BitVec 15).getLsbD j.val = false := by decide
        exact hall ⟨i, h14⟩
      cases (if isAdd then borSub y (bigSigma0 x) 4 else borSub (bigSigma0 x) y 4) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_and,
          BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
          hi, show i < 15 by omega, decide_true, Bool.true_and, hm32, hm15, h40,
          Bool.and_true, Bool.or_false]
    · have hm32 : (0x00003fff#32 : Word).getLsbD i = false := by
        have hall : ∀ j : Fin 32, 14 ≤ j.val → (0x00003fff#32 : Word).getLsbD j.val = false := by decide
        exact hall ⟨i, hi⟩ (show 14 ≤ i by omega)
      simp [hm32]
  have hbMid : ((if isAdd then ((y >>> 4) &&& 0x00003fff#32) - ((A >>> 4) &&& 0x00003fff#32) -
          (if borSub y A 4 then 1#32 else 0#32)
        else ((A >>> 4) &&& 0x00003fff#32) - ((y >>> 4) &&& 0x00003fff#32) -
          (if borSub A y 4 then 1#32 else 0#32)) &&& 0x00003fff#32) =
      ((B >>> 4) &&& 0x00003fff#32) := by
    cases isAdd
    · simp only [Bool.false_eq_true, ↓reduceIte] at hB ⊢
      rw [sub_mid14_eq A y]; dsimp only [B, A]; rw [hB]
    · simp only [↓reduceIte] at hB ⊢
      rw [sub_mid14_eq y A]; dsimp only [B, A]; rw [hB]
  have hShEq : ∀ (w m : Word),
      (∀ j : Fin 32, m.getLsbD j.val = true → 4 ≤ j.val ∧ j.val < 18) →
      (((w >>> 4) &&& 0x00003fff#32) <<< 4) &&& m = w &&& m := by
    intro w m hm
    apply and_mask_congr; intro i hi hmi
    obtain ⟨hge, hlt⟩ := hm ⟨i, hi⟩ hmi
    dsimp only at hge hlt
    have hm14 : (0x00003fff#32 : Word).getLsbD (i - 4) = true := by
      have hall : ∀ j : Fin 14, (0x00003fff#32 : Word).getLsbD j.val = true := by decide
      exact hall ⟨i - 4, by omega⟩
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      hi, decide_true, Bool.true_and, show ¬ i < 4 by omega, decide_false, Bool.not_false,
      hm14, Bool.and_true, show 4 + (i - 4) = i by omega]
  have haLo : packLow4
      (wordParity ((((A >>> 4) &&& 0x00003fff#32) <<< 4) &&& 0x000118a0#32) ^^
       wordParity ((((B >>> 4) &&& 0x00003fff#32) <<< 4) &&& 0x00016100#32))
      (wordParity ((((A >>> 4) &&& 0x00003fff#32) <<< 4) &&& 0x00023140#32) ^^
       wordParity ((((B >>> 4) &&& 0x00003fff#32) <<< 4) &&& 0x0002c200#32))
      (wordParity ((((A >>> 4) &&& 0x00003fff#32) <<< 4) &&& 0x0002e130#32) ^^
       wordParity ((((B >>> 4) &&& 0x00003fff#32) <<< 4) &&& 0x00023400#32))
      (wordParity ((((A >>> 4) &&& 0x00003fff#32) <<< 4) &&& 0x000341d0#32) ^^
       wordParity ((((B >>> 4) &&& 0x00003fff#32) <<< 4) &&& 0x0003d800#32)) =
      A &&& 0x0000000f#32 := by
    rw [hShEq A 0x000118a0#32 (by decide), hShEq B 0x00016100#32 (by decide),
      hShEq A 0x00023140#32 (by decide), hShEq B 0x0002c200#32 (by decide),
      hShEq A 0x0002e130#32 (by decide), hShEq B 0x00023400#32 (by decide),
      hShEq A 0x000341d0#32 (by decide), hShEq B 0x0003d800#32 (by decide),
      ← sigmaSplit_a0_parity x, ← sigmaSplit_a1_parity x,
      ← sigmaSplit_a2_parity x, ← sigmaSplit_a3_parity x]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold packLow4
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
      cases A.getLsbD 0 <;> cases A.getLsbD 1 <;> cases A.getLsbD 2 <;> cases A.getLsbD 3 <;> decide
    | i + 4, hi =>
      have hall : ∀ j : Fin 32, 4 ≤ j.val →
          (1#32 : Word).getLsbD j.val = false ∧ (2#32 : Word).getLsbD j.val = false ∧
          (4#32 : Word).getLsbD j.val = false ∧ (8#32 : Word).getLsbD j.val = false ∧
          (0x0000000f#32 : Word).getLsbD j.val = false := by decide
      have ⟨h1, h2, h4, h8, hf⟩ := hall ⟨i + 4, hi⟩ (show 4 ≤ i + 4 by omega)
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
      cases A.getLsbD 0 <;> cases A.getLsbD 1 <;> cases A.getLsbD 2 <;> cases A.getLsbD 3 <;>
        simp [h1, h2, h4, h8, hf]
  have hbLo : ((if isAdd then y - (A &&& 0x0000000f#32) else (A &&& 0x0000000f#32) - y) &&& 0x0000000f#32) =
      B &&& 0x0000000f#32 := by
    have ⟨h1, h2⟩ := sub_low_and_congr (k := 4) (by decide) (m := 0x0000000f#32) (by decide) A y
    cases isAdd <;> simp only [Bool.false_eq_true, ↓reduceIte] at hB ⊢
    · dsimp only [B, A]; rw [hB]; exact h1
    · dsimp only [B, A]; rw [hB]; exact h2
  unfold sigmaSplit15Reconstruct
  dsimp only
  rw [hseed14, haMid]
  have hbMid' : ((if isAdd then ((y >>> 4) &&& 0x00003fff#32) - ((A >>> 4) &&& 0x00003fff#32) -
          (if (if isAdd then borSub y A 4 else borSub A y 4) then 1#32 else 0#32)
        else ((A >>> 4) &&& 0x00003fff#32) - ((y >>> 4) &&& 0x00003fff#32) -
          (if (if isAdd then borSub y A 4 else borSub A y 4) then 1#32 else 0#32)) &&& 0x00003fff#32) =
      ((B >>> 4) &&& 0x00003fff#32) := by
    cases isAdd <;> simpa using hbMid
  rw [hbMid', haLo, hbLo]
  exact sigmaSplitInv_left x

/-- **Exact `2^{15} = 32,768` Split-Carry Solver for `sigmaDiff x = y`** (`8×` tighter unconditionally
than `StepLeanFirstR20SigmaSolver`'s `2^{18}` bound!). -/
def sigmaDiffSplit15Roots (y : Word) : List Word :=
  ((List.finRange (2 ^ 15)).map (fun i => sigmaSplit15Reconstruct false y (BitVec.ofFin i))).filter
    (fun x => sigmaDiff x == y)

/-- **Exact `2^{15} = 32,768` Split-Carry Solver for `sigmaSum x = y` (`bigSigma0 x + bigSigma1 x = y`)**. -/
def sigmaSumSplit15Roots (y : Word) : List Word :=
  ((List.finRange (2 ^ 15)).map (fun i => sigmaSplit15Reconstruct true y (BitVec.ofFin i))).filter
    (fun x => sigmaSum x == y)

theorem mem_sigmaDiffSplit15Roots_iff (x y : Word) :
    x ∈ sigmaDiffSplit15Roots y ↔ sigmaDiff x = y := by
  simp only [sigmaDiffSplit15Roots, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
    beq_iff_eq]
  refine ⟨fun h => h.2, fun h => ⟨⟨(sigmaSplit15Seed false x y).toFin, ?_⟩, h⟩⟩
  have hB : bigSigma1 x = bigSigma0 x - y :=
    (BitVec.sub_eq_iff_eq_add.mpr ((BitVec.sub_eq_iff_eq_add.mp h).trans (BitVec.add_comm _ _))).symm
  rw [BitVec.ofFin_toFin]; exact sigmaSplit15Reconstruct_of_root false x y hB

theorem sigmaDiffSplit15Roots_length_le (y : Word) : (sigmaDiffSplit15Roots y).length ≤ 32768 := by
  have h1 := List.length_filter_le (fun x => sigmaDiff x == y)
    ((List.finRange (2 ^ 15)).map (fun i => sigmaSplit15Reconstruct false y (BitVec.ofFin i)))
  simpa only [sigmaDiffSplit15Roots, List.length_map, List.length_finRange] using h1

theorem mem_sigmaSumSplit15Roots_iff (x y : Word) :
    x ∈ sigmaSumSplit15Roots y ↔ sigmaSum x = y := by
  simp only [sigmaSumSplit15Roots, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
    beq_iff_eq]
  refine ⟨fun h => h.2, fun h => ⟨⟨(sigmaSplit15Seed true x y).toFin, ?_⟩, h⟩⟩
  have hB : bigSigma1 x = y - bigSigma0 x := by
    apply BitVec.eq_sub_iff_add_eq.mpr; rw [BitVec.add_comm]; exact h
  rw [BitVec.ofFin_toFin]; exact sigmaSplit15Reconstruct_of_root true x y hB

theorem sigmaSumSplit15Roots_length_le (y : Word) : (sigmaSumSplit15Roots y).length ≤ 32768 := by
  have h1 := List.length_filter_le (fun x => sigmaSum x == y)
    ((List.finRange (2 ^ 15)).map (fun i => sigmaSplit15Reconstruct true y (BitVec.ofFin i)))
  simpa only [sigmaSumSplit15Roots, List.length_map, List.length_finRange] using h1

/-! ### Part 1C: Exact `2^{15} = 32,768` Zero-RAM Solvers for `x ± smallSigma0 x` (`q0`) & `x ± bigSigma1 x`, and `2^{16}` for `smallSigma0 ± smallSigma1` -/

/-- 32-bit GF(2)-linear projection for `x ± smallSigma0 x`: packs `x[0..14]` (bits 0..14),
`(smallSigma0 x)[0..14]` (bits 15..29), and `x[15..16]` (bits 30..31). -/
def q0Peel15Proj (x : Word) : Word :=
  (x &&& 0x00007fff#32) ^^^
  (((smallSigma0 x) &&& 0x00007fff#32) <<< 15) ^^^
  (((x >>> 15) &&& 0x00000003#32) <<< 30)

def q0Peel15InvCols : Vector Word 32 :=
  ⟨#[0x10020001#32, 0x00000002#32, 0x00000004#32, 0x20040008#32,
     0x40080010#32, 0x80100020#32, 0x10220040#32, 0x20440080#32,
     0x40880100#32, 0x81100200#32, 0x12220400#32, 0x04400800#32,
     0x08801000#32, 0x11002000#32, 0x22004000#32, 0x20040000#32,
     0x40080000#32, 0x80100000#32, 0x10220000#32, 0x00400000#32,
     0x00800000#32, 0x01000000#32, 0x02000000#32, 0x04000000#32,
     0x08000000#32, 0x10000000#32, 0x20000000#32, 0x40000000#32,
     0x80000000#32, 0x10020000#32, 0x44008000#32, 0x88010000#32], rfl⟩

def q0Peel15Inv (y : Word) : Word := gf2Apply q0Peel15InvCols y

private theorem q0Peel15Proj_xor (x y : Word) :
    q0Peel15Proj (x ^^^ y) = q0Peel15Proj x ^^^ q0Peel15Proj y := by
  unfold q0Peel15Proj
  simp only [smallSigma0_xor, xor_ushr_dist, xor_and_dist, xor_shl_dist]
  exact xor6_rearr ..

theorem q0Peel15Inv_left (x : Word) : q0Peel15Inv (q0Peel15Proj x) = x := by
  apply gf2_linear_ext_basis (f := fun z => q0Peel15Inv (q0Peel15Proj z)) (g := id)
  · intro u v; unfold q0Peel15Inv; rw [q0Peel15Proj_xor, gf2Apply_xor]
  · intro u v; rfl
  · decide

theorem q0Peel15_b15_parity (x : Word) :
    (smallSigma0 x).getLsbD 15 =
      (wordParity (x &&& 0x0000080a#32) ^^ wordParity (smallSigma0 x &&& 0x00000011#32)) :=
  gf2_parity_identity id smallSigma0 (fun _ _ => rfl) smallSigma0_xor
    (fun z => (smallSigma0 z).getLsbD 15) (fun u v => by simp [smallSigma0_xor])
    0x0000080a#32 0x00000011#32 (by decide) x

theorem q0Peel15_b16_parity (x : Word) :
    (smallSigma0 x).getLsbD 16 =
      (wordParity (x &&& 0x00001014#32) ^^ wordParity (smallSigma0 x &&& 0x00000022#32)) :=
  gf2_parity_identity id smallSigma0 (fun _ _ => rfl) smallSigma0_xor
    (fun z => (smallSigma0 z).getLsbD 16) (fun u v => by simp [smallSigma0_xor])
    0x00001014#32 0x00000022#32 (by decide) x

/-- 15-bit zero-RAM reconstructor for `sigma0Difference x = y` (`isSum = false`, i.e. `x = smallSigma0 x - y`)
and `idAddSmallSigma0 x = y` (`isSum = true`, i.e. `x = y - smallSigma0 x`). -/
def q0Peel15Reconstruct (isSum : Bool) (y : Word) (p : BitVec 15) : Word :=
  let bLo : Word := p.setWidth 32
  let aLo : Word := (if isSum then y - bLo else bLo - y) &&& 0x00007fff#32
  let b15 := wordParity (aLo &&& 0x0000080a#32) ^^ wordParity (bLo &&& 0x00000011#32)
  let b16 := wordParity (aLo &&& 0x00001014#32) ^^ wordParity (bLo &&& 0x00000022#32)
  let b17 : Word := bLo ||| (if b15 then 0x00008000#32 else 0#32) ||| (if b16 then 0x00010000#32 else 0#32)
  let a17 : Word := if isSum then y - b17 else b17 - y
  let aHi2 : Word := (a17 >>> 15) &&& 0x00000003#32
  q0Peel15Inv (aLo ^^^ (bLo <<< 15) ^^^ (aHi2 <<< 30))

private theorem mod_two_pow_and (w : Word) (k : Nat) (hk : k ≤ 32) :
    (w &&& BitVec.ofNat 32 (2 ^ k - 1)).toNat = w.toNat % 2 ^ k := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  have hlt : 2 ^ k - 1 < 2 ^ 32 := by
    have : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
    have : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  rw [Nat.mod_eq_of_lt hlt, Nat.and_two_pow_sub_one_eq_mod]

private theorem q0Peel15Reconstruct_of_root (isSum : Bool) (x y : Word)
    (hx : x = if isSum then y - smallSigma0 x else smallSigma0 x - y) :
    q0Peel15Reconstruct isSum y ((smallSigma0 x).setWidth 15) = x := by
  let B := smallSigma0 x
  have hbLo : ((B.setWidth 15).setWidth 32) = B &&& 0x00007fff#32 := by
    apply BitVec.eq_of_toNat_eq
    have h15 : (0x00007fff#32 : Word) = BitVec.ofNat 32 (2 ^ 15 - 1) := by decide
    rw [h15, mod_two_pow_and B 15 (by decide)]
    simp only [BitVec.toNat_setWidth]
    have hlt : B.toNat % 2 ^ 15 < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    exact Nat.mod_eq_of_lt hlt
  have haLo : ((if isSum then y - (B &&& 0x00007fff#32) else (B &&& 0x00007fff#32) - y) &&& 0x00007fff#32) =
      x &&& 0x00007fff#32 := by
    have ⟨h1, h2⟩ := sub_low_and_congr (k := 15) (by decide) (m := 0x00007fff#32) (by decide) B y
    cases isSum <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢
    · rw [hx]; exact h1
    · rw [hx]; exact h2
  have hLow15Mask : ∀ (w m : Word),
      (∀ j : Fin 32, m.getLsbD j.val = true → j.val < 15) →
      (w &&& 0x00007fff#32) &&& m = w &&& m := by
    intro w m hm; apply and_mask_congr; intro i hi hmi
    have hlt := hm ⟨i, hi⟩ hmi
    have hm15 : (0x00007fff#32 : Word).getLsbD i = true := by
      have hall : ∀ j : Fin 15, (0x00007fff#32 : Word).getLsbD j.val = true := by decide
      exact hall ⟨i, hlt⟩
    simp [BitVec.getLsbD_and, hm15]
  have hb17 : ((B &&& 0x00007fff#32) |||
      (if (wordParity ((x &&& 0x00007fff#32) &&& 0x0000080a#32) ^^
           wordParity ((B &&& 0x00007fff#32) &&& 0x00000011#32)) then 0x00008000#32 else 0#32) |||
      (if (wordParity ((x &&& 0x00007fff#32) &&& 0x00001014#32) ^^
           wordParity ((B &&& 0x00007fff#32) &&& 0x00000022#32)) then 0x00010000#32 else 0#32)) =
      B &&& 0x0001ffff#32 := by
    rw [hLow15Mask x 0x0000080a#32 (by decide), hLow15Mask B 0x00000011#32 (by decide),
      hLow15Mask x 0x00001014#32 (by decide), hLow15Mask B 0x00000022#32 (by decide),
      ← q0Peel15_b15_parity x, ← q0Peel15_b16_parity x]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
    by_cases h15 : i < 15
    · have hm15 : (0x00007fff#32 : Word).getLsbD i = true := by
        have hall : ∀ j : Fin 15, (0x00007fff#32 : Word).getLsbD j.val = true := by decide
        exact hall ⟨i, h15⟩
      have hm17 : (0x0001ffff#32 : Word).getLsbD i = true := by
        have hall : ∀ j : Fin 15, (0x0001ffff#32 : Word).getLsbD j.val = true := by decide
        exact hall ⟨i, h15⟩
      have h8 : (0x00008000#32 : Word).getLsbD i = false := by
        have hall : ∀ j : Fin 15, (0x00008000#32 : Word).getLsbD j.val = false := by decide
        exact hall ⟨i, h15⟩
      have h1 : (0x00010000#32 : Word).getLsbD i = false := by
        have hall : ∀ j : Fin 15, (0x00010000#32 : Word).getLsbD j.val = false := by decide
        exact hall ⟨i, h15⟩
      cases B.getLsbD 15 <;> cases B.getLsbD 16 <;> simp [hm15, hm17, h8, h1]
    · by_cases hi15 : i = 15
      · subst hi15; cases B.getLsbD 15 <;> cases B.getLsbD 16 <;> decide
      · by_cases hi16 : i = 16
        · subst hi16; cases B.getLsbD 15 <;> cases B.getLsbD 16 <;> decide
        · have hall : ∀ j : Fin 32, 17 ≤ j.val →
              (0x00007fff#32 : Word).getLsbD j.val = false ∧
              (0x00008000#32 : Word).getLsbD j.val = false ∧
              (0x00010000#32 : Word).getLsbD j.val = false ∧
              (0x0001ffff#32 : Word).getLsbD j.val = false := by decide
          have ⟨h1, h2, h3, h4⟩ := hall ⟨i, hi⟩ (show 17 ≤ i by omega)
          cases B.getLsbD 15 <;> cases B.getLsbD 16 <;> simp [h1, h2, h3, h4]
  have haHi2 : (((if isSum then y - (B &&& 0x0001ffff#32) else (B &&& 0x0001ffff#32) - y) >>> 15) &&& 0x00000003#32) =
      ((x >>> 15) &&& 0x00000003#32) := by
    have ⟨h1, h2⟩ := sub_hi2_of_low17_congr B y
    cases isSum <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢
    · rw [hx]; exact h1
    · rw [hx]; exact h2
  unfold q0Peel15Reconstruct
  dsimp only
  rw [hbLo, haLo, hb17, haHi2]
  exact q0Peel15Inv_left x

/-- **Exact `2^{15} = 32,768` Zero-RAM Solver for `sigma0Difference x = y` (`q0`)**. -/
def sigma0DiffRoots15 (y : Word) : List Word :=
  ((List.finRange (2 ^ 15)).map (fun i => q0Peel15Reconstruct false y (BitVec.ofFin i))).filter
    (fun x => sigma0Difference x == y)

/-- **Exact `2^{15} = 32,768` Zero-RAM Solver for `idAddSmallSigma0 x = y` (`x + smallSigma0 x = y`)**. -/
def sigma0SumRoots15 (y : Word) : List Word :=
  ((List.finRange (2 ^ 15)).map (fun i => q0Peel15Reconstruct true y (BitVec.ofFin i))).filter
    (fun x => idAddSmallSigma0 x == y)

theorem mem_sigma0DiffRoots15_iff (x y : Word) :
    x ∈ sigma0DiffRoots15 y ↔ sigma0Difference x = y := by
  simp only [sigma0DiffRoots15, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
    beq_iff_eq]
  refine ⟨fun h => h.2, fun h => ⟨⟨((smallSigma0 x).setWidth 15).toFin, ?_⟩, h⟩⟩
  have hx : x = smallSigma0 x - y :=
    (BitVec.sub_eq_iff_eq_add.mpr ((BitVec.sub_eq_iff_eq_add.mp h).trans (BitVec.add_comm _ _))).symm
  rw [BitVec.ofFin_toFin]; exact q0Peel15Reconstruct_of_root false x y hx

theorem sigma0DiffRoots15_length_le (y : Word) : (sigma0DiffRoots15 y).length ≤ 32768 := by
  have h1 := List.length_filter_le (fun x => sigma0Difference x == y)
    ((List.finRange (2 ^ 15)).map (fun i => q0Peel15Reconstruct false y (BitVec.ofFin i)))
  simpa only [sigma0DiffRoots15, List.length_map, List.length_finRange] using h1

theorem mem_sigma0SumRoots15_iff (x y : Word) :
    x ∈ sigma0SumRoots15 y ↔ idAddSmallSigma0 x = y := by
  simp only [sigma0SumRoots15, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
    beq_iff_eq]
  refine ⟨fun h => h.2, fun h => ⟨⟨((smallSigma0 x).setWidth 15).toFin, ?_⟩, h⟩⟩
  have hx : x = y - smallSigma0 x := BitVec.eq_sub_iff_add_eq.mpr h
  rw [BitVec.ofFin_toFin]; exact q0Peel15Reconstruct_of_root true x y hx

theorem sigma0SumRoots15_length_le (y : Word) : (sigma0SumRoots15 y).length ≤ 32768 := by
  have h1 := List.length_filter_le (fun x => idAddSmallSigma0 x == y)
    ((List.finRange (2 ^ 15)).map (fun i => q0Peel15Reconstruct true y (BitVec.ofFin i)))
  simpa only [sigma0SumRoots15, List.length_map, List.length_finRange] using h1

/-- 32-bit GF(2)-linear projection for `x ± bigSigma1 x`: packs `x[0..14]` (bits 0..14),
`(bigSigma1 x)[0..14]` (bits 15..29), and `(bigSigma1 x)[15..16]` (bits 30..31). -/
def idS1Peel15Proj (x : Word) : Word :=
  (x &&& 0x00007fff#32) ^^^
  (((bigSigma1 x) &&& 0x00007fff#32) <<< 15) ^^^
  ((((bigSigma1 x) >>> 15) &&& 0x00000003#32) <<< 30)

def idS1Peel15InvCols : Vector Word 32 :=
  ⟨#[0x00840001#32, 0x01080002#32, 0x20008004#32, 0x40010008#32,
     0x80020010#32, 0x00800020#32, 0x23108040#32, 0x64318080#32,
     0xc8630100#32, 0x90420200#32, 0x20000400#32, 0x62108800#32,
     0xc4211000#32, 0x88c62000#32, 0x11084000#32, 0x22108000#32,
     0x44210000#32, 0x88420000#32, 0x10000000#32, 0x20000000#32,
     0x40000000#32, 0x80000000#32, 0x00840000#32, 0x01080000#32,
     0x20008000#32, 0x40010000#32, 0x80020000#32, 0x00800000#32,
     0x01000000#32, 0x20108000#32, 0x40210000#32, 0x80420000#32], rfl⟩

def idS1Peel15Inv (y : Word) : Word := gf2Apply idS1Peel15InvCols y

private theorem idS1Peel15Proj_xor (x y : Word) :
    idS1Peel15Proj (x ^^^ y) = idS1Peel15Proj x ^^^ idS1Peel15Proj y := by
  unfold idS1Peel15Proj
  simp only [bigSigma1_xor, xor_ushr_dist, xor_and_dist, xor_shl_dist]
  exact xor6_rearr ..

theorem idS1Peel15Inv_left (x : Word) : idS1Peel15Inv (idS1Peel15Proj x) = x := by
  apply gf2_linear_ext_basis (f := fun z => idS1Peel15Inv (idS1Peel15Proj z)) (g := id)
  · intro u v; unfold idS1Peel15Inv; rw [idS1Peel15Proj_xor, gf2Apply_xor]
  · intro u v; rfl
  · decide

theorem idS1Peel15_a15_parity (x : Word) :
    x.getLsbD 15 =
      (wordParity (x &&& 0x000008c4#32) ^^ wordParity (bigSigma1 x &&& 0x00004201#32)) :=
  gf2_parity_identity id bigSigma1 (fun _ _ => rfl) bigSigma1_xor
    (fun z => z.getLsbD 15) (fun u v => by simp)
    0x000008c4#32 0x00004201#32 (by decide) x

theorem idS1Peel15_a16_parity (x : Word) :
    x.getLsbD 16 =
      (wordParity (x &&& 0x00001188#32) ^^ wordParity (bigSigma1 x &&& 0x00008402#32)) :=
  gf2_parity_identity id bigSigma1 (fun _ _ => rfl) bigSigma1_xor
    (fun z => z.getLsbD 16) (fun u v => by simp)
    0x00001188#32 0x00008402#32 (by decide) x

/-- 15-bit reconstructor for `x + bigSigma1 x = y` (`isSub = false`) and `x - bigSigma1 x = y` (`isSub = true`). -/
def idS1Peel15Reconstruct (isSub : Bool) (y : Word) (p : BitVec 15) : Word :=
  let aLo : Word := p.setWidth 32
  let bLo : Word := (if isSub then aLo - y else y - aLo) &&& 0x00007fff#32
  let a15 := wordParity (aLo &&& 0x000008c4#32) ^^ wordParity (bLo &&& 0x00004201#32)
  let a16w : Word := aLo ||| (if a15 then 0x00008000#32 else 0#32)
  let b16w : Word := (if isSub then a16w - y else y - a16w) &&& 0x0000ffff#32
  let a16 := wordParity (aLo &&& 0x00001188#32) ^^ wordParity (b16w &&& 0x00008402#32)
  let a17w : Word := a16w ||| (if a16 then 0x00010000#32 else 0#32)
  let b17w : Word := if isSub then a17w - y else y - a17w
  let bHi2 : Word := (b17w >>> 15) &&& 0x00000003#32
  idS1Peel15Inv (aLo ^^^ (bLo <<< 15) ^^^ (bHi2 <<< 30))

private theorem idS1Peel15Reconstruct_of_root (isSub : Bool) (x y : Word)
    (hB : bigSigma1 x = if isSub then x - y else y - x) :
    idS1Peel15Reconstruct isSub y (x.setWidth 15) = x := by
  let B := bigSigma1 x
  have haLo : ((x.setWidth 15).setWidth 32) = x &&& 0x00007fff#32 := by
    apply BitVec.eq_of_toNat_eq
    have h15 : (0x00007fff#32 : Word) = BitVec.ofNat 32 (2 ^ 15 - 1) := by decide
    rw [h15, mod_two_pow_and x 15 (by decide)]
    simp only [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  have hbLo : ((if isSub then (x &&& 0x00007fff#32) - y else y - (x &&& 0x00007fff#32)) &&& 0x00007fff#32) =
      B &&& 0x00007fff#32 := by
    have ⟨h1, h2⟩ := sub_low_and_congr (k := 15) (by decide) (m := 0x00007fff#32) (by decide) x y
    cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte] at hB ⊢
    · dsimp only [B]; rw [hB]; exact h2
    · dsimp only [B]; rw [hB]; exact h1
  have hMaskK : ∀ (k : Nat) (mk : Word) (w m : Word),
      (∀ j : Fin 32, m.getLsbD j.val = true → mk.getLsbD j.val = true) →
      (w &&& mk) &&& m = w &&& m := by
    intro _ mk w m hm; apply and_mask_congr; intro i hi hmi
    simp [BitVec.getLsbD_and, hm ⟨i, hi⟩ hmi]
  have ha16w : ((x &&& 0x00007fff#32) |||
      (if (wordParity ((x &&& 0x00007fff#32) &&& 0x000008c4#32) ^^
           wordParity ((B &&& 0x00007fff#32) &&& 0x00004201#32)) then 0x00008000#32 else 0#32)) =
      x &&& 0x0000ffff#32 := by
    rw [hMaskK 15 0x00007fff#32 x 0x000008c4#32 (by decide),
      hMaskK 15 0x00007fff#32 B 0x00004201#32 (by decide), ← idS1Peel15_a15_parity x]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
    by_cases h15 : i < 15
    · have hall : ∀ j : Fin 15, (0x00007fff#32 : Word).getLsbD j.val = true ∧
          (0x00008000#32 : Word).getLsbD j.val = false ∧
          (0x0000ffff#32 : Word).getLsbD j.val = true := by decide
      have ⟨h1, h2, h3⟩ := hall ⟨i, h15⟩
      cases x.getLsbD 15 <;> simp [h1, h2, h3]
    · by_cases hi15 : i = 15
      · subst hi15; cases x.getLsbD 15 <;> decide
      · have hall : ∀ j : Fin 32, 16 ≤ j.val →
            (0x00007fff#32 : Word).getLsbD j.val = false ∧
            (0x00008000#32 : Word).getLsbD j.val = false ∧
            (0x0000ffff#32 : Word).getLsbD j.val = false := by decide
        have ⟨h1, h2, h3⟩ := hall ⟨i, hi⟩ (show 16 ≤ i by omega)
        cases x.getLsbD 15 <;> simp [h1, h2, h3]
  have hb16w : ((if isSub then (x &&& 0x0000ffff#32) - y else y - (x &&& 0x0000ffff#32)) &&& 0x0000ffff#32) =
      B &&& 0x0000ffff#32 := by
    have ⟨h1, h2⟩ := sub_low_and_congr (k := 16) (by decide) (m := 0x0000ffff#32) (by decide) x y
    cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte] at hB ⊢
    · dsimp only [B]; rw [hB]; exact h2
    · dsimp only [B]; rw [hB]; exact h1
  have ha17w : ((x &&& 0x0000ffff#32) |||
      (if (wordParity ((x &&& 0x00007fff#32) &&& 0x00001188#32) ^^
           wordParity ((B &&& 0x0000ffff#32) &&& 0x00008402#32)) then 0x00010000#32 else 0#32)) =
      x &&& 0x0001ffff#32 := by
    rw [hMaskK 15 0x00007fff#32 x 0x00001188#32 (by decide),
      hMaskK 16 0x0000ffff#32 B 0x00008402#32 (by decide), ← idS1Peel15_a16_parity x]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
    by_cases h16 : i < 16
    · have hall : ∀ j : Fin 16, (0x0000ffff#32 : Word).getLsbD j.val = true ∧
          (0x00010000#32 : Word).getLsbD j.val = false ∧
          (0x0001ffff#32 : Word).getLsbD j.val = true := by decide
      have ⟨h1, h2, h3⟩ := hall ⟨i, h16⟩
      cases x.getLsbD 16 <;> simp [h1, h2, h3]
    · by_cases hi16 : i = 16
      · subst hi16; cases x.getLsbD 16 <;> decide
      · have hall : ∀ j : Fin 32, 17 ≤ j.val →
            (0x0000ffff#32 : Word).getLsbD j.val = false ∧
            (0x00010000#32 : Word).getLsbD j.val = false ∧
            (0x0001ffff#32 : Word).getLsbD j.val = false := by decide
        have ⟨h1, h2, h3⟩ := hall ⟨i, hi⟩ (show 17 ≤ i by omega)
        cases x.getLsbD 16 <;> simp [h1, h2, h3]
  have hbHi2 : (((if isSub then (x &&& 0x0001ffff#32) - y else y - (x &&& 0x0001ffff#32)) >>> 15) &&& 0x00000003#32) =
      ((B >>> 15) &&& 0x00000003#32) := by
    have ⟨h1, h2⟩ := sub_hi2_of_low17_congr x y
    cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte] at hB ⊢
    · dsimp only [B]; rw [hB]; exact h2
    · dsimp only [B]; rw [hB]; exact h1
  unfold idS1Peel15Reconstruct
  dsimp only
  rw [haLo, hbLo, ha16w, hb16w, ha17w, hbHi2]
  exact idS1Peel15Inv_left x

def idAddBigSigma1Roots15 (y : Word) : List Word :=
  ((List.finRange (2 ^ 15)).map (fun i => idS1Peel15Reconstruct false y (BitVec.ofFin i))).filter
    (fun x => idAddBigSigma1 x == y)

def idSubBigSigma1Roots15 (y : Word) : List Word :=
  ((List.finRange (2 ^ 15)).map (fun i => idS1Peel15Reconstruct true y (BitVec.ofFin i))).filter
    (fun x => idSubBigSigma1 x == y)

theorem mem_idAddBigSigma1Roots15_iff (x y : Word) :
    x ∈ idAddBigSigma1Roots15 y ↔ idAddBigSigma1 x = y := by
  simp only [idAddBigSigma1Roots15, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
    beq_iff_eq]
  refine ⟨fun h => h.2, fun h => ⟨⟨(x.setWidth 15).toFin, ?_⟩, h⟩⟩
  have hB : bigSigma1 x = y - x := by
    apply BitVec.eq_sub_iff_add_eq.mpr; rw [BitVec.add_comm]; exact h
  rw [BitVec.ofFin_toFin]; exact idS1Peel15Reconstruct_of_root false x y hB

theorem idAddBigSigma1Roots15_length_le (y : Word) : (idAddBigSigma1Roots15 y).length ≤ 32768 := by
  have h1 := List.length_filter_le (fun x => idAddBigSigma1 x == y)
    ((List.finRange (2 ^ 15)).map (fun i => idS1Peel15Reconstruct false y (BitVec.ofFin i)))
  simpa only [idAddBigSigma1Roots15, List.length_map, List.length_finRange] using h1

theorem mem_idSubBigSigma1Roots15_iff (x y : Word) :
    x ∈ idSubBigSigma1Roots15 y ↔ idSubBigSigma1 x = y := by
  simp only [idSubBigSigma1Roots15, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
    beq_iff_eq]
  refine ⟨fun h => h.2, fun h => ⟨⟨(x.setWidth 15).toFin, ?_⟩, h⟩⟩
  have hB : bigSigma1 x = x - y :=
    (BitVec.sub_eq_iff_eq_add.mpr ((BitVec.sub_eq_iff_eq_add.mp h).trans (BitVec.add_comm _ _))).symm
  rw [BitVec.ofFin_toFin]; exact idS1Peel15Reconstruct_of_root true x y hB

theorem idSubBigSigma1Roots15_length_le (y : Word) : (idSubBigSigma1Roots15 y).length ≤ 32768 := by
  have h1 := List.length_filter_le (fun x => idSubBigSigma1 x == y)
    ((List.finRange (2 ^ 15)).map (fun i => idS1Peel15Reconstruct true y (BitVec.ofFin i)))
  simpa only [idSubBigSigma1Roots15, List.length_map, List.length_finRange] using h1

/-- Direct 16-bit GF(2)-linear projection for `smallSigma0 x ± smallSigma1 x` (ZERO filters needed!). -/
def smallSigmaPeel16Proj (x : Word) : Word :=
  ((smallSigma0 x) &&& 0x0000ffff#32) ^^^ (((smallSigma1 x) &&& 0x0000ffff#32) <<< 16)

def smallSigmaPeel16InvCols : Vector Word 32 :=
  ⟨#[0x00000008#32, 0x00000010#32, 0x00000020#32, 0x00000040#32,
     0x00000088#32, 0x00000110#32, 0x00000220#32, 0x5d95e13a#32,
     0xbb2bc274#32, 0x765784e1#32, 0xecaf09c2#32, 0xd95e1385#32,
     0xb2bc270b#32, 0x65784e17#32, 0x9765795c#32, 0x2ecaf2b9#32,
     0x5d95e57a#32, 0xbb2bcafc#32, 0x765795f1#32, 0xecaf2be2#32,
     0x84cbb2bf#32, 0x0997657f#32, 0x132ecaf6#32, 0x265d95e4#32,
     0x4cbb2bc8#32, 0x99765790#32, 0x32ecaf29#32, 0x65d95e52#32,
     0xcbb2bcac#32, 0x97657959#32, 0x2ecaf2bb#32, 0x00000004#32], rfl⟩

def smallSigmaPeel16Inv (y : Word) : Word := gf2Apply smallSigmaPeel16InvCols y

private theorem smallSigmaPeel16Proj_xor (x y : Word) :
    smallSigmaPeel16Proj (x ^^^ y) = smallSigmaPeel16Proj x ^^^ smallSigmaPeel16Proj y := by
  unfold smallSigmaPeel16Proj
  simp only [smallSigma0_xor, smallSigma1_xor, xor_and_dist, xor_shl_dist]
  exact xor4_rearr ..

theorem smallSigmaPeel16Inv_left (x : Word) :
    smallSigmaPeel16Inv (smallSigmaPeel16Proj x) = x := by
  apply gf2_linear_ext_basis (f := fun z => smallSigmaPeel16Inv (smallSigmaPeel16Proj z)) (g := id)
  · intro u v; unfold smallSigmaPeel16Inv; rw [smallSigmaPeel16Proj_xor, gf2Apply_xor]
  · intro u v; rfl
  · decide

def smallSigma16Reconstruct (isAdd : Bool) (y : Word) (p : BitVec 16) : Word :=
  let aLo : Word := p.setWidth 32
  let bLo : Word := (if isAdd then y - aLo else aLo - y) &&& 0x0000ffff#32
  smallSigmaPeel16Inv (aLo ^^^ (bLo <<< 16))

def smallSigmaDiffRoots16 (y : Word) : List Word :=
  ((List.finRange (2 ^ 16)).map (fun i => smallSigma16Reconstruct false y (BitVec.ofFin i))).filter
    (fun x => smallSigmaDiff x == y)

def smallSigmaSumRoots16 (y : Word) : List Word :=
  ((List.finRange (2 ^ 16)).map (fun i => smallSigma16Reconstruct true y (BitVec.ofFin i))).filter
    (fun x => smallSigmaSum x == y)

private theorem smallSigma16Reconstruct_of_root (isAdd : Bool) (x y : Word)
    (hB : smallSigma1 x = if isAdd then y - smallSigma0 x else smallSigma0 x - y) :
    smallSigma16Reconstruct isAdd y ((smallSigma0 x).setWidth 16) = x := by
  let A := smallSigma0 x
  let B := smallSigma1 x
  have haLo : ((A.setWidth 16).setWidth 32) = A &&& 0x0000ffff#32 := by
    apply BitVec.eq_of_toNat_eq
    have h16 : (0x0000ffff#32 : Word) = BitVec.ofNat 32 (2 ^ 16 - 1) := by decide
    rw [h16, mod_two_pow_and A 16 (by decide)]
    simp only [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  have hbLo : ((if isAdd then y - (A &&& 0x0000ffff#32) else (A &&& 0x0000ffff#32) - y) &&& 0x0000ffff#32) =
      B &&& 0x0000ffff#32 := by
    have ⟨h1, h2⟩ := sub_low_and_congr (k := 16) (by decide) (m := 0x0000ffff#32) (by decide) A y
    cases isAdd <;> simp only [Bool.false_eq_true, ↓reduceIte] at hB ⊢
    · dsimp only [B, A]; rw [hB]; exact h1
    · dsimp only [B, A]; rw [hB]; exact h2
  unfold smallSigma16Reconstruct
  dsimp only
  rw [haLo, hbLo]
  exact smallSigmaPeel16Inv_left x

theorem mem_smallSigmaDiffRoots16_iff (x y : Word) :
    x ∈ smallSigmaDiffRoots16 y ↔ smallSigmaDiff x = y := by
  simp only [smallSigmaDiffRoots16, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
    beq_iff_eq]
  refine ⟨fun h => h.2, fun h => ⟨⟨((smallSigma0 x).setWidth 16).toFin, ?_⟩, h⟩⟩
  have hB : smallSigma1 x = smallSigma0 x - y :=
    (BitVec.sub_eq_iff_eq_add.mpr ((BitVec.sub_eq_iff_eq_add.mp h).trans (BitVec.add_comm _ _))).symm
  rw [BitVec.ofFin_toFin]; exact smallSigma16Reconstruct_of_root false x y hB

theorem smallSigmaDiffRoots16_length_le (y : Word) : (smallSigmaDiffRoots16 y).length ≤ 65536 := by
  have h1 := List.length_filter_le (fun x => smallSigmaDiff x == y)
    ((List.finRange (2 ^ 16)).map (fun i => smallSigma16Reconstruct false y (BitVec.ofFin i)))
  simpa only [smallSigmaDiffRoots16, List.length_map, List.length_finRange] using h1

theorem mem_smallSigmaSumRoots16_iff (x y : Word) :
    x ∈ smallSigmaSumRoots16 y ↔ smallSigmaSum x = y := by
  simp only [smallSigmaSumRoots16, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
    beq_iff_eq]
  refine ⟨fun h => h.2, fun h => ⟨⟨((smallSigma0 x).setWidth 16).toFin, ?_⟩, h⟩⟩
  have hB : smallSigma1 x = y - smallSigma0 x := by
    apply BitVec.eq_sub_iff_add_eq.mpr; rw [BitVec.add_comm]; exact h
  rw [BitVec.ofFin_toFin]; exact smallSigma16Reconstruct_of_root true x y hB

theorem smallSigmaSumRoots16_length_le (y : Word) : (smallSigmaSumRoots16 y).length ≤ 65536 := by
  have h1 := List.length_filter_le (fun x => smallSigmaSum x == y)
    ((List.finRange (2 ^ 16)).map (fun i => smallSigma16Reconstruct true y (BitVec.ofFin i)))
  simpa only [smallSigmaSumRoots16, List.length_map, List.length_finRange] using h1

/-! ### Part 1D: Exact Analysis of `sigmaDiffShift Δ x = bigSigma0 x - bigSigma1 (x + Δ)` -/

theorem sigmaDiffShift_zero (x : Word) : sigmaDiffShift 0#32 x = sigmaDiff x := by
  simp [sigmaDiffShift, sigmaDiff]

/-- At `Δ = 0x80000000` (MSB shift), `x + msb = x ^^^ msb` has zero carry, so `sigmaDiffShift msb x`
equals `bigSigma0 x - (bigSigma1 x ^^^ 0x02100040)` and preserves the low 6 bits of `sigmaDiff x`! -/
theorem sigmaDiffShift_msb_exact_and_lowEq6 (x : Word) :
    sigmaDiffShift 0x80000000#32 x = bigSigma0 x - (bigSigma1 x ^^^ 0x02100040#32) ∧
    lowEq 6 (sigmaDiffShift 0x80000000#32 x) (sigmaDiff x) := by
  have h1 : sigmaDiffShift 0x80000000#32 x = bigSigma0 x - (bigSigma1 x ^^^ 0x02100040#32) := by
    unfold sigmaDiffShift
    rw [← xor_msb_eq_add, bigSigma1_xor, StepLeanFirstImpliedWord.bigSigma1_msb]
  refine ⟨h1, ?_⟩
  rw [h1]
  unfold sigmaDiff
  apply lowEq_sub (by decide) (lowEq_refl 6 _)
  intro i hi
  have h0 : (0x02100040#32 : Word).getLsbD i = false := by
    have hall : ∀ j : Fin 6, (0x02100040#32 : Word).getLsbD j.val = false := by decide
    exact hall ⟨i, hi⟩
  simp [BitVec.getLsbD_xor, h0]

/-- **Universal Odd-Shift GF(2) Non-Affinity Obstruction for `sigmaDiffShift`**:
For EVERY odd shift `Δ` (`Δ.getLsbD 0 = true`), the inner map `x ↦ bigSigma1 (x + Δ)` is NOT
GF(2)-affine (its 2nd XOR derivative at `(0, 1, 1)` is nonzero because bit 0 carries into bit 1!),
so `sigmaDiffShift Δ` is genuinely a 2-carry operator whenever `Δ` is odd. -/
theorem sigmaDiffShift_odd_breaks_gf2_affinity (Δ : Word) (hodd : Δ.getLsbD 0 = true) :
    ¬ IsXorAffine (fun x : Word => bigSigma1 (x + Δ)) := by
  intro haff
  have h4 := haff 1#32 1#32
  have h11 : (1#32 : Word) ^^^ 1#32 = 0#32 := by decide
  rw [h11] at h4
  have hxor : bigSigma1 (0#32 + Δ) ^^^ bigSigma1 (1#32 + Δ) ^^^
      bigSigma1 (1#32 + Δ) ^^^ bigSigma1 (0#32 + Δ) = 0#32 := by
    simp only [BitVec.xor_assoc]
    have hx : bigSigma1 (1#32 + Δ) ^^^ (bigSigma1 (1#32 + Δ) ^^^ bigSigma1 (0#32 + Δ)) =
        bigSigma1 (0#32 + Δ) := by
      rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    rw [hx, BitVec.xor_self]
  -- Evaluate 2nd XOR derivative at (1, 2): f(3) ^^^ f(1) ^^^ f(2) ^^^ f(0) = 0
  have h12 := haff 1#32 2#32
  dsimp only at h12
  have h3 : (1#32 : Word) ^^^ 2#32 = 3#32 := by decide
  rw [h3, BitVec.zero_add] at h12
  -- Push bigSigma1 outside XOR
  have hcomb : bigSigma1 ((3#32 + Δ) ^^^ (1#32 + Δ) ^^^ (2#32 + Δ) ^^^ Δ) = 0#32 := by
    simpa only [bigSigma1_xor] using h12
  -- Since bigSigma1 is GF(2)-invertible (or inspect bit 1 directly via bit 26/21/7):
  -- Even simpler: compute ((3 + Δ) ^^^ (1 + Δ) ^^^ (2 + Δ) ^^^ Δ).getLsbD 1 = true when Δ is odd!
  -- Wait: test (1, 1) isn't needed; look at (3 + Δ) ^^^ (1 + Δ) ^^^ (2 + Δ) ^^^ Δ mod 4:
  -- For Δ % 4 = 1: (0 ^ 2 ^ 3 ^ 1) = 0; for Δ % 4 = 3: (2 ^ 0 ^ 1 ^ 3) = 0!
  -- AHA! Use (1, 3) -> 1^3 = 2? No, use x=0, u=1, v=1? Wait: IsXorAffine is f(u^v)^f(u)^f(v)^f(0)=0,
  -- for u=1, v=2: mod 4 of (3+Δ)^(1+Δ)^(2+Δ)^Δ:
  --   Δ%4 = 1: 4^2^3^1 = 4 (bit 2 = 1!!)!
  --   Δ%4 = 3: 6^4^5^3 = 4 (bit 2 = 1!!)!
  -- Let's check bit 2 of ((3+Δ)^(1+Δ)^(2+Δ)^Δ) mod 8!
  have hne : ((3#32 + Δ) ^^^ (1#32 + Δ) ^^^ (2#32 + Δ) ^^^ Δ) ≠ 0#32 := by
    intro h0
    have hmod8 := congrArg (fun w : Word => w.toNat % 8) h0
    have hbit2 : (((3#32 + Δ) ^^^ (1#32 + Δ) ^^^ (2#32 + Δ) ^^^ Δ).getLsbD 2) = false := by
      rw [h0]; rfl
    -- Direct check on Δ % 8 (odd => Δ % 8 ∈ {1, 3, 5, 7}):
    have hlt : Δ.toNat < 2 ^ 32 := Δ.isLt
    have hodd_nat : Δ.toNat % 2 = 1 := by
      have h0b : Δ.toNat.testBit 0 = true := hodd
      rw [Nat.testBit_zero] at h0b
      exact decide_eq_true_eq.mp h0b
    have hset3 : ∀ a : Word, (a + Δ).setWidth 3 = a.setWidth 3 + Δ.setWidth 3 := fun a => by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
      have ha := a.isLt; omega
    have h3eq := congrArg (BitVec.setWidth 3) h0
    simp only [BitVec.setWidth_xor, hset3] at h3eq
    have hrem : (Δ.setWidth 3).toNat % 2 = 1 := by
      simp only [BitVec.toNat_setWidth]; omega
    have hcases : Δ.setWidth 3 = 1#3 ∨ Δ.setWidth 3 = 3#3 ∨ Δ.setWidth 3 = 5#3 ∨ Δ.setWidth 3 = 7#3 := by
      have hlt8 : (Δ.setWidth 3).toNat < 8 := BitVec.isLt _
      have hv : (Δ.setWidth 3).toNat = 1 ∨ (Δ.setWidth 3).toNat = 3 ∨
          (Δ.setWidth 3).toNat = 5 ∨ (Δ.setWidth 3).toNat = 7 := by omega
      rcases hv with h | h | h | h
      · exact Or.inl (BitVec.eq_of_toNat_eq h)
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
      · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
      · exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))
    rcases hcases with hd | hd | hd | hd <;> rw [hd] at h3eq <;> revert h3eq <;> decide
  -- Now contradict `bigSigma1 w = 0` for `w ≠ 0` using `StepSatCarryElim.bigSigma1_inv`!
  have hw0 : ((3#32 + Δ) ^^^ (1#32 + Δ) ^^^ (2#32 + Δ) ^^^ Δ) = 0#32 := by
    have hinv := StepSatCarryElim.inv_bigSigma1 ((3#32 + Δ) ^^^ (1#32 + Δ) ^^^ (2#32 + Δ) ^^^ Δ)
    rw [hcomb] at hinv
    have h00 : StepSatCarryElim.bigSigma1Inv 0#32 = 0#32 := by decide
    exact hinv.symm.trans h00
  exact hne hw0

/-! ## Section 2: Track 2 — Universal `3`-of-`4` `O(1)` + `4th`-Eq `1`-Carry Audit on R=20 -/

/-! ### Part 2A: Five Direct Universal `BitVec 32` Stream Non-Constancy Patterns (All `2^{256}` Backgrounds) -/

private theorem msb_low_false {i : Nat} (hi : i < 31) : (0x80000000#32 : Word).getLsbD i = false := by
  have hall : ∀ j : Fin 31, (0x80000000#32 : Word).getLsbD j.val = false := by decide
  exact hall ⟨i, hi⟩

private theorem s0Inv_msb_bit1 : (smallSigma0Inv 0x80000000#32).getLsbD 1 = true := by decide
private theorem s1Inv_msb_bit1 : (smallSigma1Inv 0x80000000#32).getLsbD 1 = true := by decide
private theorem s1_msb_val : smallSigma1 0x80000000#32 = 0x00205000#32 := by decide

private theorem lowEq_eq_or_msb_low31 {a b : Word} (h : lowEq 31 a b) :
    b = a ∨ b = a ^^^ 0x80000000#32 := by
  by_cases h31 : b.getLsbD 31 = a.getLsbD 31
  · left
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases hlt : i < 31
    · exact (h i hlt).symm
    · have hi31 : i = 31 := by omega
      subst hi31; exact h31
  · right
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases hlt : i < 31
    · rw [BitVec.getLsbD_xor, msb_low_false hlt, Bool.xor_false]
      exact (h i hlt).symm
    · have hi31 : i = 31 := by omega
      subst hi31
      rw [BitVec.getLsbD_xor, show (0x80000000#32 : Word).getLsbD 31 = true by decide,
        Bool.xor_true]
      cases ha : a.getLsbD 31 <;> cases hb : b.getLsbD 31 <;> simp_all

private theorem smallSigma1_low12_of_low31 {a b : Word} (h : lowEq 31 a b) :
    lowEq 12 (smallSigma1 a) (smallSigma1 b) := by
  rcases lowEq_eq_or_msb_low31 h with rfl | rfl
  · exact lowEq_refl 12 _
  · rw [smallSigma1_xor, s1_msb_val]
    intro i hi
    have h0 : (0x00205000#32 : Word).getLsbD i = false := by
      have hall : ∀ j : Fin 12, (0x00205000#32 : Word).getLsbD j.val = false := by decide
      exact hall ⟨i, hi⟩
    simp [BitVec.getLsbD_xor, h0]

private theorem impliedWord_x5_msb_low31 (k : Word) (h : History) (nxt v : Word) :
    lowEq 31 (impliedWord k { h with x5 := v } nxt)
      (impliedWord k { h with x5 := v ^^^ 0x80000000#32 } nxt) := by
  have hm : ∀ a b : Word, lowEq 31 (majority a b v) (majority a b (v ^^^ 0x80000000#32)) := by
    intro a b i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, msb_low_false hi, Bool.xor_false]
  have hm2 : ∀ a b : Word, lowEq 31 (majority a v b) (majority a (v ^^^ 0x80000000#32) b) := by
    intro a b i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, msb_low_false hi, Bool.xor_false]
  have hf : lowEq 31 (stateOf { h with x5 := v }).f (stateOf { h with x5 := v ^^^ 0x80000000#32 }).f := by
    intro i hi
    change (v + (h.x1 - temp2 h.x2 h.x3 h.x4)).getLsbD i =
      ((v ^^^ 0x80000000#32) + (h.x1 - temp2 h.x2 h.x3 h.x4)).getLsbD i
    rw [add_msb_left, BitVec.getLsbD_xor, msb_low_false hi, Bool.xor_false]
  have hg : lowEq 31 (stateOf { h with x5 := v }).g (stateOf { h with x5 := v ^^^ 0x80000000#32 }).g := by
    change lowEq 31 (h.x6 + (h.x2 - (bigSigma0 h.x3 + majority h.x3 h.x4 v)))
      (h.x6 + (h.x2 - (bigSigma0 h.x3 + majority h.x3 h.x4 (v ^^^ 0x80000000#32))))
    exact lowEq_add (by decide) (lowEq_refl 31 _)
      (lowEq_sub (by decide) (lowEq_refl 31 _) (lowEq_add (by decide) (lowEq_refl 31 _) (hm h.x3 h.x4)))
  have hh : lowEq 31 (stateOf { h with x5 := v }).h (stateOf { h with x5 := v ^^^ 0x80000000#32 }).h := by
    change lowEq 31 (h.x7 + (h.x3 - (bigSigma0 h.x4 + majority h.x4 v h.x6)))
      (h.x7 + (h.x3 - (bigSigma0 h.x4 + majority h.x4 (v ^^^ 0x80000000#32) h.x6)))
    exact lowEq_add (by decide) (lowEq_refl 31 _)
      (lowEq_sub (by decide) (lowEq_refl 31 _) (lowEq_add (by decide) (lowEq_refl 31 _) (hm2 h.x4 h.x6)))
  have he : (stateOf { h with x5 := v }).e = (stateOf { h with x5 := v ^^^ 0x80000000#32 }).e := rfl
  have hch : lowEq 31
      (choose (stateOf { h with x5 := v }).e (stateOf { h with x5 := v }).f (stateOf { h with x5 := v }).g)
      (choose (stateOf { h with x5 := v ^^^ 0x80000000#32 }).e
              (stateOf { h with x5 := v ^^^ 0x80000000#32 }).f
              (stateOf { h with x5 := v ^^^ 0x80000000#32 }).g) := by
    rw [he]; intro i hi
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      show i < 32 by omega, decide_true, Bool.true_and, hf i hi, hg i hi]
  unfold impliedWord temp1Base
  rw [he]
  exact lowEq_sub (by decide) (lowEq_refl 31 _)
    (lowEq_add (by decide) hh (lowEq_add (by decide) (lowEq_add (by decide) (lowEq_refl 31 _) hch) (lowEq_refl 31 _)))

private theorem impliedWord_x6_msb_low31 (k : Word) (h : History) (nxt v : Word) :
    lowEq 31 (impliedWord k { h with x6 := v } nxt)
      (impliedWord k { h with x6 := v ^^^ 0x80000000#32 } nxt) := by
  have hm : lowEq 31 (majority h.x4 h.x5 v) (majority h.x4 h.x5 (v ^^^ 0x80000000#32)) := by
    intro i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, msb_low_false hi, Bool.xor_false]
  have hg : lowEq 31 (stateOf { h with x6 := v }).g (stateOf { h with x6 := v ^^^ 0x80000000#32 }).g := by
    intro i hi
    change (v + (h.x2 - temp2 h.x3 h.x4 h.x5)).getLsbD i =
      ((v ^^^ 0x80000000#32) + (h.x2 - temp2 h.x3 h.x4 h.x5)).getLsbD i
    rw [add_msb_left, BitVec.getLsbD_xor, msb_low_false hi, Bool.xor_false]
  have hh : lowEq 31 (stateOf { h with x6 := v }).h (stateOf { h with x6 := v ^^^ 0x80000000#32 }).h := by
    change lowEq 31 (h.x7 + (h.x3 - (bigSigma0 h.x4 + majority h.x4 h.x5 v)))
      (h.x7 + (h.x3 - (bigSigma0 h.x4 + majority h.x4 h.x5 (v ^^^ 0x80000000#32))))
    exact lowEq_add (by decide) (lowEq_refl 31 _)
      (lowEq_sub (by decide) (lowEq_refl 31 _) (lowEq_add (by decide) (lowEq_refl 31 _) hm))
  have he : (stateOf { h with x6 := v }).e = (stateOf { h with x6 := v ^^^ 0x80000000#32 }).e := rfl
  have hf : (stateOf { h with x6 := v }).f = (stateOf { h with x6 := v ^^^ 0x80000000#32 }).f := rfl
  have hch : lowEq 31
      (choose (stateOf { h with x6 := v }).e (stateOf { h with x6 := v }).f (stateOf { h with x6 := v }).g)
      (choose (stateOf { h with x6 := v ^^^ 0x80000000#32 }).e
              (stateOf { h with x6 := v ^^^ 0x80000000#32 }).f
              (stateOf { h with x6 := v ^^^ 0x80000000#32 }).g) := by
    rw [he, hf]; intro i hi
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      show i < 32 by omega, decide_true, Bool.true_and, hg i hi]
  unfold impliedWord temp1Base
  rw [he]
  exact lowEq_sub (by decide) (lowEq_refl 31 _)
    (lowEq_add (by decide) hh (lowEq_add (by decide) (lowEq_add (by decide) (lowEq_refl 31 _) hch) (lowEq_refl 31 _)))

/-- **Universal Pattern 3 (`W[j](next) + s0(W[j+1](x0))` Non-Constancy, All `2^{256}` Backgrounds)**:
Covers `(a1, E16)`, `(a2, E17)`, `(a3, E18)`, and `(a4, E19)`!
Under `x ↦ x ^^^ msb`, `x + c0` flips bit 31 (`^^^ msb`), which would force `W[j+1](x0)` to flip by
`smallSigma0Inv msb = 0x94857ee6` (bit 1 = `true`), contradicting `d0_msb_flip_bit6`'s `lowEq 6`! -/
theorem stream_next_add_s0_d0_nonConst (c0 k1 : Word) (h1 : History) (nxt1 : Word) :
    ¬ IsConst (fun x : Word => (x + c0) + smallSigma0 (impliedWord k1 { h1 with x0 := x } nxt1)) := by
  intro hc
  have heq := hc 0x80000000#32 0#32
  dsimp only at heq
  have h0m : (0#32 : Word) ^^^ 0x80000000#32 = 0x80000000#32 := by decide
  have hadd : (0x80000000#32 : Word) + c0 = (0#32 + c0) ^^^ 0x80000000#32 := by
    conv => lhs; rw [← h0m]
    rw [add_msb_left]
  rw [hadd, add_msb_left] at heq
  have hs0 : smallSigma0 (impliedWord k1 { h1 with x0 := 0x80000000#32 } nxt1) =
      smallSigma0 (impliedWord k1 { h1 with x0 := 0#32 } nxt1) ^^^ 0x80000000#32 := by
    have h1' := congrArg (fun z => (z - (0#32 + c0)) ^^^ 0x80000000#32) heq
    rw [sub_msb_left] at h1'
    have hcan : ∀ A B : Word, (A + B) - A = B := fun A B => by
      simp only [BitVec.sub_eq_add_neg]; calc A + B + -A = (A + -A) + B := by ac_rfl
        _ = B := by rw [BitVec.add_right_neg, BitVec.zero_add]
    rw [hcan, hcan, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at h1'
    exact h1'
  have hs0Inv_xor : ∀ u v : Word, smallSigma0Inv (u ^^^ v) = smallSigma0Inv u ^^^ smallSigma0Inv v := fun u v => by
    rw [← inv_smallSigma0 (smallSigma0Inv u ^^^ smallSigma0Inv v), smallSigma0_xor,
      smallSigma0_inv, smallSigma0_inv]
  have hinv := congrArg smallSigma0Inv hs0
  rw [hs0Inv_xor, inv_smallSigma0, inv_smallSigma0] at hinv
  have hbit1 := congrArg (fun w : Word => w.getLsbD 1) hinv
  have ⟨hlow, _⟩ := d0_msb_flip_bit6 k1 h1 nxt1 0#32
  have hb1 : (impliedWord k1 { h1 with x0 := 0x80000000#32 } nxt1).getLsbD 1 =
      (impliedWord k1 { h1 with x0 := 0#32 } nxt1).getLsbD 1 := by
    change (StepLeanFirstImpliedWord.sliceX0 k1 h1 nxt1 0x80000000#32).getLsbD 1 =
      (StepLeanFirstImpliedWord.sliceX0 k1 h1 nxt1 0#32).getLsbD 1
    simpa [h0m] using hlow 1 (by decide)
  rw [BitVec.getLsbD_xor, s0Inv_msb_bit1, hb1] at hbit1
  cases (impliedWord k1 { h1 with x0 := 0#32 } nxt1).getLsbD 1 <;> simp at hbit1

/-- **Universal Pattern 5 (`s1(W[j+5](x6)) + W[j](x1)` Non-Constancy, All `2^{256}` Backgrounds)**:
Covers `(a8, E16)`, `(a10, E18)`, `(a11, E19)`!
At the witness `a` of `d1_exists_msb_flip_bit3`, `W[j](x1)` agrees on bits `0..2` and flips bit 3,
while `smallSigma1(W[j+5](x6))` agrees on all low 12 bits (`lowEq 12`), so their sum flips bit 3! -/
theorem stream_s1_d6_add_d1_nonConst (k5 : Word) (h5 : History) (nxt5 : Word)
    (k0 : Word) (h0 : History) (nxt0 : Word) :
    ¬ IsConst (fun x : Word =>
      smallSigma1 (impliedWord k5 { h5 with x6 := x } nxt5) +
      impliedWord k0 { h0 with x1 := x } nxt0) := by
  intro hc
  obtain ⟨a, _, hlow3, hflip3⟩ := d1_exists_msb_flip_bit3 k0 h0 nxt0
  have heq := hc (a ^^^ 0x80000000#32) a
  dsimp only at heq
  have hs1 : lowEq 12
      (smallSigma1 (impliedWord k5 { h5 with x6 := a } nxt5))
      (smallSigma1 (impliedWord k5 { h5 with x6 := a ^^^ 0x80000000#32 } nxt5)) :=
    smallSigma1_low12_of_low31 (impliedWord_x6_msb_low31 k5 h5 nxt5 a)
  have hsum_flip := (StepLeanFirstImpliedWord.add_flip_left_at
    (impliedWord k0 { h0 with x1 := a } nxt0)
    (impliedWord k0 { h0 with x1 := a ^^^ 0x80000000#32 } nxt0)
    (smallSigma1 (impliedWord k5 { h5 with x6 := a } nxt5))
    (smallSigma1 (impliedWord k5 { h5 with x6 := a ^^^ 0x80000000#32 } nxt5))
    3 (by decide)
    (fun i hi => hlow3 i hi) hflip3
    (fun i hi => (hs1 i (by omega)).symm)).2
  rw [BitVec.add_comm (smallSigma1 _) _, BitVec.add_comm (smallSigma1 _) _] at heq
  have hb3 := congrArg (fun w : Word => w.getLsbD 3) heq
  rw [hsum_flip] at hb3
  cases (impliedWord k0 { h0 with x1 := a } nxt0 +
      smallSigma1 (impliedWord k5 { h5 with x6 := a } nxt5)).getLsbD 3 <;> simp at hb3

/-- **Universal Pattern 7 (`W[j+7](x7) - s1(W[j+5](x5)) - W[j](x0)` Non-Constancy, All `2^{256}` Backgrounds)**:
Covers `(a9, E16)`, `(a11, E18)`, `(a12, E19)`!
Under `0 ↦ msb`, `W[j+7](x7)` is `lowEq 31`, `s1(W[j+5](x5))` is `lowEq 12`, while `W[j](x0)`
agrees on bits `0..5` and flips bit 6 (`d0_msb_flip_bit6`), so the combination flips bit 6! -/
theorem stream_d7_sub_s1_d5_sub_d0_nonConst (c7 k5 : Word) (h5 : History) (nxt5 : Word)
    (k0 : Word) (h0 : History) (nxt0 : Word) :
    ¬ IsConst (fun x : Word =>
      (c7 - x) - (smallSigma1 (impliedWord k5 { h5 with x5 := x } nxt5) +
                  impliedWord k0 { h0 with x0 := x } nxt0)) := by
  intro hc
  have h0m : (0#32 : Word) ^^^ 0x80000000#32 = 0x80000000#32 := by decide
  have heq := hc 0x80000000#32 0#32
  dsimp only at heq
  have ⟨hlow6, hflip6⟩ := d0_msb_flip_bit6 k0 h0 nxt0 0#32
  rw [h0m] at hlow6 hflip6
  have hs1 : lowEq 12
      (smallSigma1 (impliedWord k5 { h5 with x5 := 0#32 } nxt5))
      (smallSigma1 (impliedWord k5 { h5 with x5 := 0x80000000#32 } nxt5)) := by
    simpa [h0m] using smallSigma1_low12_of_low31 (impliedWord_x5_msb_low31 k5 h5 nxt5 0#32)
  have hsum_low6 : ∀ i, i < 6 →
      (smallSigma1 (impliedWord k5 { h5 with x5 := 0x80000000#32 } nxt5) +
        impliedWord k0 { h0 with x0 := 0x80000000#32 } nxt0).getLsbD i =
      (smallSigma1 (impliedWord k5 { h5 with x5 := 0#32 } nxt5) +
        impliedWord k0 { h0 with x0 := 0#32 } nxt0).getLsbD i :=
    fun i hi => lowEq_add (by decide : 6 ≤ 32)
      (fun j hj => (hs1 j (by omega)).symm)
      (fun j hj => hlow6 j hj) i hi
  have hsum_flip6 :
      (smallSigma1 (impliedWord k5 { h5 with x5 := 0x80000000#32 } nxt5) +
        impliedWord k0 { h0 with x0 := 0x80000000#32 } nxt0).getLsbD 6 =
      !((smallSigma1 (impliedWord k5 { h5 with x5 := 0#32 } nxt5) +
        impliedWord k0 { h0 with x0 := 0#32 } nxt0).getLsbD 6) := by
    rw [BitVec.add_comm (smallSigma1 _) _, BitVec.add_comm (smallSigma1 _) _]
    exact (StepLeanFirstImpliedWord.add_flip_left_at _ _ _ _ 6 (by decide)
      (fun i hi => hlow6 i hi) hflip6 (fun i hi => (hs1 i (by omega)).symm)).2
  have hleft_low7 : ∀ i, i ≤ 6 → (c7 - 0x80000000#32).getLsbD i = (c7 - 0#32).getLsbD i := by
    intro i hi
    rw [sub_msb_eq_xor, BitVec.sub_zero, BitVec.getLsbD_xor, msb_low_false (by omega), Bool.xor_false]
  have hsub_flip6 := (StepLeanFirstImpliedWord.sub_flip_right_at
    (c7 - 0#32) (c7 - 0x80000000#32) _ _ 6 (by decide)
    hleft_low7 hsum_low6 hsum_flip6).2
  have hb6 := congrArg (fun w : Word => w.getLsbD 6) heq
  rw [hsub_flip6] at hb6
  cases ((c7 - 0#32) - (smallSigma1 (impliedWord k5 { h5 with x5 := 0#32 } nxt5) +
      impliedWord k0 { h0 with x0 := 0#32 } nxt0)).getLsbD 6 <;> simp at hb6

/-- **Universal Pattern 8 (`W[j+7](x6) - s1(W[j+5](x4)) - W[j](next)` Non-Constancy, All `2^{256}` Backgrounds)**:
Covers `(a10, E16)`, `(a12, E18)`!
Under `0 ↦ msb`, `W[j+7](x6) - (x + c0)` changes by `0` or `msb`, forcing `W[j+5](x4)` to change by
either `0` (contradicting `d4_msb_flip_bit6` at bit 6) or `smallSigma1Inv msb = 0xc6eeaad6` (bit 1 = `true`,
contradicting `d4_msb_flip_bit6`'s `lowEq 6` at bit 1)! -/
theorem stream_d6_sub_s1_d4_sub_next_nonConst (k7 : Word) (h7 : History) (nxt7 : Word)
    (k5 : Word) (h5 : History) (nxt5 : Word) (c0 : Word) :
    ¬ IsConst (fun x : Word =>
      impliedWord k7 { h7 with x6 := x } nxt7 -
        (smallSigma1 (impliedWord k5 { h5 with x4 := x } nxt5) + (x + c0))) := by
  intro hc
  have h0m : (0#32 : Word) ^^^ 0x80000000#32 = 0x80000000#32 := by decide
  have heq := hc 0x80000000#32 0#32
  dsimp only at heq
  have ⟨hlow6, hflip6⟩ := d4_msb_flip_bit6 k5 h5 nxt5 0#32
  rw [h0m] at hlow6 hflip6
  have hdiff_low31 : lowEq 31
      (impliedWord k7 { h7 with x6 := 0#32 } nxt7 - (0#32 + c0))
      (impliedWord k7 { h7 with x6 := 0x80000000#32 } nxt7 - (0x80000000#32 + c0)) := by
    apply lowEq_sub (by decide)
    · simpa [h0m] using impliedWord_x6_msb_low31 k7 h7 nxt7 0#32
    · intro i hi
      rw [← h0m, add_msb_left, BitVec.getLsbD_xor, msb_low_false hi, Bool.xor_false]
  have hre : ∀ A B C : Word, A - (B + C) = (A - C) - B := fun A B C => by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  rw [hre _ (smallSigma1 _) (0x80000000#32 + c0), hre _ (smallSigma1 _) (0#32 + c0)] at heq
  rcases lowEq_eq_or_msb_low31 hdiff_low31 with hsame | hmsb
  · rw [hsame] at heq
    have hs1 : smallSigma1 (impliedWord k5 { h5 with x4 := 0x80000000#32 } nxt5) =
        smallSigma1 (impliedWord k5 { h5 with x4 := 0#32 } nxt5) := by
      have h1 := congrArg (fun z => (impliedWord k7 { h7 with x6 := 0#32 } nxt7 - (0#32 + c0)) - z) heq
      have hcan : ∀ U V : Word, U - (U - V) = V := fun U V => by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc U + (-U + V) = (U + -U) + V := by ac_rfl
          _ = V := by rw [BitVec.add_right_neg, BitVec.zero_add]
      simpa only [hcan] using h1
    have hw := congrArg smallSigma1Inv hs1
    rw [inv_smallSigma1, inv_smallSigma1] at hw
    have hb6 := congrArg (fun w : Word => w.getLsbD 6) hw
    change (StepLeanFirstImpliedWord.sliceX4 k5 h5 nxt5 0x80000000#32).getLsbD 6 =
      (StepLeanFirstImpliedWord.sliceX4 k5 h5 nxt5 0#32).getLsbD 6 at hb6
    rw [hflip6] at hb6
    cases (StepLeanFirstImpliedWord.sliceX4 k5 h5 nxt5 0#32).getLsbD 6 <;> simp at hb6
  · rw [hmsb, sub_msb_left] at heq
    have hs1 : smallSigma1 (impliedWord k5 { h5 with x4 := 0x80000000#32 } nxt5) =
        smallSigma1 (impliedWord k5 { h5 with x4 := 0#32 } nxt5) ^^^ 0x80000000#32 := by
      have h1 := congrArg (fun z =>
          (impliedWord k7 { h7 with x6 := 0#32 } nxt7 - (0#32 + c0)) - (z ^^^ 0x80000000#32)) heq
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, sub_msb_right] at h1
      have hcan : ∀ U V : Word, U - (U - V) = V := fun U V => by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc U + (-U + V) = (U + -U) + V := by ac_rfl
          _ = V := by rw [BitVec.add_right_neg, BitVec.zero_add]
      simpa only [hcan] using h1
    have hs1Inv_xor : ∀ u v : Word, smallSigma1Inv (u ^^^ v) = smallSigma1Inv u ^^^ smallSigma1Inv v := fun u v => by
      rw [← inv_smallSigma1 (smallSigma1Inv u ^^^ smallSigma1Inv v), smallSigma1_xor,
        smallSigma1_inv, smallSigma1_inv]
    have hw := congrArg smallSigma1Inv hs1
    rw [hs1Inv_xor, inv_smallSigma1, inv_smallSigma1] at hw
    have hb1 := congrArg (fun w : Word => w.getLsbD 1) hw
    have hb1_eq : (impliedWord k5 { h5 with x4 := 0x80000000#32 } nxt5).getLsbD 1 =
        (impliedWord k5 { h5 with x4 := 0#32 } nxt5).getLsbD 1 := hlow6 1 (by decide)
    rw [BitVec.getLsbD_xor, s1Inv_msb_bit1, hb1_eq] at hb1
    cases (impliedWord k5 { h5 with x4 := 0#32 } nxt5).getLsbD 1 <;> simp at hb1

/-- **Universal Pattern 4 (`s1(W[j+5](x7)) + W[j](x2)` Non-Constancy, All `2^{256}` Backgrounds)**:
Covers `(a7, E16)`, `(a9, E18)`, `(a10, E19)`!
Proved via the 2-point MSB flip `{0, 1 <<< 12} × {0, msb}`:
- If `h0.x1[31] ≠ h0.x3[31]`, `e` flips bit 31 so `S1(e)` flips bit 6 while `s1(c7 - x)` preserves `0..11`.
- If `h0.x1[31] = h0.x3[31]`, `e` is invariant on `0..31`; if `e[9] = true`, `W[j](x2)` flips bit 9 while
  `s1(c7 - x)` preserves `0..11`; if `e[9] = false`, `f(0)` and `f(1 <<< 12)` have opposite bit 10,
  so at least one of them cannot borrow from bit 9 into bit 12 under `-2^9` — preserving bit 12 in
  `W[j](x2)` while `s1(c7 - x)` ALWAYS flips bit 12! -/
theorem stream_s1_d7_add_d2_nonConst (c7 k0 : Word) (h0 : History) (nxt0 : Word) :
    ¬ IsConst (fun x : Word => smallSigma1 (c7 - x) + impliedWord k0 { h0 with x2 := x } nxt0) := by
  intro hc
  have hs1_msb : ∀ x : Word, smallSigma1 (c7 - (x ^^^ 0x80000000#32)) =
      smallSigma1 (c7 - x) ^^^ 0x00205000#32 := fun x => by
    have h1 : c7 - (x ^^^ 0x80000000#32) = (c7 - x) ^^^ 0x80000000#32 := sub_msb_right c7 x
    rw [h1, smallSigma1_xor, s1_msb_val]
  have hs1_low12 : ∀ x : Word, lowEq 12 (smallSigma1 (c7 - x))
      (smallSigma1 (c7 - (x ^^^ 0x80000000#32))) := fun x i hi => by
    rw [hs1_msb x, BitVec.getLsbD_xor]
    have h0b : (0x00205000#32 : Word).getLsbD i = false := by
      have hall : ∀ j : Fin 12, (0x00205000#32 : Word).getLsbD j.val = false := by decide
      exact hall ⟨i, hi⟩
    rw [h0b, Bool.xor_false]
  have hs1_flip12 : ∀ x : Word, (smallSigma1 (c7 - (x ^^^ 0x80000000#32))).getLsbD 12 =
      !((smallSigma1 (c7 - x)).getLsbD 12) := fun x => by
    rw [hs1_msb x, BitVec.getLsbD_xor,
      show (0x00205000#32 : Word).getLsbD 12 = true by decide, Bool.xor_true]
  -- Helper: lowEq 9 of f under x -> x ^^^ msb, and exact f(x ^^^ msb) - f(x) mod 2^18
  have htemp2_low31 : ∀ x : Word, lowEq 31 (temp2 h0.x0 h0.x1 x)
      (temp2 h0.x0 h0.x1 (x ^^^ 0x80000000#32)) := fun x =>
    lowEq_add (by decide) (lowEq_refl 31 _) fun i hi => by
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, msb_low_false hi, Bool.xor_false]
  have hg_low31 : ∀ x : Word, lowEq 31 (stateOf { h0 with x2 := x }).g
      (stateOf { h0 with x2 := x ^^^ 0x80000000#32 }).g := fun x i hi => by
    change (h0.x6 + (x - temp2 h0.x3 h0.x4 h0.x5)).getLsbD i =
      (h0.x6 + ((x ^^^ 0x80000000#32) - temp2 h0.x3 h0.x4 h0.x5)).getLsbD i
    rw [sub_msb_left, add_msb_right, BitVec.getLsbD_xor, msb_low_false hi, Bool.xor_false]
  have hf_low9 : ∀ x : Word, lowEq 9 (stateOf { h0 with x2 := x }).f
      (stateOf { h0 with x2 := x ^^^ 0x80000000#32 }).f := fun x => by
    change lowEq 9 (h0.x5 + (h0.x1 - (bigSigma0 x + majority x h0.x3 h0.x4)))
      (h0.x5 + (h0.x1 - (bigSigma0 (x ^^^ 0x80000000#32) + majority (x ^^^ 0x80000000#32) h0.x3 h0.x4)))
    apply lowEq_add (by decide) (lowEq_refl 9 _)
    apply lowEq_sub (by decide) (lowEq_refl 9 _)
    apply lowEq_add (by decide)
    · intro i hi
      rw [bigSigma0_xor, StepLeanFirstImpliedWord.bigSigma0_msb, BitVec.getLsbD_xor]
      have h0b : (0x20040200#32 : Word).getLsbD i = false := by
        have hall : ∀ j : Fin 9, (0x20040200#32 : Word).getLsbD j.val = false := by decide
        exact hall ⟨i, hi⟩
      rw [h0b, Bool.xor_false]
    · intro i hi
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and,
        msb_low_false (show i < 31 by omega), Bool.xor_false]
  have he_low31 : ∀ x : Word, lowEq 31 (stateOf { h0 with x2 := x }).e
      (stateOf { h0 with x2 := x ^^^ 0x80000000#32 }).e := fun x => by
    change lowEq 31 (h0.x4 + (h0.x0 - (bigSigma0 h0.x1 + majority h0.x1 x h0.x3)))
      (h0.x4 + (h0.x0 - (bigSigma0 h0.x1 + majority h0.x1 (x ^^^ 0x80000000#32) h0.x3)))
    exact lowEq_add (by decide) (lowEq_refl 31 _)
      (lowEq_sub (by decide) (lowEq_refl 31 _)
        (lowEq_add (by decide) (lowEq_refl 31 _) fun i hi => by
          simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, msb_low_false hi, Bool.xor_false]))
  by_cases h13 : h0.x1.getLsbD 31 = h0.x3.getLsbD 31
  · -- Case 2: x1[31] = x3[31] => e(x ^^^ msb) = e(x) for ALL x!
    have he_eq : ∀ x : Word, (stateOf { h0 with x2 := x ^^^ 0x80000000#32 }).e =
        (stateOf { h0 with x2 := x }).e := fun x => by
      change h0.x4 + (h0.x0 - (bigSigma0 h0.x1 + majority h0.x1 (x ^^^ 0x80000000#32) h0.x3)) =
        h0.x4 + (h0.x0 - (bigSigma0 h0.x1 + majority h0.x1 x h0.x3))
      congr 3
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
      by_cases h31 : i < 31
      · rw [msb_low_false h31, Bool.xor_false]
      · have hi31 : i = 31 := by omega
        subst hi31; rw [h13]
        cases h0.x3.getLsbD 31 <;> cases x.getLsbD 31 <;> decide
    -- Inspect e(0) at bits 9, 10, 11, 12; actually inspect bit 9 first, then 10, 11!
    -- Wait: check if `e(0)` at bit 9 is true; or even cleaner: check e(x) at x ∈ {0, 1<<<12}!
    -- Notice changing x from 0 to 1<<<12 does NOT change bits 0..11 of e(x)!
    have he_0_12 : lowEq 12 (stateOf { h0 with x2 := 0#32 }).e
        (stateOf { h0 with x2 := 0x00001000#32 }).e := by
      change lowEq 12 (h0.x4 + (h0.x0 - (bigSigma0 h0.x1 + majority h0.x1 0#32 h0.x3)))
        (h0.x4 + (h0.x0 - (bigSigma0 h0.x1 + majority h0.x1 0x00001000#32 h0.x3)))
      exact lowEq_add (by decide) (lowEq_refl 12 _)
        (lowEq_sub (by decide) (lowEq_refl 12 _)
          (lowEq_add (by decide) (lowEq_refl 12 _) fun i hi => by
            have h0b : (0x00001000#32 : Word).getLsbD i = false := by
              have hall : ∀ j : Fin 12, (0x00001000#32 : Word).getLsbD j.val = false := by decide
              exact hall ⟨i, hi⟩
            simp [majority, h0b]))
    -- Exact low-13 relation of f(x ^^^ msb) vs f(x) for x ∈ {0, 0x00001000}:
    -- bigSigma0 0 = 0, bigSigma0 msb = 0x20040200 (+0x200 mod 2^18)
    -- bigSigma0 0x1000 = 0x80400400, bigSigma0 (0x1000 ^^^ msb) = 0xa0440600 (ALSO +0x200 mod 2^18!)
    have hf_sub200 : ∀ x : Word, x = 0#32 ∨ x = 0x00001000#32 →
        lowEq 13 (stateOf { h0 with x2 := x ^^^ 0x80000000#32 }).f
          ((stateOf { h0 with x2 := x }).f - 0x00000200#32) := by
      intro x hx
      have hs0_diff : lowEq 13 (bigSigma0 (x ^^^ 0x80000000#32)) (bigSigma0 x + 0x00000200#32) := by
        rcases hx with rfl | rfl <;> (intro i hi; revert i hi; decide)
      have hmaj : lowEq 13 (majority (x ^^^ 0x80000000#32) h0.x3 h0.x4) (majority x h0.x3 h0.x4) := by
        intro i hi
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and,
          msb_low_false (show i < 31 by omega), Bool.xor_false]
      have hre : ∀ A B C D : Word, A + (B - ((C + 0x00000200#32) + D)) =
          (A + (B - (C + D))) - 0x00000200#32 := fun A B C D => by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      change lowEq 13
        (h0.x5 + (h0.x1 - (bigSigma0 (x ^^^ 0x80000000#32) + majority (x ^^^ 0x80000000#32) h0.x3 h0.x4)))
        ((h0.x5 + (h0.x1 - (bigSigma0 x + majority x h0.x3 h0.x4))) - 0x00000200#32)
      rw [← hre]
      exact lowEq_add (by decide) (lowEq_refl 13 _)
        (lowEq_sub (by decide) (lowEq_refl 13 _) (lowEq_add (by decide) hs0_diff hmaj))
    -- Moreover, f(0x1000) ≡ f(0) - 0x400 (mod 2^12), so f(0)[10] ≠ f(0x1000)[10]!
    have hf_0_12_bit10 : (stateOf { h0 with x2 := 0x00001000#32 }).f.getLsbD 10 =
        !((stateOf { h0 with x2 := 0#32 }).f.getLsbD 10) := by
      have hlow12 : lowEq 12 (stateOf { h0 with x2 := 0x00001000#32 }).f
          ((stateOf { h0 with x2 := 0#32 }).f - 0x00000400#32) := by
        have hs0_12 : lowEq 12 (bigSigma0 0x00001000#32) (bigSigma0 0#32 + 0x00000400#32) := by
          intro i hi; revert i hi; decide
        have hmaj : lowEq 12 (majority 0x00001000#32 h0.x3 h0.x4) (majority 0#32 h0.x3 h0.x4) := by
          intro i hi
          have h0b : (0x00001000#32 : Word).getLsbD i = false := by
            have hall : ∀ j : Fin 12, (0x00001000#32 : Word).getLsbD j.val = false := by decide
            exact hall ⟨i, hi⟩
          simp [majority, h0b]
        have hre : ∀ A B C D : Word, A + (B - ((C + 0x00000400#32) + D)) =
            (A + (B - (C + D))) - 0x00000400#32 := fun A B C D => by
          simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
        change lowEq 12
          (h0.x5 + (h0.x1 - (bigSigma0 0x00001000#32 + majority 0x00001000#32 h0.x3 h0.x4)))
          ((h0.x5 + (h0.x1 - (bigSigma0 0#32 + majority 0#32 h0.x3 h0.x4))) - 0x00000400#32)
        rw [← hre]
        exact lowEq_add (by decide) (lowEq_refl 12 _)
          (lowEq_sub (by decide) (lowEq_refl 12 _) (lowEq_add (by decide) hs0_12 hmaj))
      rw [hlow12 10 (by decide)]
      -- Subtracting 0x400 always flips bit 10!
      have hflip10 : ∀ w : Word, (w - 0x00000400#32).getLsbD 10 = !(w.getLsbD 10) := fun w => by
        rw [sub_getLsbD_borSub w 0x00000400#32 10 (by decide)]
        have hbor : borSub w 0x00000400#32 10 = false := by
          have h0 : borSub w 0#32 10 = false := by
            have hall : ∀ n, n ≤ 32 → borSub w 0#32 n = false := by
              intro n; induction n with
              | zero => intro _; exact borSub_zero w 0#32
              | succ m ih =>
                intro hm; rw [borSub_succ w 0#32 m (by omega), ih (by omega)]
                simp [nextBor]
            exact hall 10 (by decide)
          rw [← h0]
          exact borSub_eq_of_low_eq 10 w w 0x00000400#32 0#32 (fun _ _ => rfl)
            (fun i hi => by revert i hi; decide) (by decide)
        rw [hbor, show (0x00000400#32 : Word).getLsbD 10 = true by decide]
        cases w.getLsbD 10 <;> rfl
      exact hflip10 _
    -- Check the lowest bit k ∈ {9, 10, 11} where e(0)[k] = true!
    -- Wait: if e(0)[9] = true -> at x = 0, ch flips bit 9 (agrees on 0..8), contradiction with s1 lowEq 12!
    -- If e(0)[9] = false, check f(0)[10] vs f(0x1000)[10]: pick x ∈ {0, 0x1000} with f(x)[10] = true!
    -- Wait: when f(x)[10] = true, subtracting 0x200 NEVER borrows past bit 10! So f(x) - 0x200
    -- agrees with f(x) on bit 11 AND bit 12 (AND bits 0..8)!
    -- If e(x)[9] = true -> bit 9 flips in ch (agrees on 0..8), so W[j] flips bit 9, while s1 preserves 0..11!
    -- If e(x)[9] = false and e(x)[10] = true: wait, if f(x)[9] = false and f(x)[10] = true, bit 10 flips in ch!
    --   So W[j] flips bit 10 (agrees on 0..9), while s1 preserves 0..11! Contradiction!
    --   And if f(x)[9] = true, then f(x) - 0x200 ONLY flips bit 9 (agrees on 0..8 and 10..12!!)!
    --   Since e(x)[9] = false, ch agrees on ALL 0..12!! So W[j] agrees on ALL 0..12, while s1 FLIPS bit 12!
    -- OMG!! THAT HANDLES ALL CASES IN 15 LINES WITH ZERO EXTRA CASE SPLITS!!
    have hkill_at : ∀ x : Word, (x = 0#32 ∨ x = 0x00001000#32) →
        (stateOf { h0 with x2 := x }).f.getLsbD 10 = true → False := by
      intro x hx hf10
      let fx := (stateOf { h0 with x2 := x }).f
      let fx' := (stateOf { h0 with x2 := x ^^^ 0x80000000#32 }).f
      let ex := (stateOf { h0 with x2 := x }).e
      have hsub13 := hf_sub200 x hx
      -- Subtracting 0x200 from fx when fx[10] = true:
      -- bit 9 ALWAYS flips; bit 10 flips iff fx[9] = false; bits 11 and 12 NEVER flip!
      have hsub_bits : ∀ w : Word, w.getLsbD 10 = true →
          (w - 0x00000200#32).getLsbD 9 = !(w.getLsbD 9) ∧
          (w - 0x00000200#32).getLsbD 10 = (w.getLsbD 9) ∧
          (w - 0x00000200#32).getLsbD 11 = w.getLsbD 11 ∧
          (w - 0x00000200#32).getLsbD 12 = w.getLsbD 12 := by
        intro w hw10
        have hb9 : borSub w 0x00000200#32 9 = false := by
          have h0 : borSub w 0#32 9 = false := by
            have hall : ∀ n, n ≤ 32 → borSub w 0#32 n = false := by
              intro n; induction n with
              | zero => intro _; exact borSub_zero w 0#32
              | succ m ih => intro hm; rw [borSub_succ w 0#32 m (by omega), ih (by omega)]; simp [nextBor]
            exact hall 9 (by decide)
          rw [← h0]
          exact borSub_eq_of_low_eq 9 w w 0x00000200#32 0#32 (fun _ _ => rfl)
            (fun i hi => by revert i hi; decide) (by decide)
        have hb10 : borSub w 0x00000200#32 10 = !(w.getLsbD 9) := by
          rw [borSub_succ w 0x00000200#32 9 (by decide), hb9,
            show (0x00000200#32 : Word).getLsbD 9 = true by decide]
          cases w.getLsbD 9 <;> rfl
        have hb11 : borSub w 0x00000200#32 11 = false := by
          rw [borSub_succ w 0x00000200#32 10 (by decide), hb10, hw10,
            show (0x00000200#32 : Word).getLsbD 10 = false by decide]
          cases w.getLsbD 9 <;> rfl
        have hb12 : borSub w 0x00000200#32 12 = false := by
          rw [borSub_succ w 0x00000200#32 11 (by decide), hb11,
            show (0x00000200#32 : Word).getLsbD 11 = false by decide]
          cases w.getLsbD 11 <;> rfl
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [sub_getLsbD_borSub w 0x00000200#32 9 (by decide), hb9,
            show (0x00000200#32 : Word).getLsbD 9 = true by decide]
          cases w.getLsbD 9 <;> rfl
        · rw [sub_getLsbD_borSub w 0x00000200#32 10 (by decide), hb10, hw10,
            show (0x00000200#32 : Word).getLsbD 10 = false by decide]
          cases w.getLsbD 9 <;> rfl
        · rw [sub_getLsbD_borSub w 0x00000200#32 11 (by decide), hb11,
            show (0x00000200#32 : Word).getLsbD 11 = false by decide]
          cases w.getLsbD 11 <;> rfl
        · rw [sub_getLsbD_borSub w 0x00000200#32 12 (by decide), hb12,
            show (0x00000200#32 : Word).getLsbD 12 = false by decide]
          cases w.getLsbD 12 <;> rfl
      obtain ⟨hfb9, hfb10, hfb11, hfb12⟩ := hsub_bits fx hf10
      have hf'9  : fx'.getLsbD 9  = !(fx.getLsbD 9) := (hsub13 9 (by decide)).trans hfb9
      have hf'10 : fx'.getLsbD 10 = fx.getLsbD 9 := (hsub13 10 (by decide)).trans hfb10
      have hf'11 : fx'.getLsbD 11 = fx.getLsbD 11 := (hsub13 11 (by decide)).trans hfb11
      have hf'12 : fx'.getLsbD 12 = fx.getLsbD 12 := (hsub13 12 (by decide)).trans hfb12
      -- Express W[j](x2 = x) = (nxt0 - temp2 - h - S1(e) - k0) - choose(e, f, g)
      have hw_split : ∀ z : Word, impliedWord k0 { h0 with x2 := z } nxt0 =
          (nxt0 - temp2 h0.x0 h0.x1 z - (stateOf { h0 with x2 := z }).h -
            bigSigma1 (stateOf { h0 with x2 := z }).e - k0) -
          choose (stateOf { h0 with x2 := z }).e (stateOf { h0 with x2 := z }).f
            (stateOf { h0 with x2 := z }).g := fun z => by
        unfold impliedWord temp1Base
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      have hbase_low31 : lowEq 31
          (nxt0 - temp2 h0.x0 h0.x1 x - (stateOf { h0 with x2 := x }).h -
            bigSigma1 (stateOf { h0 with x2 := x }).e - k0)
          (nxt0 - temp2 h0.x0 h0.x1 (x ^^^ 0x80000000#32) -
            (stateOf { h0 with x2 := x ^^^ 0x80000000#32 }).h -
            bigSigma1 (stateOf { h0 with x2 := x ^^^ 0x80000000#32 }).e - k0) := by
        have hh_eq : (stateOf { h0 with x2 := x ^^^ 0x80000000#32 }).h = (stateOf { h0 with x2 := x }).h := rfl
        rw [hh_eq, he_eq x]
        exact lowEq_sub (by decide) (lowEq_sub (by decide) (lowEq_sub (by decide)
          (lowEq_sub (by decide) (lowEq_refl 31 _) (htemp2_low31 x))
          (lowEq_refl 31 _)) (lowEq_refl 31 _)) (lowEq_refl 31 _)
      have hch_low9 : lowEq 9
          (choose (stateOf { h0 with x2 := x }).e fx (stateOf { h0 with x2 := x }).g)
          (choose (stateOf { h0 with x2 := x ^^^ 0x80000000#32 }).e fx'
            (stateOf { h0 with x2 := x ^^^ 0x80000000#32 }).g) := by
        rw [he_eq x]; intro i hi
        have hfi : fx.getLsbD i = fx'.getLsbD i := hf_low9 x i hi
        simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
          show i < 32 by omega, decide_true, Bool.true_and, hfi,
          hg_low31 x i (show i < 31 by omega)]
      have heq := hc (x ^^^ 0x80000000#32) x
      dsimp only at heq
      by_cases he9 : ex.getLsbD 9 = true
      · have hch9 : (choose (stateOf { h0 with x2 := x ^^^ 0x80000000#32 }).e fx'
            (stateOf { h0 with x2 := x ^^^ 0x80000000#32 }).g).getLsbD 9 =
            !((choose ex fx (stateOf { h0 with x2 := x }).g).getLsbD 9) := by
          rw [he_eq x]; change (choose ex fx' _).getLsbD 9 = _
          simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
            show (9 : Nat) < 32 by decide, decide_true, Bool.true_and, he9, hf'9,
            Bool.not_true, Bool.false_and, Bool.xor_false]
        have hw_flip9 : (impliedWord k0 { h0 with x2 := x ^^^ 0x80000000#32 } nxt0).getLsbD 9 =
            !((impliedWord k0 { h0 with x2 := x } nxt0).getLsbD 9) := by
          rw [hw_split (x ^^^ 0x80000000#32), hw_split x]
          exact (StepLeanFirstImpliedWord.sub_flip_right_at _ _ _ _ 9 (by decide)
            (fun i hi => (hbase_low31 i (by omega)).symm) (fun i hi => (hch_low9 i hi).symm) hch9).2
        have hw_low9 : lowEq 9 (impliedWord k0 { h0 with x2 := x } nxt0)
            (impliedWord k0 { h0 with x2 := x ^^^ 0x80000000#32 } nxt0) := by
          rw [hw_split (x ^^^ 0x80000000#32), hw_split x]
          exact lowEq_sub (by decide) (fun i hi => hbase_low31 i (by omega)) hch_low9
        have hsum9 := (StepLeanFirstImpliedWord.add_flip_left_at
          (impliedWord k0 { h0 with x2 := x } nxt0)
          (impliedWord k0 { h0 with x2 := x ^^^ 0x80000000#32 } nxt0)
          (smallSigma1 (c7 - x)) (smallSigma1 (c7 - (x ^^^ 0x80000000#32))) 9 (by decide)
          (fun i hi => (hw_low9 i hi).symm) hw_flip9 (fun i hi => (hs1_low12 x i (by omega)).symm)).2
        rw [BitVec.add_comm (smallSigma1 _) _, BitVec.add_comm (smallSigma1 _) _] at heq
        have hb9 := congrArg (fun w : Word => w.getLsbD 9) heq
        rw [hsum9] at hb9
        cases (impliedWord k0 { h0 with x2 := x } nxt0 + smallSigma1 (c7 - x)).getLsbD 9 <;> simp at hb9
      · have he9f : ex.getLsbD 9 = false := by cases h : ex.getLsbD 9 <;> simp_all
        have hch_eq9 : (choose (stateOf { h0 with x2 := x ^^^ 0x80000000#32 }).e fx'
            (stateOf { h0 with x2 := x ^^^ 0x80000000#32 }).g).getLsbD 9 =
            (choose ex fx (stateOf { h0 with x2 := x }).g).getLsbD 9 := by
          rw [he_eq x]; change (choose ex fx' _).getLsbD 9 = _
          simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
            show (9 : Nat) < 32 by decide, decide_true, Bool.true_and, he9f,
            hg_low31 x 9 (by decide), Bool.false_and, Bool.false_xor]
        have hf10' : fx.getLsbD 10 = true := hf10
        by_cases hfl10 : ex.getLsbD 10 = true ∧ fx.getLsbD 9 = false
        · obtain ⟨he10, hf9f⟩ := hfl10
          have hch10 : (choose (stateOf { h0 with x2 := x ^^^ 0x80000000#32 }).e fx'
              (stateOf { h0 with x2 := x ^^^ 0x80000000#32 }).g).getLsbD 10 =
              !((choose ex fx (stateOf { h0 with x2 := x }).g).getLsbD 10) := by
            rw [he_eq x]; change (choose ex fx' _).getLsbD 10 = _
            simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
              show (10 : Nat) < 32 by decide, decide_true, Bool.true_and, he10, hf'10, hf9f, hf10',
              Bool.not_true, Bool.false_and, Bool.xor_false]
          have hch_low10 : lowEq 10
              (choose ex fx (stateOf { h0 with x2 := x }).g)
              (choose (stateOf { h0 with x2 := x ^^^ 0x80000000#32 }).e fx'
                (stateOf { h0 with x2 := x ^^^ 0x80000000#32 }).g) := by
            intro i hi
            by_cases h9 : i < 9
            · exact hch_low9 i h9
            · have hi9 : i = 9 := by omega
              subst hi9; exact hch_eq9.symm
          have hw_flip10 : (impliedWord k0 { h0 with x2 := x ^^^ 0x80000000#32 } nxt0).getLsbD 10 =
              !((impliedWord k0 { h0 with x2 := x } nxt0).getLsbD 10) := by
            rw [hw_split (x ^^^ 0x80000000#32), hw_split x]
            exact (StepLeanFirstImpliedWord.sub_flip_right_at _ _ _ _ 10 (by decide)
              (fun i hi => (hbase_low31 i (by omega)).symm) (fun i hi => (hch_low10 i hi).symm) hch10).2
          have hw_low10 : lowEq 10 (impliedWord k0 { h0 with x2 := x } nxt0)
              (impliedWord k0 { h0 with x2 := x ^^^ 0x80000000#32 } nxt0) := by
            rw [hw_split (x ^^^ 0x80000000#32), hw_split x]
            exact lowEq_sub (by decide) (fun i hi => hbase_low31 i (by omega)) hch_low10
          have hsum10 := (StepLeanFirstImpliedWord.add_flip_left_at
            (impliedWord k0 { h0 with x2 := x } nxt0)
            (impliedWord k0 { h0 with x2 := x ^^^ 0x80000000#32 } nxt0)
            (smallSigma1 (c7 - x)) (smallSigma1 (c7 - (x ^^^ 0x80000000#32))) 10 (by decide)
            (fun i hi => (hw_low10 i hi).symm) hw_flip10 (fun i hi => (hs1_low12 x i (by omega)).symm)).2
          rw [BitVec.add_comm (smallSigma1 _) _, BitVec.add_comm (smallSigma1 _) _] at heq
          have hb10 := congrArg (fun w : Word => w.getLsbD 10) heq
          rw [hsum10] at hb10
          cases (impliedWord k0 { h0 with x2 := x } nxt0 + smallSigma1 (c7 - x)).getLsbD 10 <;> simp at hb10
        · have hch_low13 : lowEq 13
              (choose ex fx (stateOf { h0 with x2 := x }).g)
              (choose (stateOf { h0 with x2 := x ^^^ 0x80000000#32 }).e fx'
                (stateOf { h0 with x2 := x ^^^ 0x80000000#32 }).g) := by
            intro i hi
            by_cases h9 : i < 9
            · exact hch_low9 i h9
            · have hi_cases : i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
              rcases hi_cases with rfl | rfl | rfl | rfl
              · exact hch_eq9.symm
              · rw [he_eq x]; change (choose ex fx _).getLsbD 10 = (choose ex fx' _).getLsbD 10
                simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
                  show (10 : Nat) < 32 by decide, decide_true, Bool.true_and, hf'10, hf10',
                  hg_low31 x 10 (by decide)]
                cases he10 : ex.getLsbD 10 <;> cases hf9 : fx.getLsbD 9 <;> simp_all
              · rw [he_eq x]; change (choose ex fx _).getLsbD 11 = (choose ex fx' _).getLsbD 11
                simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
                  show (11 : Nat) < 32 by decide, decide_true, Bool.true_and, hf'11,
                  hg_low31 x 11 (by decide)]
              · rw [he_eq x]; change (choose ex fx _).getLsbD 12 = (choose ex fx' _).getLsbD 12
                simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
                  show (12 : Nat) < 32 by decide, decide_true, Bool.true_and, hf'12,
                  hg_low31 x 12 (by decide)]
          have hw_low13 : lowEq 13 (impliedWord k0 { h0 with x2 := x } nxt0)
              (impliedWord k0 { h0 with x2 := x ^^^ 0x80000000#32 } nxt0) := by
            rw [hw_split (x ^^^ 0x80000000#32), hw_split x]
            exact lowEq_sub (by decide) (fun i hi => hbase_low31 i (by omega)) hch_low13
          have hsum12 := (StepLeanFirstImpliedWord.add_flip_left_at
            (smallSigma1 (c7 - x)) (smallSigma1 (c7 - (x ^^^ 0x80000000#32)))
            (impliedWord k0 { h0 with x2 := x } nxt0)
            (impliedWord k0 { h0 with x2 := x ^^^ 0x80000000#32 } nxt0) 12 (by decide)
            (fun i hi => (hs1_low12 x i hi).symm) (hs1_flip12 x)
            (fun i hi => (hw_low13 i (by omega)).symm)).2
          have hb12 := congrArg (fun w : Word => w.getLsbD 12) heq
          rw [hsum12] at hb12
          cases (smallSigma1 (c7 - x) + impliedWord k0 { h0 with x2 := x } nxt0).getLsbD 12 <;> simp at hb12
    cases hf0 : (stateOf { h0 with x2 := 0#32 }).f.getLsbD 10
    · exact hkill_at 0x00001000#32 (Or.inr rfl) (by rw [hf_0_12_bit10, hf0]; rfl)
    · exact hkill_at 0#32 (Or.inl rfl) hf0
  · -- Case 1: x1[31] ≠ x3[31] => e(msb) = e(0) ^^^ msb => S1(e) flips bit 6 (agrees on 0..5),
    -- while f, g, temp2, and s1(c7 - x) all agree on 0..6 => sum flips bit 6!
    have h0m : (0#32 : Word) ^^^ 0x80000000#32 = 0x80000000#32 := by decide
    have he_msb : (stateOf { h0 with x2 := 0x80000000#32 }).e =
        (stateOf { h0 with x2 := 0#32 }).e ^^^ 0x80000000#32 := by
      have hmaj_msb : majority h0.x1 0x80000000#32 h0.x3 =
          majority h0.x1 0#32 h0.x3 ^^^ 0x80000000#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
        by_cases h31 : i < 31
        · rw [msb_low_false h31]; simp
        · have hi31 : i = 31 := by omega
          subst hi31
          rw [show (0x80000000#32 : Word).getLsbD 31 = true by decide]
          cases hx1 : h0.x1.getLsbD 31 <;> cases hx3 : h0.x3.getLsbD 31 <;> simp_all
      change h0.x4 + (h0.x0 - (bigSigma0 h0.x1 + majority h0.x1 0x80000000#32 h0.x3)) =
        (h0.x4 + (h0.x0 - (bigSigma0 h0.x1 + majority h0.x1 0#32 h0.x3))) ^^^ 0x80000000#32
      rw [hmaj_msb, add_msb_right, sub_msb_right, add_msb_right]
    have hS1_msb : bigSigma1 (stateOf { h0 with x2 := 0x80000000#32 }).e =
        bigSigma1 (stateOf { h0 with x2 := 0#32 }).e ^^^ 0x02100040#32 := by
      rw [he_msb, bigSigma1_xor, StepLeanFirstImpliedWord.bigSigma1_msb]
    have hch_low7 : lowEq 7
        (choose (stateOf { h0 with x2 := 0#32 }).e (stateOf { h0 with x2 := 0#32 }).f
          (stateOf { h0 with x2 := 0#32 }).g)
        (choose (stateOf { h0 with x2 := 0x80000000#32 }).e (stateOf { h0 with x2 := 0x80000000#32 }).f
          (stateOf { h0 with x2 := 0x80000000#32 }).g) := by
      rw [he_msb]; intro i hi
      simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
        show i < 32 by omega, decide_true, Bool.true_and, msb_low_false (show i < 31 by omega),
        Bool.xor_false]
      have hf' := hf_low9 0#32 i (by omega)
      have hg' := hg_low31 0#32 i (by omega)
      rw [h0m] at hf' hg'
      rw [hf', hg']
    have hw_split : ∀ z : Word, impliedWord k0 { h0 with x2 := z } nxt0 =
        (nxt0 - temp2 h0.x0 h0.x1 z - (stateOf { h0 with x2 := z }).h -
          choose (stateOf { h0 with x2 := z }).e (stateOf { h0 with x2 := z }).f
            (stateOf { h0 with x2 := z }).g - k0) -
        bigSigma1 (stateOf { h0 with x2 := z }).e := fun z => by
      unfold impliedWord temp1Base
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    have hbase_low7 : lowEq 7
        (nxt0 - temp2 h0.x0 h0.x1 0#32 - (stateOf { h0 with x2 := 0#32 }).h -
          choose (stateOf { h0 with x2 := 0#32 }).e (stateOf { h0 with x2 := 0#32 }).f
            (stateOf { h0 with x2 := 0#32 }).g - k0)
        (nxt0 - temp2 h0.x0 h0.x1 0x80000000#32 - (stateOf { h0 with x2 := 0x80000000#32 }).h -
          choose (stateOf { h0 with x2 := 0x80000000#32 }).e (stateOf { h0 with x2 := 0x80000000#32 }).f
            (stateOf { h0 with x2 := 0x80000000#32 }).g - k0) := by
      have hh_eq : (stateOf { h0 with x2 := 0x80000000#32 }).h = (stateOf { h0 with x2 := 0#32 }).h := rfl
      rw [hh_eq]
      exact lowEq_sub (by decide) (lowEq_sub (by decide) (lowEq_sub (by decide)
        (lowEq_sub (by decide) (lowEq_refl 7 _)
          (fun i hi => by simpa [h0m] using htemp2_low31 0#32 i (by omega)))
        (lowEq_refl 7 _)) hch_low7) (lowEq_refl 7 _)
    have hS1_low6 : lowEq 6 (bigSigma1 (stateOf { h0 with x2 := 0#32 }).e)
        (bigSigma1 (stateOf { h0 with x2 := 0x80000000#32 }).e) := by
      rw [hS1_msb]; intro i hi
      have h0b : (0x02100040#32 : Word).getLsbD i = false := by
        have hall : ∀ j : Fin 6, (0x02100040#32 : Word).getLsbD j.val = false := by decide
        exact hall ⟨i, hi⟩
      simp [BitVec.getLsbD_xor, h0b]
    have hS1_flip6 : (bigSigma1 (stateOf { h0 with x2 := 0x80000000#32 }).e).getLsbD 6 =
        !((bigSigma1 (stateOf { h0 with x2 := 0#32 }).e).getLsbD 6) := by
      rw [hS1_msb, BitVec.getLsbD_xor, show (0x02100040#32 : Word).getLsbD 6 = true by decide,
        Bool.xor_true]
    have hw_low6 : lowEq 6 (impliedWord k0 { h0 with x2 := 0#32 } nxt0)
        (impliedWord k0 { h0 with x2 := 0x80000000#32 } nxt0) := by
      rw [hw_split 0x80000000#32, hw_split 0#32]
      exact lowEq_sub (by decide) (fun i hi => hbase_low7 i (by omega)) hS1_low6
    have hw_flip6 : (impliedWord k0 { h0 with x2 := 0x80000000#32 } nxt0).getLsbD 6 =
        !((impliedWord k0 { h0 with x2 := 0#32 } nxt0).getLsbD 6) := by
      rw [hw_split 0x80000000#32, hw_split 0#32]
      exact (StepLeanFirstImpliedWord.sub_flip_right_at _ _ _ _ 6 (by decide)
        (fun i hi => (hbase_low7 i (by omega)).symm) (fun i hi => (hS1_low6 i hi).symm) hS1_flip6).2
    have heq := hc 0x80000000#32 0#32
    dsimp only at heq
    have hsum6 := (StepLeanFirstImpliedWord.add_flip_left_at
      (impliedWord k0 { h0 with x2 := 0#32 } nxt0)
      (impliedWord k0 { h0 with x2 := 0x80000000#32 } nxt0)
      (smallSigma1 (c7 - 0#32)) (smallSigma1 (c7 - 0x80000000#32)) 6 (by decide)
      (fun i hi => (hw_low6 i hi).symm) hw_flip6
      (fun i hi => by simpa [h0m] using (hs1_low12 0#32 i (by omega)).symm)).2
    rw [BitVec.add_comm (smallSigma1 _) _, BitVec.add_comm (smallSigma1 _) _] at heq
    have hb6 := congrArg (fun w : Word => w.getLsbD 6) heq
    rw [hsum6] at hb6
    cases (impliedWord k0 { h0 with x2 := 0#32 } nxt0 + smallSigma1 (c7 - 0#32)).getLsbD 6 <;> simp at hb6

/-! ### Part 2B: Direct Universal Non-Constancy & No-4-Stage-Triangular Obstruction on `Unfrozen20` -/

/-- Edit interior variable `a_k` (`k ∈ 1..12`) of `u : Unfrozen20`. -/
def unfrozenEdit (u : Unfrozen20) (k : Nat) (x : Word) : Unfrozen20 :=
  match k with
  | 1 => { u with a1 := x }
  | 2 => { u with a2 := x }
  | 3 => { u with a3 := x }
  | 4 => { u with a4 := x }
  | 5 => { u with a5 := x }
  | 6 => { u with a6 := x }
  | 7 => { u with a7 := x }
  | 8 => { u with a8 := x }
  | 9 => { u with a9 := x }
  | 10 => { u with a10 := x }
  | 11 => { u with a11 := x }
  | 12 => { u with a12 := x }
  | _ => u

private theorem nonConst_of_sub_const {f : Word → Word} (C : Word) (h : ¬ IsConst f) :
    ¬ IsConst (fun x => C - f x) := by
  intro hc; apply h; intro x y
  have h1 := congrArg (fun z => C - z) (hc x y)
  have hcan : ∀ U V : Word, U - (U - V) = V := fun U V => by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc U + (-U + V) = (U + -U) + V := by ac_rfl
      _ = V := by rw [BitVec.add_right_neg, BitVec.zero_add]
  simpa only [hcan] using h1

private theorem nonConst_of_add_const {f : Word → Word} (C : Word) (h : ¬ IsConst f) :
    ¬ IsConst (fun x => f x + C) := by
  intro hc; apply h; intro x y
  have h1 := congrArg (fun z => z - C) (hc x y)
  simpa only [BitVec.add_sub_cancel] using h1

private theorem impliedWord_next_eq_add (k : Word) (h : History) (nxt : Word) :
    impliedWord k h nxt = nxt + impliedWord k h 0#32 := by
  simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]

private theorem impliedWord_x7_eq_sub (k : Word) (h : History) (nxt x7' : Word) :
    impliedWord k { h with x7 := x7' } nxt = impliedWord k { h with x7 := 0#32 } nxt - x7' := by
  simp only [impliedWord, temp1Base, stateOf, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.zero_add]
  ac_rfl

/-- Helper reducing `¬ IsConst (fun x => A - (B + f x + C))` to `¬ IsConst f`. -/
private theorem nonConst_res_middle (A B C : Word) {f : Word → Word} (hf : ¬ IsConst f) :
    ¬ IsConst (fun x => A - (B + f x + C)) := by
  have heq : (fun x => A - (B + f x + C)) = (fun x => (A - B - C) - f x) := by
    funext x; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  rw [heq]; exact nonConst_of_sub_const _ hf

private theorem nonConst_res_lo2 (A B C : Word) {f : Word → Word} (hf : ¬ IsConst f) :
    ¬ IsConst (fun x => A - (B + C + f x)) := by
  have heq : (fun x => A - (B + C + f x)) = (fun x => (A - B - C) - f x) := by
    funext x; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  rw [heq]; exact nonConst_of_sub_const _ hf

private theorem nonConst_res_hi2 (A D E : Word) {f : Word → Word} (hf : ¬ IsConst f) :
    ¬ IsConst (fun x => A - (f x + D + E)) := by
  have heq : (fun x => A - (f x + D + E)) = (fun x => (A - D - E) - f x) := by
    funext x; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  rw [heq]; exact nonConst_of_sub_const _ hf

private theorem nonConst_res_hi3 (D E : Word) {f : Word → Word} (hf : ¬ IsConst f) :
    ¬ IsConst (fun x => f x - D - E) := by
  have heq : (fun x => f x - D - E) = (fun x => f x + (-D + -E)) := by
    funext x; simp only [BitVec.sub_eq_add_neg]; ac_rfl
  rw [heq]; exact nonConst_of_add_const _ hf

private theorem q0_sub_nonConst (C S : Word) :
    ¬ IsConst (fun x : Word => C - sigma0Difference (x + S)) := by
  intro hc
  have h := hc (0x80000000#32 - S) (-S)
  dsimp only at h
  have h1 : (0x80000000#32 - S) + S = 0x80000000#32 := BitVec.sub_add_cancel _ _
  have h2 : -S + S = 0#32 := BitVec.add_left_neg S
  rw [h1, h2] at h
  have hdiff := congrArg (fun z => C - z) h
  have hcan : ∀ U V : Word, U - (U - V) = V := fun U V => by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc U + (-U + V) = (U + -U) + V := by ac_rfl
      _ = V := by rw [BitVec.add_right_neg, BitVec.zero_add]
  rw [hcan, hcan] at hdiff
  exact absurd hdiff (by decide)

private theorem nonConst_q0_lock_e17 (u : Unfrozen20) :
    ¬ IsConst (fun x => (unfrozenEdit u 3 x).localRes 17) := by
  have hobs : ∀ z : Word, (unfrozenEdit u 3 z).obs = StepLeanFirstCompKillKnot.updateObs u.obs 10 z := by
    intro z; funext i
    simp only [Unfrozen20.obs, unfrozenEdit, StepLeanFirstCompKillKnot.updateObs]
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
    | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | _ + 28 => simp [Unfrozen20.aSeq]
  have heq : (fun x => (unfrozenEdit u 3 x).localRes 17) =
      (fun x => StepLeanFirstCompKillKnot.streamConst u.coeff u.obs 17 -
        sigma0Difference (x + StepLeanFirstCompKillKnot.streamShift u.coeff u.obs 17)) := by
    funext z
    have hq := universal_stream_q0_lock u.coeff u.obs 17 (by decide) z
    change StepLeanFirstCompKillKnot.streamLocalRes u.coeff (unfrozenEdit u 3 z).obs 17 = _
    rw [hobs z]; exact hq
  rw [heq]; exact q0_sub_nonConst _ _

private theorem nonConst_q0_lock_e19 (u : Unfrozen20) :
    ¬ IsConst (fun x => (unfrozenEdit u 5 x).localRes 19) := by
  have hobs : ∀ z : Word, (unfrozenEdit u 5 z).obs = StepLeanFirstCompKillKnot.updateObs u.obs 12 z := by
    intro z; funext i
    simp only [Unfrozen20.obs, unfrozenEdit, StepLeanFirstCompKillKnot.updateObs]
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
    | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | _ + 28 => simp [Unfrozen20.aSeq]
  have heq : (fun x => (unfrozenEdit u 5 x).localRes 19) =
      (fun x => StepLeanFirstCompKillKnot.streamConst u.coeff u.obs 19 -
        sigma0Difference (x + StepLeanFirstCompKillKnot.streamShift u.coeff u.obs 19)) := by
    funext z
    have hq := universal_stream_q0_lock u.coeff u.obs 19 (by decide) z
    change StepLeanFirstCompKillKnot.streamLocalRes u.coeff (unfrozenEdit u 5 z).obs 19 = _
    rw [hobs z]; exact hq
  rw [heq]; exact q0_sub_nonConst _ _

/-- **Direct Universal `BitVec 32` Non-Constancy Certificate on `Unfrozen20.localRes` (ZERO Surrogates!)**:
Across ALL `2^{256}` IVs, ALL `2^{256}` targets, and ALL interior backgrounds `u : Unfrozen20`,
proves unconditionally on exact `Unfrozen20.localRes` that:
- `a6` is non-constant in `E17`;
- EVERY variable `a_k` for `k ∈ {4, 5, 7, 8, 9, 10, 11, 12}` is non-constant in **at least 2 of `{E16, E18, E19}`**;
- `a2` is non-constant in `{E16, E17}`, `a3` is non-constant in `{E17, E18}`, and `a1` is non-constant in `E16`. -/
theorem unfrozen20_direct_nonConst_cert (u : Unfrozen20) :
    ¬ IsConst (fun x => (unfrozenEdit u 1 x).localRes 16) ∧
    (¬ IsConst (fun x => (unfrozenEdit u 2 x).localRes 16) ∧
     ¬ IsConst (fun x => (unfrozenEdit u 2 x).localRes 17)) ∧
    (¬ IsConst (fun x => (unfrozenEdit u 3 x).localRes 17) ∧
     ¬ IsConst (fun x => (unfrozenEdit u 3 x).localRes 18)) ∧
    (¬ IsConst (fun x => (unfrozenEdit u 4 x).localRes 18) ∧
     ¬ IsConst (fun x => (unfrozenEdit u 4 x).localRes 19)) ∧
    (¬ IsConst (fun x => (unfrozenEdit u 5 x).localRes 16) ∧
     ¬ IsConst (fun x => (unfrozenEdit u 5 x).localRes 19)) ∧
    ¬ IsConst (fun x => (unfrozenEdit u 6 x).localRes 17) ∧
    (¬ IsConst (fun x => (unfrozenEdit u 7 x).localRes 16) ∧
     ¬ IsConst (fun x => (unfrozenEdit u 7 x).localRes 18)) ∧
    (¬ IsConst (fun x => (unfrozenEdit u 8 x).localRes 16) ∧
     ¬ IsConst (fun x => (unfrozenEdit u 8 x).localRes 19)) ∧
    (¬ IsConst (fun x => (unfrozenEdit u 9 x).localRes 16) ∧
     ¬ IsConst (fun x => (unfrozenEdit u 9 x).localRes 18)) ∧
    (¬ IsConst (fun x => (unfrozenEdit u 10 x).localRes 16) ∧
     ¬ IsConst (fun x => (unfrozenEdit u 10 x).localRes 18) ∧
     ¬ IsConst (fun x => (unfrozenEdit u 10 x).localRes 19)) ∧
    (¬ IsConst (fun x => (unfrozenEdit u 11 x).localRes 18) ∧
     ¬ IsConst (fun x => (unfrozenEdit u 11 x).localRes 19)) ∧
    (¬ IsConst (fun x => (unfrozenEdit u 12 x).localRes 18) ∧
     ¬ IsConst (fun x => (unfrozenEdit u 12 x).localRes 19)) := by
  -- Helper: Pattern 3 on (next in W[j], x0 in W[j+1])
  have hP3 : ∀ (A B C c0 k1 : Word) (h1 : History) (nxt1 : Word),
      ¬ IsConst (fun x : Word => A - (B + C + smallSigma0 (impliedWord k1 { h1 with x0 := x } nxt1) + (x + c0))) := by
    intro A B C c0 k1 h1 nxt1
    have hre : (fun x => A - (B + C + smallSigma0 (impliedWord k1 { h1 with x0 := x } nxt1) + (x + c0))) =
        (fun x => A - (B + C + ((x + c0) + smallSigma0 (impliedWord k1 { h1 with x0 := x } nxt1)))) := by
      funext x; congr 1; ac_rfl
    rw [hre]; exact nonConst_res_lo2 A B C (stream_next_add_s0_d0_nonConst c0 k1 h1 nxt1)
  refine ⟨?a1, ⟨?a2_16, ?a2_17⟩, ⟨?a3_17, ?a3_18⟩, ⟨?a4_18, ?a4_19⟩, ⟨?a5_16, ?a5_19⟩,
    ?a6_17, ⟨?a7_16, ?a7_18⟩, ⟨?a8_16, ?a8_19⟩, ⟨?a9_16, ?a9_18⟩,
    ⟨?a10_16, ?a10_18, ?a10_19⟩, ⟨?a11_18, ?a11_19⟩, ⟨?a12_18, ?a12_19⟩⟩
  case a1 =>
    have heq : (fun x => (unfrozenEdit u 1 x).localRes 16) =
        (fun x => u.w 16 - (smallSigma1 (u.w 14) + u.w 9 +
          smallSigma0 (impliedWord (u.coeff 1) { streamHistory u.obs 1 with x0 := x } u.a2) +
          (x + impliedWord (u.coeff 0) (streamHistory u.obs 0) 0#32))) := by
      funext x
      change u.w 16 - (smallSigma1 (u.w 14) + u.w 9 +
        smallSigma0 (impliedWord (u.coeff 1) { streamHistory u.obs 1 with x0 := x } u.a2) +
        impliedWord (u.coeff 0) (streamHistory u.obs 0) x) = _
      rw [impliedWord_next_eq_add (u.coeff 0) (streamHistory u.obs 0) x]
    rw [heq]; exact hP3 _ _ _ _ _ _ _
  case a2_16 =>
    intro hc; obtain ⟨x, y, hne⟩ := (unfrozen20_e16_a2_no_escape u).1; exact hne (hc x y)
  case a2_17 =>
    have heq : (fun x => (unfrozenEdit u 2 x).localRes 17) =
        (fun x => u.w 17 - (smallSigma1 (u.w 15) + u.w 10 +
          smallSigma0 (impliedWord (u.coeff 2) { streamHistory u.obs 2 with x0 := x } u.a3) +
          (x + impliedWord (u.coeff 1) (streamHistory u.obs 1) 0#32))) := by
      funext x
      change u.w 17 - (smallSigma1 (u.w 15) + u.w 10 +
        smallSigma0 (impliedWord (u.coeff 2) { streamHistory u.obs 2 with x0 := x } u.a3) +
        impliedWord (u.coeff 1) (streamHistory u.obs 1) x) = _
      rw [impliedWord_next_eq_add (u.coeff 1) (streamHistory u.obs 1) x]
    rw [heq]; exact hP3 _ _ _ _ _ _ _
  case a3_17 => exact nonConst_q0_lock_e17 u
  case a3_18 =>
    have heq : (fun x => (unfrozenEdit u 3 x).localRes 18) =
        (fun x => u.w 18 - (smallSigma1 (u.w 16) + u.w 11 +
          smallSigma0 (impliedWord (u.coeff 3) { streamHistory u.obs 3 with x0 := x } u.a4) +
          (x + impliedWord (u.coeff 2) (streamHistory u.obs 2) 0#32))) := by
      funext x
      change u.w 18 - (smallSigma1 (u.w 16) + u.w 11 +
        smallSigma0 (impliedWord (u.coeff 3) { streamHistory u.obs 3 with x0 := x } u.a4) +
        impliedWord (u.coeff 2) (streamHistory u.obs 2) x) = _
      rw [impliedWord_next_eq_add (u.coeff 2) (streamHistory u.obs 2) x]
    rw [heq]; exact hP3 _ _ _ _ _ _ _
  case a4_18 =>
    intro hc; obtain ⟨x, y, hne⟩ := (unfrozen20_e18_a4_no_escape u).1; exact hne (hc x y)
  case a4_19 =>
    have heq : (fun x => (unfrozenEdit u 4 x).localRes 19) =
        (fun x => u.w 19 - (smallSigma1 (u.w 17) + u.w 12 +
          smallSigma0 (impliedWord (u.coeff 4) { streamHistory u.obs 4 with x0 := x } u.a5) +
          (x + impliedWord (u.coeff 3) (streamHistory u.obs 3) 0#32))) := by
      funext x
      change u.w 19 - (smallSigma1 (u.w 17) + u.w 12 +
        smallSigma0 (impliedWord (u.coeff 4) { streamHistory u.obs 4 with x0 := x } u.a5) +
        impliedWord (u.coeff 3) (streamHistory u.obs 3) x) = _
      rw [impliedWord_next_eq_add (u.coeff 3) (streamHistory u.obs 3) x]
    rw [heq]; exact hP3 _ _ _ _ _ _ _
  case a5_16 =>
    have heq : (fun x => (unfrozenEdit u 5 x).localRes 16) =
        (fun x => u.w 16 - (smallSigma1 (u.w 14) +
          impliedWord (u.coeff 9) { streamHistory u.obs 9 with x4 := x } u.a10 +
          (smallSigma0 (u.w 1) + u.w 0))) := by
      funext x
      change u.w 16 - (smallSigma1 (u.w 14) +
        impliedWord (u.coeff 9) { streamHistory u.obs 9 with x4 := x } u.a10 +
        smallSigma0 (u.w 1) + u.w 0) = _
      congr 1; ac_rfl
    rw [heq]; exact nonConst_res_middle _ _ _ (d4_nonConst (u.coeff 9) (streamHistory u.obs 9) u.a10)
  case a5_19 => exact nonConst_q0_lock_e19 u
  case a6_17 =>
    have heq : (fun x => (unfrozenEdit u 6 x).localRes 17) =
        (fun x => u.w 17 - (smallSigma1 (u.w 15) +
          impliedWord (u.coeff 10) { streamHistory u.obs 10 with x4 := x } u.a11 +
          (smallSigma0 (u.w 2) + u.w 1))) := by
      funext x
      change u.w 17 - (smallSigma1 (u.w 15) +
        impliedWord (u.coeff 10) { streamHistory u.obs 10 with x4 := x } u.a11 +
        smallSigma0 (u.w 2) + u.w 1) = _
      congr 1; ac_rfl
    rw [heq]; exact nonConst_res_middle _ _ _ (d4_nonConst (u.coeff 10) (streamHistory u.obs 10) u.a11)
  case a7_16 =>
    have heq : (fun x => (unfrozenEdit u 7 x).localRes 16) =
        (fun x => u.w 16 - ((smallSigma1 (impliedWord (u.coeff 14) { streamHistory u.obs 14 with x7 := 0#32 } (u.obs 22) - x) +
          impliedWord (u.coeff 9) { streamHistory u.obs 9 with x2 := x } u.a10) +
          smallSigma0 (u.w 1) + u.w 0)) := by
      funext x
      change u.w 16 - (smallSigma1 (impliedWord (u.coeff 14) { streamHistory u.obs 14 with x7 := x } (u.obs 22)) +
        impliedWord (u.coeff 9) { streamHistory u.obs 9 with x2 := x } u.a10 +
        smallSigma0 (u.w 1) + u.w 0) = _
      rw [impliedWord_x7_eq_sub]
    rw [heq]; exact nonConst_res_hi2 _ _ _ (stream_s1_d7_add_d2_nonConst _ _ _ _)
  case a7_18 =>
    have heq : (fun x => (unfrozenEdit u 7 x).localRes 18) =
        (fun x => u.w 18 - (smallSigma1 (u.w 16) +
          impliedWord (u.coeff 11) { streamHistory u.obs 11 with x4 := x } u.a12 +
          (smallSigma0 (u.w 3) + u.w 2))) := by
      funext x
      change u.w 18 - (smallSigma1 (u.w 16) +
        impliedWord (u.coeff 11) { streamHistory u.obs 11 with x4 := x } u.a12 +
        smallSigma0 (u.w 3) + u.w 2) = _
      congr 1; ac_rfl
    rw [heq]; exact nonConst_res_middle _ _ _ (d4_nonConst (u.coeff 11) (streamHistory u.obs 11) u.a12)
  case a8_16 =>
    have heq : (fun x => (unfrozenEdit u 8 x).localRes 16) =
        (fun x => u.w 16 - ((smallSigma1 (impliedWord (u.coeff 14) { streamHistory u.obs 14 with x6 := x } (u.obs 22)) +
          impliedWord (u.coeff 9) { streamHistory u.obs 9 with x1 := x } u.a10) +
          smallSigma0 (u.w 1) + u.w 0)) := rfl
    rw [heq]; exact nonConst_res_hi2 _ _ _ (stream_s1_d6_add_d1_nonConst _ _ _ _ _ _)
  case a8_19 =>
    have heq : (fun x => (unfrozenEdit u 8 x).localRes 19) =
        (fun x => u.w 19 - (smallSigma1 (u.w 17) +
          impliedWord (u.coeff 12) { streamHistory u.obs 12 with x4 := x } (u.obs 20) +
          (smallSigma0 (u.w 4) + u.w 3))) := by
      funext x
      change u.w 19 - (smallSigma1 (u.w 17) +
        impliedWord (u.coeff 12) { streamHistory u.obs 12 with x4 := x } (u.obs 20) +
        smallSigma0 (u.w 4) + u.w 3) = _
      congr 1; ac_rfl
    rw [heq]; exact nonConst_res_middle _ _ _ (d4_nonConst (u.coeff 12) (streamHistory u.obs 12) (u.obs 20))
  case a9_16 =>
    have heq : (fun x => (unfrozenEdit u 9 x).localRes 16) =
        (fun x => ((impliedWord (u.coeff 16) { streamHistory u.obs 16 with x7 := 0#32 } (u.obs 24) - x) -
          (smallSigma1 (impliedWord (u.coeff 14) { streamHistory u.obs 14 with x5 := x } (u.obs 22)) +
           impliedWord (u.coeff 9) { streamHistory u.obs 9 with x0 := x } u.a10)) -
          smallSigma0 (u.w 1) - u.w 0) := by
      funext x
      change impliedWord (u.coeff 16) { streamHistory u.obs 16 with x7 := x } (u.obs 24) -
        (smallSigma1 (impliedWord (u.coeff 14) { streamHistory u.obs 14 with x5 := x } (u.obs 22)) +
         impliedWord (u.coeff 9) { streamHistory u.obs 9 with x0 := x } u.a10 +
         smallSigma0 (u.w 1) + u.w 0) = _
      rw [impliedWord_x7_eq_sub]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rw [heq]; exact nonConst_res_hi3 _ _ (stream_d7_sub_s1_d5_sub_d0_nonConst _ _ _ _ _ _ _)
  case a9_18 =>
    have heq : (fun x => (unfrozenEdit u 9 x).localRes 18) =
        (fun x => u.w 18 - ((smallSigma1 (impliedWord (u.coeff 16) { streamHistory u.obs 16 with x7 := 0#32 } (u.obs 24) - x) +
          impliedWord (u.coeff 11) { streamHistory u.obs 11 with x2 := x } u.a12) +
          smallSigma0 (u.w 3) + u.w 2)) := by
      funext x
      change u.w 18 - (smallSigma1 (impliedWord (u.coeff 16) { streamHistory u.obs 16 with x7 := x } (u.obs 24)) +
        impliedWord (u.coeff 11) { streamHistory u.obs 11 with x2 := x } u.a12 +
        smallSigma0 (u.w 3) + u.w 2) = _
      rw [impliedWord_x7_eq_sub]
    rw [heq]; exact nonConst_res_hi2 _ _ _ (stream_s1_d7_add_d2_nonConst _ _ _ _)
  case a10_16 =>
    have heq : (fun x => (unfrozenEdit u 10 x).localRes 16) =
        (fun x => (impliedWord (u.coeff 16) { streamHistory u.obs 16 with x6 := x } (u.obs 24) -
          (smallSigma1 (impliedWord (u.coeff 14) { streamHistory u.obs 14 with x4 := x } (u.obs 22)) +
           (x + impliedWord (u.coeff 9) (streamHistory u.obs 9) 0#32))) -
          smallSigma0 (u.w 1) - u.w 0) := by
      funext x
      change impliedWord (u.coeff 16) { streamHistory u.obs 16 with x6 := x } (u.obs 24) -
        (smallSigma1 (impliedWord (u.coeff 14) { streamHistory u.obs 14 with x4 := x } (u.obs 22)) +
         impliedWord (u.coeff 9) (streamHistory u.obs 9) x +
         smallSigma0 (u.w 1) + u.w 0) = _
      rw [impliedWord_next_eq_add (u.coeff 9) (streamHistory u.obs 9) x]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rw [heq]; exact nonConst_res_hi3 _ _ (stream_d6_sub_s1_d4_sub_next_nonConst _ _ _ _ _ _ _)
  case a10_18 =>
    have heq : (fun x => (unfrozenEdit u 10 x).localRes 18) =
        (fun x => u.w 18 - ((smallSigma1 (impliedWord (u.coeff 16) { streamHistory u.obs 16 with x6 := x } (u.obs 24)) +
          impliedWord (u.coeff 11) { streamHistory u.obs 11 with x1 := x } u.a12) +
          smallSigma0 (u.w 3) + u.w 2)) := rfl
    rw [heq]; exact nonConst_res_hi2 _ _ _ (stream_s1_d6_add_d1_nonConst _ _ _ _ _ _)
  case a10_19 =>
    have heq : (fun x => (unfrozenEdit u 10 x).localRes 19) =
        (fun x => u.w 19 - ((smallSigma1 (impliedWord (u.coeff 17) { streamHistory u.obs 17 with x7 := 0#32 } (u.obs 25) - x) +
          impliedWord (u.coeff 12) { streamHistory u.obs 12 with x2 := x } (u.obs 20)) +
          smallSigma0 (u.w 4) + u.w 3)) := by
      funext x
      change u.w 19 - (smallSigma1 (impliedWord (u.coeff 17) { streamHistory u.obs 17 with x7 := x } (u.obs 25)) +
        impliedWord (u.coeff 12) { streamHistory u.obs 12 with x2 := x } (u.obs 20) +
        smallSigma0 (u.w 4) + u.w 3) = _
      rw [impliedWord_x7_eq_sub]
    rw [heq]; exact nonConst_res_hi2 _ _ _ (stream_s1_d7_add_d2_nonConst _ _ _ _)
  case a11_18 =>
    have heq : (fun x => (unfrozenEdit u 11 x).localRes 18) =
        (fun x => ((impliedWord (u.coeff 18) { streamHistory u.obs 18 with x7 := 0#32 } (u.obs 26) - x) -
          (smallSigma1 (impliedWord (u.coeff 16) { streamHistory u.obs 16 with x5 := x } (u.obs 24)) +
           impliedWord (u.coeff 11) { streamHistory u.obs 11 with x0 := x } u.a12)) -
          smallSigma0 (u.w 3) - u.w 2) := by
      funext x
      change impliedWord (u.coeff 18) { streamHistory u.obs 18 with x7 := x } (u.obs 26) -
        (smallSigma1 (impliedWord (u.coeff 16) { streamHistory u.obs 16 with x5 := x } (u.obs 24)) +
         impliedWord (u.coeff 11) { streamHistory u.obs 11 with x0 := x } u.a12 +
         smallSigma0 (u.w 3) + u.w 2) = _
      rw [impliedWord_x7_eq_sub]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rw [heq]; exact nonConst_res_hi3 _ _ (stream_d7_sub_s1_d5_sub_d0_nonConst _ _ _ _ _ _ _)
  case a11_19 =>
    have heq : (fun x => (unfrozenEdit u 11 x).localRes 19) =
        (fun x => u.w 19 - ((smallSigma1 (impliedWord (u.coeff 17) { streamHistory u.obs 17 with x6 := x } (u.obs 25)) +
          impliedWord (u.coeff 12) { streamHistory u.obs 12 with x1 := x } (u.obs 20)) +
          smallSigma0 (u.w 4) + u.w 3)) := rfl
    rw [heq]; exact nonConst_res_hi2 _ _ _ (stream_s1_d6_add_d1_nonConst _ _ _ _ _ _)
  case a12_18 =>
    have heq : (fun x => (unfrozenEdit u 12 x).localRes 18) =
        (fun x => (impliedWord (u.coeff 18) { streamHistory u.obs 18 with x6 := x } (u.obs 26) -
          (smallSigma1 (impliedWord (u.coeff 16) { streamHistory u.obs 16 with x4 := x } (u.obs 24)) +
           (x + impliedWord (u.coeff 11) (streamHistory u.obs 11) 0#32))) -
          smallSigma0 (u.w 3) - u.w 2) := by
      funext x
      change impliedWord (u.coeff 18) { streamHistory u.obs 18 with x6 := x } (u.obs 26) -
        (smallSigma1 (impliedWord (u.coeff 16) { streamHistory u.obs 16 with x4 := x } (u.obs 24)) +
         impliedWord (u.coeff 11) (streamHistory u.obs 11) x +
         smallSigma0 (u.w 3) + u.w 2) = _
      rw [impliedWord_next_eq_add (u.coeff 11) (streamHistory u.obs 11) x]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rw [heq]; exact nonConst_res_hi3 _ _ (stream_d6_sub_s1_d4_sub_next_nonConst _ _ _ _ _ _ _)
  case a12_19 =>
    have heq : (fun x => (unfrozenEdit u 12 x).localRes 19) =
        (fun x => ((impliedWord (u.coeff 19) { streamHistory u.obs 19 with x7 := 0#32 } (u.obs 27) - x) -
          (smallSigma1 (impliedWord (u.coeff 17) { streamHistory u.obs 17 with x5 := x } (u.obs 25)) +
           impliedWord (u.coeff 12) { streamHistory u.obs 12 with x0 := x } (u.obs 20))) -
          smallSigma0 (u.w 4) - u.w 3) := by
      funext x
      change impliedWord (u.coeff 19) { streamHistory u.obs 19 with x7 := x } (u.obs 27) -
        (smallSigma1 (impliedWord (u.coeff 17) { streamHistory u.obs 17 with x5 := x } (u.obs 25)) +
         impliedWord (u.coeff 12) { streamHistory u.obs 12 with x0 := x } (u.obs 20) +
         smallSigma0 (u.w 4) + u.w 3) = _
      rw [impliedWord_x7_eq_sub]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rw [heq]; exact nonConst_res_hi3 _ _ (stream_d7_sub_s1_d5_sub_d0_nonConst _ _ _ _ _ _ _)

/-- **Universal Direct `BitVec 32` Obstruction to `3`-of-`4` + `4th`-Eq Triangular Solvers on R=20
(Including Arbitrary 1-Carry / Univariate Oracles on ANY Stage!)**:
Directly on exact `Unfrozen20.localRes` (ZERO Boolean surrogate tables, across ALL `2^{256}` IVs,
ALL `2^{256}` targets, and ALL interior backgrounds):
1. For EVERY `v4 ∈ {2..12}`, if `v4` is killed in 3 distinct equations `{eq1, eq2, eq3} ⊆ {16..19}`,
   then **`v4 = 6` (`a6`) AND `{eq1, eq2, eq3} = {16, 18, 19}`** (so `E16`, `E18`, and `E19` can NEVER
   be the 4th equation for any `v4 ∈ {2..12}`!).
2. No distinct `v3 ∈ {4..12}` can then be killed in 2 of `{eq1, eq2, eq3} = {16, 18, 19}` — closing
   ALL 4-stage triangular solvers `(v1, v2, v3, v4)` with `v3 ∈ {a4..a12}, v4 ∈ {a2..a12}`, even if
   EVERY stage were allowed an arbitrary 1-carry or univariate oracle! -/
theorem unfrozen20_no_4stage_triangular_direct (u : Unfrozen20)
    (v3 v4 eq1 eq2 eq3 : Nat)
    (hv4_lo : 2 ≤ v4) (hv4_hi : v4 ≤ 12)
    (heq1 : 16 ≤ eq1 ∧ eq1 ≤ 19) (heq2 : 16 ≤ eq2 ∧ eq2 ≤ 19) (heq3 : 16 ≤ eq3 ∧ eq3 ≤ 19)
    (h12 : eq1 ≠ eq2) (h13 : eq1 ≠ eq3) (h23 : eq2 ≠ eq3)
    (hk4_1 : IsConst (fun x => (unfrozenEdit u v4 x).localRes eq1))
    (hk4_2 : IsConst (fun x => (unfrozenEdit u v4 x).localRes eq2))
    (hk4_3 : IsConst (fun x => (unfrozenEdit u v4 x).localRes eq3)) :
    (v4 = 6 ∧ (eq1 ≠ 17 ∧ eq2 ≠ 17 ∧ eq3 ≠ 17)) ∧
    (4 ≤ v3 → v3 ≤ 12 → v3 ≠ v4 →
      ¬ (IsConst (fun x => (unfrozenEdit u v3 x).localRes eq1) ∧
         IsConst (fun x => (unfrozenEdit u v3 x).localRes eq2))) := by
  have ⟨_, ⟨h2_16, h2_17⟩, ⟨h3_17, h3_18⟩, ⟨h4_18, h4_19⟩, ⟨h5_16, h5_19⟩,
    h6_17, ⟨h7_16, h7_18⟩, ⟨h8_16, h8_19⟩, ⟨h9_16, h9_18⟩,
    ⟨h10_16, h10_18, h10_19⟩, ⟨h11_18, h11_19⟩, ⟨h12_18, h12_19⟩⟩ :=
    unfrozen20_direct_nonConst_cert u
  have hnot3 : ∀ (P : Nat → Prop) (a b : Nat),
      16 ≤ a → a ≤ 19 → 16 ≤ b → b ≤ 19 → a ≠ b →
      P eq1 → P eq2 → P eq3 → ¬ P a → ¬ P b → False := by
    intro P a b _ _ _ _ _ hp1 hp2 hp3 hna hnb
    have hhit : (eq1 = a ∨ eq1 = b) ∨ (eq2 = a ∨ eq2 = b) ∨ (eq3 = a ∨ eq3 = b) := by omega
    rcases hhit with (h | h) | (h | h) | (h | h)
    · exact hna (h ▸ hp1)
    · exact hnb (h ▸ hp1)
    · exact hna (h ▸ hp2)
    · exact hnb (h ▸ hp2)
    · exact hna (h ▸ hp3)
    · exact hnb (h ▸ hp3)
  have hv4_eq6 : v4 = 6 := by
    have hv4_cases : v4 = 2 ∨ v4 = 3 ∨ v4 = 4 ∨ v4 = 5 ∨ v4 = 6 ∨
        v4 = 7 ∨ v4 = 8 ∨ v4 = 9 ∨ v4 = 10 ∨ v4 = 11 ∨ v4 = 12 := by omega
    rcases hv4_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hnot3 (fun e => IsConst (fun x => (unfrozenEdit u 2 x).localRes e)) 16 17 (by decide) (by decide) (by decide) (by decide) (by decide) hk4_1 hk4_2 hk4_3 h2_16 h2_17)
    · exact False.elim (hnot3 (fun e => IsConst (fun x => (unfrozenEdit u 3 x).localRes e)) 17 18 (by decide) (by decide) (by decide) (by decide) (by decide) hk4_1 hk4_2 hk4_3 h3_17 h3_18)
    · exact False.elim (hnot3 (fun e => IsConst (fun x => (unfrozenEdit u 4 x).localRes e)) 18 19 (by decide) (by decide) (by decide) (by decide) (by decide) hk4_1 hk4_2 hk4_3 h4_18 h4_19)
    · exact False.elim (hnot3 (fun e => IsConst (fun x => (unfrozenEdit u 5 x).localRes e)) 16 19 (by decide) (by decide) (by decide) (by decide) (by decide) hk4_1 hk4_2 hk4_3 h5_16 h5_19)
    · rfl
    · exact False.elim (hnot3 (fun e => IsConst (fun x => (unfrozenEdit u 7 x).localRes e)) 16 18 (by decide) (by decide) (by decide) (by decide) (by decide) hk4_1 hk4_2 hk4_3 h7_16 h7_18)
    · exact False.elim (hnot3 (fun e => IsConst (fun x => (unfrozenEdit u 8 x).localRes e)) 16 19 (by decide) (by decide) (by decide) (by decide) (by decide) hk4_1 hk4_2 hk4_3 h8_16 h8_19)
    · exact False.elim (hnot3 (fun e => IsConst (fun x => (unfrozenEdit u 9 x).localRes e)) 16 18 (by decide) (by decide) (by decide) (by decide) (by decide) hk4_1 hk4_2 hk4_3 h9_16 h9_18)
    · exact False.elim (hnot3 (fun e => IsConst (fun x => (unfrozenEdit u 10 x).localRes e)) 16 18 (by decide) (by decide) (by decide) (by decide) (by decide) hk4_1 hk4_2 hk4_3 h10_16 h10_18)
    · exact False.elim (hnot3 (fun e => IsConst (fun x => (unfrozenEdit u 11 x).localRes e)) 18 19 (by decide) (by decide) (by decide) (by decide) (by decide) hk4_1 hk4_2 hk4_3 h11_18 h11_19)
    · exact False.elim (hnot3 (fun e => IsConst (fun x => (unfrozenEdit u 12 x).localRes e)) 18 19 (by decide) (by decide) (by decide) (by decide) (by decide) hk4_1 hk4_2 hk4_3 h12_18 h12_19)
  subst hv4_eq6
  have hne17 : eq1 ≠ 17 ∧ eq2 ≠ 17 ∧ eq3 ≠ 17 :=
    ⟨fun h => h6_17 (h ▸ hk4_1), fun h => h6_17 (h ▸ hk4_2), fun h => h6_17 (h ▸ hk4_3)⟩
  refine ⟨⟨rfl, hne17⟩, ?_⟩
  intro hv3_lo hv3_hi hv3_ne6 ⟨hk3_1, hk3_2⟩
  have hnot2 : ∀ (P : Nat → Prop) (a b : Nat),
      (a = 16 ∨ a = 18 ∨ a = 19) → (b = 16 ∨ b = 18 ∨ b = 19) → a ≠ b →
      P eq1 → P eq2 → ¬ P a → ¬ P b → False := by
    intro P a b ha hb hab hp1 hp2 hna hnb
    have hhit : (eq1 = a ∨ eq1 = b) ∨ (eq2 = a ∨ eq2 = b) := by omega
    rcases hhit with (h | h) | (h | h)
    · exact hna (h ▸ hp1)
    · exact hnb (h ▸ hp1)
    · exact hna (h ▸ hp2)
    · exact hnb (h ▸ hp2)
  have hv3_cases : v3 = 4 ∨ v3 = 5 ∨ v3 = 7 ∨ v3 = 8 ∨ v3 = 9 ∨ v3 = 10 ∨ v3 = 11 ∨ v3 = 12 := by omega
  rcases hv3_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hnot2 (fun e => IsConst (fun x => (unfrozenEdit u 4 x).localRes e)) 18 19 (by omega) (by omega) (by decide) hk3_1 hk3_2 h4_18 h4_19
  · exact hnot2 (fun e => IsConst (fun x => (unfrozenEdit u 5 x).localRes e)) 16 19 (by omega) (by omega) (by decide) hk3_1 hk3_2 h5_16 h5_19
  · exact hnot2 (fun e => IsConst (fun x => (unfrozenEdit u 7 x).localRes e)) 16 18 (by omega) (by omega) (by decide) hk3_1 hk3_2 h7_16 h7_18
  · exact hnot2 (fun e => IsConst (fun x => (unfrozenEdit u 8 x).localRes e)) 16 19 (by omega) (by omega) (by decide) hk3_1 hk3_2 h8_16 h8_19
  · exact hnot2 (fun e => IsConst (fun x => (unfrozenEdit u 9 x).localRes e)) 16 18 (by omega) (by omega) (by decide) hk3_1 hk3_2 h9_16 h9_18
  · exact hnot2 (fun e => IsConst (fun x => (unfrozenEdit u 10 x).localRes e)) 16 18 (by omega) (by omega) (by decide) hk3_1 hk3_2 h10_16 h10_18
  · exact hnot2 (fun e => IsConst (fun x => (unfrozenEdit u 11 x).localRes e)) 18 19 (by omega) (by omega) (by decide) hk3_1 hk3_2 h11_18 h11_19
  · exact hnot2 (fun e => IsConst (fun x => (unfrozenEdit u 12 x).localRes e)) 18 19 (by omega) (by omega) (by decide) hk3_1 hk3_2 h12_18 h12_19

/-! ### Part 2C: Complete Shift Audit Across ALL `j ∈ {8, 9, 10, 11, 12}` (`r20ZeroCarryJ9..J12`) -/

private theorem temp2_allOnes_outer_nc (x : Word) :
    temp2 0xffffffff#32 x 0xffffffff#32 = 0xfffffffe#32 := by
  have hm : majority 0xffffffff#32 x 0xffffffff#32 = 0xffffffff#32 :=
    StepLeanFirstImpliedWord.majority_eq_outer 0xffffffff#32 x
  rw [temp2, hm]; decide

private theorem allOnes32_getLsbD (i : Nat) (hi : i < 32) :
    (0xffffffff#32 : Word).getLsbD i = true := by
  have hall : ∀ j : Fin 32, (0xffffffff#32 : Word).getLsbD j.val = true := by decide
  exact hall ⟨i, hi⟩

private theorem choose_allOnes_left (f g : Word) : choose 0xffffffff#32 f g = f := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and, allOnes32_getLsbD i hi, Bool.true_and, Bool.not_true,
    Bool.false_and, Bool.xor_false]

private theorem temp2_neg2_allOnes_odd_nc (x : Word) (hodd : x.getLsbD 0 = true) :
    temp2 0xfffffffe#32 0xffffffff#32 x = temp2 0xfffffffe#32 0xffffffff#32 1#32 := by
  have hm : majority 0xfffffffe#32 0xffffffff#32 x = 0xffffffff#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 := allOnes32_getLsbD i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, h1, Bool.and_true, Bool.true_and]
    by_cases hi0 : i = 0
    · subst hi0; rw [hodd, show (0xfffffffe#32 : Word).getLsbD 0 = false by decide]; rfl
    · have h2 : (0xfffffffe#32 : Word).getLsbD i = true := by
        have hall : ∀ j : Fin 32, j.val ≠ 0 → (0xfffffffe#32 : Word).getLsbD j.val = true := by decide
        exact hall ⟨i, hi⟩ (by change i ≠ 0; exact hi0)
      rw [h2]; cases x.getLsbD i <;> rfl
  have hm1 : majority 0xfffffffe#32 0xffffffff#32 1#32 = 0xffffffff#32 := by decide
  simp only [temp2, hm, hm1]

private theorem maj_allOnes_sub_choose_zero (z4 z6 : Word) :
    majority z6 0xffffffff#32 z4 - choose z6 0xffffffff#32 z4 = 0#32 := by
  have heq : majority z6 0xffffffff#32 z4 = choose z6 0xffffffff#32 z4 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 := allOnes32_getLsbD i hi
    simp only [majority, choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      hi, decide_true, Bool.true_and, h1, Bool.and_true, Bool.true_and]
    cases z6.getLsbD i <;> cases z4.getLsbD i <;> rfl
  rw [heq, BitVec.sub_self]

/-- **Shift `j = 8` Exclusion**: `W[8]` is outside the 4-equation R=20 schedule window
`{W[i], W[i-2], W[i-7], W[i-15], W[i-16]}` for all `i ∈ {16, 17, 18, 19}`. -/
theorem r20_j8_outside_schedule_window :
    ∀ i ∈ [16, 17, 18, 19], 8 ∉ [i, i - 2, i - 7, i - 15, i - 16] := by decide

/-- **Shift `j = 9` (`r20ZeroCarryJ9`, `E16 ↔ sigmaDiff a5`) Obstruction**:
Even though `r20ZeroCarryJ9` collapses `W[9]` (`E16`) to `sigmaDiff a5` and kills `a5` in `E17, E18`,
`a5` is universally locked in `E19` via `q0`-lock (`W[4](next) + W[12](x7)`), so `a5` can NEVER
be decoupled from `{E17, E18, E19}`! -/
theorem r20_j9_sigmaDiff_a5_locked_in_e19 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a8 a12 : Word) :
    ¬ IsConst (fun a5 => (r20ZeroCarryJ9 coeff initial target a1 a2 a3 a5 a8 a12).localRes 19) :=
  nonConst_q0_lock_e19 (r20ZeroCarryJ9 coeff initial target a1 a2 a3 0#32 a8 a12)

/-- **Shift `j = 10` (`r20ZeroCarryJ10`) Exact Full 4-Equation Profile & `E16 - E19` `a6`-Elimination**:
On `r20ZeroCarryJ10(a1, a2, a4, a6)` for ALL odd `a6`:
1. `E16` is exact `q0(a2 + W[1]_0)` plus linear `+ a4 + a6` (so `a6` survives in `E16`!).
2. `E17` is pure `sigmaDiff a6` (100% independent of `a4`!).
3. `E18` is exact `q0(a4 + W[3]_0)` (100% independent of `a6`!).
4. `E19` is strictly linear `+a6` (`O(1)` in `a6`).
5. **`E16 - E19`** cancels `a6` identically (`100%` independent of odd `a6`!), leaving a coupled
   2-equation system `(E16 - E19, E18)` in `(a1, a2, a4)`. -/
theorem r20_j10_all4_exact_and_e16_sub_e19_indep_a6 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a4 a6 : Word) (hodd : a6.getLsbD 0 = true) :
    let u := r20ZeroCarryJ10 coeff initial target a1 a2 a4 a6
    let u0 := r20ZeroCarryJ10 coeff initial target a1 0#32 0#32 1#32
    let u2 := r20ZeroCarryJ10 coeff initial target a1 a2 0#32 1#32
    u.localRes 16 = (u0.w 16 - smallSigma1 (u0.w 14) - u0.w 9 - u0.w 0 - u0.w 1 - 1#32) -
      sigma0Difference (a2 + u0.w 1) + a4 + a6 ∧
    u.localRes 17 = (u2.localRes 17 + sigmaDiff 1#32) - sigmaDiff a6 ∧
    u.localRes 18 = (u2.w 18 - smallSigma1 (u2.w 16) - u2.w 11 - u2.w 2 - u2.w 3) -
      sigma0Difference (a4 + u2.w 3) ∧
    u.localRes 19 = (r20ZeroCarryJ10 coeff initial target a1 a2 a4 1#32).localRes 19 - 1#32 + a6 ∧
    (u.localRes 16 - u.localRes 19 =
      (r20ZeroCarryJ10 coeff initial target a1 a2 a4 1#32).localRes 16 -
      (r20ZeroCarryJ10 coeff initial target a1 a2 a4 1#32).localRes 19) := by
  intro u u0 u2
  have ⟨hw10, hw11, hw12, hw9⟩ := r20_zeroCarry_j10_w10_pure_sigma_diff coeff initial target a1 a2 a4 a6 hodd
  have ⟨hw10_2, _, _, _⟩ := r20_zeroCarry_j10_w10_pure_sigma_diff coeff initial target a1 a2 0#32 1#32 (by decide)
  have ⟨_, _, hw12_1, hw9_1⟩ := r20_zeroCarry_j10_w10_pure_sigma_diff coeff initial target a1 a2 a4 1#32 (by decide)
  have hw1 : u.w 1 = a2 + u0.w 1 := impliedWord_next_eq_add (coeff 1) (streamHistory u0.obs 1) a2
  have hw3 : u.w 3 = a4 + u2.w 3 := impliedWord_next_eq_add (coeff 3) (streamHistory u2.obs 3) a4
  have he16_alg : ∀ (W16 S14 W9 W0 W1 S1 A2 A4 A6 : Word),
      W16 - (S14 + (W9 - A2 - A4 - A6 + 1#32) + S1 + W0) =
      (W16 - S14 - W9 - W0 - W1 - 1#32) - (S1 - (A2 + W1)) + A4 + A6 := by
    intro W16 S14 W9 W0 W1 S1 A2 A4 A6
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc W16 + (-S14 + (-W9 + A2 + A4 + A6 + -1#32) + -S1 + -W0)
        = (W1 + -W1) + (W16 + (-S14 + (-W9 + A2 + A4 + A6 + -1#32) + -S1 + -W0)) := by
            rw [BitVec.add_right_neg, BitVec.zero_add]
      _ = _ := by ac_rfl
  have he16 : u.localRes 16 = (u0.w 16 - smallSigma1 (u0.w 14) - u0.w 9 - u0.w 0 - u0.w 1 - 1#32) -
      sigma0Difference (a2 + u0.w 1) + a4 + a6 := by
    change u0.w 16 - (smallSigma1 (u0.w 14) + u.w 9 + smallSigma0 (u.w 1) + u0.w 0) = _
    rw [hw9, hw1]; unfold sigma0Difference
    exact he16_alg (u0.w 16) (smallSigma1 (u0.w 14)) (u0.w 9) (u0.w 0) (u0.w 1)
      (smallSigma0 (a2 + u0.w 1)) a2 a4 a6
  have he17_alg : ∀ (W17 S15 W10 S2 W1 D1 Da : Word),
      W17 - (S15 + (W10 + Da - D1) + S2 + W1) =
      (W17 - (S15 + W10 + S2 + W1) + D1) - Da := by
    intro W17 S15 W10 S2 W1 D1 Da
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have he17 : u.localRes 17 = (u2.localRes 17 + sigmaDiff 1#32) - sigmaDiff a6 := by
    have hw10_2' : u2.w 10 = u0.w 10 := by
      rw [hw10_2, BitVec.add_sub_cancel]
    change u2.w 17 - (smallSigma1 (u2.w 15) + u.w 10 + smallSigma0 (u2.w 2) + u2.w 1) =
      (u2.w 17 - (smallSigma1 (u2.w 15) + u2.w 10 + smallSigma0 (u2.w 2) + u2.w 1) + sigmaDiff 1#32) -
        sigmaDiff a6
    rw [hw10, hw10_2']
    exact he17_alg (u2.w 17) (smallSigma1 (u2.w 15)) (u0.w 10) (smallSigma0 (u2.w 2)) (u2.w 1)
      (sigmaDiff 1#32) (sigmaDiff a6)
  have he18_alg : ∀ (W18 S16 W11 W2 W3 S3 A4 : Word),
      W18 - (S16 + (W11 - A4) + S3 + W2) =
      (W18 - S16 - W11 - W2 - W3) - (S3 - (A4 + W3)) := by
    intro W18 S16 W11 W2 W3 S3 A4
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc W18 + (-S16 + (-W11 + A4) + -S3 + -W2)
        = (W3 + -W3) + (W18 + (-S16 + (-W11 + A4) + -S3 + -W2)) := by
            rw [BitVec.add_right_neg, BitVec.zero_add]
      _ = _ := by ac_rfl
  have he18 : u.localRes 18 = (u2.w 18 - smallSigma1 (u2.w 16) - u2.w 11 - u2.w 2 - u2.w 3) -
      sigma0Difference (a4 + u2.w 3) := by
    have hw11_2 : u2.w 11 = u0.w 11 := by
      have ⟨_, h, _, _⟩ := r20_zeroCarry_j10_w10_pure_sigma_diff coeff initial target a1 a2 0#32 1#32 (by decide)
      simpa using h
    change u2.w 18 - (smallSigma1 (u2.w 16) + u.w 11 + smallSigma0 (u.w 3) + u2.w 2) = _
    rw [hw11, ← hw11_2, hw3]; unfold sigma0Difference
    exact he18_alg (u2.w 18) (smallSigma1 (u2.w 16)) (u2.w 11) (u2.w 2) (u2.w 3)
      (smallSigma0 (a4 + u2.w 3)) a4
  have he19_alg : ∀ (W19 S17 W12 S4 W3 A6 : Word),
      W19 - (S17 + (W12 - A6 + 1#32) + S4 + W3) =
      W19 - (S17 + (W12 - 1#32 + 1#32) + S4 + W3) - 1#32 + A6 := by
    intro W19 S17 W12 S4 W3 A6
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc W19 + (-S17 + (-W12 + A6 + -1#32) + -S4 + -W3)
        = (1#32 + -1#32) + (W19 + (-S17 + (-W12 + A6 + -1#32) + -S4 + -W3)) := by
            rw [BitVec.add_right_neg, BitVec.zero_add]
      _ = _ := by ac_rfl
  have he19 : u.localRes 19 = (r20ZeroCarryJ10 coeff initial target a1 a2 a4 1#32).localRes 19 - 1#32 + a6 := by
    let u1 := r20ZeroCarryJ10 coeff initial target a1 a2 a4 1#32
    change u1.w 19 - (smallSigma1 (u1.w 17) + u.w 12 + smallSigma0 (u1.w 4) + u1.w 3) =
      u1.w 19 - (smallSigma1 (u1.w 17) + u1.w 12 + smallSigma0 (u1.w 4) + u1.w 3) - 1#32 + a6
    rw [hw12, hw12_1]
    exact he19_alg (u1.w 19) (smallSigma1 (u1.w 17)) (u0.w 12) (smallSigma0 (u1.w 4)) (u1.w 3) a6
  have he16_1 : (r20ZeroCarryJ10 coeff initial target a1 a2 a4 1#32).localRes 16 =
      (u0.w 16 - smallSigma1 (u0.w 14) - u0.w 9 - u0.w 0 - u0.w 1 - 1#32) -
        sigma0Difference (a2 + u0.w 1) + a4 + 1#32 := by
    let u1 := r20ZeroCarryJ10 coeff initial target a1 a2 a4 1#32
    have hw1_1 : u1.w 1 = a2 + u0.w 1 := impliedWord_next_eq_add (coeff 1) (streamHistory u0.obs 1) a2
    change u0.w 16 - (smallSigma1 (u0.w 14) + u1.w 9 + smallSigma0 (u1.w 1) + u0.w 0) = _
    rw [hw9_1, hw1_1]; unfold sigma0Difference
    exact he16_alg (u0.w 16) (smallSigma1 (u0.w 14)) (u0.w 9) (u0.w 0) (u0.w 1)
      (smallSigma0 (a2 + u0.w 1)) a2 a4 1#32
  refine ⟨he16, he17, he18, he19, ?_⟩
  rw [he16, he19, he16_1]
  have hsub_alg : ∀ (P Q A6 : Word), (P + A6) - (Q - 1#32 + A6) = (P + 1#32) - Q := by
    intro P Q A6
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc P + A6 + (-Q + 1#32 + -A6) = (A6 + -A6) + (P + 1#32 + -Q) := by ac_rfl
      _ = P + 1#32 + -Q := by rw [BitVec.add_right_neg, BitVec.zero_add]
  exact hsub_alg _ _ a6

/-- Unpinning `a3` in `r20ZeroCarryJ10` (`a4` free) immediately injects `a4 ||| a3` into `W[9]`,
universally coupling `(a3, a4)` at **bit 0** in `E16` across ALL `2^{256}` IVs & targets! -/
theorem r20_j10_unpin_a3_couples_a3_a4_bit0 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a6 : Word) (hodd : a6.getLsbD 0 = true) :
    let base (a3 a4 : Word) : Unfrozen20 :=
      { r20ZeroCarryJ10 coeff initial target a1 a2 a4 a6 with a3 := a3 }
    (StepLeanFirstR20HigherCurves.mixedDiff2 (fun a3 a4 => (base a3 a4).localRes 16)
      0#32 1#32 0#32 1#32).getLsbD 0 = true := by
  intro base
  let u0 := r20ZeroCarryJ10 coeff initial target a1 a2 0#32 a6
  have he9 : 0xffffffff#32 + (u0.a9 - temp2 0xfffffffe#32 0xffffffff#32 a6) = 0xffffffff#32 := by
    change 0xffffffff#32 + (temp2 0xfffffffe#32 0xffffffff#32 1#32 - temp2 0xfffffffe#32 0xffffffff#32 a6) = _
    rw [temp2_neg2_allOnes_odd_nc a6 hodd, BitVec.sub_self, BitVec.add_zero]
  have hf9 : ∀ a4 : Word, a4 + (0xfffffffe#32 - temp2 0xffffffff#32 a6 0xffffffff#32) = a4 := fun a4 => by
    rw [temp2_allOnes_outer_nc a6, BitVec.sub_self, BitVec.add_zero]
  have hmaj_or : ∀ a4 a3 : Word, majority 0xffffffff#32 a4 a3 = (a4 ||| a3) := fun a4 a3 => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 := allOnes32_getLsbD i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, h1, Bool.true_and]
    cases a4.getLsbD i <;> cases a3.getLsbD i <;> rfl
  have hw9 : ∀ a3 a4 : Word, (base a3 a4).w 9 =
      (u0.a10 - temp2 u0.a9 0xfffffffe#32 0xffffffff#32 -
        (a2 + (a6 - bigSigma0 0xffffffff#32) + bigSigma1 0xffffffff#32 + coeff 9)) +
        (a4 ||| a3) - a4 := fun a3 a4 => by
    change impliedWord (coeff 9) ⟨u0.a9, 0xfffffffe#32, 0xffffffff#32, a6, 0xffffffff#32, a4, a3, a2⟩ u0.a10 = _
    have hch := choose_allOnes_left a4 (a3 + (0xffffffff#32 - temp2 a6 0xffffffff#32 a4))
    simp only [impliedWord, temp1Base, stateOf]
    rw [he9, hf9 a4, hch]
    simp only [temp2, hmaj_or a4 a3, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have hres : ∀ a3 a4 : Word, (base a3 a4).localRes 16 =
      (u0.w 16 - smallSigma1 (u0.w 14) -
        (u0.a10 - temp2 u0.a9 0xfffffffe#32 0xffffffff#32 -
          (a2 + (a6 - bigSigma0 0xffffffff#32) + bigSigma1 0xffffffff#32 + coeff 9)) -
        smallSigma0 (u0.w 1) - u0.w 0) + a4 - (a4 ||| a3) := fun a3 a4 => by
    change u0.w 16 - (smallSigma1 (u0.w 14) + (base a3 a4).w 9 + smallSigma0 (u0.w 1) + u0.w 0) = _
    rw [hw9 a3 a4]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have hmd : StepLeanFirstR20HigherCurves.mixedDiff2 (fun a3 a4 => (base a3 a4).localRes 16)
      0#32 1#32 0#32 1#32 = 1#32 := by
    unfold StepLeanFirstR20HigherCurves.mixedDiff2
    dsimp only
    rw [hres 0#32 0#32, hres 0#32 1#32, hres 1#32 0#32, hres 1#32 1#32]
    have halg : ∀ C : Word, (C + 1#32 - (1#32 ||| 1#32)) - (C + 0#32 - (0#32 ||| 1#32)) -
        (C + 1#32 - (1#32 ||| 0#32)) + (C + 0#32 - (0#32 ||| 0#32)) = 1#32 := by
      intro C
      have ho00 : (0#32 : Word) ||| 0#32 = 0#32 := by decide
      have ho10 : (1#32 : Word) ||| 0#32 = 1#32 := by decide
      have ho01 : (0#32 : Word) ||| 1#32 = 1#32 := by decide
      have ho11 : (1#32 : Word) ||| 1#32 = 1#32 := by decide
      rw [ho00, ho10, ho01, ho11, BitVec.add_zero, BitVec.sub_zero, BitVec.add_sub_cancel]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc C + (-C + 1#32) + -C + C = (C + -C) + (C + -C) + 1#32 := by ac_rfl
        _ = 1#32 := by simp only [BitVec.add_right_neg, BitVec.zero_add]
    exact halg _
  rw [hmd]; decide

/-- **NEW Shift `j = 11` Round-20 Zero-Carry Family (`r20ZeroCarryJ11`, `E18 ↔ sigmaDiff a7`)**:
`a4 = a6 = a8 = -1, a9 = -2, e10 = -1, e11 = a7, e12 = 0`, with free `(a1, a2, a3, a5, a7)`. -/
def r20ZeroCarryJ11 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a5 a7 : Word) : Unfrozen20 :=
  let a10 := temp2 0xfffffffe#32 0xffffffff#32 1#32
  let a11 := temp2 a10 0xfffffffe#32 0xffffffff#32
  let a12 := temp2 a11 a10 0xfffffffe#32 - 0xffffffff#32
  ⟨coeff, initial, target, a1, a2, a3, 0xffffffff#32, a5, 0xffffffff#32, a7, 0xffffffff#32,
    0xfffffffe#32, a10, a11, a12⟩

/-- **Shift `j = 11` Positive Collapse + Universal `E16` Obstruction**:
For ALL odd `a7`:
1. `W[11]` collapses to pure `const + sigmaDiff a7` (100% indep of `a5`), so `E18 ↔ sigmaDiff a7`!
2. `W[12]` is strictly linear `-a5` (100% indep of `a7`), so `E19` is exact `q0(a5)` indep of `a7`!
3. **HOWEVER**, `a7` universally survives in `E16` (`s1(W[14](x7 = -a7)) + W[9](x2 = a7)`) via Pattern 4! -/
theorem r20_j11_collapse_and_e16_wall (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a5 a7 : Word) (hodd : a7.getLsbD 0 = true) :
    let u := r20ZeroCarryJ11 coeff initial target a1 a2 a3 a5 a7
    let u0 := r20ZeroCarryJ11 coeff initial target a1 a2 a3 0#32 1#32
    u.w 11 = u0.w 11 + sigmaDiff a7 - sigmaDiff 1#32 ∧
    u.w 12 = u0.w 12 - a5 ∧
    ¬ IsConst (fun x => (r20ZeroCarryJ11 coeff initial target a1 a2 a3 a5 x).localRes 16) := by
  intro u u0
  let a10 := temp2 0xfffffffe#32 0xffffffff#32 1#32
  let a11 := temp2 a10 0xfffffffe#32 0xffffffff#32
  let a12 := temp2 a11 a10 0xfffffffe#32 - 0xffffffff#32
  have he10 : ∀ x : Word, x.getLsbD 0 = true →
      0xffffffff#32 + (a10 - temp2 0xfffffffe#32 0xffffffff#32 x) = 0xffffffff#32 := fun x hx => by
    rw [temp2_neg2_allOnes_odd_nc x hx]; simp [a10]
  have he11 : ∀ x : Word, x + (a11 - temp2 a10 0xfffffffe#32 0xffffffff#32) = x := fun x => by
    simp [a11]
  have he12 : 0xffffffff#32 + (a12 - temp2 a11 a10 0xfffffffe#32) = 0#32 := by
    simp only [a12, BitVec.sub_eq_add_neg]
    calc 0xffffffff#32 + (temp2 a11 a10 0xfffffffe#32 + -0xffffffff#32 + -temp2 a11 a10 0xfffffffe#32)
        = (0xffffffff#32 + -0xffffffff#32) + (temp2 a11 a10 0xfffffffe#32 + -temp2 a11 a10 0xfffffffe#32) := by ac_rfl
      _ = 0#32 := by simp only [BitVec.add_right_neg, BitVec.add_zero]
  have h11_eval : ∀ z5 z7 : Word, z7.getLsbD 0 = true →
      impliedWord (coeff 11) ⟨a11, a10, 0xfffffffe#32, 0xffffffff#32, z7, 0xffffffff#32, z5, 0xffffffff#32⟩ a12 =
        (a12 - temp2 a11 a10 0xfffffffe#32 - (0xffffffff#32 + 0xffffffff#32 + coeff 11)) + sigmaDiff z7 := by
    intro z5 z7 hz7
    have hg11 : z5 + (0xfffffffe#32 - temp2 0xffffffff#32 z7 0xffffffff#32) = z5 := by
      rw [temp2_allOnes_outer_nc z7, BitVec.sub_self, BitVec.add_zero]
    have hsplit : 0xffffffff#32 + (0xffffffff#32 - temp2 z7 0xffffffff#32 z5) =
        (0xffffffff#32 + (0xffffffff#32 - bigSigma0 z7)) - majority z7 0xffffffff#32 z5 := by
      simp only [temp2, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    have hre : ∀ A B C M D : Word, A - ((B - M) + (C + D)) = A - (B + C) + (M - D) := by
      intro A B C M D; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    simp only [impliedWord, temp1Base, stateOf]
    rw [he11 z7, he10 z7 hz7, hg11, hsplit,
      show bigSigma1 z7 + choose z7 0xffffffff#32 z5 + coeff 11 =
        (bigSigma1 z7 + coeff 11) + choose z7 0xffffffff#32 z5 by ac_rfl,
      hre, maj_allOnes_sub_choose_zero z5 z7, BitVec.add_zero]
    unfold sigmaDiff
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have h12_eval : ∀ z5 z7 : Word, z7.getLsbD 0 = true →
      impliedWord (coeff 12) ⟨a12, a11, a10, 0xfffffffe#32, 0xffffffff#32, z7, 0xffffffff#32, z5⟩
          (historyOf target).x7 =
        ((historyOf target).x7 - temp2 a12 a11 a10 - (bigSigma1 0#32 + 0xffffffff#32 + coeff 12)) - z5 := by
    intro z5 z7 hz7
    have hch0 : choose 0#32 z7 0xffffffff#32 = 0xffffffff#32 := by simp [choose]
    simp only [impliedWord, temp1Base, stateOf, he12, he11 z7, he10 z7 hz7, hch0,
      temp2_allOnes_outer_nc z7, BitVec.sub_self, BitVec.add_zero]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  refine ⟨?_, ?_, ?_⟩
  · change impliedWord (coeff 11) ⟨a11, a10, 0xfffffffe#32, 0xffffffff#32, a7, 0xffffffff#32, a5, 0xffffffff#32⟩ a12 =
      impliedWord (coeff 11) ⟨a11, a10, 0xfffffffe#32, 0xffffffff#32, 1#32, 0xffffffff#32, 0#32, 0xffffffff#32⟩ a12 +
        sigmaDiff a7 - sigmaDiff 1#32
    rw [h11_eval a5 a7 hodd, h11_eval 0#32 1#32 (by decide)]
    have hre : ∀ C D E : Word, C + D = C + E + D - E := fun C D E => by
      simp only [BitVec.sub_eq_add_neg]
      calc C + D = (E + -E) + (C + D) := by rw [BitVec.add_right_neg, BitVec.zero_add]
        _ = C + E + D + -E := by ac_rfl
    exact hre _ (sigmaDiff a7) (sigmaDiff 1#32)
  · change impliedWord (coeff 12) ⟨a12, a11, a10, 0xfffffffe#32, 0xffffffff#32, a7, 0xffffffff#32, a5⟩
        (historyOf target).x7 =
      impliedWord (coeff 12) ⟨a12, a11, a10, 0xfffffffe#32, 0xffffffff#32, 1#32, 0xffffffff#32, 0#32⟩
        (historyOf target).x7 - a5
    rw [h12_eval a5 a7 hodd, h12_eval 0#32 1#32 (by decide), BitVec.sub_zero]
  · exact (unfrozen20_direct_nonConst_cert (r20ZeroCarryJ11 coeff initial target a1 a2 a3 a5 0#32)).2.2.2.2.2.2.1.1

/-- **NEW Shift `j = 12` Round-20 Zero-Carry Family (`r20ZeroCarryJ12`, `E19 ↔ sigmaDiff a8`)**:
`a5 = a7 = a9 = -1, a10 = -2, e11 = -1, e12 = a8`, with free `(a1, a2, a3, a4, a6, a8)`. -/
def r20ZeroCarryJ12 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a6 a8 : Word) : Unfrozen20 :=
  let a11 := temp2 0xfffffffe#32 0xffffffff#32 1#32
  let a12 := temp2 a11 0xfffffffe#32 0xffffffff#32
  ⟨coeff, initial, target, a1, a2, a3, a4, 0xffffffff#32, a6, 0xffffffff#32, a8, 0xffffffff#32,
    0xfffffffe#32, a11, a12⟩

/-- **Shift `j = 12` Positive Collapse + Universal `E16` & `E17` Obstructions**:
For ALL odd `a8`, `W[12]` collapses to pure `const + sigmaDiff a8` (100% indep of `a6`), so
`E19 ↔ sigmaDiff a8` — **HOWEVER**, `a8` universally survives in BOTH `E16` (Pattern 5!) and `E17`
(Pattern 4: `s1(W[15](x7 = -a8)) + W[10](x2 = a8)`)! -/
theorem r20_j12_collapse_and_e16_e17_wall (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a6 a8 : Word) (hodd : a8.getLsbD 0 = true) :
    let u := r20ZeroCarryJ12 coeff initial target a1 a2 a3 a4 a6 a8
    let u0 := r20ZeroCarryJ12 coeff initial target a1 a2 a3 a4 0#32 1#32
    u.w 12 = u0.w 12 + sigmaDiff a8 - sigmaDiff 1#32 ∧
    ¬ IsConst (fun x => (r20ZeroCarryJ12 coeff initial target a1 a2 a3 a4 a6 x).localRes 16) ∧
    ¬ IsConst (fun x => (r20ZeroCarryJ12 coeff initial target a1 a2 a3 a4 a6 x).localRes 17) := by
  intro u u0
  let a11 := temp2 0xfffffffe#32 0xffffffff#32 1#32
  let a12 := temp2 a11 0xfffffffe#32 0xffffffff#32
  have he11 : ∀ x : Word, x.getLsbD 0 = true →
      0xffffffff#32 + (a11 - temp2 0xfffffffe#32 0xffffffff#32 x) = 0xffffffff#32 := fun x hx => by
    rw [temp2_neg2_allOnes_odd_nc x hx]; simp [a11]
  have he12 : ∀ x : Word, x + (a12 - temp2 a11 0xfffffffe#32 0xffffffff#32) = x := fun x => by
    simp [a12]
  have h12_eval : ∀ z6 z8 : Word, z8.getLsbD 0 = true →
      impliedWord (coeff 12) ⟨a12, a11, 0xfffffffe#32, 0xffffffff#32, z8, 0xffffffff#32, z6, 0xffffffff#32⟩
          (historyOf target).x7 =
        ((historyOf target).x7 - temp2 a12 a11 0xfffffffe#32 -
          (0xffffffff#32 + 0xffffffff#32 + coeff 12)) + sigmaDiff z8 := by
    intro z6 z8 hz8
    have hg12 : z6 + (0xfffffffe#32 - temp2 0xffffffff#32 z8 0xffffffff#32) = z6 := by
      rw [temp2_allOnes_outer_nc z8, BitVec.sub_self, BitVec.add_zero]
    have hsplit : 0xffffffff#32 + (0xffffffff#32 - temp2 z8 0xffffffff#32 z6) =
        (0xffffffff#32 + (0xffffffff#32 - bigSigma0 z8)) - majority z8 0xffffffff#32 z6 := by
      simp only [temp2, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    have hre : ∀ A B C M D : Word, A - ((B - M) + (C + D)) = A - (B + C) + (M - D) := by
      intro A B C M D; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    simp only [impliedWord, temp1Base, stateOf]
    rw [he12 z8, he11 z8 hz8, hg12, hsplit,
      show bigSigma1 z8 + choose z8 0xffffffff#32 z6 + coeff 12 =
        (bigSigma1 z8 + coeff 12) + choose z8 0xffffffff#32 z6 by ac_rfl,
      hre, maj_allOnes_sub_choose_zero z6 z8, BitVec.add_zero]
    unfold sigmaDiff
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  refine ⟨?_, ?_, ?_⟩
  · change impliedWord (coeff 12) ⟨a12, a11, 0xfffffffe#32, 0xffffffff#32, a8, 0xffffffff#32, a6, 0xffffffff#32⟩
        (historyOf target).x7 =
      impliedWord (coeff 12) ⟨a12, a11, 0xfffffffe#32, 0xffffffff#32, 1#32, 0xffffffff#32, 0#32, 0xffffffff#32⟩
        (historyOf target).x7 + sigmaDiff a8 - sigmaDiff 1#32
    rw [h12_eval a6 a8 hodd, h12_eval 0#32 1#32 (by decide)]
    have hre : ∀ C D E : Word, C + D = C + E + D - E := fun C D E => by
      simp only [BitVec.sub_eq_add_neg]
      calc C + D = (E + -E) + (C + D) := by rw [BitVec.add_right_neg, BitVec.zero_add]
        _ = C + E + D + -E := by ac_rfl
    exact hre _ (sigmaDiff a8) (sigmaDiff 1#32)
  · exact (unfrozen20_direct_nonConst_cert (r20ZeroCarryJ12 coeff initial target a1 a2 a3 a4 a6 0#32)).2.2.2.2.2.2.2.1.1
  · let ubase := r20ZeroCarryJ12 coeff initial target a1 a2 a3 a4 a6 0#32
    have heq : (fun x => (r20ZeroCarryJ12 coeff initial target a1 a2 a3 a4 a6 x).localRes 17) =
        (fun x => ubase.w 17 - ((smallSigma1 (impliedWord (coeff 15) { streamHistory ubase.obs 15 with x7 := 0#32 } (ubase.obs 23) - x) +
          impliedWord (coeff 10) { streamHistory ubase.obs 10 with x2 := x } a11) +
          smallSigma0 (ubase.w 2) + ubase.w 1)) := by
      funext x
      change ubase.w 17 - (smallSigma1 (impliedWord (coeff 15) { streamHistory ubase.obs 15 with x7 := x } (ubase.obs 23)) +
        impliedWord (coeff 10) { streamHistory ubase.obs 10 with x2 := x } a11 +
        smallSigma0 (ubase.w 2) + ubase.w 1) = _
      rw [impliedWord_x7_eq_sub]
    rw [heq]; exact nonConst_res_hi2 _ _ _ (stream_s1_d7_add_d2_nonConst _ _ _ _)

/-! ## Section 3 (Track 3): Non-Triangular Joint 2-Variable / 2-Equation Solvers & Universal Obstructions

Direct `BitVec 32` theorems on `base236`/`manifold236`, `curve246`, `r20ZeroCarryJ10`, and general
`Unfrozen20` (zero surrogate tables, across ALL `2^{256}` IVs and ALL `2^{256}` targets):

1. **Positive Discovery (`manifold236_w10_or_kill_collapse`)**: BOTH `c = 0xffffffff#32` AND the
   nontrivial alternating constant `c = 0xaaaaaaaa#32` satisfy `(c + c) - bigSigma0 c = 0xffffffff#32`.
   Setting `a10 = temp2 (a9Free c) c c` forces `g10 = ~~~z` and `e10 ||| g10 = z ||| ~~~z = 0xffffffff#32`
   identically, eliminating ALL `majority`, ALL `choose`, and ALL `|||` from `W[10]` on `base236`/`M236`
   and collapsing `W[10]` to pure additively separable `const - y + (bigSigma0 z + z - bigSigma1 z)`.
2. **Positive Non-Triangular Cancellation (`base236_e17_q0_y_and_e17_add_e18_cancels_linear_y`)**:
   On this `W[10]`-collapsed `base236` slice, `E17` collapses to `q0(y + W[2]_0)` + `-(S0(z)+z-S1(z))`,
   and **`E17 + E18` cancels the linear `±y` term identically** across all `(x, y, z)` while `z` still
   enters non-constantly via `-(bigSigma0 z + z - bigSigma1 z)`.
3. **Positive Structural Twin (`curve246_e18_indep_a6_and_q0_a4`)**:
   On `curve246`'s base trajectory (before solving `a4, a6`), `E18` is 100% independent of `a6` and
   collapses to exact `q0(a4 + W[3]_0)`, proving `curve246` (`a3 = ~~~c`) and `LinearA6_20` (`a3 = c`)
   are exact algebraic twins where `a3 = ~~~c` shifts `E16`'s linear variable onto `a4` (colliding with `E18`).
4. **Universal `E17 ± E18` Obstruction (`unfrozen20_e17_pm_e18_universal_obstruction`)**:
   Across ALL `u : Unfrozen20`, NEITHER `E17 - E18` nor `E17 + E18` cancels the shared word `W[2]`
   (leaving `-sigma0Difference(W[2])` vs `-(s0(W[2]) + W[2])`), BOTH flip **bit 13** under
   `a4 ↦ a4 ^^^ msb`, and BOTH flip **bit 6** under `a6 ↦ a6 ^^^ msb`.
5. **Universal Coupled `(E16 - E19, E18)` Obstruction on `r20ZeroCarryJ10` (`r20_j10_e16_sub_e19_a4_nonConst_universal`)**:
   Even after `E16 - E19` cancels `a6` identically, `a4` remains universally non-constant in `E16 - E19`
   (the linear `+2*a4` term is invariant under `0 ↦ msb`, exposing pure `s0(W[4](x0 = a4))` which
   contradicts `d0_msb_flip_bit6` via `inv_smallSigma0`), trapping `a4` in BOTH `E16 - E19` and `E18`!
-/

open StepLeanFirstR20Curve236Audit
  (base236 v16Of manifold236 base236_w10_exact_e10_or_g10 manifold236_solves_e16_and_e19)
open StepLeanFirstR20HigherCurves (edit236 curve236 curve236A3 curve236A6)
open WordRecurrences.Step20CrossSigmaAndLinearA6 (a9Free)

/-- **Exact `2*c - S0(c) = -1` Solutions & Bitwise Complement Identity**:
BOTH `c = 0xffffffff#32` AND the nontrivial alternating constant `c = 0xaaaaaaaa#32` satisfy
`(c + c) - bigSigma0 c = 0xffffffff#32`, and for every `z : Word`, `0xffffffff#32 - z = ~~~z`
and `(z ||| ~~~z) = 0xffffffff#32`. -/
theorem two_mul_sub_bigSigma0_solutions :
    ((0xffffffff#32 : Word) + 0xffffffff#32) - bigSigma0 0xffffffff#32 = 0xffffffff#32 ∧
    ((0xaaaaaaaa#32 : Word) + 0xaaaaaaaa#32) - bigSigma0 0xaaaaaaaa#32 = 0xffffffff#32 ∧
    (∀ z : Word, 0xffffffff#32 - z = ~~~z) ∧
    (∀ z : Word, (z ||| ~~~z) = 0xffffffff#32) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro z
    have hadd : z + ~~~z = 0xffffffff#32 := by
      apply BitVec.eq_of_toNat_eq
      have hlt : z.toNat < 2 ^ 32 := z.isLt
      have hnt : (~~~z).toNat = 2 ^ 32 - 1 - z.toNat := by
        rw [BitVec.toNat_not]
      rw [BitVec.toNat_add, hnt]
      have hsum : z.toNat + (2 ^ 32 - 1 - z.toNat) = 2 ^ 32 - 1 := by omega
      rw [hsum]; decide
    calc 0xffffffff#32 - z = (z + ~~~z) - z := by rw [hadd]
      _ = ~~~z := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  · intro z
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
      allOnes32_getLsbD i hi]
    cases z.getLsbD i <;> rfl

/-- **NEW Positive Collapse on `base236` / `M236` (`e10 ||| g10` Kill for `c ∈ {0xffffffff, 0xaaaaaaaa}`)**:
Whenever `(c + c) - bigSigma0 c = 0xffffffff#32` (satisfied by BOTH `c = 0xffffffff#32` and the
nontrivial alternating constant `c = 0xaaaaaaaa#32`!) and `a10 = temp2 (a9Free c) c c`,
`e10 = z` and `g10 = ~~~z`, so **`e10 ||| g10 = 0xffffffff#32` identically** for ALL `(a1, x, y, z)`
and ALL `2^{256}` `(initial, target)`!
Consequently `W[10]` eliminates ALL `majority`, ALL `choose`, AND ALL `|||` and collapses to the
pure additively separable form `(-(c + c) - coeff 10) - y + (bigSigma0 z + z - bigSigma1 z)`. -/
theorem manifold236_w10_or_kill_collapse (coeff : Nat → Word) (initial target : State)
    (c a1 x y z : Word) (hc : (c + c) - bigSigma0 c = 0xffffffff#32) :
    let a10 := temp2 (a9Free c) c c
    let u := base236 coeff initial target c a10 a1
    (edit236 u x y z).w 10 =
      (-(c + c) - coeff 10) - y + (bigSigma0 z + z - bigSigma1 z) := by
  intro a10 u
  have hw10 := base236_w10_exact_e10_or_g10 coeff initial target c a10 a1 x y z
  dsimp only at hw10
  have ha9 : u.a9 = a9Free c := by
    change 0xffffffff#32 - ~~~c + (bigSigma0 c + c) = 0xffffffff#32 + (bigSigma0 c + c) - ~~~c
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  have he10 : z + (a10 - temp2 u.a9 c c) = z := by
    rw [ha9]; simp only [a10, BitVec.sub_self, BitVec.add_zero]
  have hg10 : c + (c - (bigSigma0 c + z)) = ~~~z := by
    have hre : c + (c - (bigSigma0 c + z)) = ((c + c) - bigSigma0 c) - z := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rw [hre, hc]
    exact two_mul_sub_bigSigma0_solutions.2.2.1 z
  rw [hw10, he10, hg10, two_mul_sub_bigSigma0_solutions.2.2.2 z]
  have halg : ∀ (C K Y S0 Z S1 : Word),
      (0xffffffff#32 - C) - ((Y + (C - (S0 + Z))) + (S1 + 0xffffffff#32 + K)) =
      (-(C + C) - K) - Y + (S0 + Z - S1) := by
    intro C K Y S0 Z S1
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc 0xffffffff#32 + -C + (-Y + (-C + (S0 + Z)) + (-S1 + -0xffffffff#32 + -K))
        = (0xffffffff#32 + -0xffffffff#32) + ((-C + -C + -K) + -Y + (S0 + Z + -S1)) := by ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
  exact halg c (coeff 10) y (bigSigma0 z) z (bigSigma1 z)

private theorem impliedWord_kill_d5_e1_comp_local (k : Word) (h : History) (nxt z : Word)
    (he : h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3) = 0xffffffff#32) (h46 : h.x4 = ~~~h.x6) :
    impliedWord k { h with x5 := z } nxt = impliedWord k { h with x5 := 0#32 } nxt := by
  have hm : ∀ w : Word, majority h.x4 w h.x6 = w := fun w => by
    rw [h46]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      hi, decide_true, Bool.true_and]
    cases h.x6.getLsbD i <;> cases w.getLsbD i <;> rfl
  have heval : ∀ w : Word, impliedWord k { h with x5 := w } nxt =
      nxt - temp2 h.x0 h.x1 h.x2 -
        (h.x7 + (h.x3 - bigSigma0 h.x4) +
          (bigSigma1 0xffffffff#32 + (h.x1 - temp2 h.x2 h.x3 h.x4) + k)) := fun w => by
    simp only [impliedWord, temp1Base, stateOf]
    rw [he, choose_allOnes_left]
    have ht4 : temp2 h.x4 w h.x6 = bigSigma0 h.x4 + w := by simp only [temp2, hm w]
    rw [ht4]
    have halg : ∀ (A B C D E F W : Word),
        A - (B + (C - (D + W)) + (E + (W + F))) = A - (B + (C - D) + (E + F)) := by
      intro A B C D E F W
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc A + (-B + (-C + (D + W)) + (-E + (-W + -F)))
          = (W + -W) + (A + (-B + (-C + D) + (-E + -F))) := by ac_rfl
        _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
    have hre : bigSigma1 0xffffffff#32 + (w + (h.x1 - temp2 h.x2 h.x3 h.x4)) + k =
        (bigSigma1 0xffffffff#32 + k) + (w + (h.x1 - temp2 h.x2 h.x3 h.x4)) := by ac_rfl
    have hre2 : bigSigma1 0xffffffff#32 + (h.x1 - temp2 h.x2 h.x3 h.x4) + k =
        (bigSigma1 0xffffffff#32 + k) + (h.x1 - temp2 h.x2 h.x3 h.x4) := by ac_rfl
    rw [hre, hre2]
    exact halg _ _ _ _ _ _ w
  rw [heval z, heval 0#32]

/-- **NEW Non-Triangular `E17 + E18` Linear-`y` Cancellation on `W[10]`-Collapsed `base236`**:
On `edit236 (base236 coeff initial target c a10 a1) x y z` with `(c + c) - bigSigma0 c = 0xffffffff#32`
and `a10 = temp2 (a9Free c) c c`:
1. `E17` collapses to exact `q0(y + W[2]_0)` minus `(bigSigma0 z + z - bigSigma1 z)`!
2. `E18` is 100% independent of `z` and linear `-y` outside `-smallSigma0 (W[3](x, y))`!
3. **`E17 + E18` cancels the linear `±y` term identically**, collapsing to pure
   `const(x) - (bigSigma0 z + z - bigSigma1 z) - smallSigma0 (y + W[2]_0) - smallSigma0 (W[3](x, y))`!
4. Yet `E17 + E18` remains universally non-constant in `z` across ALL `2^{256}` `(initial, target)`! -/
theorem base236_e17_q0_y_and_e17_add_e18_cancels_linear_y (coeff : Nat → Word) (initial target : State)
    (c a1 x y z : Word) (hc : (c + c) - bigSigma0 c = 0xffffffff#32) :
    let a10 := temp2 (a9Free c) c c
    let u := base236 coeff initial target c a10 a1
    let u0 := edit236 u x 0#32 0#32
    let uy := edit236 u x y z
    uy.localRes 17 = (u0.w 17 - smallSigma1 (u0.w 15) - (-(c + c) - coeff 10) - u0.w 1 - u0.w 2) -
        sigma0Difference (y + u0.w 2) - (bigSigma0 z + z - bigSigma1 z) ∧
    uy.localRes 18 = (u0.w 18 - smallSigma1 (u0.w 16) - u0.w 11 - u0.w 2) -
        smallSigma0 (uy.w 3) - y ∧
    uy.localRes 17 + uy.localRes 18 =
        (u0.w 17 - smallSigma1 (u0.w 15) - (-(c + c) - coeff 10) - u0.w 1 +
         u0.w 18 - smallSigma1 (u0.w 16) - u0.w 11 - u0.w 2) -
        (bigSigma0 z + z - bigSigma1 z) - smallSigma0 (y + u0.w 2) - smallSigma0 (uy.w 3) ∧
    ¬ IsConst (fun z' => (edit236 u x y z').localRes 17 + (edit236 u x y z').localRes 18) := by
  intro a10 u u0 uy
  have hw10 := manifold236_w10_or_kill_collapse coeff initial target c a1 x y z hc
  dsimp only at hw10
  have hw2 : uy.w 2 = y + u0.w 2 := impliedWord_next_eq_add (coeff 2) (streamHistory u0.obs 2) y
  have hw11 : uy.w 11 = u0.w 11 := by
    have he11 : c + (u.a11 - temp2 a10 u.a9 c) = 0xffffffff#32 := by
      dsimp only [u, base236]
      rw [BitVec.add_sub_cancel, BitVec.add_comm, BitVec.sub_add_cancel]
    exact impliedWord_kill_d5_e1_comp_local (coeff 11)
      (streamHistory u0.obs 11) u.a12 z he11 (by change c = ~~~(~~~c); exact BitVec.not_not.symm)
  have he17_alg : ∀ (W17 S15 K10 W1 W2 S2 Y ZT : Word),
      W17 - (S15 + (K10 - Y + ZT) + S2 + W1) =
      (W17 - S15 - K10 - W1 - W2) - (S2 - (Y + W2)) - ZT := by
    intro W17 S15 K10 W1 W2 S2 Y ZT
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc W17 + (-S15 + (-K10 + Y + -ZT) + -S2 + -W1)
        = (W2 + -W2) + (W17 + (-S15 + (-K10 + Y + -ZT) + -S2 + -W1)) := by
            rw [BitVec.add_right_neg, BitVec.zero_add]
      _ = _ := by ac_rfl
  have he17 : uy.localRes 17 =
      (u0.w 17 - smallSigma1 (u0.w 15) - (-(c + c) - coeff 10) - u0.w 1 - u0.w 2) -
        sigma0Difference (y + u0.w 2) - (bigSigma0 z + z - bigSigma1 z) := by
    change u0.w 17 - (smallSigma1 (u0.w 15) + uy.w 10 + smallSigma0 (uy.w 2) + u0.w 1) = _
    rw [hw10, hw2]; unfold sigma0Difference
    exact he17_alg (u0.w 17) (smallSigma1 (u0.w 15)) (-(c + c) - coeff 10) (u0.w 1) (u0.w 2)
      (smallSigma0 (y + u0.w 2)) y (bigSigma0 z + z - bigSigma1 z)
  have he18_alg : ∀ (W18 S16 W11 S3 W2 Y : Word),
      W18 - (S16 + W11 + S3 + (Y + W2)) = (W18 - S16 - W11 - W2) - S3 - Y := by
    intro W18 S16 W11 S3 W2 Y
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have he18 : uy.localRes 18 =
      (u0.w 18 - smallSigma1 (u0.w 16) - u0.w 11 - u0.w 2) - smallSigma0 (uy.w 3) - y := by
    change u0.w 18 - (smallSigma1 (u0.w 16) + uy.w 11 + smallSigma0 (uy.w 3) + uy.w 2) = _
    rw [hw11, hw2]
    exact he18_alg (u0.w 18) (smallSigma1 (u0.w 16)) (u0.w 11) (smallSigma0 (uy.w 3)) (u0.w 2) y
  have hsum_alg : ∀ (W17 S15 K10 W1 W2 W18 S16 W11 S2 S3 Y ZT : Word),
      ((W17 - S15 - K10 - W1 - W2) - (S2 - (Y + W2)) - ZT) +
      ((W18 - S16 - W11 - W2) - S3 - Y) =
      (W17 - S15 - K10 - W1 + W18 - S16 - W11 - W2) - ZT - S2 - S3 := by
    intro W17 S15 K10 W1 W2 W18 S16 W11 S2 S3 Y ZT
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc (W17 + -S15 + -K10 + -W1 + -W2) + (-S2 + (Y + W2)) + -ZT +
          ((W18 + -S16 + -W11 + -W2) + -S3 + -Y)
        = (Y + -Y) + (W2 + -W2) +
          ((W17 + -S15 + -K10 + -W1 + W18 + -S16 + -W11 + -W2) + -ZT + -S2 + -S3) := by ac_rfl
      _ = _ := by simp only [BitVec.add_right_neg, BitVec.zero_add]
  have hsum : uy.localRes 17 + uy.localRes 18 =
      (u0.w 17 - smallSigma1 (u0.w 15) - (-(c + c) - coeff 10) - u0.w 1 +
       u0.w 18 - smallSigma1 (u0.w 16) - u0.w 11 - u0.w 2) -
      (bigSigma0 z + z - bigSigma1 z) - smallSigma0 (y + u0.w 2) - smallSigma0 (uy.w 3) := by
    rw [he17, he18]; unfold sigma0Difference
    exact hsum_alg (u0.w 17) (smallSigma1 (u0.w 15)) (-(c + c) - coeff 10) (u0.w 1) (u0.w 2)
      (u0.w 18) (smallSigma1 (u0.w 16)) (u0.w 11) (smallSigma0 (y + u0.w 2)) (smallSigma0 (uy.w 3))
      y (bigSigma0 z + z - bigSigma1 z)
  refine ⟨he17, he18, hsum, ?_⟩
  intro hconst
  have h17_z : ∀ z' : Word, (edit236 u x y z').localRes 17 + (edit236 u x y z').localRes 18 =
      (u0.w 17 - smallSigma1 (u0.w 15) - (-(c + c) - coeff 10) - u0.w 1 +
       u0.w 18 - smallSigma1 (u0.w 16) - u0.w 11 - u0.w 2) -
      (bigSigma0 z' + z' - bigSigma1 z') - smallSigma0 (y + u0.w 2) - smallSigma0 (uy.w 3) := by
    intro z'
    have hw10' := manifold236_w10_or_kill_collapse coeff initial target c a1 x y z' hc
    dsimp only at hw10'
    have hw2' : (edit236 u x y z').w 2 = y + u0.w 2 :=
      impliedWord_next_eq_add (coeff 2) (streamHistory u0.obs 2) y
    have hw3' : (edit236 u x y z').w 3 = uy.w 3 := rfl
    have hw11' : (edit236 u x y z').w 11 = u0.w 11 := by
      have he11 : c + (u.a11 - temp2 a10 u.a9 c) = 0xffffffff#32 := by
        dsimp only [u, base236]
        rw [BitVec.add_sub_cancel, BitVec.add_comm, BitVec.sub_add_cancel]
      exact impliedWord_kill_d5_e1_comp_local (coeff 11)
        (streamHistory u0.obs 11) u.a12 z' he11 (by change c = ~~~(~~~c); exact BitVec.not_not.symm)
    have h17' : (edit236 u x y z').localRes 17 =
        (u0.w 17 - smallSigma1 (u0.w 15) - (-(c + c) - coeff 10) - u0.w 1 - u0.w 2) -
          sigma0Difference (y + u0.w 2) - (bigSigma0 z' + z' - bigSigma1 z') := by
      change u0.w 17 - (smallSigma1 (u0.w 15) + (edit236 u x y z').w 10 +
        smallSigma0 ((edit236 u x y z').w 2) + u0.w 1) = _
      rw [hw10', hw2']; unfold sigma0Difference
      exact he17_alg _ _ _ _ _ _ _ _
    have h18' : (edit236 u x y z').localRes 18 =
        (u0.w 18 - smallSigma1 (u0.w 16) - u0.w 11 - u0.w 2) - smallSigma0 (uy.w 3) - y := by
      change u0.w 18 - (smallSigma1 (u0.w 16) + (edit236 u x y z').w 11 +
        smallSigma0 ((edit236 u x y z').w 3) + (edit236 u x y z').w 2) = _
      rw [hw11', hw3', hw2']
      exact he18_alg _ _ _ _ _ _
    rw [h17', h18']; unfold sigma0Difference
    exact hsum_alg _ _ _ _ _ _ _ _ _ _ _ _
  have heq := hconst 1#32 0#32
  dsimp only at heq
  rw [h17_z 1#32, h17_z 0#32] at heq
  have hcan : ∀ A B C X Y : Word, A - X - B - C = A - Y - B - C → X = Y := by
    intro A B C X Y h
    have h1 := congrArg (fun t => A - (t + C + B)) h
    have hcc : ∀ U : Word, A - ((A - U - B - C) + C + B) = U := fun U => by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc A + (-A + U + B + C + -C + -B) = (A + -A) + (B + -B) + (C + -C) + U := by ac_rfl
        _ = U := by simp only [BitVec.add_right_neg, BitVec.zero_add]
    simpa only [hcc] using h1
  have hz := hcan _ _ _ _ _ heq
  have hne : bigSigma0 1#32 + 1#32 - bigSigma1 1#32 ≠ bigSigma0 0#32 + 0#32 - bigSigma1 0#32 := by decide
  exact hne hz

/-- **Algebraic Twin Theorem (`curve246` vs `LinearA6_20`)**:
On `curve246`'s base trajectory `u0(c, a10, a1, a2)` with `a4 = x, a6 = y` (before pinning `a4, a6`):
- `E18` is **100% independent of `y` (`a6`)**, AND
- `E18` collapses to exact `q0` in `x` (`a4`): `C18 - sigma0Difference (x + u0.w 3)`.
Combined with `curve246`'s linear `E16 = E16_0 + x` and linear `E19 = E19_1 + y`, this proves
`curve246` (`a3 = ~~~c`) and `LinearA6_20` (`a3 = c`) are exact algebraic twins: flipping `a3` from `c`
to `~~~c` moves `E16`'s linear solver onto `a4`, colliding directly with `E18`'s `q0(a4)`! -/
theorem curve246_e18_indep_a6_and_q0_a4 (coeff : Nat → Word) (initial target : State)
    (c a10 a1 a2 x y : Word) :
    let a5 := ~~~c
    let a9 := 0xffffffff#32 - a5 + (bigSigma0 c + c)
    let a11 := 0xffffffff#32 - c + temp2 a10 a9 c
    let a12 := temp2 a11 a10 a9 - c
    let u0 : Unfrozen20 := ⟨coeff, initial, target, a1, a2, a5, 0#32, a5, 0#32, c, c, a9, a10, a11, a12⟩
    let u2 : Unfrozen20 := { u0 with a4 := x, a6 := y }
    u2.localRes 18 =
      (u0.w 18 - smallSigma1 (u0.w 16) - u0.w 11 - u0.w 2 - u0.w 3) -
        sigma0Difference (x + u0.w 3) := by
  intro a5 a9 a11 a12 u0 u2
  have he11 : c + (a11 - temp2 a10 a9 c) = 0xffffffff#32 := by
    simp only [a11]; rw [BitVec.add_sub_cancel, BitVec.add_comm, BitVec.sub_add_cancel]
  have hw11_y : ({ u0 with a4 := x, a6 := y } : Unfrozen20).w 11 =
      ({ u0 with a4 := x, a6 := 0#32 } : Unfrozen20).w 11 := by
    exact impliedWord_kill_d5_e1_comp_local (coeff 11)
      (streamHistory ({ u0 with a4 := x, a6 := 0#32 } : Unfrozen20).obs 11) a12 y he11
      (by change c = ~~~(~~~c); exact BitVec.not_not.symm)
  have hw11_x : ({ u0 with a4 := x, a6 := 0#32 } : Unfrozen20).w 11 = u0.w 11 - x :=
    impliedWord_x7_eq_sub (coeff 11) (streamHistory u0.obs 11) a12 x
  have hw11 : u2.w 11 = u0.w 11 - x := hw11_y.trans hw11_x
  have hw3 : u2.w 3 = x + u0.w 3 := impliedWord_next_eq_add (coeff 3) (streamHistory u0.obs 3) x
  have halg : ∀ (W18 S16 W11 W2 W3 S3 X : Word),
      W18 - (S16 + (W11 - X) + S3 + W2) =
      (W18 - S16 - W11 - W2 - W3) - (S3 - (X + W3)) := by
    intro W18 S16 W11 W2 W3 S3 X
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc W18 + (-S16 + (-W11 + X) + -S3 + -W2)
        = (W3 + -W3) + (W18 + (-S16 + (-W11 + X) + -S3 + -W2)) := by
            rw [BitVec.add_right_neg, BitVec.zero_add]
      _ = _ := by ac_rfl
  change u0.w 18 - (smallSigma1 (u0.w 16) + u2.w 11 + smallSigma0 (u2.w 3) + u0.w 2) = _
  rw [hw11, hw3]; unfold sigma0Difference
  exact halg (u0.w 18) (smallSigma1 (u0.w 16)) (u0.w 11) (u0.w 2) (u0.w 3)
    (smallSigma0 (x + u0.w 3)) x

/-- **Universal `E17 ± E18` Linear-Combination Obstruction Across ALL `Unfrozen20` (All `2^{256}` IVs & Targets)**:
1. Exact `W[2]` isolation: `E17 - E18` isolates the unique shared word `W[2]` as `-sigma0Difference (W[2])`,
   while `E17 + E18` isolates it as `-(smallSigma0 (W[2]) + W[2])` (NEITHER sign cancels `W[2]`!).
2. Under `a4 ↦ a4 ^^^ msb`: BOTH `E17 + E18` AND `E17 - E18` flip **bit 13** universally (so neither is
   constant in `a4`!).
3. Under `a6 ↦ a6 ^^^ msb`: BOTH `E17 + E18` AND `E17 - E18` flip **bit 6** universally (so neither is
   constant in `a6`!). -/
theorem unfrozen20_e17_pm_e18_universal_obstruction (u : Unfrozen20) :
    (u.localRes 17 - u.localRes 18 =
      (u.w 17 - smallSigma1 (u.w 15) - u.w 10 - u.w 1 -
       u.w 18 + smallSigma1 (u.w 16) + u.w 11 + smallSigma0 (u.w 3)) -
        sigma0Difference (u.w 2)) ∧
    (u.localRes 17 + u.localRes 18 =
      (u.w 17 - smallSigma1 (u.w 15) - u.w 10 - u.w 1 +
       u.w 18 - smallSigma1 (u.w 16) - u.w 11 - smallSigma0 (u.w 3)) -
        (smallSigma0 (u.w 2) + u.w 2)) ∧
    ((u.withA4 (u.a4 ^^^ 0x80000000#32)).localRes 17 +
        (u.withA4 (u.a4 ^^^ 0x80000000#32)).localRes 18).getLsbD 13 =
      !((u.localRes 17 + u.localRes 18).getLsbD 13) ∧
    ((u.withA4 (u.a4 ^^^ 0x80000000#32)).localRes 17 -
        (u.withA4 (u.a4 ^^^ 0x80000000#32)).localRes 18).getLsbD 13 =
      !((u.localRes 17 - u.localRes 18).getLsbD 13) ∧
    (({ u with a6 := u.a6 ^^^ 0x80000000#32 } : Unfrozen20).localRes 17 +
        ({ u with a6 := u.a6 ^^^ 0x80000000#32 } : Unfrozen20).localRes 18).getLsbD 6 =
      !((u.localRes 17 + u.localRes 18).getLsbD 6) ∧
    (({ u with a6 := u.a6 ^^^ 0x80000000#32 } : Unfrozen20).localRes 17 -
        ({ u with a6 := u.a6 ^^^ 0x80000000#32 } : Unfrozen20).localRes 18).getLsbD 6 =
      !((u.localRes 17 - u.localRes 18).getLsbD 6) := by
  have hsub_alg : ∀ (W17 S15 W10 S2 W1 W18 S16 W11 S3 W2 : Word),
      (W17 - (S15 + W10 + S2 + W1)) - (W18 - (S16 + W11 + S3 + W2)) =
      (W17 - S15 - W10 - W1 - W18 + S16 + W11 + S3) - (S2 - W2) := by
    intro W17 S15 W10 S2 W1 W18 S16 W11 S3 W2
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have hadd_alg : ∀ (W17 S15 W10 S2 W1 W18 S16 W11 S3 W2 : Word),
      (W17 - (S15 + W10 + S2 + W1)) + (W18 - (S16 + W11 + S3 + W2)) =
      (W17 - S15 - W10 - W1 + W18 - S16 - W11 - S3) - (S2 + W2) := by
    intro W17 S15 W10 S2 W1 W18 S16 W11 S3 W2
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have hsub_w2 : u.localRes 17 - u.localRes 18 =
      (u.w 17 - smallSigma1 (u.w 15) - u.w 10 - u.w 1 -
       u.w 18 + smallSigma1 (u.w 16) + u.w 11 + smallSigma0 (u.w 3)) -
        sigma0Difference (u.w 2) := by
    unfold Unfrozen20.localRes sigma0Difference
    exact hsub_alg _ _ _ _ _ _ _ _ _ _
  have hadd_w2 : u.localRes 17 + u.localRes 18 =
      (u.w 17 - smallSigma1 (u.w 15) - u.w 10 - u.w 1 +
       u.w 18 - smallSigma1 (u.w 16) - u.w 11 - smallSigma0 (u.w 3)) -
        (smallSigma0 (u.w 2) + u.w 2) := by
    unfold Unfrozen20.localRes
    exact hadd_alg _ _ _ _ _ _ _ _ _ _
  -- Part 2: a4 ↦ a4 ^^^ msb flips bit 13 in E18 (agrees on 0..12) while E17 agrees on 0..30 (lowEq 31)!
  let u4 := u.withA4 (u.a4 ^^^ 0x80000000#32)
  have he17_a4_low31 : lowEq 31 (u.localRes 17) (u4.localRes 17) := by
    have hw10_low31 : lowEq 31 (u.w 10) (u4.w 10) :=
      impliedWord_x6_msb_low31 (u.coeff 10) (streamHistory u.obs 10) u.a11 u.a4
    change lowEq 31
      (u.w 17 - (smallSigma1 (u.w 15) + u.w 10 + smallSigma0 (u.w 2) + u.w 1))
      (u.w 17 - (smallSigma1 (u.w 15) + u4.w 10 + smallSigma0 (u.w 2) + u.w 1))
    exact lowEq_sub (by decide) (lowEq_refl 31 _)
      (lowEq_add (by decide) (lowEq_add (by decide)
        (lowEq_add (by decide) (lowEq_refl 31 _) hw10_low31) (lowEq_refl 31 _)) (lowEq_refl 31 _))
  have hs0_msb : smallSigma0 0x80000000#32 = 0x11002000#32 := by decide
  have hw3_msb : u4.w 3 = u.w 3 ^^^ 0x80000000#32 := by
    have h1 := impliedWord_next_eq_add (u.coeff 3) (streamHistory u.obs 3) (u.a4 ^^^ 0x80000000#32)
    have h2 := impliedWord_next_eq_add (u.coeff 3) (streamHistory u.obs 3) u.a4
    change impliedWord (u.coeff 3) (streamHistory u.obs 3) (u.a4 ^^^ 0x80000000#32) =
      impliedWord (u.coeff 3) (streamHistory u.obs 3) u.a4 ^^^ 0x80000000#32
    rw [h1, h2, add_msb_left]
  have hs0_w3 : smallSigma0 (u4.w 3) = smallSigma0 (u.w 3) ^^^ 0x11002000#32 := by
    rw [hw3_msb, smallSigma0_xor, hs0_msb]
  have hs0_low13 : lowEq 13 (smallSigma0 (u.w 3)) (smallSigma0 (u4.w 3)) := by
    rw [hs0_w3]; intro i hi
    have h0b : (0x11002000#32 : Word).getLsbD i = false := by
      have hall : ∀ j : Fin 13, (0x11002000#32 : Word).getLsbD j.val = false := by decide
      exact hall ⟨i, hi⟩
    simp [BitVec.getLsbD_xor, h0b]
  have hs0_flip13 : (smallSigma0 (u4.w 3)).getLsbD 13 = !((smallSigma0 (u.w 3)).getLsbD 13) := by
    rw [hs0_w3, BitVec.getLsbD_xor, show (0x11002000#32 : Word).getLsbD 13 = true by decide,
      Bool.xor_true]
  have hw11_low31 : lowEq 31 (u.w 11) (u4.w 11) := by
    have h1 := impliedWord_x7_eq_sub (u.coeff 11) (streamHistory u.obs 11) u.a12 (u.a4 ^^^ 0x80000000#32)
    have h2 := impliedWord_x7_eq_sub (u.coeff 11) (streamHistory u.obs 11) u.a12 u.a4
    change lowEq 31 (impliedWord (u.coeff 11) { streamHistory u.obs 11 with x7 := u.a4 } u.a12)
      (impliedWord (u.coeff 11) { streamHistory u.obs 11 with x7 := u.a4 ^^^ 0x80000000#32 } u.a12)
    rw [h1, h2, sub_msb_right]
    intro i hi
    rw [BitVec.getLsbD_xor, msb_low_false hi, Bool.xor_false]
  have he18_a4_split : ∀ (z11 z3 : Word),
      u.w 18 - (smallSigma1 (u.w 16) + z11 + z3 + u.w 2) =
      (u.w 18 - smallSigma1 (u.w 16) - z11 - u.w 2) - z3 := by
    intro z11 z3; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have he18_a4_base_low31 : lowEq 31
      (u.w 18 - smallSigma1 (u.w 16) - u.w 11 - u.w 2)
      (u.w 18 - smallSigma1 (u.w 16) - u4.w 11 - u.w 2) :=
    lowEq_sub (by decide) (lowEq_sub (by decide) (lowEq_refl 31 _) hw11_low31) (lowEq_refl 31 _)
  have he18_a4_low13 : lowEq 13 (u.localRes 18) (u4.localRes 18) := by
    change lowEq 13 (u.w 18 - (smallSigma1 (u.w 16) + u.w 11 + smallSigma0 (u.w 3) + u.w 2))
      (u.w 18 - (smallSigma1 (u.w 16) + u4.w 11 + smallSigma0 (u4.w 3) + u.w 2))
    rw [he18_a4_split, he18_a4_split]
    exact lowEq_sub (by decide) (fun i hi => he18_a4_base_low31 i (by omega)) hs0_low13
  have he18_a4_flip13 : (u4.localRes 18).getLsbD 13 = !((u.localRes 18).getLsbD 13) := by
    change (u.w 18 - (smallSigma1 (u.w 16) + u4.w 11 + smallSigma0 (u4.w 3) + u.w 2)).getLsbD 13 =
      !((u.w 18 - (smallSigma1 (u.w 16) + u.w 11 + smallSigma0 (u.w 3) + u.w 2)).getLsbD 13)
    rw [he18_a4_split, he18_a4_split]
    exact (StepLeanFirstImpliedWord.sub_flip_right_at _ _ _ _ 13 (by decide)
      (fun i hi => (he18_a4_base_low31 i (by omega)).symm)
      (fun i hi => (hs0_low13 i hi).symm) hs0_flip13).2
  have hadd_a4_flip13 : (u4.localRes 17 + u4.localRes 18).getLsbD 13 =
      !((u.localRes 17 + u.localRes 18).getLsbD 13) := by
    rw [BitVec.add_comm (u4.localRes 17) _, BitVec.add_comm (u.localRes 17) _]
    exact (StepLeanFirstImpliedWord.add_flip_left_at (u.localRes 18) (u4.localRes 18)
      (u.localRes 17) (u4.localRes 17) 13 (by decide)
      (fun i hi => (he18_a4_low13 i hi).symm) he18_a4_flip13
      (fun i hi => (he17_a4_low31 i (by omega)).symm)).2
  have hsub_a4_flip13 : (u4.localRes 17 - u4.localRes 18).getLsbD 13 =
      !((u.localRes 17 - u.localRes 18).getLsbD 13) :=
    (StepLeanFirstImpliedWord.sub_flip_right_at (u.localRes 17) (u4.localRes 17)
      (u.localRes 18) (u4.localRes 18) 13 (by decide)
      (fun i hi => (he17_a4_low31 i (by omega)).symm)
      (fun i hi => (he18_a4_low13 i hi).symm) he18_a4_flip13).2
  -- Part 3: a6 ↦ a6 ^^^ msb flips bit 6 in E17 (agrees on 0..5) while E18 agrees on 0..30 (lowEq 31)!
  let u6 : Unfrozen20 := { u with a6 := u.a6 ^^^ 0x80000000#32 }
  have he18_a6_low31 : lowEq 31 (u.localRes 18) (u6.localRes 18) := by
    have hw11_a6_low31 : lowEq 31 (u.w 11) (u6.w 11) :=
      impliedWord_x5_msb_low31 (u.coeff 11) (streamHistory u.obs 11) u.a12 u.a6
    change lowEq 31
      (u.w 18 - (smallSigma1 (u.w 16) + u.w 11 + smallSigma0 (u.w 3) + u.w 2))
      (u.w 18 - (smallSigma1 (u.w 16) + u6.w 11 + smallSigma0 (u.w 3) + u.w 2))
    exact lowEq_sub (by decide) (lowEq_refl 31 _)
      (lowEq_add (by decide) (lowEq_add (by decide)
        (lowEq_add (by decide) (lowEq_refl 31 _) hw11_a6_low31) (lowEq_refl 31 _)) (lowEq_refl 31 _))
  have ⟨hw10_low6, hw10_flip6⟩ := d4_msb_flip_bit6 (u.coeff 10) (streamHistory u.obs 10) u.a11 u.a6
  have he17_a6_split : ∀ z10 : Word,
      u.w 17 - (smallSigma1 (u.w 15) + z10 + smallSigma0 (u.w 2) + u.w 1) =
      (u.w 17 - smallSigma1 (u.w 15) - smallSigma0 (u.w 2) - u.w 1) - z10 := by
    intro z10; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have he17_a6_low6 : lowEq 6 (u.localRes 17) (u6.localRes 17) := by
    change lowEq 6 (u.w 17 - (smallSigma1 (u.w 15) + u.w 10 + smallSigma0 (u.w 2) + u.w 1))
      (u.w 17 - (smallSigma1 (u.w 15) + u6.w 10 + smallSigma0 (u.w 2) + u.w 1))
    rw [he17_a6_split, he17_a6_split]
    exact lowEq_sub (by decide) (lowEq_refl 6 _) (fun i hi => (hw10_low6 i hi).symm)
  have he17_a6_flip6 : (u6.localRes 17).getLsbD 6 = !((u.localRes 17).getLsbD 6) := by
    change (u.w 17 - (smallSigma1 (u.w 15) + u6.w 10 + smallSigma0 (u.w 2) + u.w 1)).getLsbD 6 =
      !((u.w 17 - (smallSigma1 (u.w 15) + u.w 10 + smallSigma0 (u.w 2) + u.w 1)).getLsbD 6)
    rw [he17_a6_split, he17_a6_split]
    exact (StepLeanFirstImpliedWord.sub_flip_right_at _ _ _ _ 6 (by decide)
      (fun _ _ => rfl) hw10_low6 hw10_flip6).2
  have hadd_a6_flip6 : (u6.localRes 17 + u6.localRes 18).getLsbD 6 =
      !((u.localRes 17 + u.localRes 18).getLsbD 6) :=
    (StepLeanFirstImpliedWord.add_flip_left_at (u.localRes 17) (u6.localRes 17)
      (u.localRes 18) (u6.localRes 18) 6 (by decide)
      (fun i hi => (he17_a6_low6 i hi).symm) he17_a6_flip6
      (fun i hi => (he18_a6_low31 i (by omega)).symm)).2
  have hsub_a6_flip6 : (u6.localRes 17 - u6.localRes 18).getLsbD 6 =
      !((u.localRes 17 - u.localRes 18).getLsbD 6) := by
    have hneg_low31 : lowEq 31 (-u.localRes 18) (-u6.localRes 18) := by
      have h0 : ∀ x : Word, -x = 0#32 - x := fun x => (BitVec.zero_sub x).symm
      rw [h0, h0]
      exact lowEq_sub (by decide) (lowEq_refl 31 _) he18_a6_low31
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
    exact (StepLeanFirstImpliedWord.add_flip_left_at (u.localRes 17) (u6.localRes 17)
      (-u.localRes 18) (-u6.localRes 18) 6 (by decide)
      (fun i hi => (he17_a6_low6 i hi).symm) he17_a6_flip6
      (fun i hi => (hneg_low31 i (by omega)).symm)).2
  exact ⟨hsub_w2, hadd_w2, hadd_a4_flip13, hsub_a4_flip13, hadd_a6_flip6, hsub_a6_flip6⟩

/-- **Universal Coupled `(E16 - E19, E18)` Obstruction on `r20ZeroCarryJ10` (All `2^{256}` IVs & Targets)**:
Even though `E16 - E19` eliminates `a6` identically (`r20_j10_all4_exact_and_e16_sub_e19_indep_a6`),
`a4` STILL universally survives in `E16 - E19`: the linear `+2*a4` term is 100% invariant under
`0 ↦ 0x80000000#32` (`msb + msb = 0`), leaving pure `smallSigma0 (W[4](x0 = a4))`, which contradicts
`d0_msb_flip_bit6` via `inv_smallSigma0`! Thus eliminating `a6` still leaves `a4` non-constantly
trapped in BOTH `E16 - E19` and `E18` (`q0(a4)`). -/
theorem r20_j10_e16_sub_e19_a4_nonConst_universal (coeff : Nat → Word) (initial target : State)
    (a1 a2 a6 : Word) (hodd : a6.getLsbD 0 = true) :
    ¬ IsConst (fun a4 : Word =>
      (r20ZeroCarryJ10 coeff initial target a1 a2 a4 a6).localRes 16 -
      (r20ZeroCarryJ10 coeff initial target a1 a2 a4 a6).localRes 19) := by
  intro hc
  have h0m : (0#32 : Word) ^^^ 0x80000000#32 = 0x80000000#32 := by decide
  have heq := hc 0x80000000#32 0#32
  dsimp only at heq
  let u (a4 : Word) := r20ZeroCarryJ10 coeff initial target a1 a2 a4 a6
  let u0 := r20ZeroCarryJ10 coeff initial target a1 a2 0#32 a6
  -- Express (u a4).localRes 16 - (u a4).localRes 19 = const + (a4 + a4) + smallSigma0 (W[4](x0 = a4))!
  have hexpr : ∀ a4 : Word, (u a4).localRes 16 - (u a4).localRes 19 =
      (u0.localRes 16 - u0.w 19 + smallSigma1 (u0.w 17) + u0.w 12 + u0.w 3) +
      (a4 + a4) + smallSigma0 (impliedWord (coeff 4) { streamHistory u0.obs 4 with x0 := a4 } 0xffffffff#32) := by
    intro a4
    have h16 := (r20_j10_all4_exact_and_e16_sub_e19_indep_a6 coeff initial target a1 a2 a4 a6 hodd).1
    have h16_0 := (r20_j10_all4_exact_and_e16_sub_e19_indep_a6 coeff initial target a1 a2 0#32 a6 hodd).1
    have h16_shift : (u a4).localRes 16 = u0.localRes 16 + a4 := by
      change (r20ZeroCarryJ10 coeff initial target a1 a2 a4 a6).localRes 16 =
        (r20ZeroCarryJ10 coeff initial target a1 a2 0#32 a6).localRes 16 + a4
      rw [h16, h16_0]
      have halg : ∀ P A4 A6 : Word, P + A4 + A6 = P + 0#32 + A6 + A4 := fun P A4 A6 => by
        rw [BitVec.add_zero]; ac_rfl
      exact halg _ a4 a6
    have hw12_eq : (u a4).w 12 = u0.w 12 := by
      have h1 := (r20_zeroCarry_j10_w10_pure_sigma_diff coeff initial target a1 a2 a4 a6 hodd).2.2.1
      have h2 := (r20_zeroCarry_j10_w10_pure_sigma_diff coeff initial target a1 a2 0#32 a6 hodd).2.2.1
      exact h1.trans h2.symm
    have hw3_eq : (u a4).w 3 = a4 + u0.w 3 :=
      impliedWord_next_eq_add (coeff 3) (streamHistory u0.obs 3) a4
    have h19 : (u a4).localRes 19 =
        u0.w 19 - (smallSigma1 (u0.w 17) + u0.w 12 +
          smallSigma0 (impliedWord (coeff 4) { streamHistory u0.obs 4 with x0 := a4 } 0xffffffff#32) +
          (a4 + u0.w 3)) := by
      change u0.w 19 - (smallSigma1 (u0.w 17) + (u a4).w 12 +
        smallSigma0 (impliedWord (coeff 4) { streamHistory u0.obs 4 with x0 := a4 } 0xffffffff#32) +
        (u a4).w 3) = _
      rw [hw12_eq, hw3_eq]
    rw [h16_shift, h19]
    have halg : ∀ (R16 W19 S17 W12 S4 W3 A4 : Word),
        (R16 + A4) - (W19 - (S17 + W12 + S4 + (A4 + W3))) =
        (R16 - W19 + S17 + W12 + W3) + (A4 + A4) + S4 := by
      intro R16 W19 S17 W12 S4 W3 A4
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    exact halg _ _ _ _ _ _ _
  change (u 0x80000000#32).localRes 16 - (u 0x80000000#32).localRes 19 =
    (u 0#32).localRes 16 - (u 0#32).localRes 19 at heq
  rw [hexpr 0x80000000#32, hexpr 0#32] at heq
  have h2msb : (0x80000000#32 : Word) + 0x80000000#32 = 0#32 + 0#32 := by decide
  rw [h2msb] at heq
  have hs0_eq : smallSigma0 (impliedWord (coeff 4) { streamHistory u0.obs 4 with x0 := 0x80000000#32 } 0xffffffff#32) =
      smallSigma0 (impliedWord (coeff 4) { streamHistory u0.obs 4 with x0 := 0#32 } 0xffffffff#32) := by
    have hcan : ∀ C X Y : Word, C + X = C + Y → X = Y := fun C X Y h => by
      have h1 := congrArg (fun t => -C + t) h
      simpa only [← BitVec.add_assoc, BitVec.add_left_neg, BitVec.zero_add] using h1
    exact hcan _ _ _ heq
  have hw4_eq := congrArg smallSigma0Inv hs0_eq
  rw [inv_smallSigma0, inv_smallSigma0] at hw4_eq
  have ⟨_, hflip6⟩ := d0_msb_flip_bit6 (coeff 4) (streamHistory u0.obs 4) 0xffffffff#32 0#32
  rw [h0m] at hflip6
  have hb6 := congrArg (fun w : Word => w.getLsbD 6) hw4_eq
  change (StepLeanFirstImpliedWord.sliceX0 (coeff 4) (streamHistory u0.obs 4) 0xffffffff#32 0x80000000#32).getLsbD 6 =
    (StepLeanFirstImpliedWord.sliceX0 (coeff 4) (streamHistory u0.obs 4) 0xffffffff#32 0#32).getLsbD 6 at hb6
  rw [hflip6] at hb6
  cases (StepLeanFirstImpliedWord.sliceX0 (coeff 4) (streamHistory u0.obs 4) 0xffffffff#32 0#32).getLsbD 6 <;> simp at hb6

end WordRecurrences.StepLeanFirstR20OneCarryAndNonTri
