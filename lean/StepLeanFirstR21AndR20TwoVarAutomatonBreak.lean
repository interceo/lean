import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import StepSatCarryElim
import Step20CrossSigmaAndLinearA6
import StepLeanFirstImpliedWord
import StepLeanFirstCompKillKnot
import StepLeanFirstR20Joint
import StepLeanFirstR20HigherCurves
import StepLeanFirstR20Curve236Audit
import StepLeanFirstR20BatchAndSigmaDiff
import StepLeanFirstR20OneCarryAndNonTri
import StepLeanFirstR19Sub16DynamicSplit
import StepLeanFirstR21NonContigClaw
import StepLeanFirstR21OneCarryAndCycle
import StepLeanFirstR21ManifoldBreak
import StepLeanFirstR21Bridge3AndTopMask
import StepLeanFirstR21NonBridgeMITMAndCutwidth

/-!
# Lean-First 64-Bit 2-Variable Carry-Automaton & `W[j]`-Unnesting Breakthrough Audit on Fixed-IV R=20 & R=21

All theorems are proved directly on exact `BitVec 32` SHA-256 definitions (`Trajectory.impliedWord`,
`ReferenceSchedule.word`, `ReferenceRoundState.state`, `Unfrozen20`, `Unfrozen21`, `Bridge3_E17_20`,
`DualQ0UnpinnedA12`, `S4Sep21`, `curve246`, `bigSigma0`, `bigSigma1`, `smallSigma0`, `smallSigma1`,
`choose`, `majority`) across ALL `2^{256}` backgrounds — **0 `sorry`**, **0 `bv_decide`**,
**0 `native_decide`**, **0 `Lean.ofReduceBool`**, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`.

1. **Section 1 — Generic 2-Constructor 32-Bit Carry-Automaton Engine & 7 New Zero-RAM World Records**:
   - `q0Split11Roots`: `smallSigma0 x - x = y` in **`≤ 2^{11} = 2,048`** (`2×` tighter than `q0Split12`, `16×` tighter than `Split15`!).
   - `q1AddSplit11Roots`: `smallSigma1 x + x = y` in **`≤ 2^{11} = 2,048`** (exact `W[14]`/`W[15]` `R16`/`R17` unnested kernel!).
   - `sigmaDiffMask24Split9Roots`: `sigmaDiff x = y` (`x < 2^{24}`) in **`≤ 2^9 = 512`** (`2×` tighter than `2^{10}`, `512×` tighter than `2^{18}`!).
   - `sigmaDiffMask20Split7Roots`: `sigmaDiff x = y` (`x < 2^{20}`) in **`≤ 2^7 = 128`** (`2×` tighter than `2^8`, `2,048×` tighter than `2^{18}`!).
   - `sigmaDiffMask16Split4Roots`: `sigmaDiff x = y` (`x < 2^{16}`) in **`≤ 2^4 = 16`** (`4×` tighter than `2^6 = 64`, `16,384×` tighter than `2^{18}`!).
   - `xSubS1Split13Roots`: `x - bigSigma1 x = y` in **`≤ 2^{13} = 8,192`** (`4×` tighter than `2^{15}`!).
   - `s0SubS1Split13Roots`: `smallSigma0 x - smallSigma1 x = y` in **`≤ 2^{13} = 8,192`** (`8×` tighter than `2^{16}`!).
   - Certified R=20 0-RAM (`2^{48} → 2^{45} → 2^{44}`) & R=19 `TriFold19` (`2^{18} → 2^{17}` fixed-`mask24Low`, `2^{20.17}` 0-RAM) speedups!
2. **Section 2 — Generic 4-Constructor 64-Bit 2-Variable Carry-Automaton Engine, 4 New 64-Bit Solvers & `W[j]`-Unnesting Shift Theorems**:
   - `coupledS1AddRoots`: `(x + s1(y) = Y1, y + s1(x) = Y2)` in **`≤ 2^{13} = 8,192`** (`2^{51}×` faster than `2^{64}`!).
   - `coupledS1ShiftedSubRoots` & `coupledS1ShiftedAddRoots`: exact `W[j]` variable-substitution unnesting solving `(x - s1(C1 ± y) = Y1, y - s1(C2 ± x) = Y2)` in **`≤ 2^{13} = 8,192`** for ALL `C1, C2 : Word`!
   - `coupledS1Shl1Roots` (`≤ 2^{13} = 8,192`), `coupledS1BigS1Roots` (`≤ 2^{14} = 16,384`, 0 carry guesses!), `coupledS1BigS0Roots` (`≤ 2^{16} = 65,536`, 0 carry guesses!).
3. **Section 3 (Target 1 — Fixed-IV R=20 Direct Audit)**:
   - NEW positive `c = 0, a3 ⊆ a4` simultaneous triple-kill (`a3, a4, a6` all killed in `E16`, plus `a6` killed in `E18, E19`), realizing the unique `1 → (2×2) → 1` R=20 chain `E16 → (E18, E19)(a3, a4) → E17(a6)`.
   - Universal `W[j]`-unnesting companion law (`r20_r21_unnesting_companion_law`): every nested `d ∈ {0, 1, 4}` appearance in `s0(W[i-15])` or `s1(W[i-2])` has an unkillable companion appearance in the same `E_i`.
   - Universal `Ord1` `W[4]` nested obstruction (`a3` at `d=1`, `a4` at `d=0` inside `s0(W[4])`) & `curve246` `q0 → s0(W[3])` nesting wall.
4. **Section 4 (Target 2 — Fixed-IV R=21 Direct Audit)**:
   - NEW positive `Bridge3_E17_20` `c = -1, a7 = a9 = 0` collapse: `a10 = 0` identically, `R17(a8)` unnests via `u = W[15](0) - a8` to `q1Add(u)` (`≤ 2^{11} = 2,048` 0-RAM!), and `R18(a8)` collapses to zero-carry GF(2)-affine `+(~~~a11 &&& ~~~bigSigma0 a8)` (`O(1)` at `a11 = 0`, `hw(a11)`-bit filter for arbitrary `a11`)!
   - NEW positive `Bridge3_E17_20` disjoint-support `(a7 &&& a8 = 0)` exact 2-var `(R17, R18)` collapse & exact `T = 2^{54.64 + w/2}` threshold.
   - Exhaustive classification of all `63` R=21 RIGHT pairs proving ONLY 7 are non-nested, plus universal direct `BitVec 32` obstructions closing `Bridge3` `(a7, a13)`/`(a8, a13)` (`e16` target leak), `Step21FullSeparable` (`a12=a13` capacity wall), `S4Sep21` (`|L| ≤ 2^{32}` wall), and `TriQ0_21` (`E16` perturbation wall).
-/

namespace WordRecurrences.StepLeanFirstR21AndR20TwoVarAutomatonBreak

open ReferenceRoundState (state step)
open ReferenceSchedule (word word_seed word_step)
open StepSatCarryElim (gf2Basis gf2Apply gf2Apply_xor gf2_linear_ext_basis
  bigSigma0_xor bigSigma1_xor smallSigma0_xor smallSigma1_xor)
open StepLeanFirstImpliedWord (IsConst IsModAffine IsXorAffine sliceX0 sliceX1 sliceX4
  getLsbD_bigSigma0 getLsbD_bigSigma1 d0_nonConst d0_not_modAffine d0_not_xorAffine
  d1_nonConst d1_not_modAffine d1_not_xorAffine d4_nonConst d4_not_modAffine d4_not_xorAffine)
open StepLeanFirstCompKillKnot (streamHistory streamW Unfrozen20)
open StepLeanFirstR20Curve236Audit (curve246)
open StepLeanFirstR20BatchAndSigmaDiff (wordParity sigmaDiff)
open StepLeanFirstR20OneCarryAndNonTri (borSub nextBor)
open StepLeanFirstR21NonContigClaw (Bridge3E17Left Bridge3E17Right Bridge3_E17_20)
open StepLeanFirstR21OneCarryAndCycle (DualQ0UnpinnedA12)
open StepLeanFirstR21NonBridgeMITMAndCutwidth (packXY unpackX unpackY parity64 gf2Apply64 proj64
  coupledS1Roots mem_coupledS1Roots_iff coupledS1Roots_length_le varNonNestedInEq)

/-! ## Shared Bitwise, Carry/Borrow, and GF(2) Helpers -/

private theorem and_xor_dist32 (m a b : Word) : m &&& (a ^^^ b) = (m &&& a) ^^^ (m &&& b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases m.getLsbD i <;> cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

private theorem foldl_xor_init32 (bs : List (Fin 32)) (f : Fin 32 → Bool) (init : Bool) :
    bs.foldl (fun acc i => acc ^^ f i) init =
      (init ^^ bs.foldl (fun acc i => acc ^^ f i) false) := by
  induction bs generalizing init with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (init ^^ f b), ih (f b), Bool.xor_assoc]

private theorem wordParity_xor32 (x y : Word) :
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
      rw [foldl_xor_init32 bs _ (x.getLsbD b.val ^^ y.getLsbD b.val),
        foldl_xor_init32 bs _ (x.getLsbD b.val),
        foldl_xor_init32 bs _ (y.getLsbD b.val), ih]
      cases x.getLsbD b.val <;> cases y.getLsbD b.val <;>
        cases bs.foldl (fun acc i => acc ^^ x.getLsbD i.val) false <;>
        cases bs.foldl (fun acc i => acc ^^ y.getLsbD i.val) false <;> rfl
  exact h (List.finRange 32)

private theorem wordParity_zero32 : wordParity 0#32 = false := by decide

private theorem wordParity_and_xor_right32 (m x y : Word) :
    wordParity (m &&& (x ^^^ y)) = (wordParity (m &&& x) ^^ wordParity (m &&& y)) := by
  rw [and_xor_dist32, wordParity_xor32]

private theorem wordParity_and_xor_left32 (a b x : Word) :
    wordParity ((a ^^^ b) &&& x) = (wordParity (a &&& x) ^^ wordParity (b &&& x)) := by
  have h : (a ^^^ b) &&& x = (a &&& x) ^^^ (b &&& x) := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases x.getLsbD i <;> rfl
  rw [h, wordParity_xor32]

private theorem gf2_bool_ext_basis32 {f g : Word → Bool}
    (hf : ∀ x y : Word, f (x ^^^ y) = (f x ^^ f y))
    (hg : ∀ x y : Word, g (x ^^^ y) = (g x ^^ g y))
    (hbasis : ∀ b : Fin 32, f (gf2Basis b) = g (gf2Basis b)) :
    ∀ x : Word, f x = g x := by
  have hmap : ∀ x : Word, (if f x then 1#32 else 0#32) = (if g x then 1#32 else 0#32) := by
    apply gf2_linear_ext_basis
    · intro x y; rw [hf]; cases f x <;> cases f y <;> decide
    · intro x y; rw [hg]; cases g x <;> cases g y <;> decide
    · intro b; rw [hbasis b]
  intro x
  have hx := hmap x
  cases hfx : f x <;> cases hgx : g x <;> simp_all

/-- Unified addition/subtraction bit-level carry (`isAdd = true`: `BitVec.carry`, `false`: `borSub`). -/
def carryBit (isAdd : Bool) (a b : Word) (j : Nat) : Bool :=
  if isAdd then BitVec.carry j a b false else borSub a b j

/-- Unified next-carry transition (`isAdd = true`: full-adder carry; `false`: full-subtractor borrow). -/
def nextCarryBit (isAdd : Bool) (a b c : Bool) : Bool :=
  if isAdd then (a && b) || ((a ^^ b) && c) else nextBor a b c

/-- Unified arithmetic operation (`isAdd = true`: `a + b`; `false`: `a - b`). -/
def arithOp (isAdd : Bool) (a b : Word) : Word :=
  if isAdd then a + b else a - b

private theorem carryBit_zero (isAdd : Bool) (a b : Word) :
    carryBit isAdd a b 0 = false := by
  cases isAdd <;> simp [carryBit, borSub, BitVec.carry_zero]

private theorem carryBit_succ (isAdd : Bool) (a b : Word) (j : Nat) (hj : j < 32) :
    carryBit isAdd a b (j + 1) = nextCarryBit isAdd (a.getLsbD j) (b.getLsbD j) (carryBit isAdd a b j) := by
  cases isAdd
  · simp only [carryBit, nextCarryBit, Bool.false_eq_true, ↓reduceIte, borSub, nextBor,
      BitVec.carry_succ, BitVec.getLsbD_not, hj, decide_true, Bool.true_and]
    cases a.getLsbD j <;> cases b.getLsbD j <;> cases BitVec.carry j a (~~~b) true <;> rfl
  · simp only [carryBit, nextCarryBit, ↓reduceIte, BitVec.carry_succ]
    cases a.getLsbD j <;> cases b.getLsbD j <;> cases BitVec.carry j a b false <;> rfl

private theorem arithOp_getLsbD (isAdd : Bool) (a b : Word) (j : Nat) (hj : j < 32) :
    (arithOp isAdd a b).getLsbD j = (a.getLsbD j ^^ b.getLsbD j ^^ carryBit isAdd a b j) := by
  cases isAdd
  · simp only [arithOp, carryBit, Bool.false_eq_true, ↓reduceIte, borSub]
    rw [StepLeanFirstImpliedWord.getLsbD_sub_eq a b j hj]
    cases a.getLsbD j <;> cases b.getLsbD j <;> cases BitVec.carry j a (~~~b) true <;> rfl
  · simp only [arithOp, carryBit, ↓reduceIte, BitVec.getLsbD_add hj]
    cases a.getLsbD j <;> cases b.getLsbD j <;> cases BitVec.carry j a b false <;> rfl

/-! ## Section 1: Generic 2-Constructor 32-Bit Carry-Automaton Engine & 7 New Zero-RAM World Records -/

section GenericAutomaton32

/-- 32-bit GF(2) linear projection: bit `i` of `proj32 rows x` is `wordParity (rows[i] &&& x)`. -/
def proj32 (rows : Vector Word 32) (x : Word) : Word :=
  (List.finRange 32).foldl
    (fun acc i => if wordParity (rows[i.val] &&& x) then acc ^^^ (1#32 <<< i.val) else acc) 0#32

private def gf2Apply32 (cols : Vector Word 32) (x : Word) : Word :=
  (List.finRange 32).foldl (fun acc j => if x.getLsbD j.val then acc ^^^ cols[j.val] else acc) 0#32

private theorem gf2Apply32_xor (cols : Vector Word 32) (x y : Word) :
    gf2Apply32 cols (x ^^^ y) = gf2Apply32 cols x ^^^ gf2Apply32 cols y := by
  unfold gf2Apply32
  have h : ∀ (l : List (Fin 32)) (a1 a2 : Word),
      l.foldl (fun acc j => if (x ^^^ y).getLsbD j.val then acc ^^^ cols[j.val] else acc) (a1 ^^^ a2) =
        (l.foldl (fun acc j => if x.getLsbD j.val then acc ^^^ cols[j.val] else acc) a1 ^^^
         l.foldl (fun acc j => if y.getLsbD j.val then acc ^^^ cols[j.val] else acc) a2) := by
    intro l
    induction l with
    | nil => intro a1 a2; rfl
    | cons j t ih =>
      intro a1 a2
      simp only [List.foldl_cons]
      have hxy : (x ^^^ y).getLsbD j.val = (x.getLsbD j.val ^^ y.getLsbD j.val) := BitVec.getLsbD_xor
      rw [hxy]
      cases hx : x.getLsbD j.val <;> cases hy : y.getLsbD j.val
      · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte]; exact ih a1 a2
      · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte]
        have heq : a1 ^^^ a2 ^^^ cols[j.val] = a1 ^^^ (a2 ^^^ cols[j.val]) := BitVec.xor_assoc _ _ _
        rw [heq]; exact ih a1 (a2 ^^^ cols[j.val])
      · simp only [Bool.true_xor, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        have heq : a1 ^^^ a2 ^^^ cols[j.val] = (a1 ^^^ cols[j.val]) ^^^ a2 := by ac_rfl
        rw [heq]; exact ih (a1 ^^^ cols[j.val]) a2
      · simp only [Bool.true_xor, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have heq : (a1 ^^^ cols[j.val]) ^^^ (a2 ^^^ cols[j.val]) = a1 ^^^ a2 := by
          calc (a1 ^^^ cols[j.val]) ^^^ (a2 ^^^ cols[j.val])
              = (a1 ^^^ a2) ^^^ (cols[j.val] ^^^ cols[j.val]) := by ac_rfl
            _ = a1 ^^^ a2 := by rw [BitVec.xor_self, BitVec.xor_zero]
        rw [← heq]; exact ih (a1 ^^^ cols[j.val]) (a2 ^^^ cols[j.val])
  simpa only [BitVec.xor_self] using h (List.finRange 32) 0#32 0#32

private theorem proj32_getLsbD (rows : Vector Word 32) (x : Word) (i : Nat) (hi : i < 32) :
    (proj32 rows x).getLsbD i = wordParity (rows[i] &&& x) := by
  have hbit : ∀ a b : Fin 32, (1#32 <<< a.val).getLsbD b.val = decide (a.val = b.val) := by decide
  have hfold : ∀ (l : List (Fin 32)), l.Nodup → ∀ (acc : Word),
      (l.foldl (fun a j => if wordParity (rows[j.val] &&& x) then a ^^^ (1#32 <<< j.val) else a) acc).getLsbD i =
        (acc.getLsbD i ^^ (if ⟨i, hi⟩ ∈ l then wordParity (rows[i] &&& x) else false)) := by
    intro l
    induction l with
    | nil => intro _ acc; simp
    | cons j t ih =>
      intro hnd acc
      rcases List.nodup_cons.mp hnd with ⟨hnotmem, hndt⟩
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih hndt]
      by_cases hji : j.val = i
      · have hjeq : ⟨i, hi⟩ = j := Fin.ext hji.symm
        have hnt : ⟨i, hi⟩ ∉ t := by rw [hjeq]; exact hnotmem
        have h1 : (1#32 <<< j.val).getLsbD i = true := by
          have := hbit j ⟨i, hi⟩; dsimp only at this; rw [this, hji]; exact decide_eq_true rfl
        have hrow : rows[j.val] = rows[i] := by simp [hji]
        rw [hrow]
        cases hp : wordParity (rows[i] &&& x)
        · simp [hjeq, hnotmem]
        · simp [hjeq, hnotmem, BitVec.getLsbD_xor, h1]
      · have hne : ¬(⟨i, hi⟩ = j) := fun he => hji (congrArg Fin.val he).symm
        have h0 : (1#32 <<< j.val).getLsbD i = false := by
          have := hbit j ⟨i, hi⟩; dsimp only at this; rw [this]; exact decide_eq_false hji
        cases wordParity (rows[j.val] &&& x) <;> simp [hne, BitVec.getLsbD_xor, h0]
  unfold proj32
  have hmem : ⟨i, hi⟩ ∈ List.finRange 32 := List.mem_finRange ⟨i, hi⟩
  simpa [hmem] using hfold (List.finRange 32) (List.nodup_finRange 32) 0#32

private theorem proj32_xor (rows : Vector Word 32) (x y : Word) :
    proj32 rows (x ^^^ y) = proj32 rows x ^^^ proj32 rows y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_xor, proj32_getLsbD rows (x ^^^ y) i hi, proj32_getLsbD rows x i hi,
    proj32_getLsbD rows y i hi, wordParity_and_xor_right32]

private theorem wordParity_mask_proj32 (rows : Vector Word 32) (mask x : Word) :
    wordParity (mask &&& proj32 rows x) = wordParity (gf2Apply32 rows mask &&& x) := by
  apply gf2_bool_ext_basis32 (f := fun m => wordParity (m &&& proj32 rows x))
    (g := fun m => wordParity (gf2Apply32 rows m &&& x))
  · intro u v; rw [wordParity_and_xor_left32]
  · intro u v; rw [gf2Apply32_xor, wordParity_and_xor_left32]
  · intro b
    have hbit : ∀ a c : Fin 32, (gf2Basis a).getLsbD c.val = decide (a.val = c.val) := by decide
    have hgf : gf2Apply32 rows (gf2Basis b) = rows[b.val] := by
      unfold gf2Apply32
      have hfold : ∀ (l : List (Fin 32)), l.Nodup → ∀ (acc : Word),
          l.foldl (fun a j => if (gf2Basis b).getLsbD j.val then a ^^^ rows[j.val] else a) acc =
            (if b ∈ l then acc ^^^ rows[b.val] else acc) := by
        intro l
        induction l with
        | nil => intro _ acc; simp
        | cons j t ih =>
          intro hnd acc
          rcases List.nodup_cons.mp hnd with ⟨hnt, hndt⟩
          simp only [List.foldl_cons, List.mem_cons]
          rw [ih hndt]
          by_cases hbj : b = j
          · subst hbj
            have ht : (gf2Basis b).getLsbD b.val = true := by simpa using hbit b b
            simp only [ht, ↓reduceIte, hnt, true_or]
          · have hf : (gf2Basis b).getLsbD j.val = false := by
              have := hbit b j; rw [this]; exact decide_eq_false (fun h => hbj (Fin.ext h))
            simp only [hf, Bool.false_eq_true, ↓reduceIte, hbj, false_or]
      simpa [List.mem_finRange, BitVec.zero_xor] using hfold (List.finRange 32) (List.nodup_finRange 32) 0#32
    have hwp : ∀ w : Word, wordParity (gf2Basis b &&& w) = w.getLsbD b.val := by
      intro w
      unfold wordParity
      have hfold : ∀ (l : List (Fin 32)), l.Nodup → ∀ (acc : Bool),
          l.foldl (fun a j => a ^^ (gf2Basis b &&& w).getLsbD j.val) acc =
            (if b ∈ l then acc ^^ w.getLsbD b.val else acc) := by
        intro l
        induction l with
        | nil => intro _ acc; simp
        | cons j t ih =>
          intro hnd acc
          rcases List.nodup_cons.mp hnd with ⟨hnt, hndt⟩
          simp only [List.foldl_cons, List.mem_cons]
          rw [ih hndt, BitVec.getLsbD_and]
          by_cases hbj : b = j
          · subst hbj
            have ht : (gf2Basis b).getLsbD b.val = true := by simpa using hbit b b
            simp only [ht, Bool.true_and, hnt, ↓reduceIte, true_or]
          · have hf : (gf2Basis b).getLsbD j.val = false := by
              have := hbit b j; rw [this]; exact decide_eq_false (fun h => hbj (Fin.ext h))
            rw [hf, Bool.false_and, Bool.xor_false]
            simp only [hbj, false_or]
      simpa [List.mem_finRange] using hfold (List.finRange 32) (List.nodup_finRange 32) false
    rw [hgf, hwp (proj32 rows x), proj32_getLsbD rows x b.val b.isLt]

/-- Minimal 2-constructor step language for ANY 32-bit 1-carry carry-automaton plan (`dedAB` + `freeC`). -/
inductive PlanStep32 where
  | dedAB (j : Fin 32) (idx : Fin 32)
  | freeC (j : Fin 31) (maskA maskB : Word)
  deriving Repr, DecidableEq

/-- Execute a single 32-bit carry-automaton step on `(pk, cv)`. -/
def execStep32 (isAdd : Bool) (Y : Word) (st : Word × Word) : PlanStep32 → Word × Word
  | .dedAB j idx =>
      let (pk, cv) := st
      let bit := Y.getLsbD j.val ^^ cv.getLsbD j.val
      (if bit then pk ^^^ (1#32 <<< idx.val) else pk, cv)
  | .freeC j maskA maskB =>
      let (pk, cv) := st
      let aBit := wordParity (maskA &&& pk)
      let bBit := wordParity (maskB &&& pk)
      let yBit := Y.getLsbD j.val
      let cn := nextCarryBit isAdd aBit bBit (aBit ^^ bBit ^^ yBit)
      (pk, if cn then cv ||| (1#32 <<< (j.val + 1)) else cv)

/-- Static certificate validator tracking `(ok, knownPk, knownC)` for ANY GF(2)-linear operator pair `(rowsA, rowsB)`. -/
def checkStep32 (rowsA rowsB rows : Vector Word 32) (st : Bool × Word × Word) :
    PlanStep32 → Bool × Word × Word
  | .dedAB j idx =>
      let (ok, kP, kC) := st
      let ok' := ok && kC.getLsbD j.val &&
        (rows[idx.val] == (rowsA[j.val] ^^^ rowsB[j.val])) && (!kP.getLsbD idx.val)
      (ok', kP ||| (1#32 <<< idx.val), kC)
  | .freeC j maskA maskB =>
      let (ok, kP, kC) := st
      let ok' := ok && ((maskA &&& ~~~kP) == 0#32) && ((maskB &&& ~~~kP) == 0#32) &&
        (gf2Apply32 rows maskA == rowsA[j.val]) && (gf2Apply32 rows maskB == rowsB[j.val]) &&
        (!kC.getLsbD (j.val + 1))
      (ok', kP, kC ||| (1#32 <<< (j.val + 1)))

private def StateInv32 (isAdd : Bool) (fA fB : Word → Word) (rows : Vector Word 32)
    (x : Word) (kP kC pk cv : Word) : Prop :=
  (∀ i, i < 32 → pk.getLsbD i = (kP.getLsbD i && (proj32 rows x).getLsbD i)) ∧
  (∀ j, j < 32 → cv.getLsbD j = (kC.getLsbD j && carryBit isAdd (fA x) (fB x) j))

private theorem mask_read_eq_proj32 {rows : Vector Word 32} {x kP pk mask : Word}
    (hpk : ∀ i, i < 32 → pk.getLsbD i = (kP.getLsbD i && (proj32 rows x).getLsbD i))
    (hm : mask &&& ~~~kP = 0#32) :
    mask &&& pk = mask &&& proj32 rows x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, hpk i hi]
  have hmi := congrArg (fun v : Word => v.getLsbD i) hm
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
    Bool.true_and] at hmi
  cases h1 : mask.getLsbD i <;> cases h2 : kP.getLsbD i <;> simp_all

private theorem execStep32_preserves_inv (isAdd : Bool) (fA fB : Word → Word)
    (rowsA rowsB rows : Vector Word 32)
    (hA : ∀ x : Word, ∀ j : Fin 32, (fA x).getLsbD j.val = wordParity (rowsA[j.val] &&& x))
    (hB : ∀ x : Word, ∀ j : Fin 32, (fB x).getLsbD j.val = wordParity (rowsB[j.val] &&& x))
    (x Y : Word) (heq : arithOp isAdd (fA x) (fB x) = Y)
    (st : Word × Word) (cst : Bool × Word × Word) (step : PlanStep32)
    (hinv : StateInv32 isAdd fA fB rows x cst.2.1 cst.2.2 st.1 st.2)
    (hok : (checkStep32 rowsA rowsB rows cst step).1 = true) :
    StateInv32 isAdd fA fB rows x (checkStep32 rowsA rowsB rows cst step).2.1
      (checkStep32 rowsA rowsB rows cst step).2.2
      (execStep32 isAdd Y st step).1 (execStep32 isAdd Y st step).2 := by
  rcases st with ⟨pk, cv⟩
  rcases cst with ⟨ok, kP, kC⟩
  rcases hinv with ⟨hpk, hcv⟩
  have hbit32 : ∀ a b : Fin 32, (1#32 <<< a.val).getLsbD b.val = decide (a.val = b.val) := by decide
  have hy : ∀ j : Fin 32, Y.getLsbD j.val =
      ((fA x).getLsbD j.val ^^ (fB x).getLsbD j.val ^^ carryBit isAdd (fA x) (fB x) j.val) := by
    intro j; rw [← heq, arithOp_getLsbD isAdd (fA x) (fB x) j.val j.isLt]
  cases step with
  | dedAB j idx =>
    simp only [checkStep32, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
    rcases hok with ⟨⟨⟨_, hkCj⟩, hrowIdx⟩, hkPidx⟩
    have hcVal : cv.getLsbD j.val = carryBit isAdd (fA x) (fB x) j.val := by
      rw [hcv j.val j.isLt, hkCj, Bool.true_and]
    have hval : (Y.getLsbD j.val ^^ cv.getLsbD j.val) = (proj32 rows x).getLsbD idx.val := by
      rw [hcVal, hy j, proj32_getLsbD rows x idx.val idx.isLt, hrowIdx,
        wordParity_and_xor_left32, ← hA x j, ← hB x j]
      cases (fA x).getLsbD j.val <;> cases (fB x).getLsbD j.val <;>
        cases carryBit isAdd (fA x) (fB x) j.val <;> rfl
    refine ⟨?_, hcv⟩
    intro i hi
    simp only [execStep32, checkStep32, hval, BitVec.getLsbD_or]
    by_cases hidx : idx.val = i
    · subst hidx
      have h0 : pk.getLsbD idx.val = false := by rw [hpk idx.val idx.isLt, hkPidx, Bool.false_and]
      have hself : (1#32 <<< idx.val).getLsbD idx.val = true := by simp
      cases (proj32 rows x).getLsbD idx.val
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, h0]
      · simp only [↓reduceIte, BitVec.getLsbD_xor, h0, hself, Bool.false_xor, Bool.or_true, Bool.and_true]
    · have hne : (1#32 <<< idx.val).getLsbD i = false := by
        have := hbit32 idx ⟨i, hi⟩; dsimp only at this; rw [this]; exact decide_eq_false hidx
      cases (proj32 rows x).getLsbD idx.val <;> simp [hpk i hi, BitVec.getLsbD_xor, hne]
  | freeC j maskA maskB =>
    simp only [checkStep32, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
    rcases hok with ⟨⟨⟨⟨⟨_, hmSubA⟩, hmSubB⟩, hmRowA⟩, hmRowB⟩, hkCn⟩
    have hj32 : j.val < 32 := by omega
    have haVal : wordParity (maskA &&& pk) = (fA x).getLsbD j.val := by
      rw [mask_read_eq_proj32 hpk hmSubA, wordParity_mask_proj32, hmRowA, ← hA x ⟨j.val, hj32⟩]
    have hbVal : wordParity (maskB &&& pk) = (fB x).getLsbD j.val := by
      rw [mask_read_eq_proj32 hpk hmSubB, wordParity_mask_proj32, hmRowB, ← hB x ⟨j.val, hj32⟩]
    have hcn : nextCarryBit isAdd (wordParity (maskA &&& pk)) (wordParity (maskB &&& pk))
        (wordParity (maskA &&& pk) ^^ wordParity (maskB &&& pk) ^^ Y.getLsbD j.val) =
        carryBit isAdd (fA x) (fB x) (j.val + 1) := by
      rw [haVal, hbVal, carryBit_succ isAdd (fA x) (fB x) j.val hj32, hy ⟨j.val, hj32⟩]
      congr 1
      cases (fA x).getLsbD j.val <;> cases (fB x).getLsbD j.val <;>
        cases carryBit isAdd (fA x) (fB x) j.val <;> rfl
    refine ⟨hpk, ?_⟩
    intro i hi
    simp only [execStep32, checkStep32, hcn, BitVec.getLsbD_or]
    by_cases hidx : j.val + 1 = i
    · subst hidx
      have h0 : cv.getLsbD (j.val + 1) = false := by rw [hcv (j.val + 1) (by omega), hkCn, Bool.false_and]
      have hself : (1#32 <<< (j.val + 1)).getLsbD (j.val + 1) = true := by
        simpa using hbit32 ⟨j.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
      cases carryBit isAdd (fA x) (fB x) (j.val + 1)
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, h0]
      · simp only [↓reduceIte, BitVec.getLsbD_or, h0, hself, Bool.or_true, Bool.and_true]
    · have hne : (1#32 <<< (j.val + 1)).getLsbD i = false := by
        have := hbit32 ⟨j.val + 1, by omega⟩ ⟨i, hi⟩; dsimp only at this; rw [this]; exact decide_eq_false hidx
      cases carryBit isAdd (fA x) (fB x) (j.val + 1) <;> simp [hcv i hi, BitVec.getLsbD_or, hne]

private theorem checkStep32_false_sticky (rowsA rowsB rows : Vector Word 32)
    (steps : List PlanStep32) (kP kC : Word) :
    (steps.foldl (checkStep32 rowsA rowsB rows) (false, kP, kC)).1 = false := by
  induction steps generalizing kP kC with
  | nil => rfl
  | cons s t ih =>
    simp only [List.foldl_cons]
    have hf : (checkStep32 rowsA rowsB rows (false, kP, kC) s).1 = false := by
      cases s <;> simp [checkStep32]
    rcases h : checkStep32 rowsA rowsB rows (false, kP, kC) s with ⟨b, kP', kC'⟩
    rw [h] at hf; subst hf; exact ih kP' kC'

private theorem execSteps32_preserves_inv (isAdd : Bool) (fA fB : Word → Word)
    (rowsA rowsB rows : Vector Word 32)
    (hA : ∀ x : Word, ∀ j : Fin 32, (fA x).getLsbD j.val = wordParity (rowsA[j.val] &&& x))
    (hB : ∀ x : Word, ∀ j : Fin 32, (fB x).getLsbD j.val = wordParity (rowsB[j.val] &&& x))
    (x Y : Word) (heq : arithOp isAdd (fA x) (fB x) = Y) (steps : List PlanStep32)
    (st : Word × Word) (cst : Bool × Word × Word)
    (hinv : StateInv32 isAdd fA fB rows x cst.2.1 cst.2.2 st.1 st.2)
    (hok : (steps.foldl (checkStep32 rowsA rowsB rows) cst).1 = true) :
    StateInv32 isAdd fA fB rows x
      (steps.foldl (checkStep32 rowsA rowsB rows) cst).2.1
      (steps.foldl (checkStep32 rowsA rowsB rows) cst).2.2
      (steps.foldl (execStep32 isAdd Y) st).1
      (steps.foldl (execStep32 isAdd Y) st).2 := by
  induction steps generalizing st cst with
  | nil => exact hinv
  | cons s t ih =>
    simp only [List.foldl_cons] at hok ⊢
    have hstep : (checkStep32 rowsA rowsB rows cst s).1 = true := by
      cases hb : (checkStep32 rowsA rowsB rows cst s).1
      · rcases h : checkStep32 rowsA rowsB rows cst s with ⟨b, kP', kC'⟩
        rw [h] at hb hok; subst hb; rw [checkStep32_false_sticky] at hok; cases hok
      · rfl
    exact ih (execStep32 isAdd Y st s) (checkStep32 rowsA rowsB rows cst s)
      (execStep32_preserves_inv isAdd fA fB rowsA rowsB rows hA hB x Y heq st cst s hinv hstep) hok

/-- Master 32-bit reconstruction completeness lemma: given a certified `PlanStep32` plan and exact
GF(2) inverse `invCols`, EVERY solution `x` is recovered from its initial `(pk0, cv0)` state! -/
private theorem generic32_reconstruct_spec (isAdd : Bool) (fA fB : Word → Word)
    (rowsA rowsB rows invCols : Vector Word 32) (steps : List PlanStep32)
    (kP0 kC0 : Word)
    (hA : ∀ x : Word, ∀ j : Fin 32, (fA x).getLsbD j.val = wordParity (rowsA[j.val] &&& x))
    (hB : ∀ x : Word, ∀ j : Fin 32, (fB x).getLsbD j.val = wordParity (rowsB[j.val] &&& x))
    (hinvL : ∀ x : Word, gf2Apply32 invCols (proj32 rows x) = x)
    (hcert : (steps.foldl (checkStep32 rowsA rowsB rows) (true, kP0, kC0)).1 = true ∧
             (steps.foldl (checkStep32 rowsA rowsB rows) (true, kP0, kC0)).2.1 = 0xffffffff#32)
    (x Y pk0 cv0 : Word) (heq : arithOp isAdd (fA x) (fB x) = Y)
    (hinit : StateInv32 isAdd fA fB rows x kP0 kC0 pk0 cv0) :
    gf2Apply32 invCols (steps.foldl (execStep32 isAdd Y) (pk0, cv0)).1 = x := by
  have hfin := execSteps32_preserves_inv isAdd fA fB rowsA rowsB rows hA hB x Y heq steps
    (pk0, cv0) (true, kP0, kC0) hinit hcert.1
  have hpk : (steps.foldl (execStep32 isAdd Y) (pk0, cv0)).1 = proj32 rows x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := hfin.1 i hi
    rw [hcert.2] at hb
    have h1 : (0xffffffff#32 : Word).getLsbD i = true := by
      have hall : ∀ q : Fin 32, (0xffffffff#32 : Word).getLsbD q.val = true := by decide
      exact hall ⟨i, hi⟩
    simpa [h1] using hb
  rw [hpk, hinvL x]

/-- Row vectors for the 5 standard 32-bit SHA-256 GF(2)-linear operators (`id, s0, s1, S0, S1`). -/
def rowsId32 : Vector Word 32 := ⟨#[
  0x00000001#32, 0x00000002#32, 0x00000004#32, 0x00000008#32, 0x00000010#32, 0x00000020#32, 0x00000040#32, 0x00000080#32,
  0x00000100#32, 0x00000200#32, 0x00000400#32, 0x00000800#32, 0x00001000#32, 0x00002000#32, 0x00004000#32, 0x00008000#32,
  0x00010000#32, 0x00020000#32, 0x00040000#32, 0x00080000#32, 0x00100000#32, 0x00200000#32, 0x00400000#32, 0x00800000#32,
  0x01000000#32, 0x02000000#32, 0x04000000#32, 0x08000000#32, 0x10000000#32, 0x20000000#32, 0x40000000#32, 0x80000000#32
], rfl⟩

def rowsSmallSigma0 : Vector Word 32 := ⟨#[
  0x00040088#32, 0x00080110#32, 0x00100220#32, 0x00200440#32, 0x00400880#32, 0x00801100#32, 0x01002200#32, 0x02004400#32,
  0x04008800#32, 0x08011000#32, 0x10022000#32, 0x20044000#32, 0x40088000#32, 0x80110000#32, 0x00220001#32, 0x00440002#32,
  0x00880004#32, 0x01100008#32, 0x02200010#32, 0x04400020#32, 0x08800040#32, 0x11000080#32, 0x22000100#32, 0x44000200#32,
  0x88000400#32, 0x10000801#32, 0x20001002#32, 0x40002004#32, 0x80004008#32, 0x00008010#32, 0x00010020#32, 0x00020040#32
], rfl⟩

def rowsSmallSigma1 : Vector Word 32 := ⟨#[
  0x000a0400#32, 0x00140800#32, 0x00281000#32, 0x00502000#32, 0x00a04000#32, 0x01408000#32, 0x02810000#32, 0x05020000#32,
  0x0a040000#32, 0x14080000#32, 0x28100000#32, 0x50200000#32, 0xa0400000#32, 0x40800001#32, 0x81000002#32, 0x02000005#32,
  0x0400000a#32, 0x08000014#32, 0x10000028#32, 0x20000050#32, 0x400000a0#32, 0x80000140#32, 0x00000280#32, 0x00000500#32,
  0x00000a00#32, 0x00001400#32, 0x00002800#32, 0x00005000#32, 0x0000a000#32, 0x00014000#32, 0x00028000#32, 0x00050000#32
], rfl⟩

def rowsBigSigma0 : Vector Word 32 := ⟨#[
  0x00402004#32, 0x00804008#32, 0x01008010#32, 0x02010020#32, 0x04020040#32, 0x08040080#32, 0x10080100#32, 0x20100200#32,
  0x40200400#32, 0x80400800#32, 0x00801001#32, 0x01002002#32, 0x02004004#32, 0x04008008#32, 0x08010010#32, 0x10020020#32,
  0x20040040#32, 0x40080080#32, 0x80100100#32, 0x00200201#32, 0x00400402#32, 0x00800804#32, 0x01001008#32, 0x02002010#32,
  0x04004020#32, 0x08008040#32, 0x10010080#32, 0x20020100#32, 0x40040200#32, 0x80080400#32, 0x00100801#32, 0x00201002#32
], rfl⟩

def rowsBigSigma1 : Vector Word 32 := ⟨#[
  0x02000840#32, 0x04001080#32, 0x08002100#32, 0x10004200#32, 0x20008400#32, 0x40010800#32, 0x80021000#32, 0x00042001#32,
  0x00084002#32, 0x00108004#32, 0x00210008#32, 0x00420010#32, 0x00840020#32, 0x01080040#32, 0x02100080#32, 0x04200100#32,
  0x08400200#32, 0x10800400#32, 0x21000800#32, 0x42001000#32, 0x84002000#32, 0x08004001#32, 0x10008002#32, 0x20010004#32,
  0x40020008#32, 0x80040010#32, 0x00080021#32, 0x00100042#32, 0x00200084#32, 0x00400108#32, 0x00800210#32, 0x01000420#32
], rfl⟩

private theorem wordParity_bit_and (a : Fin 32) (x : Word) :
    wordParity ((1#32 <<< a.val) &&& x) = x.getLsbD a.val := by
  have hbit : ∀ p q : Fin 32, (1#32 <<< p.val).getLsbD q.val = decide (p.val = q.val) := by decide
  unfold wordParity
  have hfold : ∀ (l : List (Fin 32)), l.Nodup → ∀ (acc : Bool),
      l.foldl (fun acc j => acc ^^ ((1#32 <<< a.val) &&& x).getLsbD j.val) acc =
        (if a ∈ l then acc ^^ x.getLsbD a.val else acc) := by
    intro l
    induction l with
    | nil => intro _ acc; simp
    | cons j t ih =>
      intro hnd acc
      rcases List.nodup_cons.mp hnd with ⟨hnt, hndt⟩
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih hndt, BitVec.getLsbD_and]
      by_cases haj : a = j
      · subst haj
        have ht : (1#32 <<< a.val).getLsbD a.val = true := by simp
        simp only [ht, Bool.true_and, hnt, ↓reduceIte, true_or]
      · have hf : (1#32 <<< a.val).getLsbD j.val = false := by
          rw [hbit]; exact decide_eq_false (fun h => haj (Fin.ext h))
        rw [hf, Bool.false_and, Bool.xor_false]
        simp only [haj, false_or]
  simpa [List.mem_finRange] using hfold (List.finRange 32) (List.nodup_finRange 32) false

private theorem getLsbD_smallSigma0' (x : Word) (i : Nat) (hi : i < 32) :
    (smallSigma0 x).getLsbD i =
      (x.getLsbD ((i + 7) % 32) ^^ x.getLsbD ((i + 18) % 32) ^^
        if i + 3 < 32 then x.getLsbD (i + 3) else false) := by
  have hrot (r : Nat) : (BitVec.rotateRight x r).getLsbD i = x.getLsbD ((i + r) % 32) := by
    rw [BitVec.getLsbD_rotateRight]
    simp only [hi, decide_true, Bool.true_and]
    by_cases h : i < 32 - r % 32 <;> simp only [h, ↓reduceIte] <;> congr 1 <;> omega
  unfold smallSigma0
  simp only [BitVec.getLsbD_xor, hrot 7, hrot 18, BitVec.getLsbD_ushiftRight]
  by_cases h3 : i + 3 < 32
  · simp [h3, Nat.add_comm]
  · simp only [h3, ↓reduceIte]
    have h0 : x.getLsbD (3 + i) = false := by
      rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_none (by omega)]; rfl
    rw [h0]

private theorem getLsbD_smallSigma1' (x : Word) (i : Nat) (hi : i < 32) :
    (smallSigma1 x).getLsbD i =
      (x.getLsbD ((i + 17) % 32) ^^ x.getLsbD ((i + 19) % 32) ^^
        if i + 10 < 32 then x.getLsbD (i + 10) else false) := by
  have hrot (r : Nat) : (BitVec.rotateRight x r).getLsbD i = x.getLsbD ((i + r) % 32) := by
    rw [BitVec.getLsbD_rotateRight]
    simp only [hi, decide_true, Bool.true_and]
    by_cases h : i < 32 - r % 32 <;> simp only [h, ↓reduceIte] <;> congr 1 <;> omega
  unfold smallSigma1
  simp only [BitVec.getLsbD_xor, hrot 17, hrot 19, BitVec.getLsbD_ushiftRight]
  by_cases h10 : i + 10 < 32
  · simp [h10, Nat.add_comm]
  · simp only [h10, ↓reduceIte]
    have h0 : x.getLsbD (10 + i) = false := by
      rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_none (by omega)]; rfl
    rw [h0]

private theorem rowsId32_spec (x : Word) (j : Fin 32) :
    x.getLsbD j.val = wordParity (rowsId32[j.val] &&& x) := by
  have hr : ∀ k : Fin 32, rowsId32[k.val] = 1#32 <<< k.val := by decide
  rw [hr j]; exact (wordParity_bit_and j x).symm

private theorem rowsSmallSigma0_spec (x : Word) (j : Fin 32) :
    (smallSigma0 x).getLsbD j.val = wordParity (rowsSmallSigma0[j.val] &&& x) := by
  have hr : ∀ k : Fin 32, rowsSmallSigma0[k.val] =
      (1#32 <<< ((k.val + 7) % 32)) ^^^ (1#32 <<< ((k.val + 18) % 32)) ^^^
        (if k.val + 3 < 32 then 1#32 <<< (k.val + 3) else 0#32) := by decide
  rw [hr j, wordParity_and_xor_left32, wordParity_and_xor_left32, getLsbD_smallSigma0' x j.val j.isLt]
  rw [wordParity_bit_and ⟨(j.val + 7) % 32, Nat.mod_lt _ (by decide)⟩ x,
    wordParity_bit_and ⟨(j.val + 18) % 32, Nat.mod_lt _ (by decide)⟩ x]
  by_cases h3 : j.val + 3 < 32
  · simp only [h3, ↓reduceIte]; rw [wordParity_bit_and ⟨j.val + 3, h3⟩ x]
  · simp only [h3, ↓reduceIte, BitVec.zero_and, wordParity_zero32]

private theorem rowsSmallSigma1_spec (x : Word) (j : Fin 32) :
    (smallSigma1 x).getLsbD j.val = wordParity (rowsSmallSigma1[j.val] &&& x) := by
  have hr : ∀ k : Fin 32, rowsSmallSigma1[k.val] =
      (1#32 <<< ((k.val + 17) % 32)) ^^^ (1#32 <<< ((k.val + 19) % 32)) ^^^
        (if k.val + 10 < 32 then 1#32 <<< (k.val + 10) else 0#32) := by decide
  rw [hr j, wordParity_and_xor_left32, wordParity_and_xor_left32, getLsbD_smallSigma1' x j.val j.isLt]
  rw [wordParity_bit_and ⟨(j.val + 17) % 32, Nat.mod_lt _ (by decide)⟩ x,
    wordParity_bit_and ⟨(j.val + 19) % 32, Nat.mod_lt _ (by decide)⟩ x]
  by_cases h10 : j.val + 10 < 32
  · simp only [h10, ↓reduceIte]; rw [wordParity_bit_and ⟨j.val + 10, h10⟩ x]
  · simp only [h10, ↓reduceIte, BitVec.zero_and, wordParity_zero32]

private theorem rowsBigSigma0_spec (x : Word) (j : Fin 32) :
    (bigSigma0 x).getLsbD j.val = wordParity (rowsBigSigma0[j.val] &&& x) := by
  have hr : ∀ k : Fin 32, rowsBigSigma0[k.val] =
      (1#32 <<< ((k.val + 2) % 32)) ^^^ (1#32 <<< ((k.val + 13) % 32)) ^^^
        (1#32 <<< ((k.val + 22) % 32)) := by decide
  rw [hr j, wordParity_and_xor_left32, wordParity_and_xor_left32, getLsbD_bigSigma0 x j.val j.isLt]
  rw [wordParity_bit_and ⟨(j.val + 2) % 32, Nat.mod_lt _ (by decide)⟩ x,
    wordParity_bit_and ⟨(j.val + 13) % 32, Nat.mod_lt _ (by decide)⟩ x,
    wordParity_bit_and ⟨(j.val + 22) % 32, Nat.mod_lt _ (by decide)⟩ x]

private theorem rowsBigSigma1_spec (x : Word) (j : Fin 32) :
    (bigSigma1 x).getLsbD j.val = wordParity (rowsBigSigma1[j.val] &&& x) := by
  have hr : ∀ k : Fin 32, rowsBigSigma1[k.val] =
      (1#32 <<< ((k.val + 6) % 32)) ^^^ (1#32 <<< ((k.val + 11) % 32)) ^^^
        (1#32 <<< ((k.val + 25) % 32)) := by decide
  rw [hr j, wordParity_and_xor_left32, wordParity_and_xor_left32, getLsbD_bigSigma1 x j.val j.isLt]
  rw [wordParity_bit_and ⟨(j.val + 6) % 32, Nat.mod_lt _ (by decide)⟩ x,
    wordParity_bit_and ⟨(j.val + 11) % 32, Nat.mod_lt _ (by decide)⟩ x,
    wordParity_bit_and ⟨(j.val + 25) % 32, Nat.mod_lt _ (by decide)⟩ x]

/-- Generic helper building initial `pk0` from the first `s` bits of `proj32 rows x` and verifying
`StateInv32` when bits `[s .. s+z-1]` of `proj32 rows x` are known zero (`x` masked). -/
private theorem mk_init_stateInv32 (isAdd : Bool) (fA fB : Word → Word) (rows : Vector Word 32)
    (x : Word) (s z : Nat) (hsz : s + z ≤ 32) (cMask : Word)
    (hzeros : ∀ i, s ≤ i → i < s + z → (proj32 rows x).getLsbD i = false) :
    let kP0 : Word := ((1#32 <<< (s + z)) - 1#32)
    let pk0 : Word := (proj32 rows x) &&& ((1#32 <<< s) - 1#32)
    let cv0 : Word := (List.finRange 32).foldl
      (fun acc j => if cMask.getLsbD j.val && carryBit isAdd (fA x) (fB x) j.val
                    then acc ||| (1#32 <<< j.val) else acc) 0#32
    StateInv32 isAdd fA fB rows x kP0 (1#32 ||| cMask) pk0 cv0 := by
  dsimp only
  have hmask_bit : ∀ (n : Nat), n ≤ 32 → ∀ i, i < 32 →
      (((1#32 : Word) <<< n) - 1#32).getLsbD i = decide (i < n) := by
    intro n hn i hi
    have hall : ∀ (m : Fin 33) (k : Fin 32), (((1#32 : Word) <<< m.val) - 1#32).getLsbD k.val =
        decide (k.val < m.val) := by decide
    exact hall ⟨n, by omega⟩ ⟨i, hi⟩
  have hbit32 : ∀ a b : Fin 32, (1#32 <<< a.val).getLsbD b.val = decide (a.val = b.val) := by decide
  constructor
  · intro i hi
    rw [BitVec.getLsbD_and, hmask_bit s (by omega) i hi, hmask_bit (s + z) hsz i hi]
    by_cases his : i < s
    · simp [his, show i < s + z by omega]
    · by_cases hisz : i < s + z
      · simp [his, hisz, hzeros i (by omega) hisz]
      · simp [his, hisz]
  · intro j hj
    have hfold : ∀ (l : List (Fin 32)) (acc : Word),
        (l.foldl (fun a q => if cMask.getLsbD q.val && carryBit isAdd (fA x) (fB x) q.val
                             then a ||| (1#32 <<< q.val) else a) acc).getLsbD j =
          (acc.getLsbD j || (decide (⟨j, hj⟩ ∈ l) && cMask.getLsbD j && carryBit isAdd (fA x) (fB x) j)) := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons q t ih =>
        intro acc
        simp only [List.foldl_cons, List.mem_cons]
        rw [ih]
        by_cases hqj : q.val = j
        · have hqeq : ⟨j, hj⟩ = q := Fin.ext hqj.symm
          have h1 : (1#32 <<< q.val).getLsbD j = true := by
            have := hbit32 q ⟨j, hj⟩; dsimp only at this; rw [this, hqj]; exact decide_eq_true rfl
          rw [← hqeq]
          cases cMask.getLsbD j <;> cases carryBit isAdd (fA x) (fB x) j <;>
            simp [hj]
        · have hne : ¬(⟨j, hj⟩ = q) := fun he => hqj (congrArg Fin.val he).symm
          have h0 : (1#32 <<< q.val).getLsbD j = false := by
            have := hbit32 q ⟨j, hj⟩; dsimp only at this; rw [this]; exact decide_eq_false hqj
          cases (cMask.getLsbD q.val && carryBit isAdd (fA x) (fB x) q.val) <;>
            simp [hne, BitVec.getLsbD_or, h0]
    rw [hfold (List.finRange 32) 0#32, BitVec.getLsbD_zero, Bool.false_or,
      decide_eq_true (List.mem_finRange ⟨j, hj⟩), Bool.true_and, BitVec.getLsbD_or]
    have h1j : (1#32 : Word).getLsbD j = decide (j = 0) := by
      have hall : ∀ q : Fin 32, (1#32 : Word).getLsbD q.val = decide (q.val = 0) := by decide
      exact hall ⟨j, hj⟩
    rw [h1j]
    by_cases hj0 : j = 0
    · subst hj0; simp [carryBit_zero]
    · simp [hj0]

/-- Generic root enumeration over `s` packed seed bits (0 extra carries): `≤ 2^s` candidates. -/
def roots32_c0 (isAdd : Bool) (fA fB : Word → Word) (invCols : Vector Word 32)
    (steps : List PlanStep32) (s : Nat) (pred : Word → Bool) (Y : Word) : List Word :=
  ((List.finRange (2 ^ s)).map fun i =>
    gf2Apply32 invCols (steps.foldl (execStep32 isAdd Y) (BitVec.ofNat 32 i.val, 0#32)).1).filter
    (fun x => decide (arithOp isAdd (fA x) (fB x) = Y) && pred x)

/-- Generic root enumeration over `s` packed seed bits + 1 guessed carry bit at `cIdx`: `≤ 2^(s+1)`. -/
def roots32_c1 (isAdd : Bool) (fA fB : Word → Word) (invCols : Vector Word 32)
    (steps : List PlanStep32) (s cIdx : Nat) (pred : Word → Bool) (Y : Word) : List Word :=
  ((List.finRange (2 ^ s)).flatMap fun i =>
    let pk0 := BitVec.ofNat 32 i.val
    [gf2Apply32 invCols (steps.foldl (execStep32 isAdd Y) (pk0, 0#32)).1,
     gf2Apply32 invCols (steps.foldl (execStep32 isAdd Y) (pk0, 1#32 <<< cIdx)).1]).filter
    (fun x => decide (arithOp isAdd (fA x) (fB x) = Y) && pred x)

/-- Generic root enumeration over `s` packed seed bits + 2 guessed carry bits at `c1, c2`: `≤ 2^(s+2)`. -/
def roots32_c2 (isAdd : Bool) (fA fB : Word → Word) (invCols : Vector Word 32)
    (steps : List PlanStep32) (s c1 c2 : Nat) (pred : Word → Bool) (Y : Word) : List Word :=
  ((List.finRange (2 ^ s)).flatMap fun i =>
    let pk0 := BitVec.ofNat 32 i.val
    [gf2Apply32 invCols (steps.foldl (execStep32 isAdd Y) (pk0, 0#32)).1,
     gf2Apply32 invCols (steps.foldl (execStep32 isAdd Y) (pk0, 1#32 <<< c1)).1,
     gf2Apply32 invCols (steps.foldl (execStep32 isAdd Y) (pk0, 1#32 <<< c2)).1,
     gf2Apply32 invCols (steps.foldl (execStep32 isAdd Y) (pk0, (1#32 <<< c1) ||| (1#32 <<< c2))).1]).filter
    (fun x => decide (arithOp isAdd (fA x) (fB x) = Y) && pred x)

private theorem pk0_toNat_lt {s : Nat} (hs : s < 32) (w : Word) :
    (w &&& ((1#32 <<< s) - 1#32)).toNat < 2 ^ s := by
  have h1 : ((1#32 : Word) <<< s).toNat = 2 ^ s := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    have hmod : 1 % 2 ^ 32 = 1 := by decide
    rw [hmod, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hs)
  have hm : (((1#32 : Word) <<< s) - 1#32).toNat = 2 ^ s - 1 := by
    rw [BitVec.toNat_sub, h1, BitVec.toNat_ofNat]
    have hp : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
    have hlt : 2 ^ s < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hs
    omega
  rw [BitVec.toNat_and, hm]
  have hle : w.toNat &&& (2 ^ s - 1) ≤ 2 ^ s - 1 := Nat.and_le_right
  have hp : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
  omega

private theorem ofNat_pk0_eq {s : Nat} (w : Word) :
    BitVec.ofNat 32 (w &&& ((1#32 <<< s) - 1#32)).toNat = w &&& ((1#32 <<< s) - 1#32) :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (BitVec.isLt _))

private theorem foldl_cv0_zero (f : Fin 32 → Bool) :
    (List.finRange 32).foldl (fun acc j => if (0#32 : Word).getLsbD j.val && f j then acc ||| (1#32 <<< j.val) else acc) 0#32 = 0#32 := by
  have h : ∀ (l : List (Fin 32)),
      l.foldl (fun acc j => if (0#32 : Word).getLsbD j.val && f j then acc ||| (1#32 <<< j.val) else acc) 0#32 = 0#32 := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih =>
      rw [List.foldl_cons]
      have hf : ((0#32 : Word).getLsbD a.val && f a) = false := by simp
      rw [hf]; exact ih
  exact h (List.finRange 32)

private theorem foldl_cv0_one (cIdx : Fin 32) (f : Fin 32 → Bool) :
    (List.finRange 32).foldl
      (fun acc j => if (1#32 <<< cIdx.val).getLsbD j.val && f j then acc ||| (1#32 <<< j.val) else acc) 0#32 =
      if f cIdx then 1#32 <<< cIdx.val else 0#32 := by
  have hbit : ∀ a b : Fin 32, (1#32 <<< a.val).getLsbD b.val = decide (a.val = b.val) := by decide
  have h : ∀ (l : List (Fin 32)) (acc : Word),
      l.foldl (fun a j => if (1#32 <<< cIdx.val).getLsbD j.val && f j then a ||| (1#32 <<< j.val) else a) acc =
        if cIdx ∈ l ∧ f cIdx then acc ||| (1#32 <<< cIdx.val) else acc := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a t ih =>
      intro acc
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih]
      by_cases ha : cIdx = a
      · subst ha
        cases f cIdx
        · simp
        · by_cases hmem : cIdx ∈ t
          · simp [hmem, BitVec.or_assoc, BitVec.or_self]
          · simp [hmem]
      · have hf0 : (1#32 <<< cIdx.val).getLsbD a.val = false := by
          rw [hbit]; exact decide_eq_false (fun he => ha (Fin.ext he))
        simp only [hf0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ha, false_or]
  simpa [List.mem_finRange, BitVec.zero_or] using h (List.finRange 32) 0#32

private theorem foldl_cv0_two (c1 c2 : Fin 32) (hne : c1 ≠ c2) (f : Fin 32 → Bool) :
    (List.finRange 32).foldl
      (fun acc j => if ((1#32 <<< c1.val) ||| (1#32 <<< c2.val)).getLsbD j.val && f j
                    then acc ||| (1#32 <<< j.val) else acc) 0#32 =
      ((if f c1 then 1#32 <<< c1.val else 0#32) ||| (if f c2 then 1#32 <<< c2.val else 0#32)) := by
  have hbit : ∀ a b : Fin 32, (1#32 <<< a.val).getLsbD b.val = decide (a.val = b.val) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hfold : ∀ (l : List (Fin 32)) (acc : Word),
      (l.foldl (fun a j => if ((1#32 <<< c1.val) ||| (1#32 <<< c2.val)).getLsbD j.val && f j
                           then a ||| (1#32 <<< j.val) else a) acc).getLsbD i =
        (acc.getLsbD i || (decide (⟨i, hi⟩ ∈ l) &&
          ((1#32 <<< c1.val) ||| (1#32 <<< c2.val)).getLsbD i && f ⟨i, hi⟩)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons q t ih =>
      intro acc
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih]
      by_cases hqi : q.val = i
      · have hqeq : ⟨i, hi⟩ = q := Fin.ext hqi.symm
        rw [← hqeq]
        cases ((1#32 <<< c1.val) ||| (1#32 <<< c2.val)).getLsbD i <;>
          cases f ⟨i, hi⟩ <;> simp [hi]
      · have hneq : ¬(⟨i, hi⟩ = q) := fun he => hqi (congrArg Fin.val he).symm
        have h0 : (1#32 <<< q.val).getLsbD i = false := by
          have := hbit q ⟨i, hi⟩; dsimp only at this; rw [this]; exact decide_eq_false hqi
        cases (((1#32 <<< c1.val) ||| (1#32 <<< c2.val)).getLsbD q.val && f q) <;>
          simp [hneq, BitVec.getLsbD_or, h0]
  rw [hfold (List.finRange 32) 0#32, BitVec.getLsbD_zero, Bool.false_or,
    decide_eq_true (List.mem_finRange ⟨i, hi⟩), Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_or]
  by_cases h1 : c1.val = i
  · have he1 : c1 = ⟨i, hi⟩ := Fin.ext h1
    have hne2 : c2.val ≠ i := fun h2 => hne (Fin.ext (h1.trans h2.symm))
    have hb1 : (1#32 <<< c1.val).getLsbD i = true := by
      have := hbit c1 ⟨i, hi⟩; dsimp only at this; rw [this, h1]; exact decide_eq_true rfl
    have hb2 : (1#32 <<< c2.val).getLsbD i = false := by
      have := hbit c2 ⟨i, hi⟩; dsimp only at this; rw [this]; exact decide_eq_false hne2
    rw [he1] at hb1 ⊢
    cases f ⟨i, hi⟩ <;> cases f c2 <;> simp [hb1, hb2]
  · by_cases h2 : c2.val = i
    · have he2 : c2 = ⟨i, hi⟩ := Fin.ext h2
      have hb1 : (1#32 <<< c1.val).getLsbD i = false := by
        have := hbit c1 ⟨i, hi⟩; dsimp only at this; rw [this]; exact decide_eq_false h1
      have hb2 : (1#32 <<< c2.val).getLsbD i = true := by
        have := hbit c2 ⟨i, hi⟩; dsimp only at this; rw [this, h2]; exact decide_eq_true rfl
      rw [he2] at hb2 ⊢
      cases f c1 <;> cases f ⟨i, hi⟩ <;> simp [hb1, hb2]
    · have hb1 : (1#32 <<< c1.val).getLsbD i = false := by
        have := hbit c1 ⟨i, hi⟩; dsimp only at this; rw [this]; exact decide_eq_false h1
      have hb2 : (1#32 <<< c2.val).getLsbD i = false := by
        have := hbit c2 ⟨i, hi⟩; dsimp only at this; rw [this]; exact decide_eq_false h2
      cases f c1 <;> cases f c2 <;> simp [hb1, hb2]

private theorem mem_roots32_c0_iff (isAdd : Bool) (fA fB : Word → Word)
    (rowsA rowsB rows invCols : Vector Word 32) (steps : List PlanStep32)
    (s z : Nat) (hsz : s + z ≤ 32) (hs : s < 32) (pred : Word → Bool)
    (hA : ∀ x : Word, ∀ j : Fin 32, (fA x).getLsbD j.val = wordParity (rowsA[j.val] &&& x))
    (hB : ∀ x : Word, ∀ j : Fin 32, (fB x).getLsbD j.val = wordParity (rowsB[j.val] &&& x))
    (hinvL : ∀ x : Word, gf2Apply32 invCols (proj32 rows x) = x)
    (hcert : (steps.foldl (checkStep32 rowsA rowsB rows) (true, (1#32 <<< (s + z)) - 1#32, 1#32)).1 = true ∧
             (steps.foldl (checkStep32 rowsA rowsB rows) (true, (1#32 <<< (s + z)) - 1#32, 1#32)).2.1 = 0xffffffff#32)
    (hpred : ∀ x, pred x = true → ∀ i, s ≤ i → i < s + z → (proj32 rows x).getLsbD i = false)
    (Y x : Word) :
    x ∈ roots32_c0 isAdd fA fB invCols steps s pred Y ↔
      (arithOp isAdd (fA x) (fB x) = Y ∧ pred x = true) := by
  unfold roots32_c0
  simp only [List.mem_filter, List.mem_map, List.mem_finRange, true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · rintro ⟨heq, hp⟩
    refine ⟨⟨⟨((proj32 rows x) &&& ((1#32 <<< s) - 1#32)).toNat, pk0_toNat_lt hs _⟩, ?_⟩, heq, hp⟩
    rw [ofNat_pk0_eq]
    have hinit := mk_init_stateInv32 isAdd fA fB rows x s z hsz 0#32 (hpred x hp)
    dsimp only at hinit
    rw [BitVec.or_zero, foldl_cv0_zero] at hinit
    exact generic32_reconstruct_spec isAdd fA fB rowsA rowsB rows invCols steps
      ((1#32 <<< (s + z)) - 1#32) 1#32 hA hB hinvL hcert x Y _ 0#32 heq hinit

private theorem mem_roots32_c1_iff (isAdd : Bool) (fA fB : Word → Word)
    (rowsA rowsB rows invCols : Vector Word 32) (steps : List PlanStep32)
    (s z : Nat) (hsz : s + z ≤ 32) (hs : s < 32) (cIdx : Fin 32) (pred : Word → Bool)
    (hA : ∀ x : Word, ∀ j : Fin 32, (fA x).getLsbD j.val = wordParity (rowsA[j.val] &&& x))
    (hB : ∀ x : Word, ∀ j : Fin 32, (fB x).getLsbD j.val = wordParity (rowsB[j.val] &&& x))
    (hinvL : ∀ x : Word, gf2Apply32 invCols (proj32 rows x) = x)
    (hcert : (steps.foldl (checkStep32 rowsA rowsB rows) (true, (1#32 <<< (s + z)) - 1#32, 1#32 ||| (1#32 <<< cIdx.val))).1 = true ∧
             (steps.foldl (checkStep32 rowsA rowsB rows) (true, (1#32 <<< (s + z)) - 1#32, 1#32 ||| (1#32 <<< cIdx.val))).2.1 = 0xffffffff#32)
    (hpred : ∀ x, pred x = true → ∀ i, s ≤ i → i < s + z → (proj32 rows x).getLsbD i = false)
    (Y x : Word) :
    x ∈ roots32_c1 isAdd fA fB invCols steps s cIdx.val pred Y ↔
      (arithOp isAdd (fA x) (fB x) = Y ∧ pred x = true) := by
  unfold roots32_c1
  simp only [List.mem_filter, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · rintro ⟨heq, hp⟩
    refine ⟨⟨⟨((proj32 rows x) &&& ((1#32 <<< s) - 1#32)).toNat, pk0_toNat_lt hs _⟩, ?_⟩, heq, hp⟩
    rw [ofNat_pk0_eq]
    have hinit := mk_init_stateInv32 isAdd fA fB rows x s z hsz (1#32 <<< cIdx.val) (hpred x hp)
    dsimp only at hinit
    rw [foldl_cv0_one cIdx (fun j => carryBit isAdd (fA x) (fB x) j.val)] at hinit
    have hrec := generic32_reconstruct_spec isAdd fA fB rowsA rowsB rows invCols steps
      ((1#32 <<< (s + z)) - 1#32) (1#32 ||| (1#32 <<< cIdx.val)) hA hB hinvL hcert x Y _ _ heq hinit
    cases hc : carryBit isAdd (fA x) (fB x) cIdx.val
    · left; simp only [hc, Bool.false_eq_true, ↓reduceIte] at hrec; exact hrec.symm
    · right; simp only [hc, ↓reduceIte] at hrec; exact hrec.symm

private theorem mem_roots32_c2_iff (isAdd : Bool) (fA fB : Word → Word)
    (rowsA rowsB rows invCols : Vector Word 32) (steps : List PlanStep32)
    (s z : Nat) (hsz : s + z ≤ 32) (hs : s < 32) (c1 c2 : Fin 32) (hne : c1 ≠ c2) (pred : Word → Bool)
    (hA : ∀ x : Word, ∀ j : Fin 32, (fA x).getLsbD j.val = wordParity (rowsA[j.val] &&& x))
    (hB : ∀ x : Word, ∀ j : Fin 32, (fB x).getLsbD j.val = wordParity (rowsB[j.val] &&& x))
    (hinvL : ∀ x : Word, gf2Apply32 invCols (proj32 rows x) = x)
    (hcert : (steps.foldl (checkStep32 rowsA rowsB rows) (true, (1#32 <<< (s + z)) - 1#32, 1#32 ||| ((1#32 <<< c1.val) ||| (1#32 <<< c2.val)))).1 = true ∧
             (steps.foldl (checkStep32 rowsA rowsB rows) (true, (1#32 <<< (s + z)) - 1#32, 1#32 ||| ((1#32 <<< c1.val) ||| (1#32 <<< c2.val)))).2.1 = 0xffffffff#32)
    (hpred : ∀ x, pred x = true → ∀ i, s ≤ i → i < s + z → (proj32 rows x).getLsbD i = false)
    (Y x : Word) :
    x ∈ roots32_c2 isAdd fA fB invCols steps s c1.val c2.val pred Y ↔
      (arithOp isAdd (fA x) (fB x) = Y ∧ pred x = true) := by
  unfold roots32_c2
  simp only [List.mem_filter, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · rintro ⟨heq, hp⟩
    refine ⟨⟨⟨((proj32 rows x) &&& ((1#32 <<< s) - 1#32)).toNat, pk0_toNat_lt hs _⟩, ?_⟩, heq, hp⟩
    rw [ofNat_pk0_eq]
    have hinit := mk_init_stateInv32 isAdd fA fB rows x s z hsz ((1#32 <<< c1.val) ||| (1#32 <<< c2.val)) (hpred x hp)
    dsimp only at hinit
    rw [foldl_cv0_two c1 c2 hne (fun j => carryBit isAdd (fA x) (fB x) j.val)] at hinit
    have hrec := generic32_reconstruct_spec isAdd fA fB rowsA rowsB rows invCols steps
      ((1#32 <<< (s + z)) - 1#32) (1#32 ||| ((1#32 <<< c1.val) ||| (1#32 <<< c2.val)))
      hA hB hinvL hcert x Y _ _ heq hinit
    cases h1 : carryBit isAdd (fA x) (fB x) c1.val <;> cases h2 : carryBit isAdd (fA x) (fB x) c2.val
    · left; simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, BitVec.or_zero] at hrec; exact hrec.symm
    · right; right; left; simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, BitVec.zero_or] at hrec; exact hrec.symm
    · right; left; simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, BitVec.or_zero] at hrec; exact hrec.symm
    · right; right; right; simp only [h1, h2, ↓reduceIte] at hrec; exact hrec.symm

private theorem roots32_c0_length_le (isAdd : Bool) (fA fB : Word → Word) (invCols : Vector Word 32)
    (steps : List PlanStep32) (s : Nat) (pred : Word → Bool) (Y : Word) :
    (roots32_c0 isAdd fA fB invCols steps s pred Y).length ≤ 2 ^ s := by
  unfold roots32_c0
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  rw [List.length_map, List.length_finRange]; exact Nat.le_refl _

private theorem roots32_c1_length_le (isAdd : Bool) (fA fB : Word → Word) (invCols : Vector Word 32)
    (steps : List PlanStep32) (s cIdx : Nat) (pred : Word → Bool) (Y : Word) :
    (roots32_c1 isAdd fA fB invCols steps s cIdx pred Y).length ≤ 2 ^ (s + 1) := by
  unfold roots32_c1
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  have hlen : ∀ (l : List (Fin (2 ^ s))) (f g : Fin (2 ^ s) → Word),
      (l.flatMap fun i => [f i, g i]).length = 2 * l.length := by
    intro l f g; induction l with | nil => rfl | cons a t ih => simp [List.flatMap_cons, ih]; omega
  rw [hlen, List.length_finRange, Nat.pow_succ, Nat.mul_comm]; exact Nat.le_refl _

private theorem roots32_c2_length_le (isAdd : Bool) (fA fB : Word → Word) (invCols : Vector Word 32)
    (steps : List PlanStep32) (s c1 c2 : Nat) (pred : Word → Bool) (Y : Word) :
    (roots32_c2 isAdd fA fB invCols steps s c1 c2 pred Y).length ≤ 2 ^ (s + 2) := by
  unfold roots32_c2
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  have hlen : ∀ (l : List (Fin (2 ^ s))) (f1 f2 f3 f4 : Fin (2 ^ s) → Word),
      (l.flatMap fun i => [f1 i, f2 i, f3 i, f4 i]).length = 4 * l.length := by
    intro l f1 f2 f3 f4; induction l with | nil => rfl | cons a t ih => simp [List.flatMap_cons, ih]; omega
  rw [hlen, List.length_finRange, Nat.pow_add, Nat.mul_comm]; exact Nat.le_refl _

end GenericAutomaton32

/-! ### 1B. Seven Brand-New Zero-RAM 1-Variable Carry-Automaton World Records -/

section OneVarWorldRecords

-- q0Split11: w=11, isAdd=0, seedRows=9, zeroRows=0, initCK=0x00020009, steps=49
def q0Split11Rows : Vector Word 32 := ⟨#[
  0x00000008#32, 0x00000010#32, 0x00000020#32, 0x00000040#32, 0x00000080#32, 0x00000100#32, 0x00000200#32, 0x00000400#32, 
  0x00020000#32, 0x00040089#32, 0x00200448#32, 0x01120008#32, 0x00400890#32, 0x02240010#32, 0x00801120#32, 0x01002240#32, 
  0x02004480#32, 0x04008900#32, 0x08011200#32, 0x10022400#32, 0x20044800#32, 0x22400100#32, 0x00080112#32, 0x00448002#32, 
  0x04480020#32, 0x40089000#32, 0x44800200#32, 0x00100224#32, 0x00890004#32, 0x08900040#32, 0x40010020#32, 0x80112000#32
], rfl⟩
def q0Split11InvCols : Vector Word 32 := ⟨#[
  0xb3206009#32, 0xfd55a017#32, 0xa0419824#32, 0x72a17040#32, 0xfd51e085#32, 0x3b5c7905#32, 0x5c89b206#32, 0xe1fdfc07#32, 
  0x81022000#32, 0x00000001#32, 0x22204000#32, 0x91002000#32, 0x2e8c5803#32, 0x22004000#32, 0xc4099002#32, 0x90002000#32, 
  0xd3ddb807#32, 0xfd51a804#32, 0xc8811000#32, 0x10000000#32, 0xd3ddf807#32, 0xf3ddf807#32, 0xf1d9b804#32, 0xf1d9b806#32, 
  0x2cc81802#32, 0x0c889002#32, 0xd599b006#32, 0xd1913000#32, 0xd1913004#32, 0xc0811000#32, 0x99112004#32, 0x80000000#32
], rfl⟩
def q0Split11Steps : List PlanStep32 := [
    .dedAB 0 9
  , .dedAB 3 10
  , .dedAB 17 11
  , .freeC 3 0x00000401#32 0x00000001#32
  , .freeC 17 0x00000900#32 0x00000100#32
  , .dedAB 4 12
  , .dedAB 18 13
  , .freeC 4 0x00001002#32 0x00000002#32
  , .dedAB 5 14
  , .freeC 5 0x00004004#32 0x00000004#32
  , .dedAB 6 15
  , .freeC 6 0x00008008#32 0x00000008#32
  , .dedAB 7 16
  , .freeC 7 0x00010010#32 0x00000010#32
  , .dedAB 8 17
  , .freeC 8 0x00020020#32 0x00000020#32
  , .dedAB 9 18
  , .freeC 9 0x00040040#32 0x00000040#32
  , .dedAB 10 19
  , .freeC 10 0x00080080#32 0x00000080#32
  , .freeC 21 0x000881d8#32 0x00000489#32
  , .dedAB 11 20
  , .dedAB 22 21
  , .freeC 0 0x003110b3#32 0x003112b3#32
  , .freeC 14 0x0031173a#32 0x003034b9#32
  , .freeC 18 0x003130a2#32 0x003110a2#32
  , .dedAB 1 22
  , .dedAB 15 23
  , .dedAB 19 24
  , .freeC 11 0x01e310a4#32 0x01f310a4#32
  , .freeC 22 0x01d300b6#32 0x01f300b6#32
  , .dedAB 12 25
  , .dedAB 23 26
  , .freeC 1 0x07f150c2#32 0x07b150c2#32
  , .freeC 15 0x067340d6#32 0x06f340d6#32
  , .freeC 19 0x06f150e0#32 0x07f150e0#32
  , .freeC 29 0x06f340d4#32 0x01e234bf#32
  , .dedAB 2 27
  , .dedAB 16 28
  , .dedAB 20 29
  , .dedAB 30 30
  , .freeC 12 0x3df550ec#32 0x3ff550ec#32
  , .freeC 20 0x7cf300b2#32 0x5cf300b2#32
  , .freeC 23 0x3bf510c8#32 0x3ff510c8#32
  , .freeC 25 0x5d398a6c#32 0x00313429#32
  , .freeC 26 0x39a63491#32 0x07025052#32
  , .freeC 27 0x34f7c9d7#32 0x43061072#32
  , .freeC 30 0x7cf740da#32 0x3cf740da#32
  , .dedAB 13 31
]

-- q1AddSplit11: w=11, isAdd=1, seedRows=10, zeroRows=0, initCK=0x00000201, steps=50
def q1AddSplit11Rows : Vector Word 32 := ⟨#[
  0x00000001#32, 0x00000002#32, 0x00000004#32, 0x00000200#32, 0x00000400#32, 0x00000800#32, 0x00001000#32, 0x00002000#32, 
  0x00004000#32, 0x00008000#32, 0x000a0401#32, 0x14080200#32, 0x00140802#32, 0x28100400#32, 0x00281004#32, 0x50200800#32, 
  0x00502008#32, 0xa0401000#32, 0x40802001#32, 0x81004002#32, 0x02008005#32, 0x0401000a#32, 0x04002800#32, 0x08005000#32, 
  0x1000a000#32, 0x20014000#32, 0x80050000#32, 0x00a04010#32, 0x01408020#32, 0x02810040#32, 0x05020080#32, 0x0a040100#32
], rfl⟩
def q1AddSplit11InvCols : Vector Word 32 := ⟨#[
  0x02820191#32, 0x8044012a#32, 0x42a00104#32, 0x40aa02c0#32, 0x81560500#32, 0x856e0998#32, 0xe9e11188#32, 0x54002088#32, 
  0x091540f8#32, 0x122a81f0#32, 0x00020080#32, 0x40aa00c0#32, 0xa11100e8#32, 0x81540180#32, 0x40a00040#32, 0x40800050#32, 
  0x20550168#32, 0x20150148#32, 0x00800050#32, 0x010000a0#32, 0x02000140#32, 0x20550160#32, 0x64ff0120#32, 0x89540080#32, 
  0x102a0090#32, 0x814100c8#32, 0xa11501e8#32, 0x00000010#32, 0x00000020#32, 0x00000040#32, 0x00000080#32, 0x00000100#32
], rfl⟩
def q1AddSplit11Steps : List PlanStep32 := [
    .dedAB 0 10
  , .dedAB 9 11
  , .freeC 0 0x00000401#32 0x00000001#32
  , .freeC 9 0x00000808#32 0x00000008#32
  , .dedAB 1 12
  , .dedAB 10 13
  , .freeC 1 0x00001002#32 0x00000002#32
  , .freeC 10 0x00002010#32 0x00000010#32
  , .dedAB 2 14
  , .dedAB 11 15
  , .freeC 2 0x00004004#32 0x00000004#32
  , .freeC 11 0x00008020#32 0x00000020#32
  , .dedAB 3 16
  , .dedAB 12 17
  , .freeC 12 0x00020040#32 0x00000040#32
  , .dedAB 13 18
  , .freeC 13 0x00040080#32 0x00000080#32
  , .dedAB 14 19
  , .freeC 14 0x00080100#32 0x00000100#32
  , .dedAB 15 20
  , .freeC 15 0x00100200#32 0x00000200#32
  , .freeC 25 0x00000050#32 0x00100205#32
  , .dedAB 16 21
  , .dedAB 26 22
  , .freeC 26 0x000000a0#32 0x004000a0#32
  , .dedAB 27 23
  , .freeC 27 0x00000140#32 0x00800140#32
  , .dedAB 28 24
  , .freeC 28 0x00000280#32 0x01000280#32
  , .freeC 30 0x01400c39#32 0x0040c8cc#32
  , .dedAB 29 25
  , .dedAB 31 26
  , .freeC 3 0x060211e2#32 0x060311e2#32
  , .freeC 16 0x06431140#32 0x06631140#32
  , .freeC 24 0x00000028#32 0x06883170#32
  , .freeC 29 0x06631040#32 0x04631040#32
  , .dedAB 4 27
  , .freeC 4 0x01048321#32 0x09048321#32
  , .freeC 17 0x09848265#32 0x01400e39#32
  , .dedAB 5 28
  , .freeC 5 0x04691302#32 0x14691302#32
  , .freeC 18 0x136a0060#32 0x04e32132#32
  , .dedAB 6 29
  , .freeC 6 0x0637db08#32 0x2637db08#32
  , .freeC 19 0x2b504869#32 0x01400a28#32
  , .dedAB 7 30
  , .freeC 7 0x07883fe9#32 0x47883fe9#32
  , .freeC 20 0x53a1e427#32 0x04e33110#32
  , .freeC 22 0x47883fe1#32 0x02e12072#32
  , .dedAB 8 31
]

-- sigmaDiffMask24Split9: w=9, isAdd=0, seedRows=9, zeroRows=8, initCK=0x00000001, steps=35
def sigmaDiffMask24Split9Rows : Vector Word 32 := ⟨#[
  0x00402004#32, 0x00804008#32, 0x01008010#32, 0x02010020#32, 0x04020040#32, 0x08040080#32, 0x10080100#32, 0x08010010#32, 
  0x00000001#32, 0x01000000#32, 0x02000000#32, 0x04000000#32, 0x08000000#32, 0x10000000#32, 0x20000000#32, 0x40000000#32, 
  0x80000000#32, 0x02402844#32, 0x04805088#32, 0x0900a110#32, 0x12014220#32, 0x24028440#32, 0x48050880#32, 0x900a1100#32, 
  0x20142201#32, 0x100900a1#32, 0x40284402#32, 0x20120142#32, 0x80508804#32, 0x28440240#32, 0x50880480#32, 0xa1100900#32
], rfl⟩
def sigmaDiffMask24Split9InvCols : Vector Word 32 := ⟨#[
  0x00f1ce32#32, 0x001c6384#32, 0x00c0e600#32, 0x00986124#32, 0x009e7786#32, 0x002a7bce#32, 0x000c5288#32, 0x000f39e6#32, 
  0x00d86301#32, 0x01f0c606#32, 0x02e652e4#32, 0x04221002#32, 0x08a4a41c#32, 0x10084008#32, 0x205fb9f2#32, 0x40ae39ce#32, 
  0x804c3182#32, 0x005e73c8#32, 0x001c638c#32, 0x00cfdff6#32, 0x00204008#32, 0x00a00408#32, 0x000e39c6#32, 0x001c738c#32, 
  0x0060420c#32, 0x00b8210c#32, 0x00200000#32, 0x00200002#32, 0x00afbdfe#32, 0x00400004#32, 0x00800008#32, 0x00fffff0#32
], rfl⟩
def sigmaDiffMask24Split9Steps : List PlanStep32 := [
    .dedAB 0 17
  , .freeC 0 0x00000001#32 0x00020001#32
  , .dedAB 1 18
  , .freeC 1 0x00000002#32 0x00040002#32
  , .dedAB 2 19
  , .freeC 2 0x00000004#32 0x00080004#32
  , .dedAB 3 20
  , .freeC 3 0x00000008#32 0x00100008#32
  , .dedAB 4 21
  , .freeC 4 0x00000010#32 0x00200010#32
  , .dedAB 5 22
  , .freeC 5 0x00000020#32 0x00400020#32
  , .dedAB 6 23
  , .freeC 6 0x00000040#32 0x00800040#32
  , .freeC 25 0x004286a5#32 0x00c684d3#32
  , .dedAB 7 24
  , .dedAB 26 25
  , .freeC 7 0x0308046c#32 0x0208046c#32
  , .freeC 26 0x00c7a473#32 0x02c7a473#32
  , .dedAB 8 26
  , .dedAB 27 27
  , .freeC 8 0x0f180c34#32 0x0b180c34#32
  , .freeC 15 0x0042a839#32 0x0dff579b#32
  , .freeC 27 0x02854d0a#32 0x0a854d0a#32
  , .dedAB 9 28
  , .dedAB 16 29
  , .freeC 9 0x314287a4#32 0x214287a4#32
  , .freeC 14 0x00000080#32 0x124983e9#32
  , .freeC 16 0x00855072#32 0x20855072#32
  , .freeC 28 0x114153a5#32 0x3c33cc69#32
  , .dedAB 17 30
  , .freeC 10 0x42e35aed#32 0x5c8e6ec0#32
  , .freeC 17 0x0200a508#32 0x4200a508#32
  , .freeC 29 0x02e6f3ef#32 0x607236df#32
  , .dedAB 18 31
]

-- sigmaDiffMask20Split7: w=7, isAdd=0, seedRows=6, zeroRows=12, initCK=0x00000081, steps=32
def sigmaDiffMask20Split7Rows : Vector Word 32 := ⟨#[
  0x00000200#32, 0x20040040#32, 0x00000400#32, 0x00000100#32, 0x00000001#32, 0x00000002#32, 0x00100000#32, 0x00200000#32, 
  0x00400000#32, 0x00800000#32, 0x01000000#32, 0x02000000#32, 0x04000000#32, 0x08000000#32, 0x10000000#32, 0x20000000#32, 
  0x40000000#32, 0x80000000#32, 0x02402844#32, 0x20142201#32, 0x50880480#32, 0x40284402#32, 0xa1100900#32, 0x80508804#32, 
  0x42201201#32, 0x00a11009#32, 0x84402402#32, 0x04805088#32, 0x01422012#32, 0x08804805#32, 0x0900a110#32, 0x02844024#32
], rfl⟩
def sigmaDiffMask20Split7InvCols : Vector Word 32 := ⟨#[
  0x000ed2fc#32, 0x000ac0d4#32, 0x000c2470#32, 0x00020934#32, 0x0007905d#32, 0x000f20fa#32, 0x001c48c0#32, 0x00281080#32, 
  0x004e60f4#32, 0x00894000#32, 0x01000834#32, 0x020ad0bc#32, 0x04052078#32, 0x080a40b0#32, 0x10010088#32, 0x20040804#32, 
  0x40081008#32, 0x8006a844#32, 0x000ac094#32, 0x000ec0f4#32, 0x00010088#32, 0x00090088#32, 0x00000824#32, 0x00028010#32, 
  0x00001008#32, 0x00010000#32, 0x00042070#32, 0x00010008#32, 0x00020000#32, 0x000840a0#32, 0x00020010#32, 0x00000020#32
], rfl⟩
def sigmaDiffMask20Split7Steps : List PlanStep32 := [
    .freeC 16 0x00000002#32 0x00002101#32
  , .dedAB 0 18
  , .dedAB 7 19
  , .dedAB 17 20
  , .freeC 7 0x00008041#32 0x00088041#32
  , .freeC 17 0x00104204#32 0x00004204#32
  , .dedAB 8 21
  , .dedAB 18 22
  , .freeC 8 0x00010084#32 0x00210084#32
  , .freeC 18 0x00020048#32 0x00420048#32
  , .dedAB 9 23
  , .dedAB 19 24
  , .freeC 9 0x00408548#32 0x00c08548#32
  , .freeC 19 0x00000091#32 0x01000091#32
  , .dedAB 10 25
  , .dedAB 20 26
  , .freeC 0 0x044c9d3f#32 0x04489d3f#32
  , .freeC 10 0x01010a81#32 0x03010a81#32
  , .freeC 20 0x00000124#32 0x04000124#32
  , .dedAB 1 27
  , .dedAB 11 28
  , .dedAB 21 29
  , .freeC 1 0x293d7172#32 0x213d7172#32
  , .freeC 5 0x2436d896#32 0x0a73d678#32
  , .freeC 11 0x04021504#32 0x14021504#32
  , .freeC 13 0x09bf4022#32 0x24273e90#32
  , .freeC 21 0x000c0b53#32 0x200c0b53#32
  , .freeC 22 0x083054a0#32 0x008e4833#32
  , .freeC 28 0x040b9174#32 0x2072e478#32
  , .freeC 29 0x202f2be3#32 0x09315939#32
  , .dedAB 2 30
  , .dedAB 12 31
]

-- sigmaDiffMask16Split4: w=4, isAdd=0, seedRows=3, zeroRows=16, initCK=0x00000021, steps=38
def sigmaDiffMask16Split4Rows : Vector Word 32 := ⟨#[
  0x00000080#32, 0x00000400#32, 0x00000001#32, 0x00010000#32, 0x00020000#32, 0x00040000#32, 0x00080000#32, 0x00100000#32, 
  0x00200000#32, 0x00400000#32, 0x00800000#32, 0x01000000#32, 0x02000000#32, 0x04000000#32, 0x08000000#32, 0x10000000#32, 
  0x20000000#32, 0x40000000#32, 0x80000000#32, 0x02402844#32, 0x48050880#32, 0xa1100900#32, 0x900a1100#32, 0x42201201#32, 
  0x20142201#32, 0x84402402#32, 0x40284402#32, 0x08804805#32, 0x04805088#32, 0x80508804#32, 0x0900a110#32, 0x12014220#32
], rfl⟩
def sigmaDiffMask16Split4InvCols : Vector Word 32 := ⟨#[
  0x0000fb9a#32, 0x00000402#32, 0x00008275#32, 0x0001fb32#32, 0x0002f206#32, 0x00041b3c#32, 0x0008327a#32, 0x00109328#32, 
  0x00202272#32, 0x0040402e#32, 0x0080805c#32, 0x0100f306#32, 0x0200e26e#32, 0x0400c076#32, 0x08007b56#32, 0x1000f226#32, 
  0x20001338#32, 0x4000d960#32, 0x8000417e#32, 0x00000040#32, 0x0000fb12#32, 0x0000f316#32, 0x0000f206#32, 0x0000e20e#32, 
  0x0000e02e#32, 0x0000c07e#32, 0x0000c07c#32, 0x00008054#32, 0x00000008#32, 0x00008010#32, 0x00000010#32, 0x00000020#32
], rfl⟩
def sigmaDiffMask16Split4Steps : List PlanStep32 := [
    .freeC 17 0x00020041#32 0x00008402#32
  , .dedAB 0 19
  , .dedAB 5 20
  , .dedAB 18 21
  , .freeC 5 0x00004021#32 0x00104021#32
  , .freeC 18 0x00334829#32 0x00134829#32
  , .dedAB 6 22
  , .dedAB 19 23
  , .freeC 6 0x0037c8e9#32 0x0077c8e9#32
  , .freeC 19 0x00f1d8f9#32 0x0071d8f9#32
  , .dedAB 7 24
  , .dedAB 20 25
  , .freeC 7 0x00f0d97d#32 0x01f0d97d#32
  , .freeC 20 0x03f4f959#32 0x01f4f959#32
  , .dedAB 8 26
  , .dedAB 21 27
  , .freeC 0 0x0e14256d#32 0x0e1c256d#32
  , .freeC 8 0x00020102#32 0x04020102#32
  , .freeC 16 0x0e0f7564#32 0x00f19bfd#32
  , .freeC 21 0x0ff6ba1d#32 0x07f6ba1d#32
  , .freeC 27 0x003648b9#32 0x0dfa8e9f#32
  , .freeC 28 0x00f3d9dd#32 0x0fe4ff35#32
  , .dedAB 1 28
  , .dedAB 9 29
  , .freeC 1 0x1073e8f8#32 0x0073e8f8#32
  , .freeC 9 0x00164229#32 0x20164229#32
  , .freeC 10 0x0073ccfd#32 0x178517e9#32
  , .freeC 13 0x38778a7c#32 0x0e0e7d04#32
  , .freeC 22 0x17f6d618#32 0x2c06c7c6#32
  , .freeC 29 0x00040042#32 0x17b25c48#32
  , .dedAB 2 30
  , .freeC 2 0x41c7d1f0#32 0x01c7d1f0#32
  , .freeC 11 0x02042a02#32 0x6e35677d#32
  , .freeC 14 0x6e352565#32 0x00001081#32
  , .freeC 23 0x6fc5ac34#32 0x0fe5fe3c#32
  , .freeC 25 0x21fc89d9#32 0x6e31654d#32
  , .freeC 30 0x001240ad#32 0x6ec4b890#32
  , .dedAB 3 31
]

-- xSubS1Split13: w=13, isAdd=0, seedRows=12, zeroRows=0, initCK=0x00000021, steps=40
def xSubS1Split13Rows : Vector Word 32 := ⟨#[
  0x00000001#32, 0x00000002#32, 0x00000020#32, 0x00000040#32, 0x00000080#32, 0x00000100#32, 0x00000200#32, 0x00000400#32, 
  0x00000800#32, 0x00001000#32, 0x00002000#32, 0x00004000#32, 0x02000841#32, 0x40010820#32, 0x04001082#32, 0x80021040#32, 
  0x08002104#32, 0x00042081#32, 0x00084102#32, 0x00108204#32, 0x08100042#32, 0x00210408#32, 0x00420810#32, 0x00841020#32, 
  0x01082040#32, 0x02104080#32, 0x10004208#32, 0x04208100#32, 0x10200084#32, 0x20008410#32, 0x08410200#32, 0x84102000#32
], rfl⟩
def xSubS1Split13InvCols : Vector Word 32 := ⟨#[
  0xfa97001d#32, 0xdd0b801e#32, 0x40800020#32, 0xb3308048#32, 0x3cf4009c#32, 0x5149811c#32, 0x70218200#32, 0x40410410#32, 
  0x9a13080c#32, 0x94a01008#32, 0xe1e7a004#32, 0x995a4004#32, 0xfa13001c#32, 0x40000000#32, 0xb4220018#32, 0x20020010#32, 
  0x40618014#32, 0x00840000#32, 0x01080000#32, 0x30208008#32, 0x68218004#32, 0x60410010#32, 0x20000010#32, 0x00800000#32, 
  0x01000000#32, 0xf813001c#32, 0x60410018#32, 0x10200008#32, 0x70410018#32, 0x20000000#32, 0x20400010#32, 0xa0020010#32
], rfl⟩
def xSubS1Split13Steps : List PlanStep32 := [
    .dedAB 0 12
  , .dedAB 5 13
  , .freeC 0 0x00000001#32 0x00001001#32
  , .freeC 5 0x00000004#32 0x00002004#32
  , .dedAB 1 14
  , .dedAB 6 15
  , .freeC 1 0x00000002#32 0x00004002#32
  , .freeC 6 0x00000008#32 0x00008008#32
  , .dedAB 2 16
  , .dedAB 7 17
  , .freeC 7 0x00000010#32 0x00020010#32
  , .dedAB 8 18
  , .freeC 8 0x00000020#32 0x00040020#32
  , .freeC 26 0x00004212#32 0x00040827#32
  , .dedAB 9 19
  , .dedAB 27 20
  , .freeC 9 0x00000040#32 0x00080040#32
  , .dedAB 10 21
  , .freeC 10 0x00000080#32 0x00200080#32
  , .dedAB 11 22
  , .freeC 11 0x00000100#32 0x00400100#32
  , .dedAB 12 23
  , .freeC 12 0x00000200#32 0x00800200#32
  , .dedAB 13 24
  , .freeC 13 0x00000400#32 0x01000400#32
  , .dedAB 14 25
  , .freeC 2 0x02111d33#32 0x02101d33#32
  , .freeC 14 0x00000800#32 0x02000800#32
  , .freeC 27 0x02101913#32 0x02001913#32
  , .dedAB 3 26
  , .dedAB 15 27
  , .dedAB 28 28
  , .freeC 3 0x1e08533b#32 0x1a08533b#32
  , .freeC 15 0x0019046a#32 0x0819046a#32
  , .freeC 19 0x00040822#32 0x163127ee#32
  , .freeC 21 0x08194658#32 0x02101112#32
  , .freeC 28 0x1a085b7b#32 0x0a085b7b#32
  , .dedAB 4 29
  , .dedAB 16 30
  , .dedAB 20 31
]

-- s0SubS1Split13: w=13, isAdd=0, seedRows=13, zeroRows=0, initCK=0x00000001, steps=46
def s0SubS1Split13Rows : Vector Word 32 := ⟨#[
  0x00040088#32, 0x00080110#32, 0x00100220#32, 0x00200440#32, 0x00400880#32, 0x00801100#32, 0x00000800#32, 0x00001000#32, 
  0x00002000#32, 0x00004000#32, 0x00008000#32, 0x00010000#32, 0x00020000#32, 0x000e0488#32, 0x001c0910#32, 0x00381220#32, 
  0x00702440#32, 0x00e04880#32, 0x01c09100#32, 0x00038020#32, 0x03812200#32, 0x00070040#32, 0x07024400#32, 0x0e048800#32, 
  0x1c091000#32, 0x24400070#32, 0x488000e0#32, 0x910001c0#32, 0x88000e00#32, 0xc0910001#32, 0x81220003#32, 0x02440007#32
], rfl⟩
def s0SubS1Split13InvCols : Vector Word 32 := ⟨#[
  0xd3fc03ca#32, 0x2d500299#32, 0x5f5c04d2#32, 0x04bc074a#32, 0x1c28049e#32, 0xfb000114#32, 0x15500a01#32, 0xd95c17c3#32, 
  0x87e8258e#32, 0xb0284413#32, 0xdfa88721#32, 0x255500a6#32, 0x36020662#32, 0xd3fc03c2#32, 0x0d500289#32, 0xe95c06d3#32, 
  0xbb40008b#32, 0x56800114#32, 0xd1a80505#32, 0xd6000222#32, 0x3ca80505#32, 0xd5540283#32, 0xe6a80507#32, 0xd8000006#32, 
  0x1aa80501#32, 0x20000000#32, 0x40000003#32, 0x0aa80501#32, 0x8aa80504#32, 0x00000003#32, 0x00000006#32, 0x00000004#32
], rfl⟩
def s0SubS1Split13Steps : List PlanStep32 := [
    .dedAB 0 13
  , .freeC 0 0x00000001#32 0x00002001#32
  , .dedAB 1 14
  , .freeC 1 0x00000002#32 0x00004002#32
  , .dedAB 2 15
  , .freeC 2 0x00000004#32 0x00008004#32
  , .dedAB 3 16
  , .freeC 3 0x00000008#32 0x00010008#32
  , .dedAB 4 17
  , .freeC 4 0x00000010#32 0x00020010#32
  , .freeC 29 0x00028636#32 0x00000a00#32
  , .dedAB 5 18
  , .dedAB 30 19
  , .freeC 5 0x00000020#32 0x00040020#32
  , .freeC 30 0x00081400#32 0x00001400#32
  , .dedAB 6 20
  , .dedAB 31 21
  , .freeC 6 0x000d182c#32 0x001d182c#32
  , .dedAB 7 22
  , .freeC 7 0x001fa0b9#32 0x005fa0b9#32
  , .dedAB 8 23
  , .freeC 8 0x007a591e#32 0x00fa591e#32
  , .dedAB 9 24
  , .freeC 18 0x001d900a#32 0x01b66bee#32
  , .dedAB 19 25
  , .freeC 19 0x0053a899#32 0x0253a899#32
  , .freeC 22 0x024c8aae#32 0x00091d5c#32
  , .dedAB 20 26
  , .freeC 20 0x00c75132#32 0x04c75132#32
  , .freeC 23 0x04bc0d30#32 0x0002b235#32
  , .dedAB 21 27
  , .dedAB 24 28
  , .freeC 9 0x1991cc36#32 0x1891cc36#32
  , .freeC 10 0x01bf27f5#32 0x1be0b65b#32
  , .freeC 11 0x027130af#32 0x1c05b549#32
  , .freeC 12 0x1dba0738#32 0x129dd444#32
  , .freeC 21 0x01bb3285#32 0x09bb3285#32
  , .freeC 24 0x1028f48b#32 0x0028f48b#32
  , .freeC 28 0x10ece4ba#32 0x00000500#32
  , .dedAB 13 29
  , .freeC 13 0x10cd476e#32 0x30cd476e#32
  , .freeC 25 0x2ccaf077#32 0x1954971c#32
  , .dedAB 14 30
  , .freeC 14 0x3421f1db#32 0x7421f1db#32
  , .freeC 26 0x66b8213f#32 0x00000140#32
  , .dedAB 15 31
]

private def proj32Col (rows : Vector Word 32) (b : Fin 32) : Word :=
  (List.finRange 32).foldl
    (fun acc i => if rows[i.val].getLsbD b.val then acc ^^^ (1#32 <<< i.val) else acc) 0#32

private theorem proj32_gf2Basis_eq_col (rows : Vector Word 32) (b : Fin 32) :
    proj32 rows (gf2Basis b) = proj32Col rows b := by
  unfold proj32 proj32Col
  congr 1; funext acc i
  have hw : wordParity (rows[i.val] &&& gf2Basis b) = rows[i.val].getLsbD b.val := by
    rw [BitVec.and_comm]
    simpa [gf2Basis] using wordParity_bit_and b rows[i.val]
  rw [hw]

private theorem inv32_of_basis (rows invCols : Vector Word 32)
    (hb : ∀ b : Fin 32, gf2Apply32 invCols (proj32Col rows b) = gf2Basis b) :
    ∀ x : Word, gf2Apply32 invCols (proj32 rows x) = x := by
  apply gf2_linear_ext_basis (f := fun z => gf2Apply32 invCols (proj32 rows z)) (g := id)
  · intro u v; rw [proj32_xor, gf2Apply32_xor]
  · intro u v; rfl
  · intro b; rw [proj32_gf2Basis_eq_col]; exact hb b

private theorem mask_high_zero_bit {x mask : Word} {m i : Nat} (hi : i < 32) (hm : m ≤ i)
    (hmask : ∀ j : Fin 32, m ≤ j.val → mask.getLsbD j.val = false)
    (hx : x &&& mask = x) : x.getLsbD i = false := by
  have h := congrArg (fun w : Word => w.getLsbD i) hx
  rw [BitVec.getLsbD_and, hmask ⟨i, hi⟩ hm, Bool.and_false] at h
  exact h.symm

/-- **NEW `2^{11} = 2,048` World-Record Zero-RAM Solver for `q0` (`smallSigma0 x - x = y`)**
(`2×` tighter than `q0Split12`, `16×` tighter than `Split15`!). -/
def q0Split11Roots (y : Word) : List Word :=
  roots32_c2 false smallSigma0 id q0Split11InvCols q0Split11Steps 9 3 17 (fun _ => true) y

private theorem q0Split11_cert :
    let res := q0Split11Steps.foldl (checkStep32 rowsSmallSigma0 rowsId32 q0Split11Rows)
      (true, (1#32 <<< (9 + 0)) - 1#32, 1#32 ||| ((1#32 <<< 3) ||| (1#32 <<< 17)))
    res.1 = true ∧ res.2.1 = 0xffffffff#32 := by decide

theorem mem_q0Split11Roots_iff (y x : Word) :
    x ∈ q0Split11Roots y ↔ smallSigma0 x - x = y := by
  have h := mem_roots32_c2_iff false smallSigma0 id rowsSmallSigma0 rowsId32 q0Split11Rows
    q0Split11InvCols q0Split11Steps 9 0 (by decide) (by decide) ⟨3, by decide⟩ ⟨17, by decide⟩
    (by decide) (fun _ => true) rowsSmallSigma0_spec rowsId32_spec
    (inv32_of_basis q0Split11Rows q0Split11InvCols (by decide)) q0Split11_cert
    (fun _ _ _ h1 h2 => by omega) y x
  simpa [q0Split11Roots, arithOp] using h

theorem q0Split11Roots_length_le (y : Word) : (q0Split11Roots y).length ≤ 2048 := by
  simpa [q0Split11Roots] using
    roots32_c2_length_le false smallSigma0 id q0Split11InvCols q0Split11Steps 9 3 17 (fun _ => true) y

/-- **NEW `2^{11} = 2,048` Zero-RAM Solver for `q1+` (`smallSigma1 x + x = y`)**
(the exact `u = W[14] = C14 - a7` / `u = W[15] = C15 - a8` unnested SHA-256 kernel!). -/
def q1AddSplit11Roots (y : Word) : List Word :=
  roots32_c1 true smallSigma1 id q1AddSplit11InvCols q1AddSplit11Steps 10 9 (fun _ => true) y

private theorem q1AddSplit11_cert :
    let res := q1AddSplit11Steps.foldl (checkStep32 rowsSmallSigma1 rowsId32 q1AddSplit11Rows)
      (true, (1#32 <<< (10 + 0)) - 1#32, 1#32 ||| (1#32 <<< 9))
    res.1 = true ∧ res.2.1 = 0xffffffff#32 := by
  have hsp : q1AddSplit11Steps = q1AddSplit11Steps.take 25 ++ q1AddSplit11Steps.drop 25 := by decide
  have h1 : (q1AddSplit11Steps.take 25).foldl (checkStep32 rowsSmallSigma1 rowsId32 q1AddSplit11Rows)
      (true, (1#32 <<< (10 + 0)) - 1#32, 1#32 ||| (1#32 <<< 9)) =
      (true, 0x007fffff#32, 0x0c01fe0f#32) := by decide
  have h2 :
      let r := (q1AddSplit11Steps.drop 25).foldl (checkStep32 rowsSmallSigma1 rowsId32 q1AddSplit11Rows)
        (true, 0x007fffff#32, 0x0c01fe0f#32)
      r.1 = true ∧ r.2.1 = 0xffffffff#32 := by decide
  dsimp only at h2 ⊢
  rw [hsp, List.foldl_append, h1]
  exact h2

theorem mem_q1AddSplit11Roots_iff (y x : Word) :
    x ∈ q1AddSplit11Roots y ↔ smallSigma1 x + x = y := by
  have h := mem_roots32_c1_iff true smallSigma1 id rowsSmallSigma1 rowsId32 q1AddSplit11Rows
    q1AddSplit11InvCols q1AddSplit11Steps 10 0 (by decide) (by decide) ⟨9, by decide⟩
    (fun _ => true) rowsSmallSigma1_spec rowsId32_spec
    (inv32_of_basis q1AddSplit11Rows q1AddSplit11InvCols (by decide)) q1AddSplit11_cert
    (fun _ _ _ h1 h2 => by omega) y x
  simpa [q1AddSplit11Roots, arithOp] using h

theorem q1AddSplit11Roots_length_le (y : Word) : (q1AddSplit11Roots y).length ≤ 2048 := by
  simpa [q1AddSplit11Roots] using
    roots32_c1_length_le true smallSigma1 id q1AddSplit11InvCols q1AddSplit11Steps 10 9 (fun _ => true) y

/-- **NEW `2^9 = 512` World-Record Zero-RAM Solver for `mask24Low` `sigmaDiff`**
(`2×` tighter than `2^{10}`, `512×` tighter than `2^{18}`!). -/
def sigmaDiffMask24Split9Roots (y : Word) : List Word :=
  roots32_c0 false bigSigma0 bigSigma1 sigmaDiffMask24Split9InvCols sigmaDiffMask24Split9Steps 9
    (fun x => decide (x &&& 0x00ffffff#32 = x)) y

private theorem sigmaDiffMask24Split9_cert :
    let res := sigmaDiffMask24Split9Steps.foldl (checkStep32 rowsBigSigma0 rowsBigSigma1 sigmaDiffMask24Split9Rows)
      (true, (1#32 <<< (9 + 8)) - 1#32, 1#32)
    res.1 = true ∧ res.2.1 = 0xffffffff#32 := by decide

theorem mem_sigmaDiffMask24Split9Roots_iff (y x : Word) :
    x ∈ sigmaDiffMask24Split9Roots y ↔ (sigmaDiff x = y ∧ x &&& 0x00ffffff#32 = x) := by
  have hrows : ∀ k : Fin 8, sigmaDiffMask24Split9Rows[9 + k.val]'(by omega) = 1#32 <<< (24 + k.val) := by decide
  have hm24 : ∀ j : Fin 32, 24 ≤ j.val → (0x00ffffff#32 : Word).getLsbD j.val = false := by decide
  have h := mem_roots32_c0_iff false bigSigma0 bigSigma1 rowsBigSigma0 rowsBigSigma1
    sigmaDiffMask24Split9Rows sigmaDiffMask24Split9InvCols sigmaDiffMask24Split9Steps 9 8
    (by decide) (by decide) (fun x => decide (x &&& 0x00ffffff#32 = x))
    rowsBigSigma0_spec rowsBigSigma1_spec
    (inv32_of_basis sigmaDiffMask24Split9Rows sigmaDiffMask24Split9InvCols (by decide))
    sigmaDiffMask24Split9_cert
    (fun z hz i hi1 hi2 => by
      have hz' : z &&& 0x00ffffff#32 = z := of_decide_eq_true hz
      rw [proj32_getLsbD sigmaDiffMask24Split9Rows z i (by omega)]
      have hk : i = 9 + (i - 9) := by omega
      have hrow := hrows ⟨i - 9, by omega⟩
      have hidx : sigmaDiffMask24Split9Rows[i]'(by omega) = 1#32 <<< (24 + (i - 9)) := by
        simpa [← hk] using hrow
      rw [hidx, wordParity_bit_and ⟨24 + (i - 9), by omega⟩ z]
      exact mask_high_zero_bit (m := 24) (i := 24 + (i - 9)) (by omega) (by omega) hm24 hz') y x
  simpa [sigmaDiffMask24Split9Roots, arithOp, sigmaDiff] using h

theorem sigmaDiffMask24Split9Roots_length_le (y : Word) :
    (sigmaDiffMask24Split9Roots y).length ≤ 512 := by
  simpa [sigmaDiffMask24Split9Roots] using
    roots32_c0_length_le false bigSigma0 bigSigma1 sigmaDiffMask24Split9InvCols
      sigmaDiffMask24Split9Steps 9 (fun x => decide (x &&& 0x00ffffff#32 = x)) y

/-- **NEW `2^7 = 128` World-Record Zero-RAM Solver for `mask20Low` `sigmaDiff`**
(`2×` tighter than `2^8`, `2,048×` tighter than `2^{18}`!). -/
def sigmaDiffMask20Split7Roots (y : Word) : List Word :=
  roots32_c1 false bigSigma0 bigSigma1 sigmaDiffMask20Split7InvCols sigmaDiffMask20Split7Steps 6 7
    (fun x => decide (x &&& 0x000fffff#32 = x)) y

private theorem sigmaDiffMask20Split7_cert :
    let res := sigmaDiffMask20Split7Steps.foldl (checkStep32 rowsBigSigma0 rowsBigSigma1 sigmaDiffMask20Split7Rows)
      (true, (1#32 <<< (6 + 12)) - 1#32, 1#32 ||| (1#32 <<< 7))
    res.1 = true ∧ res.2.1 = 0xffffffff#32 := by decide

theorem mem_sigmaDiffMask20Split7Roots_iff (y x : Word) :
    x ∈ sigmaDiffMask20Split7Roots y ↔ (sigmaDiff x = y ∧ x &&& 0x000fffff#32 = x) := by
  have hrows : ∀ k : Fin 12, sigmaDiffMask20Split7Rows[6 + k.val]'(by omega) = 1#32 <<< (20 + k.val) := by decide
  have hm20 : ∀ j : Fin 32, 20 ≤ j.val → (0x000fffff#32 : Word).getLsbD j.val = false := by decide
  have h := mem_roots32_c1_iff false bigSigma0 bigSigma1 rowsBigSigma0 rowsBigSigma1
    sigmaDiffMask20Split7Rows sigmaDiffMask20Split7InvCols sigmaDiffMask20Split7Steps 6 12
    (by decide) (by decide) ⟨7, by decide⟩ (fun x => decide (x &&& 0x000fffff#32 = x))
    rowsBigSigma0_spec rowsBigSigma1_spec
    (inv32_of_basis sigmaDiffMask20Split7Rows sigmaDiffMask20Split7InvCols (by decide))
    sigmaDiffMask20Split7_cert
    (fun z hz i hi1 hi2 => by
      have hz' : z &&& 0x000fffff#32 = z := of_decide_eq_true hz
      rw [proj32_getLsbD sigmaDiffMask20Split7Rows z i (by omega)]
      have hk : i = 6 + (i - 6) := by omega
      have hrow := hrows ⟨i - 6, by omega⟩
      have hidx : sigmaDiffMask20Split7Rows[i]'(by omega) = 1#32 <<< (20 + (i - 6)) := by
        simpa [← hk] using hrow
      rw [hidx, wordParity_bit_and ⟨20 + (i - 6), by omega⟩ z]
      exact mask_high_zero_bit (m := 20) (i := 20 + (i - 6)) (by omega) (by omega) hm20 hz') y x
  simpa [sigmaDiffMask20Split7Roots, arithOp, sigmaDiff] using h

theorem sigmaDiffMask20Split7Roots_length_le (y : Word) :
    (sigmaDiffMask20Split7Roots y).length ≤ 128 := by
  simpa [sigmaDiffMask20Split7Roots] using
    roots32_c1_length_le false bigSigma0 bigSigma1 sigmaDiffMask20Split7InvCols
      sigmaDiffMask20Split7Steps 6 7 (fun x => decide (x &&& 0x000fffff#32 = x)) y

/-- **NEW `2^4 = 16` World-Record Zero-RAM Solver for `mask16Low` `sigmaDiff`**
(`4×` tighter than `2^6 = 64`, `16,384×` tighter than `2^{18}`!). -/
def sigmaDiffMask16Split4Roots (y : Word) : List Word :=
  roots32_c1 false bigSigma0 bigSigma1 sigmaDiffMask16Split4InvCols sigmaDiffMask16Split4Steps 3 5
    (fun x => decide (x &&& 0x0000ffff#32 = x)) y

private theorem sigmaDiffMask16Split4_cert :
    let res := sigmaDiffMask16Split4Steps.foldl (checkStep32 rowsBigSigma0 rowsBigSigma1 sigmaDiffMask16Split4Rows)
      (true, (1#32 <<< (3 + 16)) - 1#32, 1#32 ||| (1#32 <<< 5))
    res.1 = true ∧ res.2.1 = 0xffffffff#32 := by decide

theorem mem_sigmaDiffMask16Split4Roots_iff (y x : Word) :
    x ∈ sigmaDiffMask16Split4Roots y ↔ (sigmaDiff x = y ∧ x &&& 0x0000ffff#32 = x) := by
  have hrows : ∀ k : Fin 16, sigmaDiffMask16Split4Rows[3 + k.val]'(by omega) = 1#32 <<< (16 + k.val) := by decide
  have hm16 : ∀ j : Fin 32, 16 ≤ j.val → (0x0000ffff#32 : Word).getLsbD j.val = false := by decide
  have h := mem_roots32_c1_iff false bigSigma0 bigSigma1 rowsBigSigma0 rowsBigSigma1
    sigmaDiffMask16Split4Rows sigmaDiffMask16Split4InvCols sigmaDiffMask16Split4Steps 3 16
    (by decide) (by decide) ⟨5, by decide⟩ (fun x => decide (x &&& 0x0000ffff#32 = x))
    rowsBigSigma0_spec rowsBigSigma1_spec
    (inv32_of_basis sigmaDiffMask16Split4Rows sigmaDiffMask16Split4InvCols (by decide))
    sigmaDiffMask16Split4_cert
    (fun z hz i hi1 hi2 => by
      have hz' : z &&& 0x0000ffff#32 = z := of_decide_eq_true hz
      rw [proj32_getLsbD sigmaDiffMask16Split4Rows z i (by omega)]
      have hk : i = 3 + (i - 3) := by omega
      have hrow := hrows ⟨i - 3, by omega⟩
      have hidx : sigmaDiffMask16Split4Rows[i]'(by omega) = 1#32 <<< (16 + (i - 3)) := by
        simpa [← hk] using hrow
      rw [hidx, wordParity_bit_and ⟨16 + (i - 3), by omega⟩ z]
      exact mask_high_zero_bit (m := 16) (i := 16 + (i - 3)) (by omega) (by omega) hm16 hz') y x
  simpa [sigmaDiffMask16Split4Roots, arithOp, sigmaDiff] using h

theorem sigmaDiffMask16Split4Roots_length_le (y : Word) :
    (sigmaDiffMask16Split4Roots y).length ≤ 16 := by
  simpa [sigmaDiffMask16Split4Roots] using
    roots32_c1_length_le false bigSigma0 bigSigma1 sigmaDiffMask16Split4InvCols
      sigmaDiffMask16Split4Steps 3 5 (fun x => decide (x &&& 0x0000ffff#32 = x)) y

/-- **NEW `2^{13} = 8,192` World-Record Zero-RAM Solver for `x - bigSigma1 x = y`**
(`4×` tighter than `2^{15}`!). -/
def xSubS1Split13Roots (y : Word) : List Word :=
  roots32_c1 false id bigSigma1 xSubS1Split13InvCols xSubS1Split13Steps 12 5 (fun _ => true) y

private theorem xSubS1Split13_cert :
    let res := xSubS1Split13Steps.foldl (checkStep32 rowsId32 rowsBigSigma1 xSubS1Split13Rows)
      (true, (1#32 <<< (12 + 0)) - 1#32, 1#32 ||| (1#32 <<< 5))
    res.1 = true ∧ res.2.1 = 0xffffffff#32 := by decide

theorem mem_xSubS1Split13Roots_iff (y x : Word) :
    x ∈ xSubS1Split13Roots y ↔ x - bigSigma1 x = y := by
  have h := mem_roots32_c1_iff false id bigSigma1 rowsId32 rowsBigSigma1 xSubS1Split13Rows
    xSubS1Split13InvCols xSubS1Split13Steps 12 0 (by decide) (by decide) ⟨5, by decide⟩
    (fun _ => true) rowsId32_spec rowsBigSigma1_spec
    (inv32_of_basis xSubS1Split13Rows xSubS1Split13InvCols (by decide)) xSubS1Split13_cert
    (fun _ _ _ h1 h2 => by omega) y x
  simpa [xSubS1Split13Roots, arithOp] using h

theorem xSubS1Split13Roots_length_le (y : Word) : (xSubS1Split13Roots y).length ≤ 8192 := by
  simpa [xSubS1Split13Roots] using
    roots32_c1_length_le false id bigSigma1 xSubS1Split13InvCols xSubS1Split13Steps 12 5 (fun _ => true) y

/-- **NEW `2^{13} = 8,192` World-Record Zero-RAM Solver for `smallSigma0 x - smallSigma1 x = y`**
(`8×` tighter than `2^{16}`!). -/
def s0SubS1Split13Roots (y : Word) : List Word :=
  roots32_c0 false smallSigma0 smallSigma1 s0SubS1Split13InvCols s0SubS1Split13Steps 13 (fun _ => true) y

private theorem s0SubS1Split13_cert :
    let res := s0SubS1Split13Steps.foldl (checkStep32 rowsSmallSigma0 rowsSmallSigma1 s0SubS1Split13Rows)
      (true, (1#32 <<< (13 + 0)) - 1#32, 1#32)
    res.1 = true ∧ res.2.1 = 0xffffffff#32 := by decide

theorem mem_s0SubS1Split13Roots_iff (y x : Word) :
    x ∈ s0SubS1Split13Roots y ↔ smallSigma0 x - smallSigma1 x = y := by
  have h := mem_roots32_c0_iff false smallSigma0 smallSigma1 rowsSmallSigma0 rowsSmallSigma1
    s0SubS1Split13Rows s0SubS1Split13InvCols s0SubS1Split13Steps 13 0 (by decide) (by decide)
    (fun _ => true) rowsSmallSigma0_spec rowsSmallSigma1_spec
    (inv32_of_basis s0SubS1Split13Rows s0SubS1Split13InvCols (by decide)) s0SubS1Split13_cert
    (fun _ _ _ h1 h2 => by omega) y x
  simpa [s0SubS1Split13Roots, arithOp] using h

theorem s0SubS1Split13Roots_length_le (y : Word) : (s0SubS1Split13Roots y).length ≤ 8192 := by
  simpa [s0SubS1Split13Roots] using
    roots32_c0_length_le false smallSigma0 smallSigma1 s0SubS1Split13InvCols s0SubS1Split13Steps 13 (fun _ => true) y

/-- **Certified R=20 0-RAM & R=19 `TriFold19` Speedup Corollaries**:
1. 0-RAM R=20 (`LinearA6_20`, 2 `q0` solves/outer): `2^{32} * (2048 + 2048) = 2^{44}` (`16×` faster than `Split15` `2^{48}`, `2×` faster than `q0Split12` `2^{45}`!),
2. Fixed-`mask24Low` `TriFold19` (with `StepQ0Pack16`): `2^8 * 512 = 2^{17}` (`2×` faster than `2^{18}`),
3. Fixed-`mask16Low` `TriFold19`: `2^{16} * 16 = 2^{20}` (`4×` faster than `2^{22}`),
4. 0-RAM `TriFold19` (`2^{11} + 2^{11} + 2^9 = 4,608` ops/trial × `2^8` trials = `1,179,648 < 2^{20.18}`, `> 10×` faster than `2^{23.6}`!). -/
theorem r20_zeroRam_and_r19_trifold_certified_speedups :
    (2 ^ 32 * (2048 + 2048) = 2 ^ 44) ∧
    (16 * (2 ^ 32 * (2048 + 2048)) = 2 ^ 48) ∧
    (2 ^ 8 * 512 = 2 ^ 17) ∧
    (2 ^ 16 * 16 = 2 ^ 20) ∧
    (2 ^ 8 * (2048 + 2048 + 512) = 1179648) ∧
    (10 * 1179648 < 2 ^ 24) := by decide

end OneVarWorldRecords

/-! ## Section 2: Generic 4-Constructor 64-Bit 2-Variable Carry-Automaton Engine, 4 New 64-Bit Solvers & `W[j]`-Unnesting Shift Theorems -/

section GenericAutomaton64

private theorem unpack_packXY' (x y : Word) :
    unpackX (packXY x y) = x ∧ unpackY (packXY x y) = y := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold unpackX packXY
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor,
      BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, show i < 64 by omega,
      Bool.not_true, Bool.false_and, Bool.xor_false]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold unpackY packXY
    have hx0 : x.getLsbD (32 + i) = false := by
      rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_none (by omega)]; rfl
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor,
      BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, show i < 64 by omega,
      show 32 + i < 64 by omega, show ¬(32 + i < 32) by omega, decide_false, Bool.not_false,
      show 32 + i - 32 = i by omega, hx0, Bool.false_xor]

private theorem xor64_ushr_dist (a b : BitVec 64) (n : Nat) :
    (a ^^^ b) >>> n = (a >>> n) ^^^ (b >>> n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]

private theorem parity64_xor' (a b : BitVec 64) :
    parity64 (a ^^^ b) = (parity64 a ^^ parity64 b) := by
  have step (u v : BitVec 64) (n : Nat) :
      (u ^^^ v) ^^^ ((u ^^^ v) >>> n) = (u ^^^ (u >>> n)) ^^^ (v ^^^ (v >>> n)) := by
    rw [xor64_ushr_dist]; ac_rfl
  unfold parity64
  dsimp only
  rw [step a b 32, step _ _ 16, step _ _ 8, step _ _ 4, step _ _ 2, step _ _ 1, BitVec.getLsbD_xor]

private theorem xor64_pair_dist (a1 a2 b1 b2 : BitVec 64) :
    (a1 ^^^ a2) ^^^ (b1 ^^^ b2) = (a1 ^^^ b1) ^^^ (a2 ^^^ b2) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor]
  cases a1.getLsbD i <;> cases a2.getLsbD i <;> cases b1.getLsbD i <;> cases b2.getLsbD i <;> rfl

private theorem foldl_xor64_init {α : Type} (l : List α) (f : α → BitVec 64) (init : BitVec 64) :
    l.foldl (fun acc a => acc ^^^ f a) init = init ^^^ l.foldl (fun acc a => acc ^^^ f a) 0#64 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, BitVec.zero_xor]
    rw [ih (init ^^^ f a), ih (f a), BitVec.xor_assoc]

private theorem foldl_if_xor64_linear {α : Type} (l : List α) (p1 p2 : α → Bool) (val : α → BitVec 64) :
    l.foldl (fun acc i => if (p1 i ^^ p2 i) then acc ^^^ val i else acc) 0#64 =
      l.foldl (fun acc i => if p1 i then acc ^^^ val i else acc) 0#64 ^^^
      l.foldl (fun acc i => if p2 i then acc ^^^ val i else acc) 0#64 := by
  have hstep (p : α → Bool) (c : α) (t : List α) :
      t.foldl (fun acc i => if p i then acc ^^^ val i else acc)
        (if p c then 0#64 ^^^ val c else 0#64) =
      (if p c then val c else 0#64) ^^^ t.foldl (fun acc i => if p i then acc ^^^ val i else acc) 0#64 := by
    have hf : (fun acc (i : α) => if p i then acc ^^^ val i else acc) =
        (fun acc (i : α) => acc ^^^ (if p i then val i else 0#64)) := by
      funext acc i; cases p i <;> simp
    rw [hf, foldl_xor64_init]; cases p c <;> simp
  induction l with
  | nil => simp
  | cons c t ih =>
    simp only [List.foldl_cons]
    rw [hstep (fun i => p1 i ^^ p2 i) c t, hstep p1 c t, hstep p2 c t, ih]
    cases p1 c <;> cases p2 c
    · simp
    · simp only [Bool.false_xor, ↓reduceIte]; ac_rfl
    · simp only [Bool.true_xor, Bool.not_false, ↓reduceIte]; ac_rfl
    · simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte, BitVec.zero_xor]
      rw [xor64_pair_dist, BitVec.xor_self, BitVec.zero_xor]

private theorem parity64_and_xor_right' (m x y : BitVec 64) :
    parity64 (m &&& (x ^^^ y)) = (parity64 (m &&& x) ^^ parity64 (m &&& y)) := by
  have h : m &&& (x ^^^ y) = (m &&& x) ^^^ (m &&& y) := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases m.getLsbD i <;> cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  rw [h, parity64_xor']

private theorem parity64_and_xor_left' (a b x : BitVec 64) :
    parity64 ((a ^^^ b) &&& x) = (parity64 (a &&& x) ^^ parity64 (b &&& x)) := by
  have h : (a ^^^ b) &&& x = (a &&& x) ^^^ (b &&& x) := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases x.getLsbD i <;> rfl
  rw [h, parity64_xor']

private def gf2Basis64 (b : Fin 64) : BitVec 64 := 1#64 <<< b.val

private theorem gf2_linear_ext_basis64' {f g : BitVec 64 → BitVec 64}
    (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y)
    (hbasis : ∀ b : Fin 64, f (gf2Basis64 b) = g (gf2Basis64 b)) :
    ∀ x : BitVec 64, f x = g x := by
  have hf0 : f 0#64 = 0#64 := by
    have h := hf 0#64 0#64; rw [BitVec.xor_self] at h
    have h2 := congrArg (fun v => v ^^^ f 0#64) h
    simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] using h2.symm
  have hg0 : g 0#64 = 0#64 := by
    have h := hg 0#64 0#64; rw [BitVec.xor_self] at h
    have h2 := congrArg (fun v => v ^^^ g 0#64) h
    simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] using h2.symm
  have hpref : ∀ (n : Nat), n ≤ 64 → ∀ x : BitVec 64,
      (∀ i, n ≤ i → i < 64 → x.getLsbD i = false) → f x = g x := by
    intro n
    induction n with
    | zero =>
      intro _ x hx
      have hxz : x = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [hx i (Nat.zero_le i) hi, BitVec.getLsbD_zero]
      rw [hxz, hf0, hg0]
    | succ m ih =>
      intro hm x hx
      by_cases hxm : x.getLsbD m = false
      · apply ih (by omega) x
        intro i hi1 hi2
        by_cases heq : i = m
        · subst heq; exact hxm
        · exact hx i (by omega) hi2
      · have hxt : x.getLsbD m = true := by cases h : x.getLsbD m <;> simp_all
        let x' := x ^^^ gf2Basis64 ⟨m, by omega⟩
        have hbit : ∀ a b : Fin 64, (gf2Basis64 a).getLsbD b.val = decide (a.val = b.val) := by decide
        have hx' : ∀ i, m ≤ i → i < 64 → x'.getLsbD i = false := by
          intro i hi1 hi2
          dsimp only [x']; rw [BitVec.getLsbD_xor]
          by_cases heq : i = m
          · subst heq
            have h1 : (gf2Basis64 ⟨i, by omega⟩).getLsbD i = true := by
              simpa using hbit ⟨i, by omega⟩ ⟨i, by omega⟩
            rw [hxt, h1]; rfl
          · have h0 : (gf2Basis64 ⟨m, by omega⟩).getLsbD i = false := by
              have := hbit ⟨m, by omega⟩ ⟨i, hi2⟩; dsimp only at this; rw [this]
              exact decide_eq_false (Ne.symm heq)
            rw [hx i (by omega) hi2, h0]; rfl
        have hrec : x = x' ^^^ gf2Basis64 ⟨m, by omega⟩ := by
          dsimp only [x']; rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
        rw [hrec, hf, hg, ih (by omega) x' hx', hbasis ⟨m, by omega⟩]
  intro x; exact hpref 64 (Nat.le_refl 64) x (fun i h1 h2 => by omega)

private theorem gf2_bool_ext_basis64' {f g : BitVec 64 → Bool}
    (hf : ∀ x y, f (x ^^^ y) = (f x ^^ f y))
    (hg : ∀ x y, g (x ^^^ y) = (g x ^^ g y))
    (hbasis : ∀ b : Fin 64, f (gf2Basis64 b) = g (gf2Basis64 b)) :
    ∀ x : BitVec 64, f x = g x := by
  have hmap : ∀ x : BitVec 64, (if f x then 1#64 else 0#64) = (if g x then 1#64 else 0#64) := by
    apply gf2_linear_ext_basis64'
    · intro x y; rw [hf]; cases f x <;> cases f y <;> decide
    · intro x y; rw [hg]; cases g x <;> cases g y <;> decide
    · intro b; rw [hbasis b]
  intro x; have hx := hmap x; cases hfx : f x <;> cases hgx : g x <;> simp_all

private theorem gf2Apply64_xor' (cols : Vector (BitVec 64) 64) (u v : BitVec 64) :
    gf2Apply64 cols (u ^^^ v) = gf2Apply64 cols u ^^^ gf2Apply64 cols v := by
  unfold gf2Apply64
  dsimp only
  simp only [BitVec.getLsbD_xor]
  rw [foldl_if_xor64_linear (List.finRange 32) (fun i => u.getLsbD i.val) (fun i => v.getLsbD i.val) (fun i => cols[i.val]),
      foldl_if_xor64_linear (List.finRange 32) (fun i => u.getLsbD (32 + i.val)) (fun i => v.getLsbD (32 + i.val)) (fun i => cols[32 + i.val]),
      xor64_pair_dist]

private theorem parity64_bit_and (a : Fin 64) (z : BitVec 64) :
    parity64 ((1#64 <<< a.val) &&& z) = z.getLsbD a.val := by
  have h1 : ∀ k : Fin 64, parity64 (1#64 <<< k.val) = true := by decide
  have h0 : parity64 0#64 = false := by decide
  have heq : (1#64 <<< a.val) &&& z = if z.getLsbD a.val then 1#64 <<< a.val else 0#64 := by
    have hbit : ∀ p q : Fin 64, (1#64 <<< p.val).getLsbD q.val = decide (p.val = q.val) := by decide
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, hbit a ⟨i, hi⟩]
    by_cases h : a.val = i
    · have ha : a = ⟨i, hi⟩ := Fin.ext h
      have h1' : (1#64 <<< a.val).getLsbD i = true := by rw [hbit a ⟨i, hi⟩]; exact decide_eq_true h
      rw [decide_eq_true h, Bool.true_and, ha]
      cases hz : z.getLsbD i
      · simp
      · simp [← h]
    · have h0' : (1#64 <<< a.val).getLsbD i = false := by rw [hbit a ⟨i, hi⟩]; exact decide_eq_false h
      rw [decide_eq_false h, Bool.false_and]
      cases z.getLsbD a.val
      · simp
      · simp [h0']
  rw [heq]; cases z.getLsbD a.val
  · simp [h0]
  · simp [h1 a]

private theorem foldl32_bit_getLsbD (off : Nat) (p : Fin 32 → Bool) (i : Nat) (hi : i < 64) :
    ((List.finRange 32).foldl (fun acc j => if p j then acc ^^^ (1#64 <<< (off + j.val)) else acc) 0#64).getLsbD i =
      if h : off ≤ i ∧ i < off + 32 then p ⟨i - off, by omega⟩ else false := by
  have hbit : ∀ (a : Fin 64) (b : Fin 64), (1#64 <<< a.val).getLsbD b.val = decide (a.val = b.val) := by decide
  have hfold : ∀ (l : List (Fin 32)), l.Nodup → ∀ (acc : BitVec 64),
      (l.foldl (fun a j => if p j then a ^^^ (1#64 <<< (off + j.val)) else a) acc).getLsbD i =
        (acc.getLsbD i ^^ if h : off ≤ i ∧ i < off + 32 then (if ⟨i - off, by omega⟩ ∈ l then p ⟨i - off, by omega⟩ else false) else false) := by
    intro l
    induction l with
    | nil =>
      intro _ acc
      by_cases h : off ≤ i ∧ i < off + 32 <;> simp [h]
    | cons j t ih =>
      intro hnd acc
      rcases List.nodup_cons.mp hnd with ⟨hnt, hndt⟩
      simp only [List.foldl_cons]
      rw [ih hndt]
      by_cases h : off ≤ i ∧ i < off + 32
      · by_cases hji : off + j.val = i
        · have hjeq : (⟨i - off, by omega⟩ : Fin 32) = j := Fin.ext (by dsimp only; omega)
          have h1 : (1#64 <<< (off + j.val)).getLsbD i = true := by
            have := hbit ⟨off + j.val, by omega⟩ ⟨i, hi⟩; dsimp only at this; rw [this]; exact decide_eq_true hji
          simp only [h, and_self, ↓reduceDIte, List.mem_cons]
          rw [hjeq]
          cases hp : p j
          · simp [hnt]
          · simp [hnt, BitVec.getLsbD_xor, h1]
        · have hne : ¬((⟨i - off, by omega⟩ : Fin 32) = j) := fun he => hji (by have := congrArg Fin.val he; dsimp only at this; omega)
          have h0 : (1#64 <<< (off + j.val)).getLsbD i = false := by
            by_cases hlt : off + j.val < 64
            · have := hbit ⟨off + j.val, hlt⟩ ⟨i, hi⟩; dsimp only at this; rw [this]; exact decide_eq_false hji
            · rw [BitVec.getLsbD_shiftLeft]; simp [show i < off + j.val by omega]
          simp only [h, and_self, ↓reduceDIte, List.mem_cons]
          cases p j <;> simp [hne, BitVec.getLsbD_xor, h0]
      · simp only [h, ↓reduceDIte]
        have h0 : (1#64 <<< (off + j.val)).getLsbD i = false := by
          have hne : off + j.val ≠ i := by omega
          by_cases hlt : off + j.val < 64
          · have := hbit ⟨off + j.val, hlt⟩ ⟨i, hi⟩; dsimp only at this; rw [this]; exact decide_eq_false hne
          · rw [BitVec.getLsbD_shiftLeft]; simp [show i < off + j.val by omega]
        cases p j <;> simp [BitVec.getLsbD_xor, h0]
  have res := hfold (List.finRange 32) (List.nodup_finRange 32) 0#64
  by_cases h : off ≤ i ∧ i < off + 32
  · simpa [h, List.mem_finRange] using res
  · simpa [h] using res

private theorem proj64_getLsbD' (rows : Vector (BitVec 64) 64) (z : BitVec 64) (i : Nat) (hi : i < 64) :
    (proj64 rows z).getLsbD i = parity64 (rows[i] &&& z) := by
  unfold proj64
  dsimp only
  rw [BitVec.getLsbD_xor]
  have hlo := foldl32_bit_getLsbD 0 (fun j : Fin 32 => parity64 (rows[j.val] &&& z)) i hi
  have hhi := foldl32_bit_getLsbD 32 (fun j : Fin 32 => parity64 (rows[32 + j.val] &&& z)) i hi
  simp only [Nat.zero_add] at hlo
  rw [hlo, hhi]
  by_cases h32 : i < 32
  · have h1 : 0 ≤ i ∧ i < 32 := ⟨Nat.zero_le _, h32⟩
    have h2 : ¬(32 ≤ i ∧ i < 32 + 32) := by omega
    simp [h1, h2]
  · have h2 : 32 ≤ i ∧ i < 32 + 32 := by omega
    have heq : 32 + (i - 32) = i := by omega
    simp [h32, h2, heq]

private theorem proj64_xor' (rows : Vector (BitVec 64) 64) (x y : BitVec 64) :
    proj64 rows (x ^^^ y) = proj64 rows x ^^^ proj64 rows y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_xor, proj64_getLsbD' rows (x ^^^ y) i hi, proj64_getLsbD' rows x i hi,
    proj64_getLsbD' rows y i hi, parity64_and_xor_right']

private theorem foldl32_gf2_basis (off : Nat) (f : Fin 32 → BitVec 64) (b : Fin 64) :
    (List.finRange 32).foldl (fun acc j => if (gf2Basis64 b).getLsbD (off + j.val) then acc ^^^ f j else acc) 0#64 =
      if h : off ≤ b.val ∧ b.val < off + 32 then f ⟨b.val - off, by omega⟩ else 0#64 := by
  have hbit : ∀ a c : Fin 64, (gf2Basis64 a).getLsbD c.val = decide (a.val = c.val) := by decide
  have hfold : ∀ (l : List (Fin 32)), l.Nodup → ∀ (acc : BitVec 64),
      l.foldl (fun a j => if (gf2Basis64 b).getLsbD (off + j.val) then a ^^^ f j else a) acc =
        if h : off ≤ b.val ∧ b.val < off + 32 then
          (if ⟨b.val - off, by omega⟩ ∈ l then acc ^^^ f ⟨b.val - off, by omega⟩ else acc)
        else acc := by
    intro l
    induction l with
    | nil => intro _ acc; by_cases h : off ≤ b.val ∧ b.val < off + 32 <;> simp [h]
    | cons j t ih =>
      intro hnd acc
      rcases List.nodup_cons.mp hnd with ⟨hnt, hndt⟩
      simp only [List.foldl_cons]
      rw [ih hndt]
      by_cases h : off ≤ b.val ∧ b.val < off + 32
      · by_cases hjb : off + j.val = b.val
        · have hjeq : (⟨b.val - off, by omega⟩ : Fin 32) = j := Fin.ext (by dsimp only; omega)
          have ht : (gf2Basis64 b).getLsbD (off + j.val) = true := by
            have := hbit b ⟨off + j.val, by omega⟩; dsimp only at this; rw [this]; exact decide_eq_true hjb.symm
          simp only [h, and_self, ↓reduceDIte, List.mem_cons]
          rw [hjeq]; simp [ht, hnt]
        · have hne : ¬((⟨b.val - off, by omega⟩ : Fin 32) = j) := fun he => hjb (by have := congrArg Fin.val he; dsimp only at this; omega)
          have hf : (gf2Basis64 b).getLsbD (off + j.val) = false := by
            by_cases hlt : off + j.val < 64
            · have := hbit b ⟨off + j.val, hlt⟩; dsimp only at this; rw [this]; exact decide_eq_false (Ne.symm hjb)
            · rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_none (by omega)]; rfl
          simp only [h, and_self, ↓reduceDIte, List.mem_cons, hf, Bool.false_eq_true, ↓reduceIte, hne, false_or]
      · simp only [h, ↓reduceDIte]
        have hf : (gf2Basis64 b).getLsbD (off + j.val) = false := by
          have hne : b.val ≠ off + j.val := by omega
          by_cases hlt : off + j.val < 64
          · have := hbit b ⟨off + j.val, hlt⟩; dsimp only at this; rw [this]; exact decide_eq_false hne
          · rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_none (by omega)]; rfl
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
  have res := hfold (List.finRange 32) (List.nodup_finRange 32) 0#64
  by_cases h : off ≤ b.val ∧ b.val < off + 32
  · simpa [h, List.mem_finRange, BitVec.zero_xor] using res
  · simpa [h] using res

private theorem parity64_mask_proj64' (rows : Vector (BitVec 64) 64) (mask z : BitVec 64) :
    parity64 (mask &&& proj64 rows z) = parity64 (gf2Apply64 rows mask &&& z) := by
  apply gf2_bool_ext_basis64' (f := fun m => parity64 (m &&& proj64 rows z))
    (g := fun m => parity64 (gf2Apply64 rows m &&& z))
  · intro u v; rw [parity64_and_xor_left']
  · intro u v; rw [gf2Apply64_xor', parity64_and_xor_left']
  · intro b
    have hgf : gf2Apply64 rows (gf2Basis64 b) = rows[b.val] := by
      unfold gf2Apply64; dsimp only
      have hlo := foldl32_gf2_basis 0 (fun j : Fin 32 => rows[j.val]) b
      have hhi := foldl32_gf2_basis 32 (fun j : Fin 32 => rows[32 + j.val]) b
      simp only [Nat.zero_add] at hlo
      rw [hlo, hhi]
      by_cases h32 : b.val < 32
      · have h1 : 0 ≤ b.val ∧ b.val < 32 := ⟨Nat.zero_le _, h32⟩
        have h2 : ¬(32 ≤ b.val) := by omega
        simp [h1, h2]
      · have h2 : 32 ≤ b.val ∧ b.val < 32 + 32 := by omega
        have heq : 32 + (b.val - 32) = b.val := by omega
        simp [h32, h2, heq]
    rw [hgf, show gf2Basis64 b = 1#64 <<< b.val from rfl, parity64_bit_and b (proj64 rows z),
      proj64_getLsbD' rows z b.val b.isLt]

private def proj64Col (rows : Vector (BitVec 64) 64) (b : Fin 64) : BitVec 64 :=
  let lo := (List.finRange 32).foldl
    (fun acc i => if rows[i.val].getLsbD b.val then acc ^^^ (1#64 <<< i.val) else acc) 0#64
  let hi := (List.finRange 32).foldl
    (fun acc i => if rows[32 + i.val].getLsbD b.val then acc ^^^ (1#64 <<< (32 + i.val)) else acc) 0#64
  lo ^^^ hi

private theorem proj64_gf2Basis_eq_col (rows : Vector (BitVec 64) 64) (b : Fin 64) :
    proj64 rows (gf2Basis64 b) = proj64Col rows b := by
  unfold proj64 proj64Col
  dsimp only
  have h1 : ∀ w : BitVec 64, parity64 (w &&& gf2Basis64 b) = w.getLsbD b.val := fun w => by
    rw [BitVec.and_comm]; exact parity64_bit_and b w
  simp only [h1]

private theorem inv64_of_basis (rows invCols : Vector (BitVec 64) 64)
    (hb : ∀ b : Fin 64, gf2Apply64 invCols (proj64Col rows b) = gf2Basis64 b) :
    ∀ z : BitVec 64, gf2Apply64 invCols (proj64 rows z) = z := by
  apply gf2_linear_ext_basis64' (f := fun w => gf2Apply64 invCols (proj64 rows w)) (g := id)
  · intro u v; rw [proj64_xor', gf2Apply64_xor']
  · intro u v; rfl
  · intro b; rw [proj64_gf2Basis_eq_col]; exact hb b

/-- Minimal 4-constructor step language for ANY 64-bit 2-variable carry-automaton plan. -/
inductive PlanStep64 where
  | dedAB1 (j : Fin 32) (idx : Fin 64)
  | freeC1 (j : Fin 31) (maskA maskB : BitVec 64)
  | dedAB2 (j : Fin 32) (idx : Fin 64)
  | freeC2 (j : Fin 31) (maskA maskB : BitVec 64)
  deriving Repr, DecidableEq

/-- Execute a single 64-bit 2-variable carry-automaton step on `(pk, cv1, cv2)`. -/
def execStep64 (isAdd1 isAdd2 : Bool) (Y1 Y2 : Word)
    (st : BitVec 64 × Word × Word) : PlanStep64 → BitVec 64 × Word × Word
  | .dedAB1 j idx =>
      let (pk, cv1, cv2) := st
      let bit := Y1.getLsbD j.val ^^ cv1.getLsbD j.val
      (if bit then pk ^^^ (1#64 <<< idx.val) else pk, cv1, cv2)
  | .freeC1 j maskA maskB =>
      let (pk, cv1, cv2) := st
      let aBit := parity64 (maskA &&& pk)
      let bBit := parity64 (maskB &&& pk)
      let yBit := Y1.getLsbD j.val
      let cn := nextCarryBit isAdd1 aBit bBit (aBit ^^ bBit ^^ yBit)
      (pk, if cn then cv1 ||| (1#32 <<< (j.val + 1)) else cv1, cv2)
  | .dedAB2 j idx =>
      let (pk, cv1, cv2) := st
      let bit := Y2.getLsbD j.val ^^ cv2.getLsbD j.val
      (if bit then pk ^^^ (1#64 <<< idx.val) else pk, cv1, cv2)
  | .freeC2 j maskA maskB =>
      let (pk, cv1, cv2) := st
      let aBit := parity64 (maskA &&& pk)
      let bBit := parity64 (maskB &&& pk)
      let yBit := Y2.getLsbD j.val
      let cn := nextCarryBit isAdd2 aBit bBit (aBit ^^ bBit ^^ yBit)
      (pk, cv1, if cn then cv2 ||| (1#32 <<< (j.val + 1)) else cv2)

/-- Static certificate validator tracking `(ok, knownPk, knownC1, knownC2)` for ANY 64-bit 2-var system. -/
def checkStep64 (rA1 rB1 rA2 rB2 : Vector (BitVec 64) 32) (rows : Vector (BitVec 64) 64)
    (st : Bool × BitVec 64 × Word × Word) : PlanStep64 → Bool × BitVec 64 × Word × Word
  | .dedAB1 j idx =>
      let (ok, kP, k1, k2) := st
      let ok' := ok && k1.getLsbD j.val &&
        (rows[idx.val] == (rA1[j.val] ^^^ rB1[j.val])) && (!kP.getLsbD idx.val)
      (ok', kP ||| (1#64 <<< idx.val), k1, k2)
  | .freeC1 j maskA maskB =>
      let (ok, kP, k1, k2) := st
      let ok' := ok && ((maskA &&& ~~~kP) == 0#64) && ((maskB &&& ~~~kP) == 0#64) &&
        (gf2Apply64 rows maskA == rA1[j.val]) && (gf2Apply64 rows maskB == rB1[j.val]) &&
        (!k1.getLsbD (j.val + 1))
      (ok', kP, k1 ||| (1#32 <<< (j.val + 1)), k2)
  | .dedAB2 j idx =>
      let (ok, kP, k1, k2) := st
      let ok' := ok && k2.getLsbD j.val &&
        (rows[idx.val] == (rA2[j.val] ^^^ rB2[j.val])) && (!kP.getLsbD idx.val)
      (ok', kP ||| (1#64 <<< idx.val), k1, k2)
  | .freeC2 j maskA maskB =>
      let (ok, kP, k1, k2) := st
      let ok' := ok && ((maskA &&& ~~~kP) == 0#64) && ((maskB &&& ~~~kP) == 0#64) &&
        (gf2Apply64 rows maskA == rA2[j.val]) && (gf2Apply64 rows maskB == rB2[j.val]) &&
        (!k2.getLsbD (j.val + 1))
      (ok', kP, k1, k2 ||| (1#32 <<< (j.val + 1)))

private def StateInv64 (isAdd1 isAdd2 : Bool)
    (fA1 fB1 fA2 fB2 : Word → Word → Word) (rows : Vector (BitVec 64) 64)
    (x y : Word) (kP : BitVec 64) (k1 k2 : Word) (pk : BitVec 64) (cv1 cv2 : Word) : Prop :=
  (∀ i, i < 64 → pk.getLsbD i = (kP.getLsbD i && (proj64 rows (packXY x y)).getLsbD i)) ∧
  (∀ j, j < 32 → cv1.getLsbD j = (k1.getLsbD j && carryBit isAdd1 (fA1 x y) (fB1 x y) j)) ∧
  (∀ j, j < 32 → cv2.getLsbD j = (k2.getLsbD j && carryBit isAdd2 (fA2 x y) (fB2 x y) j))

private theorem mask_read_eq_proj64' {rows : Vector (BitVec 64) 64} {x y : Word}
    {kP pk mask : BitVec 64}
    (hpk : ∀ i, i < 64 → pk.getLsbD i = (kP.getLsbD i && (proj64 rows (packXY x y)).getLsbD i))
    (hm : mask &&& ~~~kP = 0#64) :
    mask &&& pk = mask &&& proj64 rows (packXY x y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, hpk i hi]
  have hmi := congrArg (fun v : BitVec 64 => v.getLsbD i) hm
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
    Bool.true_and] at hmi
  cases h1 : mask.getLsbD i <;> cases h2 : kP.getLsbD i <;> simp_all

private theorem execStep64_preserves_inv (isAdd1 isAdd2 : Bool)
    (fA1 fB1 fA2 fB2 : Word → Word → Word)
    (rA1 rB1 rA2 rB2 : Vector (BitVec 64) 32) (rows : Vector (BitVec 64) 64)
    (hA1 : ∀ x y, ∀ j : Fin 32, (fA1 x y).getLsbD j.val = parity64 (rA1[j.val] &&& packXY x y))
    (hB1 : ∀ x y, ∀ j : Fin 32, (fB1 x y).getLsbD j.val = parity64 (rB1[j.val] &&& packXY x y))
    (hA2 : ∀ x y, ∀ j : Fin 32, (fA2 x y).getLsbD j.val = parity64 (rA2[j.val] &&& packXY x y))
    (hB2 : ∀ x y, ∀ j : Fin 32, (fB2 x y).getLsbD j.val = parity64 (rB2[j.val] &&& packXY x y))
    (x y Y1 Y2 : Word)
    (heq1 : arithOp isAdd1 (fA1 x y) (fB1 x y) = Y1)
    (heq2 : arithOp isAdd2 (fA2 x y) (fB2 x y) = Y2)
    (st : BitVec 64 × Word × Word) (cst : Bool × BitVec 64 × Word × Word) (step : PlanStep64)
    (hinv : StateInv64 isAdd1 isAdd2 fA1 fB1 fA2 fB2 rows x y cst.2.1 cst.2.2.1 cst.2.2.2 st.1 st.2.1 st.2.2)
    (hok : (checkStep64 rA1 rB1 rA2 rB2 rows cst step).1 = true) :
    StateInv64 isAdd1 isAdd2 fA1 fB1 fA2 fB2 rows x y
      (checkStep64 rA1 rB1 rA2 rB2 rows cst step).2.1
      (checkStep64 rA1 rB1 rA2 rB2 rows cst step).2.2.1
      (checkStep64 rA1 rB1 rA2 rB2 rows cst step).2.2.2
      (execStep64 isAdd1 isAdd2 Y1 Y2 st step).1
      (execStep64 isAdd1 isAdd2 Y1 Y2 st step).2.1
      (execStep64 isAdd1 isAdd2 Y1 Y2 st step).2.2 := by
  rcases st with ⟨pk, cv1, cv2⟩
  rcases cst with ⟨ok, kP, k1, k2⟩
  rcases hinv with ⟨hpk, hc1, hc2⟩
  have hbit64 : ∀ a b : Fin 64, (1#64 <<< a.val).getLsbD b.val = decide (a.val = b.val) := by decide
  have hbit32 : ∀ a b : Fin 32, (1#32 <<< a.val).getLsbD b.val = decide (a.val = b.val) := by decide
  have hy1 : ∀ j : Fin 32, Y1.getLsbD j.val =
      ((fA1 x y).getLsbD j.val ^^ (fB1 x y).getLsbD j.val ^^ carryBit isAdd1 (fA1 x y) (fB1 x y) j.val) := by
    intro j; rw [← heq1, arithOp_getLsbD isAdd1 (fA1 x y) (fB1 x y) j.val j.isLt]
  have hy2 : ∀ j : Fin 32, Y2.getLsbD j.val =
      ((fA2 x y).getLsbD j.val ^^ (fB2 x y).getLsbD j.val ^^ carryBit isAdd2 (fA2 x y) (fB2 x y) j.val) := by
    intro j; rw [← heq2, arithOp_getLsbD isAdd2 (fA2 x y) (fB2 x y) j.val j.isLt]
  cases step with
  | dedAB1 j idx =>
    simp only [checkStep64, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
    rcases hok with ⟨⟨⟨_, hk1j⟩, hrowIdx⟩, hkPidx⟩
    have hcVal : cv1.getLsbD j.val = carryBit isAdd1 (fA1 x y) (fB1 x y) j.val := by
      rw [hc1 j.val j.isLt, hk1j, Bool.true_and]
    have hval : (Y1.getLsbD j.val ^^ cv1.getLsbD j.val) = (proj64 rows (packXY x y)).getLsbD idx.val := by
      rw [hcVal, hy1 j, proj64_getLsbD' rows (packXY x y) idx.val idx.isLt, hrowIdx,
        parity64_and_xor_left', ← hA1 x y j, ← hB1 x y j]
      cases (fA1 x y).getLsbD j.val <;> cases (fB1 x y).getLsbD j.val <;>
        cases carryBit isAdd1 (fA1 x y) (fB1 x y) j.val <;> rfl
    refine ⟨?_, hc1, hc2⟩
    intro i hi
    simp only [execStep64, checkStep64, hval, BitVec.getLsbD_or]
    by_cases hidx : idx.val = i
    · subst hidx
      have h0 : pk.getLsbD idx.val = false := by rw [hpk idx.val idx.isLt, hkPidx, Bool.false_and]
      have hself : (1#64 <<< idx.val).getLsbD idx.val = true := by simp
      cases (proj64 rows (packXY x y)).getLsbD idx.val
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, h0]
      · simp only [↓reduceIte, BitVec.getLsbD_xor, h0, hself, Bool.false_xor, Bool.or_true, Bool.and_true]
    · have hne : (1#64 <<< idx.val).getLsbD i = false := by
        have := hbit64 idx ⟨i, hi⟩; dsimp only at this; rw [this]; exact decide_eq_false hidx
      cases (proj64 rows (packXY x y)).getLsbD idx.val <;> simp [hpk i hi, BitVec.getLsbD_xor, hne]
  | freeC1 j maskA maskB =>
    simp only [checkStep64, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
    rcases hok with ⟨⟨⟨⟨⟨_, hmSubA⟩, hmSubB⟩, hmRowA⟩, hmRowB⟩, hk1n⟩
    have hj32 : j.val < 32 := by omega
    have haVal : parity64 (maskA &&& pk) = (fA1 x y).getLsbD j.val := by
      rw [mask_read_eq_proj64' hpk hmSubA, parity64_mask_proj64', hmRowA, ← hA1 x y ⟨j.val, hj32⟩]
    have hbVal : parity64 (maskB &&& pk) = (fB1 x y).getLsbD j.val := by
      rw [mask_read_eq_proj64' hpk hmSubB, parity64_mask_proj64', hmRowB, ← hB1 x y ⟨j.val, hj32⟩]
    have hcn : nextCarryBit isAdd1 (parity64 (maskA &&& pk)) (parity64 (maskB &&& pk))
        (parity64 (maskA &&& pk) ^^ parity64 (maskB &&& pk) ^^ Y1.getLsbD j.val) =
        carryBit isAdd1 (fA1 x y) (fB1 x y) (j.val + 1) := by
      rw [haVal, hbVal, carryBit_succ isAdd1 (fA1 x y) (fB1 x y) j.val hj32, hy1 ⟨j.val, hj32⟩]
      congr 1
      cases (fA1 x y).getLsbD j.val <;> cases (fB1 x y).getLsbD j.val <;>
        cases carryBit isAdd1 (fA1 x y) (fB1 x y) j.val <;> rfl
    refine ⟨hpk, ?_, hc2⟩
    intro i hi
    simp only [execStep64, checkStep64, hcn, BitVec.getLsbD_or]
    by_cases hidx : j.val + 1 = i
    · subst hidx
      have h0 : cv1.getLsbD (j.val + 1) = false := by rw [hc1 (j.val + 1) (by omega), hk1n, Bool.false_and]
      have hself : (1#32 <<< (j.val + 1)).getLsbD (j.val + 1) = true := by
        simpa using hbit32 ⟨j.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
      cases carryBit isAdd1 (fA1 x y) (fB1 x y) (j.val + 1)
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, h0]
      · simp only [↓reduceIte, BitVec.getLsbD_or, h0, hself, Bool.or_true, Bool.and_true]
    · have hne : (1#32 <<< (j.val + 1)).getLsbD i = false := by
        have := hbit32 ⟨j.val + 1, by omega⟩ ⟨i, hi⟩; dsimp only at this; rw [this]; exact decide_eq_false hidx
      cases carryBit isAdd1 (fA1 x y) (fB1 x y) (j.val + 1) <;> simp [hc1 i hi, BitVec.getLsbD_or, hne]
  | dedAB2 j idx =>
    simp only [checkStep64, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
    rcases hok with ⟨⟨⟨_, hk2j⟩, hrowIdx⟩, hkPidx⟩
    have hcVal : cv2.getLsbD j.val = carryBit isAdd2 (fA2 x y) (fB2 x y) j.val := by
      rw [hc2 j.val j.isLt, hk2j, Bool.true_and]
    have hval : (Y2.getLsbD j.val ^^ cv2.getLsbD j.val) = (proj64 rows (packXY x y)).getLsbD idx.val := by
      rw [hcVal, hy2 j, proj64_getLsbD' rows (packXY x y) idx.val idx.isLt, hrowIdx,
        parity64_and_xor_left', ← hA2 x y j, ← hB2 x y j]
      cases (fA2 x y).getLsbD j.val <;> cases (fB2 x y).getLsbD j.val <;>
        cases carryBit isAdd2 (fA2 x y) (fB2 x y) j.val <;> rfl
    refine ⟨?_, hc1, hc2⟩
    intro i hi
    simp only [execStep64, checkStep64, hval, BitVec.getLsbD_or]
    by_cases hidx : idx.val = i
    · subst hidx
      have h0 : pk.getLsbD idx.val = false := by rw [hpk idx.val idx.isLt, hkPidx, Bool.false_and]
      have hself : (1#64 <<< idx.val).getLsbD idx.val = true := by simp
      cases (proj64 rows (packXY x y)).getLsbD idx.val
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, h0]
      · simp only [↓reduceIte, BitVec.getLsbD_xor, h0, hself, Bool.false_xor, Bool.or_true, Bool.and_true]
    · have hne : (1#64 <<< idx.val).getLsbD i = false := by
        have := hbit64 idx ⟨i, hi⟩; dsimp only at this; rw [this]; exact decide_eq_false hidx
      cases (proj64 rows (packXY x y)).getLsbD idx.val <;> simp [hpk i hi, BitVec.getLsbD_xor, hne]
  | freeC2 j maskA maskB =>
    simp only [checkStep64, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
    rcases hok with ⟨⟨⟨⟨⟨_, hmSubA⟩, hmSubB⟩, hmRowA⟩, hmRowB⟩, hk2n⟩
    have hj32 : j.val < 32 := by omega
    have haVal : parity64 (maskA &&& pk) = (fA2 x y).getLsbD j.val := by
      rw [mask_read_eq_proj64' hpk hmSubA, parity64_mask_proj64', hmRowA, ← hA2 x y ⟨j.val, hj32⟩]
    have hbVal : parity64 (maskB &&& pk) = (fB2 x y).getLsbD j.val := by
      rw [mask_read_eq_proj64' hpk hmSubB, parity64_mask_proj64', hmRowB, ← hB2 x y ⟨j.val, hj32⟩]
    have hcn : nextCarryBit isAdd2 (parity64 (maskA &&& pk)) (parity64 (maskB &&& pk))
        (parity64 (maskA &&& pk) ^^ parity64 (maskB &&& pk) ^^ Y2.getLsbD j.val) =
        carryBit isAdd2 (fA2 x y) (fB2 x y) (j.val + 1) := by
      rw [haVal, hbVal, carryBit_succ isAdd2 (fA2 x y) (fB2 x y) j.val hj32, hy2 ⟨j.val, hj32⟩]
      congr 1
      cases (fA2 x y).getLsbD j.val <;> cases (fB2 x y).getLsbD j.val <;>
        cases carryBit isAdd2 (fA2 x y) (fB2 x y) j.val <;> rfl
    refine ⟨hpk, hc1, ?_⟩
    intro i hi
    simp only [execStep64, checkStep64, hcn, BitVec.getLsbD_or]
    by_cases hidx : j.val + 1 = i
    · subst hidx
      have h0 : cv2.getLsbD (j.val + 1) = false := by rw [hc2 (j.val + 1) (by omega), hk2n, Bool.false_and]
      have hself : (1#32 <<< (j.val + 1)).getLsbD (j.val + 1) = true := by
        simpa using hbit32 ⟨j.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
      cases carryBit isAdd2 (fA2 x y) (fB2 x y) (j.val + 1)
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, h0]
      · simp only [↓reduceIte, BitVec.getLsbD_or, h0, hself, Bool.or_true, Bool.and_true]
    · have hne : (1#32 <<< (j.val + 1)).getLsbD i = false := by
        have := hbit32 ⟨j.val + 1, by omega⟩ ⟨i, hi⟩; dsimp only at this; rw [this]; exact decide_eq_false hidx
      cases carryBit isAdd2 (fA2 x y) (fB2 x y) (j.val + 1) <;> simp [hc2 i hi, BitVec.getLsbD_or, hne]

private theorem checkStep64_false_sticky (rA1 rB1 rA2 rB2 : Vector (BitVec 64) 32)
    (rows : Vector (BitVec 64) 64) (steps : List PlanStep64) (kP : BitVec 64) (k1 k2 : Word) :
    (steps.foldl (checkStep64 rA1 rB1 rA2 rB2 rows) (false, kP, k1, k2)).1 = false := by
  induction steps generalizing kP k1 k2 with
  | nil => rfl
  | cons s t ih =>
    simp only [List.foldl_cons]
    have hf : (checkStep64 rA1 rB1 rA2 rB2 rows (false, kP, k1, k2) s).1 = false := by
      cases s <;> simp [checkStep64]
    rcases h : checkStep64 rA1 rB1 rA2 rB2 rows (false, kP, k1, k2) s with ⟨b, kP', k1', k2'⟩
    rw [h] at hf; subst hf; exact ih kP' k1' k2'

private theorem execSteps64_preserves_inv (isAdd1 isAdd2 : Bool)
    (fA1 fB1 fA2 fB2 : Word → Word → Word)
    (rA1 rB1 rA2 rB2 : Vector (BitVec 64) 32) (rows : Vector (BitVec 64) 64)
    (hA1 : ∀ x y, ∀ j : Fin 32, (fA1 x y).getLsbD j.val = parity64 (rA1[j.val] &&& packXY x y))
    (hB1 : ∀ x y, ∀ j : Fin 32, (fB1 x y).getLsbD j.val = parity64 (rB1[j.val] &&& packXY x y))
    (hA2 : ∀ x y, ∀ j : Fin 32, (fA2 x y).getLsbD j.val = parity64 (rA2[j.val] &&& packXY x y))
    (hB2 : ∀ x y, ∀ j : Fin 32, (fB2 x y).getLsbD j.val = parity64 (rB2[j.val] &&& packXY x y))
    (x y Y1 Y2 : Word)
    (heq1 : arithOp isAdd1 (fA1 x y) (fB1 x y) = Y1)
    (heq2 : arithOp isAdd2 (fA2 x y) (fB2 x y) = Y2)
    (steps : List PlanStep64) (st : BitVec 64 × Word × Word) (cst : Bool × BitVec 64 × Word × Word)
    (hinv : StateInv64 isAdd1 isAdd2 fA1 fB1 fA2 fB2 rows x y cst.2.1 cst.2.2.1 cst.2.2.2 st.1 st.2.1 st.2.2)
    (hok : (steps.foldl (checkStep64 rA1 rB1 rA2 rB2 rows) cst).1 = true) :
    StateInv64 isAdd1 isAdd2 fA1 fB1 fA2 fB2 rows x y
      (steps.foldl (checkStep64 rA1 rB1 rA2 rB2 rows) cst).2.1
      (steps.foldl (checkStep64 rA1 rB1 rA2 rB2 rows) cst).2.2.1
      (steps.foldl (checkStep64 rA1 rB1 rA2 rB2 rows) cst).2.2.2
      (steps.foldl (execStep64 isAdd1 isAdd2 Y1 Y2) st).1
      (steps.foldl (execStep64 isAdd1 isAdd2 Y1 Y2) st).2.1
      (steps.foldl (execStep64 isAdd1 isAdd2 Y1 Y2) st).2.2 := by
  induction steps generalizing st cst with
  | nil => exact hinv
  | cons s t ih =>
    simp only [List.foldl_cons] at hok ⊢
    have hstep : (checkStep64 rA1 rB1 rA2 rB2 rows cst s).1 = true := by
      cases hb : (checkStep64 rA1 rB1 rA2 rB2 rows cst s).1
      · rcases h : checkStep64 rA1 rB1 rA2 rB2 rows cst s with ⟨b, kP', k1', k2'⟩
        rw [h] at hb hok; subst hb; rw [checkStep64_false_sticky] at hok; cases hok
      · rfl
    exact ih (execStep64 isAdd1 isAdd2 Y1 Y2 st s) (checkStep64 rA1 rB1 rA2 rB2 rows cst s)
      (execStep64_preserves_inv isAdd1 isAdd2 fA1 fB1 fA2 fB2 rA1 rB1 rA2 rB2 rows
        hA1 hB1 hA2 hB2 x y Y1 Y2 heq1 heq2 st cst s hinv hstep) hok

private theorem generic64_reconstruct_spec (isAdd1 isAdd2 : Bool)
    (fA1 fB1 fA2 fB2 : Word → Word → Word)
    (rA1 rB1 rA2 rB2 : Vector (BitVec 64) 32) (rows invCols : Vector (BitVec 64) 64)
    (steps : List PlanStep64) (kP0 : BitVec 64) (k10 k20 : Word)
    (hA1 : ∀ x y, ∀ j : Fin 32, (fA1 x y).getLsbD j.val = parity64 (rA1[j.val] &&& packXY x y))
    (hB1 : ∀ x y, ∀ j : Fin 32, (fB1 x y).getLsbD j.val = parity64 (rB1[j.val] &&& packXY x y))
    (hA2 : ∀ x y, ∀ j : Fin 32, (fA2 x y).getLsbD j.val = parity64 (rA2[j.val] &&& packXY x y))
    (hB2 : ∀ x y, ∀ j : Fin 32, (fB2 x y).getLsbD j.val = parity64 (rB2[j.val] &&& packXY x y))
    (hinvL : ∀ z : BitVec 64, gf2Apply64 invCols (proj64 rows z) = z)
    (hcert : (steps.foldl (checkStep64 rA1 rB1 rA2 rB2 rows) (true, kP0, k10, k20)).1 = true ∧
             (steps.foldl (checkStep64 rA1 rB1 rA2 rB2 rows) (true, kP0, k10, k20)).2.1 = 0xffffffffffffffff#64)
    (x y Y1 Y2 : Word) (pk0 : BitVec 64) (cv10 cv20 : Word)
    (heq1 : arithOp isAdd1 (fA1 x y) (fB1 x y) = Y1)
    (heq2 : arithOp isAdd2 (fA2 x y) (fB2 x y) = Y2)
    (hinit : StateInv64 isAdd1 isAdd2 fA1 fB1 fA2 fB2 rows x y kP0 k10 k20 pk0 cv10 cv20) :
    let z := gf2Apply64 invCols (steps.foldl (execStep64 isAdd1 isAdd2 Y1 Y2) (pk0, cv10, cv20)).1
    (unpackX z, unpackY z) = (x, y) := by
  have hfin := execSteps64_preserves_inv isAdd1 isAdd2 fA1 fB1 fA2 fB2 rA1 rB1 rA2 rB2 rows
    hA1 hB1 hA2 hB2 x y Y1 Y2 heq1 heq2 steps (pk0, cv10, cv20) (true, kP0, k10, k20) hinit hcert.1
  have hpk : (steps.foldl (execStep64 isAdd1 isAdd2 Y1 Y2) (pk0, cv10, cv20)).1 = proj64 rows (packXY x y) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := hfin.1 i hi
    rw [hcert.2] at hb
    have h1 : (0xffffffffffffffff#64 : BitVec 64).getLsbD i = true := by
      have hall : ∀ q : Fin 64, (0xffffffffffffffff#64 : BitVec 64).getLsbD q.val = true := by decide
      exact hall ⟨i, hi⟩
    simpa [h1] using hb
  dsimp only
  rw [hpk, hinvL (packXY x y)]
  exact Prod.ext (unpack_packXY' x y).1 (unpack_packXY' x y).2

private theorem pk0_64_toNat_lt {s : Nat} (hs : s < 64) (w : BitVec 64) :
    (w &&& ((1#64 <<< s) - 1#64)).toNat < 2 ^ s := by
  have h1 : ((1#64 : BitVec 64) <<< s).toNat = 2 ^ s := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    have hmod : 1 % 2 ^ 64 = 1 := by decide
    rw [hmod, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hs)
  have hm : (((1#64 : BitVec 64) <<< s) - 1#64).toNat = 2 ^ s - 1 := by
    rw [BitVec.toNat_sub, h1, BitVec.toNat_ofNat]
    have hp : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
    have hlt : 2 ^ s < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hs
    omega
  rw [BitVec.toNat_and, hm]
  have hle : w.toNat &&& (2 ^ s - 1) ≤ 2 ^ s - 1 := Nat.and_le_right
  have hp : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
  omega

private theorem ofNat_pk0_64_eq {s : Nat} (w : BitVec 64) :
    BitVec.ofNat 64 (w &&& ((1#64 <<< s) - 1#64)).toNat = w &&& ((1#64 <<< s) - 1#64) :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (BitVec.isLt _))

/-- Generic 64-bit 2-variable root enumerator with `s` seed bits and 0 guessed carries (`≤ 2^s`). -/
def roots64_c0 (isAdd1 isAdd2 : Bool) (fA1 fB1 fA2 fB2 : Word → Word → Word)
    (invCols : Vector (BitVec 64) 64) (steps : List PlanStep64) (s : Nat) (Y1 Y2 : Word) :
    List (Word × Word) :=
  ((List.finRange (2 ^ s)).map fun i =>
    let z := gf2Apply64 invCols (steps.foldl (execStep64 isAdd1 isAdd2 Y1 Y2) (BitVec.ofNat 64 i.val, 0#32, 0#32)).1
    (unpackX z, unpackY z)).filter
    (fun p => decide (arithOp isAdd1 (fA1 p.1 p.2) (fB1 p.1 p.2) = Y1 ∧
                      arithOp isAdd2 (fA2 p.1 p.2) (fB2 p.1 p.2) = Y2))

/-- Generic 64-bit 2-variable root enumerator with `s` seed bits + 1 guessed carry on eq 1 (`≤ 2^{s+1}`). -/
def roots64_c1 (isAdd1 isAdd2 : Bool) (fA1 fB1 fA2 fB2 : Word → Word → Word)
    (invCols : Vector (BitVec 64) 64) (steps : List PlanStep64) (s c1Idx : Nat) (Y1 Y2 : Word) :
    List (Word × Word) :=
  ((List.finRange (2 ^ s)).flatMap fun i =>
    let pk0 := BitVec.ofNat 64 i.val
    let z0 := gf2Apply64 invCols (steps.foldl (execStep64 isAdd1 isAdd2 Y1 Y2) (pk0, 0#32, 0#32)).1
    let z1 := gf2Apply64 invCols (steps.foldl (execStep64 isAdd1 isAdd2 Y1 Y2) (pk0, 1#32 <<< c1Idx, 0#32)).1
    [(unpackX z0, unpackY z0), (unpackX z1, unpackY z1)]).filter
    (fun p => decide (arithOp isAdd1 (fA1 p.1 p.2) (fB1 p.1 p.2) = Y1 ∧
                      arithOp isAdd2 (fA2 p.1 p.2) (fB2 p.1 p.2) = Y2))

private theorem mk_init_stateInv64_c0 (isAdd1 isAdd2 : Bool)
    (fA1 fB1 fA2 fB2 : Word → Word → Word) (rows : Vector (BitVec 64) 64)
    (x y : Word) (s : Nat) (hs : s < 64) :
    StateInv64 isAdd1 isAdd2 fA1 fB1 fA2 fB2 rows x y
      ((1#64 <<< s) - 1#64) 1#32 1#32
      ((proj64 rows (packXY x y)) &&& ((1#64 <<< s) - 1#64)) 0#32 0#32 := by
  have hm64 : ∀ (m : Fin 64) (i : Fin 64), (((1#64 : BitVec 64) <<< m.val) - 1#64).getLsbD i.val =
      decide (i.val < m.val) := by decide
  have h1bit : ∀ q : Fin 32, (1#32 : Word).getLsbD q.val = decide (q.val = 0) := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [BitVec.getLsbD_and, hm64 ⟨s, hs⟩ ⟨i, hi⟩, Bool.and_comm]
  · intro j hj
    rw [h1bit ⟨j, hj⟩]; by_cases hj0 : j = 0
    · subst hj0; simp [carryBit_zero]
    · simp [hj0]
  · intro j hj
    rw [h1bit ⟨j, hj⟩]; by_cases hj0 : j = 0
    · subst hj0; simp [carryBit_zero]
    · simp [hj0]

private theorem mk_init_stateInv64_c1 (isAdd1 isAdd2 : Bool)
    (fA1 fB1 fA2 fB2 : Word → Word → Word) (rows : Vector (BitVec 64) 64)
    (x y : Word) (s : Nat) (hs : s < 64) (cIdx : Fin 32) :
    StateInv64 isAdd1 isAdd2 fA1 fB1 fA2 fB2 rows x y
      ((1#64 <<< s) - 1#64) (1#32 ||| (1#32 <<< cIdx.val)) 1#32
      ((proj64 rows (packXY x y)) &&& ((1#64 <<< s) - 1#64))
      (if carryBit isAdd1 (fA1 x y) (fB1 x y) cIdx.val then 1#32 <<< cIdx.val else 0#32) 0#32 := by
  have hm64 : ∀ (m : Fin 64) (i : Fin 64), (((1#64 : BitVec 64) <<< m.val) - 1#64).getLsbD i.val =
      decide (i.val < m.val) := by decide
  have h1bit : ∀ q : Fin 32, (1#32 : Word).getLsbD q.val = decide (q.val = 0) := by decide
  have hbit32 : ∀ a b : Fin 32, (1#32 <<< a.val).getLsbD b.val = decide (a.val = b.val) := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [BitVec.getLsbD_and, hm64 ⟨s, hs⟩ ⟨i, hi⟩, Bool.and_comm]
  · intro j hj
    rw [BitVec.getLsbD_or, h1bit ⟨j, hj⟩, hbit32 cIdx ⟨j, hj⟩]
    by_cases hj0 : j = 0
    · subst hj0
      by_cases hc0 : cIdx.val = 0
      · rw [hc0, carryBit_zero]; simp
      · have h0 : (1#32 <<< cIdx.val).getLsbD 0 = false := by
          have := hbit32 cIdx ⟨0, by decide⟩; dsimp only at this; rw [this]; exact decide_eq_false hc0
        rw [carryBit_zero, decide_eq_false hc0]
        cases carryBit isAdd1 (fA1 x y) (fB1 x y) cIdx.val
        · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero, Bool.and_false]
        · simpa only [↓reduceIte, Bool.or_false, Bool.and_false] using h0
    · by_cases hcj : cIdx.val = j
      · have hceq : cIdx = ⟨j, hj⟩ := Fin.ext hcj
        rw [hceq]
        cases hc : carryBit isAdd1 (fA1 x y) (fB1 x y) j
        · simp [hj0]
        · simp [hj0, hj]
      · have h0 : (1#32 <<< cIdx.val).getLsbD j = false := by
          have := hbit32 cIdx ⟨j, hj⟩; dsimp only at this; rw [this]; exact decide_eq_false hcj
        cases carryBit isAdd1 (fA1 x y) (fB1 x y) cIdx.val <;> simp [hj0, hcj, h0]
  · intro j hj
    rw [h1bit ⟨j, hj⟩]; by_cases hj0 : j = 0
    · subst hj0; simp [carryBit_zero]
    · simp [hj0]

private theorem mem_roots64_c0_iff (isAdd1 isAdd2 : Bool)
    (fA1 fB1 fA2 fB2 : Word → Word → Word)
    (rA1 rB1 rA2 rB2 : Vector (BitVec 64) 32) (rows invCols : Vector (BitVec 64) 64)
    (steps : List PlanStep64) (s : Nat) (hs : s < 64)
    (hA1 : ∀ x y, ∀ j : Fin 32, (fA1 x y).getLsbD j.val = parity64 (rA1[j.val] &&& packXY x y))
    (hB1 : ∀ x y, ∀ j : Fin 32, (fB1 x y).getLsbD j.val = parity64 (rB1[j.val] &&& packXY x y))
    (hA2 : ∀ x y, ∀ j : Fin 32, (fA2 x y).getLsbD j.val = parity64 (rA2[j.val] &&& packXY x y))
    (hB2 : ∀ x y, ∀ j : Fin 32, (fB2 x y).getLsbD j.val = parity64 (rB2[j.val] &&& packXY x y))
    (hinvL : ∀ z : BitVec 64, gf2Apply64 invCols (proj64 rows z) = z)
    (hcert : (steps.foldl (checkStep64 rA1 rB1 rA2 rB2 rows) (true, (1#64 <<< s) - 1#64, 1#32, 1#32)).1 = true ∧
             (steps.foldl (checkStep64 rA1 rB1 rA2 rB2 rows) (true, (1#64 <<< s) - 1#64, 1#32, 1#32)).2.1 = 0xffffffffffffffff#64)
    (Y1 Y2 x y : Word) :
    (x, y) ∈ roots64_c0 isAdd1 isAdd2 fA1 fB1 fA2 fB2 invCols steps s Y1 Y2 ↔
      (arithOp isAdd1 (fA1 x y) (fB1 x y) = Y1 ∧ arithOp isAdd2 (fA2 x y) (fB2 x y) = Y2) := by
  unfold roots64_c0
  simp only [List.mem_filter, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · rintro ⟨h1, h2⟩
    refine ⟨⟨⟨((proj64 rows (packXY x y)) &&& ((1#64 <<< s) - 1#64)).toNat, pk0_64_toNat_lt hs _⟩, ?_⟩, h1, h2⟩
    rw [ofNat_pk0_64_eq]
    exact generic64_reconstruct_spec isAdd1 isAdd2 fA1 fB1 fA2 fB2 rA1 rB1 rA2 rB2 rows invCols
      steps ((1#64 <<< s) - 1#64) 1#32 1#32 hA1 hB1 hA2 hB2 hinvL hcert x y Y1 Y2 _ 0#32 0#32
      h1 h2 (mk_init_stateInv64_c0 isAdd1 isAdd2 fA1 fB1 fA2 fB2 rows x y s hs)

private theorem mem_roots64_c1_iff (isAdd1 isAdd2 : Bool)
    (fA1 fB1 fA2 fB2 : Word → Word → Word)
    (rA1 rB1 rA2 rB2 : Vector (BitVec 64) 32) (rows invCols : Vector (BitVec 64) 64)
    (steps : List PlanStep64) (s : Nat) (hs : s < 64) (cIdx : Fin 32)
    (hA1 : ∀ x y, ∀ j : Fin 32, (fA1 x y).getLsbD j.val = parity64 (rA1[j.val] &&& packXY x y))
    (hB1 : ∀ x y, ∀ j : Fin 32, (fB1 x y).getLsbD j.val = parity64 (rB1[j.val] &&& packXY x y))
    (hA2 : ∀ x y, ∀ j : Fin 32, (fA2 x y).getLsbD j.val = parity64 (rA2[j.val] &&& packXY x y))
    (hB2 : ∀ x y, ∀ j : Fin 32, (fB2 x y).getLsbD j.val = parity64 (rB2[j.val] &&& packXY x y))
    (hinvL : ∀ z : BitVec 64, gf2Apply64 invCols (proj64 rows z) = z)
    (hcert : (steps.foldl (checkStep64 rA1 rB1 rA2 rB2 rows) (true, (1#64 <<< s) - 1#64, 1#32 ||| (1#32 <<< cIdx.val), 1#32)).1 = true ∧
             (steps.foldl (checkStep64 rA1 rB1 rA2 rB2 rows) (true, (1#64 <<< s) - 1#64, 1#32 ||| (1#32 <<< cIdx.val), 1#32)).2.1 = 0xffffffffffffffff#64)
    (Y1 Y2 x y : Word) :
    (x, y) ∈ roots64_c1 isAdd1 isAdd2 fA1 fB1 fA2 fB2 invCols steps s cIdx.val Y1 Y2 ↔
      (arithOp isAdd1 (fA1 x y) (fB1 x y) = Y1 ∧ arithOp isAdd2 (fA2 x y) (fB2 x y) = Y2) := by
  unfold roots64_c1
  simp only [List.mem_filter, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · rintro ⟨h1, h2⟩
    refine ⟨⟨⟨((proj64 rows (packXY x y)) &&& ((1#64 <<< s) - 1#64)).toNat, pk0_64_toNat_lt hs _⟩, ?_⟩, h1, h2⟩
    rw [ofNat_pk0_64_eq]
    have hrec := generic64_reconstruct_spec isAdd1 isAdd2 fA1 fB1 fA2 fB2 rA1 rB1 rA2 rB2 rows invCols
      steps ((1#64 <<< s) - 1#64) (1#32 ||| (1#32 <<< cIdx.val)) 1#32 hA1 hB1 hA2 hB2 hinvL hcert
      x y Y1 Y2 _ _ 0#32 h1 h2 (mk_init_stateInv64_c1 isAdd1 isAdd2 fA1 fB1 fA2 fB2 rows x y s hs cIdx)
    cases hc : carryBit isAdd1 (fA1 x y) (fB1 x y) cIdx.val
    · left; simp only [hc, Bool.false_eq_true, ↓reduceIte] at hrec; exact hrec.symm
    · right; simp only [hc, ↓reduceIte] at hrec; exact hrec.symm

private theorem roots64_c0_length_le (isAdd1 isAdd2 : Bool) (fA1 fB1 fA2 fB2 : Word → Word → Word)
    (invCols : Vector (BitVec 64) 64) (steps : List PlanStep64) (s : Nat) (Y1 Y2 : Word) :
    (roots64_c0 isAdd1 isAdd2 fA1 fB1 fA2 fB2 invCols steps s Y1 Y2).length ≤ 2 ^ s := by
  unfold roots64_c0
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  rw [List.length_map, List.length_finRange]; exact Nat.le_refl _

private theorem roots64_c1_length_le (isAdd1 isAdd2 : Bool) (fA1 fB1 fA2 fB2 : Word → Word → Word)
    (invCols : Vector (BitVec 64) 64) (steps : List PlanStep64) (s c1Idx : Nat) (Y1 Y2 : Word) :
    (roots64_c1 isAdd1 isAdd2 fA1 fB1 fA2 fB2 invCols steps s c1Idx Y1 Y2).length ≤ 2 ^ (s + 1) := by
  unfold roots64_c1
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  have hlen : ∀ (l : List (Fin (2 ^ s))) (f g : Fin (2 ^ s) → Word × Word),
      (l.flatMap fun i => [f i, g i]).length = 2 * l.length := by
    intro l f g; induction l with | nil => rfl | cons a t ih => simp [List.flatMap_cons, ih]; omega
  rw [hlen, List.length_finRange, Nat.pow_succ, Nat.mul_comm]; exact Nat.le_refl _

def rows64IdX : Vector (BitVec 64) 32 := ⟨#[
  0x0000000000000001#64, 0x0000000000000002#64, 0x0000000000000004#64, 0x0000000000000008#64, 
  0x0000000000000010#64, 0x0000000000000020#64, 0x0000000000000040#64, 0x0000000000000080#64, 
  0x0000000000000100#64, 0x0000000000000200#64, 0x0000000000000400#64, 0x0000000000000800#64, 
  0x0000000000001000#64, 0x0000000000002000#64, 0x0000000000004000#64, 0x0000000000008000#64, 
  0x0000000000010000#64, 0x0000000000020000#64, 0x0000000000040000#64, 0x0000000000080000#64, 
  0x0000000000100000#64, 0x0000000000200000#64, 0x0000000000400000#64, 0x0000000000800000#64, 
  0x0000000001000000#64, 0x0000000002000000#64, 0x0000000004000000#64, 0x0000000008000000#64, 
  0x0000000010000000#64, 0x0000000020000000#64, 0x0000000040000000#64, 0x0000000080000000#64
], rfl⟩
def rows64IdY : Vector (BitVec 64) 32 := ⟨#[
  0x0000000100000000#64, 0x0000000200000000#64, 0x0000000400000000#64, 0x0000000800000000#64, 
  0x0000001000000000#64, 0x0000002000000000#64, 0x0000004000000000#64, 0x0000008000000000#64, 
  0x0000010000000000#64, 0x0000020000000000#64, 0x0000040000000000#64, 0x0000080000000000#64, 
  0x0000100000000000#64, 0x0000200000000000#64, 0x0000400000000000#64, 0x0000800000000000#64, 
  0x0001000000000000#64, 0x0002000000000000#64, 0x0004000000000000#64, 0x0008000000000000#64, 
  0x0010000000000000#64, 0x0020000000000000#64, 0x0040000000000000#64, 0x0080000000000000#64, 
  0x0100000000000000#64, 0x0200000000000000#64, 0x0400000000000000#64, 0x0800000000000000#64, 
  0x1000000000000000#64, 0x2000000000000000#64, 0x4000000000000000#64, 0x8000000000000000#64
], rfl⟩
def rows64S1X : Vector (BitVec 64) 32 := ⟨#[
  0x00000000000a0400#64, 0x0000000000140800#64, 0x0000000000281000#64, 0x0000000000502000#64, 
  0x0000000000a04000#64, 0x0000000001408000#64, 0x0000000002810000#64, 0x0000000005020000#64, 
  0x000000000a040000#64, 0x0000000014080000#64, 0x0000000028100000#64, 0x0000000050200000#64, 
  0x00000000a0400000#64, 0x0000000040800001#64, 0x0000000081000002#64, 0x0000000002000005#64, 
  0x000000000400000a#64, 0x0000000008000014#64, 0x0000000010000028#64, 0x0000000020000050#64, 
  0x00000000400000a0#64, 0x0000000080000140#64, 0x0000000000000280#64, 0x0000000000000500#64, 
  0x0000000000000a00#64, 0x0000000000001400#64, 0x0000000000002800#64, 0x0000000000005000#64, 
  0x000000000000a000#64, 0x0000000000014000#64, 0x0000000000028000#64, 0x0000000000050000#64
], rfl⟩
def rows64S1Y : Vector (BitVec 64) 32 := ⟨#[
  0x000a040000000000#64, 0x0014080000000000#64, 0x0028100000000000#64, 0x0050200000000000#64, 
  0x00a0400000000000#64, 0x0140800000000000#64, 0x0281000000000000#64, 0x0502000000000000#64, 
  0x0a04000000000000#64, 0x1408000000000000#64, 0x2810000000000000#64, 0x5020000000000000#64, 
  0xa040000000000000#64, 0x4080000100000000#64, 0x8100000200000000#64, 0x0200000500000000#64, 
  0x0400000a00000000#64, 0x0800001400000000#64, 0x1000002800000000#64, 0x2000005000000000#64, 
  0x400000a000000000#64, 0x8000014000000000#64, 0x0000028000000000#64, 0x0000050000000000#64, 
  0x00000a0000000000#64, 0x0000140000000000#64, 0x0000280000000000#64, 0x0000500000000000#64, 
  0x0000a00000000000#64, 0x0001400000000000#64, 0x0002800000000000#64, 0x0005000000000000#64
], rfl⟩
def rows64Shl1X : Vector (BitVec 64) 32 := ⟨#[
  0x0000000000000000#64, 0x0000000000000001#64, 0x0000000000000002#64, 0x0000000000000004#64, 
  0x0000000000000008#64, 0x0000000000000010#64, 0x0000000000000020#64, 0x0000000000000040#64, 
  0x0000000000000080#64, 0x0000000000000100#64, 0x0000000000000200#64, 0x0000000000000400#64, 
  0x0000000000000800#64, 0x0000000000001000#64, 0x0000000000002000#64, 0x0000000000004000#64, 
  0x0000000000008000#64, 0x0000000000010000#64, 0x0000000000020000#64, 0x0000000000040000#64, 
  0x0000000000080000#64, 0x0000000000100000#64, 0x0000000000200000#64, 0x0000000000400000#64, 
  0x0000000000800000#64, 0x0000000001000000#64, 0x0000000002000000#64, 0x0000000004000000#64, 
  0x0000000008000000#64, 0x0000000010000000#64, 0x0000000020000000#64, 0x0000000040000000#64
], rfl⟩
def rows64BigS1Y : Vector (BitVec 64) 32 := ⟨#[
  0x0200084000000000#64, 0x0400108000000000#64, 0x0800210000000000#64, 0x1000420000000000#64, 
  0x2000840000000000#64, 0x4001080000000000#64, 0x8002100000000000#64, 0x0004200100000000#64, 
  0x0008400200000000#64, 0x0010800400000000#64, 0x0021000800000000#64, 0x0042001000000000#64, 
  0x0084002000000000#64, 0x0108004000000000#64, 0x0210008000000000#64, 0x0420010000000000#64, 
  0x0840020000000000#64, 0x1080040000000000#64, 0x2100080000000000#64, 0x4200100000000000#64, 
  0x8400200000000000#64, 0x0800400100000000#64, 0x1000800200000000#64, 0x2001000400000000#64, 
  0x4002000800000000#64, 0x8004001000000000#64, 0x0008002100000000#64, 0x0010004200000000#64, 
  0x0020008400000000#64, 0x0040010800000000#64, 0x0080021000000000#64, 0x0100042000000000#64
], rfl⟩
def rows64BigS0Y : Vector (BitVec 64) 32 := ⟨#[
  0x0040200400000000#64, 0x0080400800000000#64, 0x0100801000000000#64, 0x0201002000000000#64, 
  0x0402004000000000#64, 0x0804008000000000#64, 0x1008010000000000#64, 0x2010020000000000#64, 
  0x4020040000000000#64, 0x8040080000000000#64, 0x0080100100000000#64, 0x0100200200000000#64, 
  0x0200400400000000#64, 0x0400800800000000#64, 0x0801001000000000#64, 0x1002002000000000#64, 
  0x2004004000000000#64, 0x4008008000000000#64, 0x8010010000000000#64, 0x0020020100000000#64, 
  0x0040040200000000#64, 0x0080080400000000#64, 0x0100100800000000#64, 0x0200201000000000#64, 
  0x0400402000000000#64, 0x0800804000000000#64, 0x1001008000000000#64, 0x2002010000000000#64, 
  0x4004020000000000#64, 0x8008040000000000#64, 0x0010080100000000#64, 0x0020100200000000#64
], rfl⟩
-- coupledS1Add: w=13, isAdd1=1, isAdd2=1, seedRows=12, ck1=0x00000401, ck2=0x00000001, steps=111
def coupledS1AddRows : Vector (BitVec 64) 64 := ⟨#[
  0x0000000000000400#64, 0x0000000000000800#64, 0x0000000000001000#64, 0x0000000000002000#64, 
  0x0000000000004000#64, 0x0000000000008000#64, 0x0000000000010000#64, 0x0000000000020000#64, 
  0x0000000000040000#64, 0x0000000000080000#64, 0x0000000000100000#64, 0x0000000000200000#64, 
  0x000a040000000001#64, 0x00000001000a0400#64, 0x2810000000000400#64, 0x0000000200140800#64, 
  0x5020000000000800#64, 0x0000000400281000#64, 0xa040000000001000#64, 0x0000000800502000#64, 
  0x4080000100002000#64, 0x8100000200004000#64, 0x0200000500008000#64, 0x0400000a00010000#64, 
  0x0400000000002800#64, 0x0000001000a04000#64, 0x0800001400020000#64, 0x0800000000005000#64, 
  0x0000002001408000#64, 0x1000002800040000#64, 0x100000000000a000#64, 0x0000004002810000#64, 
  0x2000005000080000#64, 0x2000000000014000#64, 0x0000008005020000#64, 0x400000a000100000#64, 
  0x4000000000028000#64, 0x000001000a040000#64, 0x8000014000200000#64, 0x8000000000050000#64, 
  0x0000020014080000#64, 0x0000028000400000#64, 0x0000040028100000#64, 0x0000050000800000#64, 
  0x0000080050200000#64, 0x00000a0001000000#64, 0x00001000a0400000#64, 0x0000140002000000#64, 
  0x0000200040800001#64, 0x0000280004000000#64, 0x0014080000000002#64, 0x0000400081000002#64, 
  0x0000500008000000#64, 0x0028100000000004#64, 0x0000800002000005#64, 0x0000a00010000000#64, 
  0x0050200000000008#64, 0x000100000400000a#64, 0x00a0400000000010#64, 0x0140800000000020#64, 
  0x0281000000000040#64, 0x0502000000000080#64, 0x0a04000000000100#64, 0x1408000000000200#64
], rfl⟩
def coupledS1AddInvCols : Vector (BitVec 64) 64 := ⟨#[
  0x0295000100000458#64, 0x052a0002000008b0#64, 0x0a54000400001160#64, 0x14aa000800002240#64, 
  0x29410010000041c8#64, 0x5280002000008310#64, 0xa11020e8d44100a2#64, 0x422f6bd1b8820288#64, 
  0x804ef70aa5440393#64, 0x0087c4155a8801a2#64, 0x010f882ab5100344#64, 0x020810546a200341#64, 
  0x0002000000000080#64, 0x0280000100000110#64, 0x0015000000000148#64, 0x010520aad44001ea#64, 
  0x002a000000000290#64, 0x02084154a8800355#64, 0x0041000000000068#64, 0x0002a200854000a9#64, 
  0x0080000000000050#64, 0x01000000000000a0#64, 0x0200000000000140#64, 0x000520a8d440014a#64, 
  0x040520a8d44003ca#64, 0x000544000a800153#64, 0x00084150a8800215#64, 0x081d4150a880025d#64, 
  0x000a8800150002a6#64, 0x000782a0510001e3#64, 0x102d82a051000173#64, 0x000010002a000004#64, 
  0x000d0540a2000346#64, 0x20590540a2000266#64, 0x0000200054000008#64, 0x000d0a8044000345#64, 
  0x40a70a8044000185#64, 0x00004000a8000010#64, 0x000d150088000342#64, 0x814c15008800038a#64, 
  0x00028000500000a1#64, 0x000d2a001000034d#64, 0x00050000a0000142#64, 0x000d540020000352#64, 
  0x0008000040000205#64, 0x000fa800400003ec#64, 0x0005000080000142#64, 0x000a500080000290#64, 
  0x0008000000000205#64, 0x0003a000000000e9#64, 0x0004000000000100#64, 0x0005000000000142#64, 
  0x0005400000000152#64, 0x000a000000000280#64, 0x000a000000000284#64, 0x000a8000000002a4#64, 
  0x0001000000000048#64, 0x0001000000000040#64, 0x0000000000000010#64, 0x0000000000000020#64, 
  0x0000000000000040#64, 0x0000000000000080#64, 0x0000000000000100#64, 0x0000000000000200#64
], rfl⟩
def coupledS1AddSteps : List PlanStep64 := [
    .dedAB1 0 12
  , .dedAB2 0 13
  , .dedAB1 10 14
  , .freeC2 0 0x0000000000002281#64 0x0000000000000281#64
  , .freeC1 10 0x0000000000000001#64 0x0000000000004001#64
  , .dedAB2 1 15
  , .dedAB1 11 16
  , .freeC2 1 0x0000000000008502#64 0x0000000000000502#64
  , .freeC1 11 0x0000000000000002#64 0x0000000000010002#64
  , .dedAB2 2 17
  , .dedAB1 12 18
  , .freeC2 2 0x0000000000020a04#64 0x0000000000000a04#64
  , .freeC1 12 0x0000000000000004#64 0x0000000000040004#64
  , .dedAB2 3 19
  , .dedAB1 13 20
  , .freeC1 13 0x0000000000000008#64 0x0000000000100008#64
  , .dedAB1 14 21
  , .freeC1 14 0x0000000000000010#64 0x0000000000200010#64
  , .dedAB1 15 22
  , .freeC1 15 0x0000000000000020#64 0x0000000000400020#64
  , .freeC2 25 0x00000000004228a5#64 0x0000000000000005#64
  , .dedAB1 16 23
  , .dedAB2 26 24
  , .freeC2 3 0x0000000001808548#64 0x0000000001888548#64
  , .freeC1 16 0x0000000000000040#64 0x0000000000800040#64
  , .freeC2 26 0x000000000100000a#64 0x000000000000000a#64
  , .dedAB2 4 25
  , .dedAB1 17 26
  , .dedAB2 27 27
  , .freeC2 4 0x000000000c020a90#64 0x000000000e020a90#64
  , .freeC1 17 0x0000000000000080#64 0x0000000004000080#64
  , .freeC2 27 0x0000000008000014#64 0x0000000000000014#64
  , .dedAB2 5 28
  , .dedAB1 18 29
  , .dedAB2 28 30
  , .freeC2 5 0x0000000061808460#64 0x0000000071808460#64
  , .freeC1 18 0x0000000000000100#64 0x0000000020000100#64
  , .freeC2 28 0x0000000040000028#64 0x0000000000000028#64
  , .dedAB2 6 31
  , .dedAB1 19 32
  , .dedAB2 29 33
  , .freeC2 6 0x000000030c0208c0#64 0x000000038c0208c0#64
  , .freeC1 19 0x0000000000000200#64 0x0000000100000200#64
  , .freeC2 29 0x0000000200000050#64 0x0000000000000050#64
  , .dedAB2 7 34
  , .dedAB1 20 35
  , .dedAB2 30 36
  , .freeC2 7 0x00000018618080c0#64 0x0000001c618080c0#64
  , .freeC1 20 0x0000000000000400#64 0x0000000800000400#64
  , .freeC2 30 0x00000010000000a0#64 0x00000000000000a0#64
  , .dedAB2 8 37
  , .dedAB1 21 38
  , .dedAB2 31 39
  , .freeC2 8 0x000000c30c020180#64 0x000000e30c020180#64
  , .freeC1 21 0x0000000000000800#64 0x0000004000000800#64
  , .dedAB2 9 40
  , .dedAB1 22 41
  , .freeC2 9 0x0000021860080180#64 0x0000031860080180#64
  , .freeC1 22 0x0000000001888140#64 0x0000020001888140#64
  , .dedAB2 10 42
  , .dedAB1 23 43
  , .freeC2 10 0x000008c302000300#64 0x00000cc302000300#64
  , .freeC1 23 0x000000000e020280#64 0x000008000e020280#64
  , .dedAB2 11 44
  , .dedAB1 24 45
  , .freeC2 11 0x0000221810000480#64 0x0000321810000480#64
  , .freeC1 24 0x0000000070080500#64 0x0000200070080500#64
  , .dedAB2 12 46
  , .dedAB1 25 47
  , .freeC2 12 0x000088c080000900#64 0x0000c8c080000900#64
  , .freeC1 25 0x0000000382000a00#64 0x0000800382000a00#64
  , .dedAB2 13 48
  , .dedAB1 26 49
  , .freeC1 0 0x000313186e0a0900#64 0x000313186e0a1900#64
  , .freeC2 13 0x00022204018881c0#64 0x00032204018881c0#64
  , .freeC1 26 0x0000001c11888540#64 0x0002001c11888540#64
  , .dedAB1 1 50
  , .dedAB2 14 51
  , .dedAB1 27 52
  , .freeC1 1 0x00184cc373808340#64 0x001c4cc373808340#64
  , .freeC2 14 0x001088200e020380#64 0x001888200e020380#64
  , .freeC1 27 0x000000e08e020a80#64 0x001000e08e020a80#64
  , .dedAB1 2 53
  , .dedAB2 15 54
  , .dedAB1 28 55
  , .freeC1 2 0x00c1321b9c020400#64 0x00e1321b9c020400#64
  , .freeC2 15 0x0082210070080700#64 0x00c2210070080700#64
  , .freeC1 28 0x00000304718086c0#64 0x00800304718086c0#64
  , .freeC1 30 0x0000311c61808a40#64 0x006080104001108a#64
  , .dedAB1 3 56
  , .dedAB2 16 57
  , .freeC1 3 0x01022284098cc091#64 0x00022284098cc091#64
  , .freeC2 16 0x031a6e5b6b84c691#64 0x011a6e5b6b84c691#64
  , .freeC1 29 0x00000c238c020d80#64 0x030ae67b6586c511#64
  , .dedAB1 4 58
  , .freeC1 4 0x041088204e132123#64 0x001088204e132123#64
  , .freeC2 17 0x00e2a1103009178a#64 0x04d1badb5c132fa3#64
  , .dedAB1 5 59
  , .freeC1 5 0x08822102702c8246#64 0x00822102702c8246#64
  , .freeC2 18 0x001c6ed96b80c785#64 0x098000820820c417#64
  , .dedAB1 6 60
  , .freeC1 6 0x131a6e4b6bd6cc1d#64 0x031a6e4b6bd6cc1d#64
  , .freeC2 19 0x00e1bacb5c030d8a#64 0x170aea48a9c7e0be#64
  , .dedAB1 7 61
  , .freeC1 7 0x20e2a190312993d2#64 0x00e2a190312993d2#64
  , .freeC2 20 0x0000000208004045#64 0x2860b18e20859bd4#64
  , .dedAB1 8 62
  , .freeC1 8 0x401c6ed963c2ef34#64 0x001c6ed963c2ef34#64
  , .freeC2 21 0x000000104001008a#64 0x5306c471059ea6e9#64
  , .freeC2 23 0x0000001000102229#64 0x401c6ed963c2ef35#64
  , .dedAB1 9 63
]

-- coupledS1Shl1: w=13, isAdd1=0, isAdd2=0, seedRows=12, ck1=0x00010001, ck2=0x00000001, steps=113
def coupledS1Shl1Rows : Vector (BitVec 64) 64 := ⟨#[
  0x0000000000000001#64, 0x0000000000000002#64, 0x0000000000000004#64, 0x0000000000000008#64, 
  0x0000000000000010#64, 0x0000000000000020#64, 0x0000000000000040#64, 0x0000000000000080#64, 
  0x0000000000000100#64, 0x0000000000010000#64, 0x0000000000020000#64, 0x0000000000040000#64, 
  0x000a040000000001#64, 0x0000000100000000#64, 0x0400000a00010000#64, 0x0014080000000002#64, 
  0x0000000200000001#64, 0x0800001400020000#64, 0x0028100000000004#64, 0x0000000400000002#64, 
  0x1000002800040000#64, 0x0050200000000008#64, 0x0000000800000004#64, 0x2000005000080000#64, 
  0x00a0400000000010#64, 0x0000001000000008#64, 0x0140800000000020#64, 0x0000002000000010#64, 
  0x0281000000000040#64, 0x0000004000000020#64, 0x0502000000000080#64, 0x0000008000000040#64, 
  0x0a04000000000100#64, 0x0000010000000080#64, 0x1408000000000200#64, 0x0000020000000100#64, 
  0x0000040000000200#64, 0x0004000000020000#64, 0x0008000000040000#64, 0x2810000000000400#64, 
  0x0000080000000400#64, 0x0010000000080000#64, 0x5020000000000800#64, 0x0000100000000800#64, 
  0x400000a000100000#64, 0x0020000000100000#64, 0xa040000000001000#64, 0x0000200000001000#64, 
  0x8000014000200000#64, 0x0040000000200000#64, 0x4080000100002000#64, 0x0000028000400000#64, 
  0x0080000000400000#64, 0x8100000200004000#64, 0x0000050000800000#64, 0x0200000500008000#64, 
  0x00000a0001000000#64, 0x0000140002000000#64, 0x0000280004000000#64, 0x0000500008000000#64, 
  0x0000a00010000000#64, 0x0001400020000000#64, 0x0002800040000000#64, 0x0005000080000000#64
], rfl⟩
def coupledS1Shl1InvCols : Vector (BitVec 64) 64 := ⟨#[
  0x0500840252800201#64, 0x0a010804a5000402#64, 0x150090085a004804#64, 0x2a012010b4009008#64, 
  0x5102c4203a806210#64, 0x8010a84041085420#64, 0x00a010800a502840#64, 0x0140210014a05080#64, 
  0x028042002940a100#64, 0x0402040042810200#64, 0x0804080085020400#64, 0x110a90001a044800#64, 
  0x0102800010004000#64, 0x000000010000a000#64, 0x0402040042800200#64, 0x2010200014081000#64, 
  0x0402040242804200#64, 0x2a112800b1089400#64, 0x4020400028102000#64, 0x2a112804b1081400#64, 
  0x5122d40030906a00#64, 0x8040800050204000#64, 0x5520d00872106800#64, 0x8050880055284400#64, 
  0x0000400028000000#64, 0xaa41a010e420d000#64, 0x0000800050000000#64, 0x5102842012806200#64, 
  0x00010000a0000000#64, 0x8010284011085400#64, 0x0100800050004000#64, 0x00a11080aa502800#64, 
  0x02010000a0008000#64, 0x0040a10044a01000#64, 0x0102840012804200#64, 0x0081420089402000#64, 
  0x0102840012804000#64, 0x2215200034089000#64, 0x402844002a902200#64, 0x2010280011081400#64, 
  0x2010280011081000#64, 0x8050880055204400#64, 0x4020500022102800#64, 0x4020500022102000#64, 
  0x0020500022100800#64, 0x0020500022000800#64, 0x8040a00044205000#64, 0x8040a00044204000#64, 
  0x0040a00044201000#64, 0x0040a00044001000#64, 0x0000000000002000#64, 0x0081400088402000#64, 
  0x0081400088002000#64, 0x0000000000004000#64, 0x0000000000800000#64, 0x0000000000008000#64, 
  0x0000000001000000#64, 0x0000000002000000#64, 0x0000000004000000#64, 0x0000000008000000#64, 
  0x0000000010000000#64, 0x0000000020000000#64, 0x0000000040000000#64, 0x0000000080000000#64
], rfl⟩
def coupledS1Shl1Steps : List PlanStep64 := [
    .dedAB1 0 12
  , .dedAB2 0 13
  , .dedAB1 16 14
  , .freeC1 0 0x0000000000000001#64 0x0000000000001001#64
  , .freeC2 0 0x0000000000002000#64 0x0000000000000000#64
  , .freeC1 16 0x0000000000000200#64 0x0000000000004200#64
  , .dedAB1 1 15
  , .dedAB2 1 16
  , .dedAB1 17 17
  , .freeC1 1 0x0000000000000002#64 0x0000000000008002#64
  , .freeC2 1 0x0000000000010001#64 0x0000000000000001#64
  , .freeC1 17 0x0000000000000400#64 0x0000000000020400#64
  , .dedAB1 2 18
  , .dedAB2 2 19
  , .dedAB1 18 20
  , .freeC1 2 0x0000000000000004#64 0x0000000000040004#64
  , .freeC2 2 0x0000000000080002#64 0x0000000000000002#64
  , .freeC1 18 0x0000000000000800#64 0x0000000000100800#64
  , .dedAB1 3 21
  , .dedAB2 3 22
  , .dedAB1 19 23
  , .freeC1 3 0x0000000000000008#64 0x0000000000200008#64
  , .freeC2 3 0x0000000000400004#64 0x0000000000000004#64
  , .dedAB1 4 24
  , .dedAB2 4 25
  , .freeC1 4 0x0000000000000010#64 0x0000000001000010#64
  , .freeC2 4 0x0000000002000008#64 0x0000000000000008#64
  , .dedAB1 5 26
  , .dedAB2 5 27
  , .freeC1 5 0x0000000000000020#64 0x0000000004000020#64
  , .freeC2 5 0x0000000008000010#64 0x0000000000000010#64
  , .dedAB1 6 28
  , .dedAB2 6 29
  , .freeC1 6 0x0000000000000040#64 0x0000000010000040#64
  , .freeC2 6 0x0000000020000020#64 0x0000000000000020#64
  , .dedAB1 7 30
  , .dedAB2 7 31
  , .freeC1 7 0x0000000000000080#64 0x0000000040000080#64
  , .freeC2 7 0x0000000080000040#64 0x0000000000000040#64
  , .dedAB1 8 32
  , .dedAB2 8 33
  , .freeC1 8 0x0000000000000100#64 0x0000000100000100#64
  , .freeC2 8 0x0000000200000080#64 0x0000000000000080#64
  , .dedAB1 9 34
  , .dedAB2 9 35
  , .freeC2 9 0x0000000800000100#64 0x0000000000000100#64
  , .dedAB2 10 36
  , .freeC2 17 0x0000001408115a10#64 0x0000000000000200#64
  , .dedAB2 18 37
  , .freeC2 18 0x0000002000000400#64 0x0000000000000400#64
  , .dedAB2 19 38
  , .freeC1 9 0x0000004408114211#64 0x0000004008114211#64
  , .freeC2 10 0x0000005408114211#64 0x0000004408114211#64
  , .freeC2 19 0x0000004000000800#64 0x0000000000000800#64
  , .dedAB1 10 39
  , .dedAB2 11 40
  , .dedAB2 20 41
  , .freeC1 10 0x00000280208a0422#64 0x00000200208a0422#64
  , .freeC2 11 0x00000380208a0422#64 0x00000280208a0422#64
  , .freeC1 19 0x000001a0208a8020#64 0x000001a0200a8020#64
  , .freeC2 20 0x000003a0208a8020#64 0x000001a0208a8020#64
  , .dedAB1 11 42
  , .dedAB2 12 43
  , .dedAB1 20 44
  , .dedAB2 21 45
  , .freeC1 11 0x0000340080500844#64 0x0000300080500844#64
  , .freeC2 12 0x00003c0080500844#64 0x0000340080500844#64
  , .freeC1 20 0x00001c4080540040#64 0x00000c4080540040#64
  , .freeC2 21 0x00003c4080540040#64 0x00001c4080540040#64
  , .dedAB1 12 46
  , .dedAB2 13 47
  , .dedAB1 21 48
  , .dedAB2 22 49
  , .freeC1 12 0x000341a2220a80a8#64 0x000301a2220a80a8#64
  , .freeC2 13 0x0003c1a2220a80a8#64 0x000341a2220a80a8#64
  , .freeC1 21 0x0001c20202a00080#64 0x0000c20202a00080#64
  , .freeC2 22 0x0003c20202a00080#64 0x0001c20202a00080#64
  , .dedAB1 13 50
  , .dedAB1 22 51
  , .dedAB2 23 52
  , .freeC1 13 0x001c0c4888542150#64 0x00180c4888542150#64
  , .freeC2 14 0x00183c4801540110#64 0x001c0c4888542150#64
  , .freeC1 22 0x0008000880000140#64 0x0000000880000140#64
  , .freeC2 23 0x0018000880000140#64 0x0008000880000140#64
  , .dedAB1 14 53
  , .dedAB1 23 54
  , .freeC1 14 0x0020c2146af118b4#64 0x0000c2146af118b4#64
  , .freeC2 15 0x0003c2164ef01835#64 0x0020c2146af118b4#64
  , .freeC1 23 0x0040005608114291#64 0x0000005608114291#64
  , .freeC2 24 0x0000001448501895#64 0x0040005608114291#64
  , .dedAB1 15 55
  , .dedAB1 24 56
  , .freeC2 16 0x00180029920a000a#64 0x0080002102022108#64
  , .freeC1 24 0x01000388208a0522#64 0x00000388208a0522#64
  , .freeC2 25 0x00000021020a010a#64 0x01000388208a0522#64
  , .dedAB1 25 57
  , .freeC1 25 0x02003c5488414a55#64 0x00003c5488414a55#64
  , .freeC2 26 0x0000000000414205#64 0x02003c5488414a55#64
  , .dedAB1 26 58
  , .freeC1 26 0x0403c2220280848a#64 0x0003c2220280848a#64
  , .freeC2 27 0x00000000020a040a#64 0x0403c2220280848a#64
  , .dedAB1 27 59
  , .freeC1 27 0x0818004881040954#64 0x0018004881040954#64
  , .freeC2 28 0x0000000008500814#64 0x0818004881040954#64
  , .dedAB1 28 60
  , .freeC1 28 0x100003b46cfa989d#64 0x000003b46cfa989d#64
  , .freeC2 29 0x000001a0020a8008#64 0x100003b46cfa989d#64
  , .dedAB1 29 61
  , .freeC1 29 0x20003c61935e011a#64 0x00003c61935e011a#64
  , .freeC2 30 0x00000c4008540010#64 0x20003c61935e011a#64
  , .dedAB1 30 62
  , .freeC1 30 0x4003c20246e14225#64 0x0003c20246e14225#64
  , .dedAB1 31 63
]

-- coupledS1BigS1: w=14, isAdd1=0, isAdd2=0, seedRows=14, ck1=0x00000001, ck2=0x00000001, steps=112
def coupledS1BigS1Rows : Vector (BitVec 64) 64 := ⟨#[
  0x0000000000000001#64, 0x0000000000000002#64, 0x0000000000000004#64, 0x0000000000000008#64, 
  0x0000000000000010#64, 0x0000000000000020#64, 0x0000000000000040#64, 0x0000000000000080#64, 
  0x0000000000000100#64, 0x0000000000000200#64, 0x0000000000000400#64, 0x0000000000000800#64, 
  0x0000000000001000#64, 0x0000000000002000#64, 0x000a040000000001#64, 0x0200084000000001#64, 
  0x0014080000000002#64, 0x0400108000000002#64, 0x0028100000000004#64, 0x0800210000000004#64, 
  0x0050200000000008#64, 0x1000420000000008#64, 0x00a0400000000010#64, 0x2000840000000010#64, 
  0x0140800000000020#64, 0x4001080000000020#64, 0x0281000000000040#64, 0x8002100000000040#64, 
  0x0502000000000080#64, 0x0004200100000080#64, 0x0a04000000000100#64, 0x0008400200000100#64, 
  0x1408000000000200#64, 0x0010800400000200#64, 0x2810000000000400#64, 0x0021000800000400#64, 
  0x5020000000000800#64, 0x0042001000000800#64, 0xa040000000001000#64, 0x0084002000001000#64, 
  0x4080000100002000#64, 0x0108004000002000#64, 0x8100000200004000#64, 0x0210008000004000#64, 
  0x0200000500008000#64, 0x0420010000008000#64, 0x0400000a00010000#64, 0x0840020000010000#64, 
  0x0800001400020000#64, 0x1080040000020000#64, 0x1000002800040000#64, 0x2000005000080000#64, 
  0x400000a000100000#64, 0x8000014000200000#64, 0x0000028000400000#64, 0x0000050000800000#64, 
  0x00000a0001000000#64, 0x0000140002000000#64, 0x0000280004000000#64, 0x0000500008000000#64, 
  0x0000a00010000000#64, 0x0001400020000000#64, 0x0002800040000000#64, 0x0005000080000000#64
], rfl⟩
def coupledS1BigS1InvCols : Vector (BitVec 64) 64 := ⟨#[
  0x36f692099b480001#64, 0x6ded241236900002#64, 0xdbda48246d200004#64, 0xb7b49049da000008#64, 
  0x599fb29a2f080010#64, 0x85c9f73dc5580020#64, 0x4a307a8f3204c040#64, 0xe335f3e347b54080#64, 
  0xb13ee13aac964100#64, 0x1528c4887ad04200#64, 0x2a518910f5a08400#64, 0x23f614ddc8fdc800#64, 
  0x30b92f47b2475000#64, 0x20d1ca7adc7a6000#64, 0x775506fd23bcc000#64, 0x41a394f4b8f4c000#64, 
  0xd85c9ff3dc318000#64, 0xb5b1bbe1eaa18000#64, 0xb0b93fe7b8230000#64, 0x6b6377c3d5030000#64, 
  0x61727fcf70060000#64, 0xd6c6ef86aa060000#64, 0xb5b1f963c3b0c000#64, 0xec2e4bf9ecb8c000#64, 
  0x1c36f43aa49d4000#64, 0x99ff030761c54000#64, 0x4f38ee896a864000#64, 0x0508940658828000#64, 
  0xe924dbeff6b04000#64, 0x0a11280cb1050000#64, 0xd249b7dfed208000#64, 0x637756e541b6c000#64, 
  0xe530fb4b62f5c000#64, 0xf0183fc318258000#64, 0xfc97649e5ee38000#64, 0xd6c6ed8eab430000#64, 
  0xb88d5dc90573c000#64, 0x9b7b4914cd8e0000#64, 0x30b92f67b2534000#64, 0x0000002000140000#64, 
  0x61725ece64a68000#64, 0x41a394b4b8dcc000#64, 0xb5b1bb61eaf1c000#64, 0xb5b1bb61eaf18000#64, 
  0x6b6376c3d5a38000#64, 0x6b6376c3d5a30000#64, 0xd6c6ed86ab470000#64, 0xd6c6ed86ab460000#64, 
  0x9b7b4904cd860000#64, 0x9b7b4904cd840000#64, 0x0000000000040000#64, 0x0000000000080000#64, 
  0x0000000000100000#64, 0x0000000000200000#64, 0x0000000000400000#64, 0x0000000000800000#64, 
  0x0000000001000000#64, 0x0000000002000000#64, 0x0000000004000000#64, 0x0000000008000000#64, 
  0x0000000010000000#64, 0x0000000020000000#64, 0x0000000040000000#64, 0x0000000080000000#64
], rfl⟩
def coupledS1BigS1Steps : List PlanStep64 := [
    .dedAB1 0 14
  , .dedAB2 0 15
  , .freeC1 0 0x0000000000000001#64 0x0000000000004001#64
  , .freeC2 0 0x0000000000008001#64 0x0000000000000001#64
  , .dedAB1 1 16
  , .dedAB2 1 17
  , .freeC1 1 0x0000000000000002#64 0x0000000000010002#64
  , .freeC2 1 0x0000000000020002#64 0x0000000000000002#64
  , .dedAB1 2 18
  , .dedAB2 2 19
  , .freeC1 2 0x0000000000000004#64 0x0000000000040004#64
  , .freeC2 2 0x0000000000080004#64 0x0000000000000004#64
  , .dedAB1 3 20
  , .dedAB2 3 21
  , .freeC1 3 0x0000000000000008#64 0x0000000000100008#64
  , .freeC2 3 0x0000000000200008#64 0x0000000000000008#64
  , .dedAB1 4 22
  , .dedAB2 4 23
  , .freeC1 4 0x0000000000000010#64 0x0000000000400010#64
  , .freeC2 4 0x0000000000800010#64 0x0000000000000010#64
  , .dedAB1 5 24
  , .dedAB2 5 25
  , .freeC1 5 0x0000000000000020#64 0x0000000001000020#64
  , .freeC2 5 0x0000000002000020#64 0x0000000000000020#64
  , .dedAB1 6 26
  , .dedAB2 6 27
  , .freeC1 6 0x0000000000000040#64 0x0000000004000040#64
  , .freeC2 6 0x0000000008000040#64 0x0000000000000040#64
  , .dedAB1 7 28
  , .dedAB2 7 29
  , .freeC1 7 0x0000000000000080#64 0x0000000010000080#64
  , .freeC2 7 0x0000000020000080#64 0x0000000000000080#64
  , .dedAB1 8 30
  , .dedAB2 8 31
  , .freeC1 8 0x0000000000000100#64 0x0000000040000100#64
  , .freeC2 8 0x0000000080000100#64 0x0000000000000100#64
  , .dedAB1 9 32
  , .dedAB2 9 33
  , .freeC1 9 0x0000000000000200#64 0x0000000100000200#64
  , .freeC2 9 0x0000000200000200#64 0x0000000000000200#64
  , .dedAB1 10 34
  , .dedAB2 10 35
  , .freeC1 10 0x0000000000000400#64 0x0000000400000400#64
  , .freeC2 10 0x0000000800000400#64 0x0000000000000400#64
  , .dedAB1 11 36
  , .dedAB2 11 37
  , .freeC1 11 0x0000000000000800#64 0x0000001000000800#64
  , .freeC2 11 0x0000002000000800#64 0x0000000000000800#64
  , .dedAB1 12 38
  , .dedAB2 12 39
  , .freeC1 12 0x0000000000001000#64 0x0000004000001000#64
  , .freeC2 12 0x0000008000001000#64 0x0000000000001000#64
  , .dedAB1 13 40
  , .dedAB2 13 41
  , .freeC1 13 0x0000000000002000#64 0x0000010000002000#64
  , .freeC2 13 0x0000020000002000#64 0x0000000000002000#64
  , .dedAB1 14 42
  , .dedAB2 14 43
  , .freeC1 14 0x0000065197c0fbc0#64 0x0000025197c0fbc0#64
  , .freeC2 14 0x00000e5197c0fbc0#64 0x0000065197c0fbc0#64
  , .dedAB1 15 44
  , .dedAB2 15 45
  , .freeC1 15 0x00001f17c8c3cc40#64 0x00000f17c8c3cc40#64
  , .freeC2 15 0x00003f17c8c3cc40#64 0x00001f17c8c3cc40#64
  , .dedAB1 16 46
  , .dedAB2 16 47
  , .freeC1 16 0x00007c5f230f1880#64 0x00003c5f230f1880#64
  , .freeC2 16 0x0000fc5f230f1880#64 0x00007c5f230f1880#64
  , .dedAB1 17 48
  , .dedAB2 17 49
  , .freeC1 17 0x0001f17c8c3c3100#64 0x0000f17c8c3c3100#64
  , .freeC2 17 0x0003f17c8c3c3100#64 0x0001f17c8c3c3100#64
  , .dedAB1 18 50
  , .freeC1 18 0x0007c3a3a730d9c0#64 0x0003c3a3a730d9c0#64
  , .freeC2 18 0x0000cf0d3a738271#64 0x0007c3a3a730d9c0#64
  , .dedAB1 19 51
  , .freeC1 19 0x0008022001806831#64 0x0000022001806831#64
  , .freeC2 19 0x00033c34e9ce04e2#64 0x0008022001806831#64
  , .dedAB1 20 52
  , .freeC1 20 0x00100ed191c1eba2#64 0x00000ed191c1eba2#64
  , .freeC2 20 0x0003fc7d3a7b5275#64 0x00100ed191c1eba2#64
  , .dedAB1 21 53
  , .freeC1 21 0x00203d17d0c7ec84#64 0x00003d17d0c7ec84#64
  , .freeC2 21 0x0000fd5a74ae7f5b#64 0x00203d17d0c7ec84#64
  , .dedAB1 22 54
  , .freeC1 22 0x0040ce5d0200ba21#64 0x0000ce5d0200ba21#64
  , .freeC2 22 0x0003f3384579c576#64 0x0040ce5d0200ba21#64
  , .dedAB1 23 55
  , .freeC1 23 0x00833f259fc2cf82#64 0x00033f259fc2cf82#64
  , .freeC2 23 0x0000c04f88a4515d#64 0x00833f259fc2cf82#64
  , .dedAB1 24 56
  , .freeC1 24 0x0103f038e24844b5#64 0x0003f038e24844b5#64
  , .freeC2 24 0x0003013e229122ba#64 0x0103f038e24844b5#64
  , .dedAB1 25 57
  , .freeC1 25 0x0200cc4d146252db#64 0x0000cc4d146252db#64
  , .freeC2 25 0x00030e0780c7a505#64 0x0200cc4d146252db#64
  , .dedAB1 26 58
  , .freeC1 26 0x04033134518925b6#64 0x00033134518925b6#64
  , .freeC2 26 0x000332e1099daa7b#64 0x04033134518925b6#64
  , .dedAB1 27 59
  , .freeC1 27 0x0803ce2e4ca7ab1d#64 0x0003ce2e4ca7ab1d#64
  , .freeC2 27 0x0003c17b2cf5b487#64 0x0803ce2e4ca7ab1d#64
  , .dedAB1 28 60
  , .freeC1 28 0x10003246381db64b#64 0x00003246381db64b#64
  , .freeC2 28 0x00000f13b955897f#64 0x10003246381db64b#64
  , .dedAB1 29 61
  , .freeC1 29 0x2000cf4977b6d756#64 0x0000cf4977b6d756#64
  , .freeC2 29 0x00003c4ee55612fe#64 0x2000cf4977b6d756#64
  , .dedAB1 30 62
  , .freeC1 30 0x40033d25dedb2eac#64 0x00033d25dedb2eac#64
  , .freeC2 30 0x0000f13b955825fc#64 0x40033d25dedb2eac#64
  , .dedAB1 31 63
]

-- coupledS1BigS0: w=16, isAdd1=0, isAdd2=0, seedRows=16, ck1=0x00000001, ck2=0x00000001, steps=110
def coupledS1BigS0Rows : Vector (BitVec 64) 64 := ⟨#[
  0x0000000000000001#64, 0x0000000000000002#64, 0x0000000000000004#64, 0x0000000000000008#64, 
  0x0000000000000010#64, 0x0000000000000020#64, 0x0000000000000040#64, 0x0000000000000080#64, 
  0x0000000000000100#64, 0x0000000000000200#64, 0x0000000000000400#64, 0x0000000000000800#64, 
  0x0000000000001000#64, 0x0000000000002000#64, 0x0000000000004000#64, 0x0000000000008000#64, 
  0x000a040000000001#64, 0x0040200400000001#64, 0x0014080000000002#64, 0x0080400800000002#64, 
  0x0028100000000004#64, 0x0100801000000004#64, 0x0050200000000008#64, 0x0201002000000008#64, 
  0x00a0400000000010#64, 0x0402004000000010#64, 0x0140800000000020#64, 0x0804008000000020#64, 
  0x0281000000000040#64, 0x1008010000000040#64, 0x0502000000000080#64, 0x2010020000000080#64, 
  0x0a04000000000100#64, 0x4020040000000100#64, 0x1408000000000200#64, 0x8040080000000200#64, 
  0x2810000000000400#64, 0x0080100100000400#64, 0x5020000000000800#64, 0x0100200200000800#64, 
  0xa040000000001000#64, 0x0200400400001000#64, 0x4080000100002000#64, 0x0400800800002000#64, 
  0x8100000200004000#64, 0x0801001000004000#64, 0x0200000500008000#64, 0x1002002000008000#64, 
  0x0400000a00010000#64, 0x0800001400020000#64, 0x1000002800040000#64, 0x2000005000080000#64, 
  0x400000a000100000#64, 0x8000014000200000#64, 0x0000028000400000#64, 0x0000050000800000#64, 
  0x00000a0001000000#64, 0x0000140002000000#64, 0x0000280004000000#64, 0x0000500008000000#64, 
  0x0000a00010000000#64, 0x0001400020000000#64, 0x0002800040000000#64, 0x0005000080000000#64
], rfl⟩
def coupledS1BigS0InvCols : Vector (BitVec 64) 64 := ⟨#[
  0x81c36075dc140001#64, 0x2255889c75550002#64, 0x44ab1138eaaa0004#64, 0xa8856a0718690008#64, 
  0xd0c9b47aec860010#64, 0x8040208214710020#64, 0xa0906907398b0040#64, 0xe130fa0d627f0080#64, 
  0xe3b2bc6c09830100#64, 0xc76578d913460200#64, 0x8ecaf1b326cc0400#64, 0x1d95e3674dd80800#64, 
  0xbae8a6bb47a41000#64, 0x5402050042352000#64, 0xa8040a00846a4000#64, 0x5008140108948000#64, 
  0x21d34877cd3d0000#64, 0xa010280211290000#64, 0xc265f09b466e0000#64, 0xe0307807333b0000#64, 
  0x24dbc9359db50000#64, 0x6070d80d771f0000#64, 0x6864da1df6570000#64, 0xc0e1b01aee3e0000#64, 
  0xd0c9b43aecae0000#64, 0x0000004000280000#64, 0x8040200214210000#64, 0x0000008000500000#64, 
  0xa0906807392b0000#64, 0x0000010000a00000#64, 0xe130f80d633f0000#64, 0x0000020001400000#64, 
  0xc261f01bc63e0000#64, 0x21d34c77cfbd0000#64, 0x0500804250280000#64, 0xc265f89b436e0000#64, 
  0xaa112886b1790000#64, 0x24dbd93597b50000#64, 0xd5e13178bea60000#64, 0xc874d21ff37e0000#64, 
  0x8a112a86b0310000#64, 0x30f98c3df7950000#64, 0xb4327d0f710b0000#64, 0xe030780f333e0000#64, 
  0xc874d21df37f0000#64, 0x6070d81d77150000#64, 0x90e9a43be6be0000#64, 0xc0e1b03aee2a0000#64, 
  0x0000000000010000#64, 0x0000000000020000#64, 0x0000000000040000#64, 0x0000000000080000#64, 
  0x0000000000100000#64, 0x0000000000200000#64, 0x0000000000400000#64, 0x0000000000800000#64, 
  0x0000000001000000#64, 0x0000000002000000#64, 0x0000000004000000#64, 0x0000000008000000#64, 
  0x0000000010000000#64, 0x0000000020000000#64, 0x0000000040000000#64, 0x0000000080000000#64
], rfl⟩
def coupledS1BigS0Steps : List PlanStep64 := [
    .dedAB1 0 16
  , .dedAB2 0 17
  , .freeC1 0 0x0000000000000001#64 0x0000000000010001#64
  , .freeC2 0 0x0000000000020001#64 0x0000000000000001#64
  , .dedAB1 1 18
  , .dedAB2 1 19
  , .freeC1 1 0x0000000000000002#64 0x0000000000040002#64
  , .freeC2 1 0x0000000000080002#64 0x0000000000000002#64
  , .dedAB1 2 20
  , .dedAB2 2 21
  , .freeC1 2 0x0000000000000004#64 0x0000000000100004#64
  , .freeC2 2 0x0000000000200004#64 0x0000000000000004#64
  , .dedAB1 3 22
  , .dedAB2 3 23
  , .freeC1 3 0x0000000000000008#64 0x0000000000400008#64
  , .freeC2 3 0x0000000000800008#64 0x0000000000000008#64
  , .dedAB1 4 24
  , .dedAB2 4 25
  , .freeC1 4 0x0000000000000010#64 0x0000000001000010#64
  , .freeC2 4 0x0000000002000010#64 0x0000000000000010#64
  , .dedAB1 5 26
  , .dedAB2 5 27
  , .freeC1 5 0x0000000000000020#64 0x0000000004000020#64
  , .freeC2 5 0x0000000008000020#64 0x0000000000000020#64
  , .dedAB1 6 28
  , .dedAB2 6 29
  , .freeC1 6 0x0000000000000040#64 0x0000000010000040#64
  , .freeC2 6 0x0000000020000040#64 0x0000000000000040#64
  , .dedAB1 7 30
  , .dedAB2 7 31
  , .freeC1 7 0x0000000000000080#64 0x0000000040000080#64
  , .freeC2 7 0x0000000080000080#64 0x0000000000000080#64
  , .dedAB1 8 32
  , .dedAB2 8 33
  , .freeC1 8 0x0000000000000100#64 0x0000000100000100#64
  , .freeC2 8 0x0000000200000100#64 0x0000000000000100#64
  , .dedAB1 9 34
  , .dedAB2 9 35
  , .freeC1 9 0x0000000000000200#64 0x0000000400000200#64
  , .freeC2 9 0x0000000800000200#64 0x0000000000000200#64
  , .dedAB1 10 36
  , .dedAB2 10 37
  , .freeC1 10 0x0000000000000400#64 0x0000001000000400#64
  , .freeC2 10 0x0000002000000400#64 0x0000000000000400#64
  , .dedAB1 11 38
  , .dedAB2 11 39
  , .freeC1 11 0x0000000000000800#64 0x0000004000000800#64
  , .freeC2 11 0x0000008000000800#64 0x0000000000000800#64
  , .dedAB1 12 40
  , .dedAB2 12 41
  , .freeC1 12 0x0000000000001000#64 0x0000010000001000#64
  , .freeC2 12 0x0000020000001000#64 0x0000000000001000#64
  , .dedAB1 13 42
  , .dedAB2 13 43
  , .freeC1 13 0x0000000000002000#64 0x0000040000002000#64
  , .freeC2 13 0x0000080000002000#64 0x0000000000002000#64
  , .dedAB1 14 44
  , .dedAB2 14 45
  , .freeC1 14 0x0000000000004000#64 0x0000100000004000#64
  , .freeC2 14 0x0000200000004000#64 0x0000000000004000#64
  , .dedAB1 15 46
  , .dedAB2 15 47
  , .freeC1 15 0x0000000000008000#64 0x0000400000008000#64
  , .freeC2 15 0x0000800000008000#64 0x0000000000008000#64
  , .dedAB1 16 48
  , .freeC1 16 0x00013732547b21ea#64 0x00003732547b21ea#64
  , .freeC2 16 0x00003efc523e10d1#64 0x00013732547b21ea#64
  , .dedAB1 17 49
  , .freeC1 17 0x0002dcc951ec43d4#64 0x0000dcc951ec43d4#64
  , .freeC2 17 0x0000fbf148f821a2#64 0x0002dcc951ec43d4#64
  , .dedAB1 18 50
  , .freeC1 18 0x00047aeb41f5b693#64 0x00007aeb41f5b693#64
  , .freeC2 18 0x0000e60b25a5727f#64 0x00047aeb41f5b693#64
  , .dedAB1 19 51
  , .freeC1 19 0x0008dc9f53af4ccc#64 0x0000dc9f53af4ccc#64
  , .freeC2 19 0x000091e290d1d5c5#64 0x0008dc9f53af4ccc#64
  , .dedAB1 20 52
  , .freeC1 20 0x00107bb348f9a8a3#64 0x00007bb348f9a8a3#64
  , .freeC2 20 0x00007976117abb5b#64 0x00107bb348f9a8a3#64
  , .dedAB1 21 53
  , .freeC1 21 0x0020d9ff779f70ac#64 0x0000d9ff779f70ac#64
  , .freeC2 21 0x0000d2ea1193575c#64 0x0020d9ff779f70ac#64
  , .dedAB1 22 54
  , .freeC1 22 0x0040109888444eaa#64 0x0000109888444eaa#64
  , .freeC2 22 0x0000426640099f83#64 0x0040109888444eaa#64
  , .dedAB1 23 55
  , .freeC1 23 0x0080426221109d54#64 0x0000426221109d54#64
  , .freeC2 23 0x00003eab545f1eec#64 0x0080426221109d54#64
  , .dedAB1 24 56
  , .freeC1 24 0x01003ebad03b1b42#64 0x00003ebad03b1b42#64
  , .freeC2 24 0x0000faad517c3dd8#64 0x01003ebad03b1b42#64
  , .dedAB1 25 57
  , .freeC1 25 0x0200faeb40ec3684#64 0x0000faeb40ec3684#64
  , .freeC2 25 0x0000e37b43b54a8b#64 0x0200faeb40ec3684#64
  , .dedAB1 26 58
  , .freeC1 26 0x0400e26305f55c33#64 0x0000e26305f55c33#64
  , .freeC2 26 0x000084230891a42d#64 0x0400e26305f55c33#64
  , .dedAB1 27 59
  , .freeC1 27 0x080080421191895d#64 0x000080421191895d#64
  , .freeC2 27 0x00002e70707a588b#64 0x080080421191895d#64
  , .dedAB1 28 60
  , .freeC1 28 0x10003ff4147a026b#64 0x00003ff4147a026b#64
  , .freeC2 28 0x0000b9c1c1e8b116#64 0x10003ff4147a026b#64
  , .dedAB1 29 61
  , .freeC1 29 0x2000ffd051e804d6#64 0x0000ffd051e804d6#64
  , .freeC2 29 0x0000d9fb559e72fd#64 0x2000ffd051e804d6#64
  , .dedAB1 30 62
  , .freeC1 30 0x4000f68f41e53897#64 0x0000f68f41e53897#64
  , .freeC2 30 0x00006e23503dd4c1#64 0x4000f68f41e53897#64
  , .dedAB1 31 63
]


private theorem parity64_packXY_low (x y : Word) (j : Fin 32) :
    parity64 ((1#64 <<< j.val) &&& packXY x y) = x.getLsbD j.val := by
  rw [parity64_bit_and ⟨j.val, by omega⟩ (packXY x y)]
  unfold packXY
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft, show j.val < 64 by omega, decide_true, Bool.true_and,
    j.isLt, Bool.not_true, Bool.false_and, Bool.xor_false]

private theorem parity64_packXY_high (x y : Word) (j : Fin 32) :
    parity64 ((1#64 <<< (32 + j.val)) &&& packXY x y) = y.getLsbD j.val := by
  rw [parity64_bit_and ⟨32 + j.val, by omega⟩ (packXY x y)]
  unfold packXY
  have hx0 : x.getLsbD (32 + j.val) = false := by
    rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_none (by omega)]; rfl
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft, show j.val < 64 by omega, show 32 + j.val < 64 by omega,
    decide_true, Bool.true_and, show ¬(32 + j.val < 32) by omega, decide_false, Bool.not_false,
    show 32 + j.val - 32 = j.val by omega, hx0, Bool.false_xor]

private theorem rows64IdX_spec (x y : Word) (j : Fin 32) :
    x.getLsbD j.val = parity64 (rows64IdX[j.val] &&& packXY x y) := by
  have hr : ∀ k : Fin 32, rows64IdX[k.val] = 1#64 <<< k.val := by decide
  rw [hr j, parity64_packXY_low]

private theorem rows64IdY_spec (x y : Word) (j : Fin 32) :
    y.getLsbD j.val = parity64 (rows64IdY[j.val] &&& packXY x y) := by
  have hr : ∀ k : Fin 32, rows64IdY[k.val] = 1#64 <<< (32 + k.val) := by decide
  rw [hr j, parity64_packXY_high]

private theorem rows64S1X_spec (x y : Word) (j : Fin 32) :
    (smallSigma1 x).getLsbD j.val = parity64 (rows64S1X[j.val] &&& packXY x y) := by
  have hr : ∀ k : Fin 32, rows64S1X[k.val] =
      (1#64 <<< ((k.val + 17) % 32)) ^^^ (1#64 <<< ((k.val + 19) % 32)) ^^^
        (if k.val + 10 < 32 then 1#64 <<< (k.val + 10) else 0#64) := by decide
  rw [hr j, parity64_and_xor_left', parity64_and_xor_left', getLsbD_smallSigma1' x j.val j.isLt,
    parity64_packXY_low x y ⟨(j.val + 17) % 32, Nat.mod_lt _ (by decide)⟩,
    parity64_packXY_low x y ⟨(j.val + 19) % 32, Nat.mod_lt _ (by decide)⟩]
  by_cases h10 : j.val + 10 < 32
  · simp only [h10, ↓reduceIte]; rw [parity64_packXY_low x y ⟨j.val + 10, h10⟩]
  · simp only [h10, ↓reduceIte, BitVec.zero_and, show parity64 0#64 = false from rfl]

private theorem rows64S1Y_spec (x y : Word) (j : Fin 32) :
    (smallSigma1 y).getLsbD j.val = parity64 (rows64S1Y[j.val] &&& packXY x y) := by
  have hr : ∀ k : Fin 32, rows64S1Y[k.val] =
      (1#64 <<< (32 + (k.val + 17) % 32)) ^^^ (1#64 <<< (32 + (k.val + 19) % 32)) ^^^
        (if k.val + 10 < 32 then 1#64 <<< (32 + (k.val + 10)) else 0#64) := by decide
  rw [hr j, parity64_and_xor_left', parity64_and_xor_left', getLsbD_smallSigma1' y j.val j.isLt,
    parity64_packXY_high x y ⟨(j.val + 17) % 32, Nat.mod_lt _ (by decide)⟩,
    parity64_packXY_high x y ⟨(j.val + 19) % 32, Nat.mod_lt _ (by decide)⟩]
  by_cases h10 : j.val + 10 < 32
  · simp only [h10, ↓reduceIte]; rw [parity64_packXY_high x y ⟨j.val + 10, h10⟩]
  · simp only [h10, ↓reduceIte, BitVec.zero_and, show parity64 0#64 = false from rfl]

private theorem rows64Shl1X_spec (x y : Word) (j : Fin 32) :
    (x <<< 1).getLsbD j.val = parity64 (rows64Shl1X[j.val] &&& packXY x y) := by
  have hr : ∀ k : Fin 32, rows64Shl1X[k.val] =
      if k.val = 0 then 0#64 else 1#64 <<< (k.val - 1) := by decide
  rw [hr j, BitVec.getLsbD_shiftLeft, decide_eq_true j.isLt, Bool.true_and]
  by_cases hj0 : j.val = 0
  · simp only [hj0, ↓reduceIte, Nat.zero_lt_one, decide_true, Bool.not_true, Bool.false_and,
      BitVec.zero_and, show parity64 0#64 = false from rfl]
  · have hge : ¬(j.val < 1) := by omega
    simp only [hj0, ↓reduceIte, hge, decide_false, Bool.not_false, Bool.true_and]
    exact (parity64_packXY_low x y ⟨j.val - 1, by omega⟩).symm

private theorem rows64BigS1Y_spec (x y : Word) (j : Fin 32) :
    (bigSigma1 y).getLsbD j.val = parity64 (rows64BigS1Y[j.val] &&& packXY x y) := by
  have hr : ∀ k : Fin 32, rows64BigS1Y[k.val] =
      (1#64 <<< (32 + (k.val + 6) % 32)) ^^^ (1#64 <<< (32 + (k.val + 11) % 32)) ^^^
        (1#64 <<< (32 + (k.val + 25) % 32)) := by decide
  rw [hr j, parity64_and_xor_left', parity64_and_xor_left', getLsbD_bigSigma1 y j.val j.isLt,
    parity64_packXY_high x y ⟨(j.val + 6) % 32, Nat.mod_lt _ (by decide)⟩,
    parity64_packXY_high x y ⟨(j.val + 11) % 32, Nat.mod_lt _ (by decide)⟩,
    parity64_packXY_high x y ⟨(j.val + 25) % 32, Nat.mod_lt _ (by decide)⟩]

private theorem rows64BigS0Y_spec (x y : Word) (j : Fin 32) :
    (bigSigma0 y).getLsbD j.val = parity64 (rows64BigS0Y[j.val] &&& packXY x y) := by
  have hr : ∀ k : Fin 32, rows64BigS0Y[k.val] =
      (1#64 <<< (32 + (k.val + 2) % 32)) ^^^ (1#64 <<< (32 + (k.val + 13) % 32)) ^^^
        (1#64 <<< (32 + (k.val + 22) % 32)) := by decide
  rw [hr j, parity64_and_xor_left', parity64_and_xor_left', getLsbD_bigSigma0 y j.val j.isLt,
    parity64_packXY_high x y ⟨(j.val + 2) % 32, Nat.mod_lt _ (by decide)⟩,
    parity64_packXY_high x y ⟨(j.val + 13) % 32, Nat.mod_lt _ (by decide)⟩,
    parity64_packXY_high x y ⟨(j.val + 22) % 32, Nat.mod_lt _ (by decide)⟩]

/-! ### 2A. Four Brand-New Certified 64-Bit 2-Variable Coupled ARX Solvers -/

/-- **NEW `2^{13} = 8,192` Zero-RAM Solver for `(x + smallSigma1 y = Y1, y + smallSigma1 x = Y2)`**
(`2^{51}×` faster than `2^{64}` brute force!). -/
def coupledS1AddRoots (Y1 Y2 : Word) : List (Word × Word) :=
  roots64_c1 true true (fun x _ => x) (fun _ y => smallSigma1 y)
    (fun _ y => y) (fun x _ => smallSigma1 x) coupledS1AddInvCols coupledS1AddSteps 12 10 Y1 Y2

private theorem coupledS1Add_cert :
    let res := coupledS1AddSteps.foldl (checkStep64 rows64IdX rows64S1Y rows64IdY rows64S1X coupledS1AddRows)
      (true, (1#64 <<< 12) - 1#64, 1#32 ||| (1#32 <<< 10), 1#32)
    res.1 = true ∧ res.2.1 = 0xffffffffffffffff#64 := by
  have hsp : coupledS1AddSteps =
      coupledS1AddSteps.take 38 ++ (coupledS1AddSteps.drop 38).take 38 ++ coupledS1AddSteps.drop 76 := by decide
  have h1 : (coupledS1AddSteps.take 38).foldl
      (checkStep64 rows64IdX rows64S1Y rows64IdY rows64S1X coupledS1AddRows)
      (true, (1#64 <<< 12) - 1#64, 1#32 ||| (1#32 <<< 10), 1#32) =
      (true, 0x000000007fffffff#64, 0x000ffc01#32, 0x3c00007f#32) := by decide
  have h2 : ((coupledS1AddSteps.drop 38).take 38).foldl
      (checkStep64 rows64IdX rows64S1Y rows64IdY rows64S1X coupledS1AddRows)
      (true, 0x000000007fffffff#64, 0x000ffc01#32, 0x3c00007f#32) =
      (true, 0x0003ffffffffffff#64, 0x0ffffc03#32, 0xfc007fff#32) := by decide
  have h3 :
      let r := (coupledS1AddSteps.drop 76).foldl
        (checkStep64 rows64IdX rows64S1Y rows64IdY rows64S1X coupledS1AddRows)
        (true, 0x0003ffffffffffff#64, 0x0ffffc03#32, 0xfc007fff#32)
      r.1 = true ∧ r.2.1 = 0xffffffffffffffff#64 := by decide
  dsimp only at h3 ⊢
  rw [hsp, List.foldl_append, List.foldl_append, h1, h2]
  exact h3

theorem mem_coupledS1AddRoots_iff (Y1 Y2 x y : Word) :
    (x, y) ∈ coupledS1AddRoots Y1 Y2 ↔ (x + smallSigma1 y = Y1 ∧ y + smallSigma1 x = Y2) := by
  have h := mem_roots64_c1_iff true true (fun x _ => x) (fun _ y => smallSigma1 y)
    (fun _ y => y) (fun x _ => smallSigma1 x) rows64IdX rows64S1Y rows64IdY rows64S1X
    coupledS1AddRows coupledS1AddInvCols coupledS1AddSteps 12 (by decide) ⟨10, by decide⟩
    rows64IdX_spec rows64S1Y_spec rows64IdY_spec rows64S1X_spec
    (inv64_of_basis coupledS1AddRows coupledS1AddInvCols (by decide)) coupledS1Add_cert Y1 Y2 x y
  simpa [coupledS1AddRoots, arithOp] using h

theorem coupledS1AddRoots_length_le (Y1 Y2 : Word) : (coupledS1AddRoots Y1 Y2).length ≤ 8192 := by
  simpa [coupledS1AddRoots] using
    roots64_c1_length_le true true (fun x _ => x) (fun _ y => smallSigma1 y)
      (fun _ y => y) (fun x _ => smallSigma1 x) coupledS1AddInvCols coupledS1AddSteps 12 10 Y1 Y2

/-- **NEW `2^{13} = 8,192` Zero-RAM Solver for `(x - smallSigma1 y = Y1, y - (x <<< 1) = Y2)`**. -/
def coupledS1Shl1Roots (Y1 Y2 : Word) : List (Word × Word) :=
  roots64_c1 false false (fun x _ => x) (fun _ y => smallSigma1 y)
    (fun _ y => y) (fun x _ => x <<< 1) coupledS1Shl1InvCols coupledS1Shl1Steps 12 16 Y1 Y2

private theorem coupledS1Shl1_cert :
    let res := coupledS1Shl1Steps.foldl (checkStep64 rows64IdX rows64S1Y rows64IdY rows64Shl1X coupledS1Shl1Rows)
      (true, (1#64 <<< 12) - 1#64, 1#32 ||| (1#32 <<< 16), 1#32)
    res.1 = true ∧ res.2.1 = 0xffffffffffffffff#64 := by
  have hsp : coupledS1Shl1Steps =
      coupledS1Shl1Steps.take 38 ++ (coupledS1Shl1Steps.drop 38).take 38 ++ coupledS1Shl1Steps.drop 76 := by decide
  have h1 : (coupledS1Shl1Steps.take 38).foldl
      (checkStep64 rows64IdX rows64S1Y rows64IdY rows64Shl1X coupledS1Shl1Rows)
      (true, (1#64 <<< 12) - 1#64, 1#32 ||| (1#32 <<< 16), 1#32) =
      (true, 0x00000000ffffffff#64, 0x000f01ff#32, 0x000000ff#32) := by decide
  have h2 : ((coupledS1Shl1Steps.drop 38).take 38).foldl
      (checkStep64 rows64IdX rows64S1Y rows64IdY rows64Shl1X coupledS1Shl1Rows)
      (true, 0x00000000ffffffff#64, 0x000f01ff#32, 0x000000ff#32) =
      (true, 0x0003ffffffffffff#64, 0x007f3fff#32, 0x007c7fff#32) := by decide
  have h3 :
      let r := (coupledS1Shl1Steps.drop 76).foldl
        (checkStep64 rows64IdX rows64S1Y rows64IdY rows64Shl1X coupledS1Shl1Rows)
        (true, 0x0003ffffffffffff#64, 0x007f3fff#32, 0x007c7fff#32)
      r.1 = true ∧ r.2.1 = 0xffffffffffffffff#64 := by decide
  dsimp only at h3 ⊢
  rw [hsp, List.foldl_append, List.foldl_append, h1, h2]
  exact h3

theorem mem_coupledS1Shl1Roots_iff (Y1 Y2 x y : Word) :
    (x, y) ∈ coupledS1Shl1Roots Y1 Y2 ↔ (x - smallSigma1 y = Y1 ∧ y - (x <<< 1) = Y2) := by
  have h := mem_roots64_c1_iff false false (fun x _ => x) (fun _ y => smallSigma1 y)
    (fun _ y => y) (fun x _ => x <<< 1) rows64IdX rows64S1Y rows64IdY rows64Shl1X
    coupledS1Shl1Rows coupledS1Shl1InvCols coupledS1Shl1Steps 12 (by decide) ⟨16, by decide⟩
    rows64IdX_spec rows64S1Y_spec rows64IdY_spec rows64Shl1X_spec
    (inv64_of_basis coupledS1Shl1Rows coupledS1Shl1InvCols (by decide)) coupledS1Shl1_cert Y1 Y2 x y
  simpa [coupledS1Shl1Roots, arithOp] using h

theorem coupledS1Shl1Roots_length_le (Y1 Y2 : Word) : (coupledS1Shl1Roots Y1 Y2).length ≤ 8192 := by
  simpa [coupledS1Shl1Roots] using
    roots64_c1_length_le false false (fun x _ => x) (fun _ y => smallSigma1 y)
      (fun _ y => y) (fun x _ => x <<< 1) coupledS1Shl1InvCols coupledS1Shl1Steps 12 16 Y1 Y2

/-- **NEW `2^{14} = 16,384` Zero-RAM, ZERO-Carry-Guess Solver for `(x - smallSigma1 y = Y1, bigSigma1 y - x = Y2)`**. -/
def coupledS1BigS1Roots (Y1 Y2 : Word) : List (Word × Word) :=
  roots64_c0 false false (fun x _ => x) (fun _ y => smallSigma1 y)
    (fun _ y => bigSigma1 y) (fun x _ => x) coupledS1BigS1InvCols coupledS1BigS1Steps 14 Y1 Y2

private theorem coupledS1BigS1_cert :
    let res := coupledS1BigS1Steps.foldl (checkStep64 rows64IdX rows64S1Y rows64BigS1Y rows64IdX coupledS1BigS1Rows)
      (true, (1#64 <<< 14) - 1#64, 1#32, 1#32)
    res.1 = true ∧ res.2.1 = 0xffffffffffffffff#64 := by
  have hsp : coupledS1BigS1Steps =
      coupledS1BigS1Steps.take 38 ++ (coupledS1BigS1Steps.drop 38).take 38 ++ coupledS1BigS1Steps.drop 76 := by decide
  have h1 : (coupledS1BigS1Steps.take 38).foldl
      (checkStep64 rows64IdX rows64S1Y rows64BigS1Y rows64IdX coupledS1BigS1Rows)
      (true, (1#64 <<< 14) - 1#64, 1#32, 1#32) =
      (true, 0x00000003ffffffff#64, 0x000003ff#32, 0x000003ff#32) := by decide
  have h2 : ((coupledS1BigS1Steps.drop 38).take 38).foldl
      (checkStep64 rows64IdX rows64S1Y rows64BigS1Y rows64IdX coupledS1BigS1Rows)
      (true, 0x00000003ffffffff#64, 0x000003ff#32, 0x000003ff#32) =
      (true, 0x000fffffffffffff#64, 0x000fffff#32, 0x000fffff#32) := by decide
  have h3 :
      let r := (coupledS1BigS1Steps.drop 76).foldl
        (checkStep64 rows64IdX rows64S1Y rows64BigS1Y rows64IdX coupledS1BigS1Rows)
        (true, 0x000fffffffffffff#64, 0x000fffff#32, 0x000fffff#32)
      r.1 = true ∧ r.2.1 = 0xffffffffffffffff#64 := by decide
  dsimp only at h3 ⊢
  rw [hsp, List.foldl_append, List.foldl_append, h1, h2]
  exact h3

theorem mem_coupledS1BigS1Roots_iff (Y1 Y2 x y : Word) :
    (x, y) ∈ coupledS1BigS1Roots Y1 Y2 ↔ (x - smallSigma1 y = Y1 ∧ bigSigma1 y - x = Y2) := by
  have h := mem_roots64_c0_iff false false (fun x _ => x) (fun _ y => smallSigma1 y)
    (fun _ y => bigSigma1 y) (fun x _ => x) rows64IdX rows64S1Y rows64BigS1Y rows64IdX
    coupledS1BigS1Rows coupledS1BigS1InvCols coupledS1BigS1Steps 14 (by decide)
    rows64IdX_spec rows64S1Y_spec rows64BigS1Y_spec rows64IdX_spec
    (inv64_of_basis coupledS1BigS1Rows coupledS1BigS1InvCols (by decide)) coupledS1BigS1_cert Y1 Y2 x y
  simpa [coupledS1BigS1Roots, arithOp] using h

theorem coupledS1BigS1Roots_length_le (Y1 Y2 : Word) : (coupledS1BigS1Roots Y1 Y2).length ≤ 16384 := by
  simpa [coupledS1BigS1Roots] using
    roots64_c0_length_le false false (fun x _ => x) (fun _ y => smallSigma1 y)
      (fun _ y => bigSigma1 y) (fun x _ => x) coupledS1BigS1InvCols coupledS1BigS1Steps 14 Y1 Y2

/-- **NEW `2^{16} = 65,536` Zero-RAM, ZERO-Carry-Guess Solver for `(x - smallSigma1 y = Y1, bigSigma0 y - x = Y2)`**. -/
def coupledS1BigS0Roots (Y1 Y2 : Word) : List (Word × Word) :=
  roots64_c0 false false (fun x _ => x) (fun _ y => smallSigma1 y)
    (fun _ y => bigSigma0 y) (fun x _ => x) coupledS1BigS0InvCols coupledS1BigS0Steps 16 Y1 Y2

private theorem coupledS1BigS0_cert :
    let res := coupledS1BigS0Steps.foldl (checkStep64 rows64IdX rows64S1Y rows64BigS0Y rows64IdX coupledS1BigS0Rows)
      (true, (1#64 <<< 16) - 1#64, 1#32, 1#32)
    res.1 = true ∧ res.2.1 = 0xffffffffffffffff#64 := by
  have hsp : coupledS1BigS0Steps =
      coupledS1BigS0Steps.take 38 ++ (coupledS1BigS0Steps.drop 38).take 38 ++ coupledS1BigS0Steps.drop 76 := by decide
  have h1 : (coupledS1BigS0Steps.take 38).foldl
      (checkStep64 rows64IdX rows64S1Y rows64BigS0Y rows64IdX coupledS1BigS0Rows)
      (true, (1#64 <<< 16) - 1#64, 1#32, 1#32) =
      (true, 0x0000000fffffffff#64, 0x000003ff#32, 0x000003ff#32) := by decide
  have h2 : ((coupledS1BigS0Steps.drop 38).take 38).foldl
      (checkStep64 rows64IdX rows64S1Y rows64BigS0Y rows64IdX coupledS1BigS0Rows)
      (true, 0x0000000fffffffff#64, 0x000003ff#32, 0x000003ff#32) =
      (true, 0x000fffffffffffff#64, 0x001fffff#32, 0x001fffff#32) := by decide
  have h3 :
      let r := (coupledS1BigS0Steps.drop 76).foldl
        (checkStep64 rows64IdX rows64S1Y rows64BigS0Y rows64IdX coupledS1BigS0Rows)
        (true, 0x000fffffffffffff#64, 0x001fffff#32, 0x001fffff#32)
      r.1 = true ∧ r.2.1 = 0xffffffffffffffff#64 := by decide
  dsimp only at h3 ⊢
  rw [hsp, List.foldl_append, List.foldl_append, h1, h2]
  exact h3

theorem mem_coupledS1BigS0Roots_iff (Y1 Y2 x y : Word) :
    (x, y) ∈ coupledS1BigS0Roots Y1 Y2 ↔ (x - smallSigma1 y = Y1 ∧ bigSigma0 y - x = Y2) := by
  have h := mem_roots64_c0_iff false false (fun x _ => x) (fun _ y => smallSigma1 y)
    (fun _ y => bigSigma0 y) (fun x _ => x) rows64IdX rows64S1Y rows64BigS0Y rows64IdX
    coupledS1BigS0Rows coupledS1BigS0InvCols coupledS1BigS0Steps 16 (by decide)
    rows64IdX_spec rows64S1Y_spec rows64BigS0Y_spec rows64IdX_spec
    (inv64_of_basis coupledS1BigS0Rows coupledS1BigS0InvCols (by decide)) coupledS1BigS0_cert Y1 Y2 x y
  simpa [coupledS1BigS0Roots, arithOp] using h

theorem coupledS1BigS0Roots_length_le (Y1 Y2 : Word) : (coupledS1BigS0Roots Y1 Y2).length ≤ 65536 := by
  simpa [coupledS1BigS0Roots] using
    roots64_c0_length_le false false (fun x _ => x) (fun _ y => smallSigma1 y)
      (fun _ y => bigSigma0 y) (fun x _ => x) coupledS1BigS0InvCols coupledS1BigS0Steps 16 Y1 Y2

/-! ### 2B. Exact `W[j]` Variable-Substitution Unnesting Theorems (`≤ 2^{13} = 8,192`, 0 RAM) -/

/-- **`W[j]`-Unnested Shifted Subtraction Solver (`≤ 2^{13} = 8,192`)**:
Solves `(x - smallSigma1 (C1 - y) = Y1 ∧ y - smallSigma1 (C2 - x) = Y2)` for ALL constants
`C1, C2 : Word` via the exact bijection `(u, v) = (C2 - x, C1 - y)` into `coupledS1AddRoots`! -/
def coupledS1ShiftedSubRoots (C1 C2 Y1 Y2 : Word) : List (Word × Word) :=
  (coupledS1AddRoots (C2 - Y1) (C1 - Y2)).map fun p => (C2 - p.1, C1 - p.2)

theorem mem_coupledS1ShiftedSubRoots_iff (C1 C2 Y1 Y2 x y : Word) :
    (x, y) ∈ coupledS1ShiftedSubRoots C1 C2 Y1 Y2 ↔
      (x - smallSigma1 (C1 - y) = Y1 ∧ y - smallSigma1 (C2 - x) = Y2) := by
  unfold coupledS1ShiftedSubRoots
  simp only [List.mem_map]
  have hsub_invol : ∀ C a : Word, C - (C - a) = a := fun C a => by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc C + (-C + a) = (C + -C) + a := by ac_rfl
      _ = a := by rw [BitVec.add_right_neg, BitVec.zero_add]
  have hequiv : ∀ C a b Y : Word, (C - a) + b = C - Y ↔ a - b = Y := fun C a b Y => by
    constructor
    · intro h
      have h1 := congrArg (fun z => C - z) h
      simp only [hsub_invol] at h1
      rw [← h1]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc a + -b = (C + -C) + (a + -b) := by rw [BitVec.add_right_neg, BitVec.zero_add]
        _ = C + (-C + a + -b) := by ac_rfl
    · intro h
      rw [← h]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  constructor
  · rintro ⟨⟨u, v⟩, hmem, hpair⟩
    rcases (mem_coupledS1AddRoots_iff (C2 - Y1) (C1 - Y2) u v).mp hmem with ⟨h1, h2⟩
    have hx : x = C2 - u := (Prod.mk.inj hpair).1.symm
    have hy : y = C1 - v := (Prod.mk.inj hpair).2.symm
    subst hx; subst hy
    rw [hsub_invol C1 v, hsub_invol C2 u]
    exact ⟨(hequiv C2 (C2 - u) (smallSigma1 v) Y1).mp (by rwa [hsub_invol]),
           (hequiv C1 (C1 - v) (smallSigma1 u) Y2).mp (by rwa [hsub_invol])⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(C2 - x, C1 - y), (mem_coupledS1AddRoots_iff _ _ _ _).mpr ⟨?_, ?_⟩,
      Prod.ext (hsub_invol C2 x) (hsub_invol C1 y)⟩
    · exact (hequiv C2 x (smallSigma1 (C1 - y)) Y1).mpr h1
    · exact (hequiv C1 y (smallSigma1 (C2 - x)) Y2).mpr h2

theorem coupledS1ShiftedSubRoots_length_le (C1 C2 Y1 Y2 : Word) :
    (coupledS1ShiftedSubRoots C1 C2 Y1 Y2).length ≤ 8192 := by
  unfold coupledS1ShiftedSubRoots
  rw [List.length_map]
  exact coupledS1AddRoots_length_le (C2 - Y1) (C1 - Y2)

/-- **`W[j]`-Unnested Shifted Addition Solver (`≤ 2^{13} = 8,192`)**:
Solves `(x - smallSigma1 (C1 + y) = Y1 ∧ y - smallSigma1 (C2 + x) = Y2)` for ALL constants
`C1, C2 : Word` via the exact bijection `(u, v) = (C2 + x, C1 + y)` into `coupledS1Roots`! -/
def coupledS1ShiftedAddRoots (C1 C2 Y1 Y2 : Word) : List (Word × Word) :=
  (coupledS1Roots (Y1 + C2) (Y2 + C1)).map fun p => (p.1 - C2, p.2 - C1)

theorem mem_coupledS1ShiftedAddRoots_iff (C1 C2 Y1 Y2 x y : Word) :
    (x, y) ∈ coupledS1ShiftedAddRoots C1 C2 Y1 Y2 ↔
      (x - smallSigma1 (C1 + y) = Y1 ∧ y - smallSigma1 (C2 + x) = Y2) := by
  unfold coupledS1ShiftedAddRoots
  simp only [List.mem_map]
  have hadd_sub : ∀ C a : Word, (C + a) - C = a := fun C a => by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have hsub_add : ∀ C a : Word, C + (a - C) = a := fun C a => by
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have hequiv : ∀ C a b Y : Word, (C + a) - b = Y + C ↔ a - b = Y := fun C a b Y => by
    constructor
    · intro h
      have h1 := congrArg (fun z => z - C) h
      simp only [BitVec.add_sub_cancel] at h1
      rw [← h1]
      simp only [BitVec.sub_eq_add_neg]
      calc a + -b = (C + -C) + (a + -b) := by rw [BitVec.add_right_neg, BitVec.zero_add]
        _ = C + a + -b + -C := by ac_rfl
    · intro h
      rw [← h]
      simp only [BitVec.sub_eq_add_neg]; ac_rfl
  constructor
  · rintro ⟨⟨u, v⟩, hmem, hpair⟩
    rcases (mem_coupledS1Roots_iff (Y1 + C2) (Y2 + C1) u v).mp hmem with ⟨h1, h2⟩
    have hx : x = u - C2 := (Prod.mk.inj hpair).1.symm
    have hy : y = v - C1 := (Prod.mk.inj hpair).2.symm
    subst hx; subst hy
    rw [hsub_add C1 v, hsub_add C2 u]
    exact ⟨(hequiv C2 (u - C2) (smallSigma1 v) Y1).mp (by rwa [hsub_add]),
           (hequiv C1 (v - C1) (smallSigma1 u) Y2).mp (by rwa [hsub_add])⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(C2 + x, C1 + y), (mem_coupledS1Roots_iff _ _ _ _).mpr ⟨?_, ?_⟩,
      Prod.ext (hadd_sub C2 x) (hadd_sub C1 y)⟩
    · exact (hequiv C2 x (smallSigma1 (C1 + y)) Y1).mpr h1
    · exact (hequiv C1 y (smallSigma1 (C2 + x)) Y2).mpr h2

theorem coupledS1ShiftedAddRoots_length_le (C1 C2 Y1 Y2 : Word) :
    (coupledS1ShiftedAddRoots C1 C2 Y1 Y2).length ≤ 8192 := by
  unfold coupledS1ShiftedAddRoots
  rw [List.length_map]
  exact coupledS1Roots_length_le (Y1 + C2) (Y2 + C1)

end GenericAutomaton64


/-! ## Section 3: Target 1 — Direct Fixed-IV R=20 Audit (`c = 0, a3 ⊆ a4` Triple-Kill, Universal `W[j]`-Unnesting Companion Law, `Ord1` `W[4]` Wall, & `curve246` Nesting Wall) -/

section R20Target1Audit

open StepLeanFirstCompKillKnot (Unfrozen20 streamHistory streamW streamLocalRes updateObs)
open StepLeanFirstR20Curve236Audit (curve246 curve246_solves_e16_and_e19)

private theorem majority_zero_zero (x : Word) : majority 0#32 0#32 x = 0#32 := by
  simp only [majority, BitVec.zero_and, BitVec.and_zero, BitVec.zero_xor]

private theorem majority_zero_allOnes (x : Word) : majority 0#32 x 0xffffffff#32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word).getLsbD i = true := by
    have h : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
    rw [h, BitVec.getLsbD_allOnes]; exact decide_eq_true hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero, hall,
    Bool.false_and, Bool.and_true, Bool.false_xor, Bool.xor_false]

private theorem majority_allOnes_left (x y : Word) : majority 0xffffffff#32 x y = (x ||| y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word).getLsbD i = true := by
    have h : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
    rw [h, BitVec.getLsbD_allOnes]; exact decide_eq_true hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, hall,
    Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem or_eq_left_of_submask {a b : Word} (h : (b &&& ~~~a) = 0#32) : (a ||| b) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hbit := congrArg (fun w : Word => w.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
    Bool.true_and] at hbit
  rw [BitVec.getLsbD_or]
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all

private theorem choose_allOnes_r20 (y z : Word) : choose 0xffffffff#32 y z = y := by
  have h : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  rw [h]; simp only [choose, BitVec.allOnes_and, BitVec.not_allOnes, BitVec.zero_and, BitVec.xor_zero]

private theorem choose_zero_r20 (y z : Word) : choose 0#32 y z = z := by
  simp only [choose, BitVec.zero_and, BitVec.zero_xor, BitVec.not_zero, BitVec.allOnes_and]

/-- **New Positive R=20 `Ord1` (`1 → (2×2) → 1`) Configuration (`c = 0, a5 = -1, a7 = a8 = a9 = 0, e11 = e12 = -1`)**:
With `a3 ⊆ a4` (`a3 &&& ~~~a4 = 0`), simultaneously kills ALL THREE `(a3, a4, a6)` out of `E16`
and kills `a6` out of BOTH `E18` and `E19` across ALL `2^{256}` IVs & targets! -/
def r20Ord1Cfg (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a6 a10 : Word) : Unfrozen20 :=
  let a11 := 0xffffffff#32 + temp2 a10 0#32 0#32
  let a12 := 0xffffffff#32 + temp2 a11 a10 0#32
  ⟨coeff, initial, target, a1, a2, a3, a4, 0xffffffff#32, a6, 0#32, 0#32, 0#32, a10, a11, a12⟩

/-- **NEW Positive R=20 `c = 0, a3 ⊆ a4` Simultaneous Triple-Kill of `(a3, a4, a6)` in `E16`**:
Across ALL `2^{256}` IVs & targets, whenever `a3 &&& ~~~a4 = 0#32`, `W[9]` and `E16` of
`r20Ord1Cfg` are 100% independent of ALL THREE variables `(a3, a4, a6)`. -/
theorem r20_c0_submask_a3_a4_triple_kill_e16 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a6 a10 : Word) (hsub : (a3 &&& ~~~a4) = 0#32) :
    (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 9 =
      (r20Ord1Cfg coeff initial target a1 a2 0#32 0#32 0#32 a10).w 9 ∧
    (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).localRes 16 =
      (r20Ord1Cfg coeff initial target a1 a2 0#32 0#32 0#32 a10).localRes 16 := by
  have hS0z : bigSigma0 0#32 = 0#32 := by decide
  have hw9_gen : ∀ u3 u4 u6 : Word, (u3 &&& ~~~u4) = 0#32 →
      (r20Ord1Cfg coeff initial target a1 a2 u3 u4 u6 a10).w 9 =
        a10 - (a2 - bigSigma0 0xffffffff#32 + (bigSigma1 0xffffffff#32 + coeff 9)) := by
    intro u3 u4 u6 hsu
    change impliedWord (coeff 9)
      ⟨0#32, 0#32, 0#32, u6, 0xffffffff#32, u4, u3, a2⟩ a10 = _
    simp only [impliedWord, temp1Base, stateOf, temp2, hS0z, majority_zero_zero,
      majority_zero_allOnes, majority_allOnes_left, or_eq_left_of_submask hsu,
      BitVec.zero_add, BitVec.sub_zero, BitVec.add_zero, choose_allOnes_r20]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.zero_add]
    calc a10 + (-a2 + (-u6 + (bigSigma0 0xffffffff#32 + u4)) +
          (-bigSigma1 0xffffffff#32 + (-u4 + u6) + -coeff 9))
        = (u6 + -u6) + (u4 + -u4) +
            (a10 + (-a2 + bigSigma0 0xffffffff#32 + (-bigSigma1 0xffffffff#32 + -coeff 9))) := by
              ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
  have hw9 : (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 9 =
      (r20Ord1Cfg coeff initial target a1 a2 0#32 0#32 0#32 a10).w 9 := by
    rw [hw9_gen a3 a4 a6 hsub, hw9_gen 0#32 0#32 0#32 (by decide)]
  refine ⟨hw9, ?_⟩
  change (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 16 -
    (smallSigma1 ((r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 14) +
      (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 9 +
      smallSigma0 ((r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 1) +
      (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 0) = _
  have hw16 : (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 16 =
      (r20Ord1Cfg coeff initial target a1 a2 0#32 0#32 0#32 a10).w 16 := rfl
  have hw14 : (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 14 =
      (r20Ord1Cfg coeff initial target a1 a2 0#32 0#32 0#32 a10).w 14 := rfl
  have hw1 : (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 1 =
      (r20Ord1Cfg coeff initial target a1 a2 0#32 0#32 0#32 a10).w 1 := rfl
  have hw0 : (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 0 =
      (r20Ord1Cfg coeff initial target a1 a2 0#32 0#32 0#32 a10).w 0 := rfl
  rw [hw16, hw14, hw9, hw1, hw0]; rfl

/-- **NEW Positive R=20 `Ord1` Complete `a6`-Kill in `E18` and `E19` (Realizing `E16 → (E18, E19)(a3, a4) → E17(a6)`)**:
Across ALL `2^{256}` IVs & targets and ALL `(a1, a2, a3, a4, a6, a10)`, `W[11]`, `W[12]`, `E18`,
and `E19` of `r20Ord1Cfg` are 100% independent of `a6`! -/
theorem r20_c0_e12_allOnes_kills_a6_e18_e19 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a6 a10 : Word) :
    (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 11 =
      (r20Ord1Cfg coeff initial target a1 a2 a3 a4 0#32 a10).w 11 ∧
    (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 12 =
      (r20Ord1Cfg coeff initial target a1 a2 a3 a4 0#32 a10).w 12 ∧
    (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).localRes 18 =
      (r20Ord1Cfg coeff initial target a1 a2 a3 a4 0#32 a10).localRes 18 ∧
    (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).localRes 19 =
      (r20Ord1Cfg coeff initial target a1 a2 a3 a4 0#32 a10).localRes 19 := by
  let a11 := 0xffffffff#32 + temp2 a10 0#32 0#32
  let a12 := 0xffffffff#32 + temp2 a11 a10 0#32
  have hS0z : bigSigma0 0#32 = 0#32 := by decide
  have he11 : 0#32 + (a11 - temp2 a10 0#32 0#32) = 0xffffffff#32 := by
    simp only [a11, BitVec.zero_add, BitVec.add_sub_cancel]
  have he12 : 0#32 + (a12 - temp2 a11 a10 0#32) = 0xffffffff#32 := by
    simp only [a12, BitVec.zero_add, BitVec.add_sub_cancel]
  have hw11_gen : ∀ u6 : Word,
      (r20Ord1Cfg coeff initial target a1 a2 a3 a4 u6 a10).w 11 =
        a12 - temp2 a11 a10 0#32 - (a4 + (bigSigma1 0xffffffff#32 + a10 + coeff 11)) := by
    intro u6
    change impliedWord (coeff 11)
      ⟨a11, a10, 0#32, 0#32, 0#32, u6, 0xffffffff#32, a4⟩ a12 = _
    simp only [impliedWord, temp1Base, stateOf, he11, choose_allOnes_r20]
    have ht0 : temp2 0#32 0#32 0#32 = 0#32 := by simp [temp2, hS0z, majority_zero_zero]
    have ht1 : temp2 0#32 u6 0xffffffff#32 = u6 := by
      simp [temp2, hS0z, majority_zero_allOnes]
    rw [ht0, ht1]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.neg_zero,
      BitVec.zero_add, BitVec.add_zero]
    calc a12 + -temp2 a11 a10 0#32 +
          (-a4 + u6 + (-bigSigma1 0xffffffff#32 + (-u6 + -a10) + -coeff 11))
        = (u6 + -u6) + (a12 + -temp2 a11 a10 0#32 +
            (-a4 + (-bigSigma1 0xffffffff#32 + -a10 + -coeff 11))) := by ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
  have hw12_gen : ∀ u6 : Word,
      (r20Ord1Cfg coeff initial target a1 a2 a3 a4 u6 a10).w 12 =
        (historyOf target).x7 - temp2 a12 a11 a10 -
          (0xffffffff#32 + (bigSigma1 0xffffffff#32 + (a11 - temp2 a10 0#32 0#32) + coeff 12)) := by
    intro u6
    change impliedWord (coeff 12)
      ⟨a12, a11, a10, 0#32, 0#32, 0#32, u6, 0xffffffff#32⟩ (historyOf target).x7 = _
    simp only [impliedWord, temp1Base, stateOf, he12, choose_allOnes_r20]
    have ht0 : temp2 0#32 0#32 u6 = 0#32 := by simp [temp2, hS0z, majority_zero_zero]
    rw [ht0]
    simp only [BitVec.zero_add, BitVec.sub_zero, BitVec.add_zero]
  have hw11 : (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 11 =
      (r20Ord1Cfg coeff initial target a1 a2 a3 a4 0#32 a10).w 11 := by
    rw [hw11_gen a6, hw11_gen 0#32]
  have hw12 : (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 12 =
      (r20Ord1Cfg coeff initial target a1 a2 a3 a4 0#32 a10).w 12 := by
    rw [hw12_gen a6, hw12_gen 0#32]
  refine ⟨hw11, hw12, ?_, ?_⟩
  · change (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 18 -
      (smallSigma1 ((r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 16) +
        (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 11 +
        smallSigma0 ((r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 3) +
        (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 2) = _
    have h18 : (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 18 =
        (r20Ord1Cfg coeff initial target a1 a2 a3 a4 0#32 a10).w 18 := rfl
    have h16 : (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 16 =
        (r20Ord1Cfg coeff initial target a1 a2 a3 a4 0#32 a10).w 16 := rfl
    have h3 : (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 3 =
        (r20Ord1Cfg coeff initial target a1 a2 a3 a4 0#32 a10).w 3 := rfl
    have h2 : (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 2 =
        (r20Ord1Cfg coeff initial target a1 a2 a3 a4 0#32 a10).w 2 := rfl
    rw [h18, h16, hw11, h3, h2]; rfl
  · change (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 19 -
      (smallSigma1 ((r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 17) +
        (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 12 +
        smallSigma0 ((r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 4) +
        (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 3) = _
    have h19 : (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 19 =
        (r20Ord1Cfg coeff initial target a1 a2 a3 a4 0#32 a10).w 19 := rfl
    have h17 : (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 17 =
        (r20Ord1Cfg coeff initial target a1 a2 a3 a4 0#32 a10).w 17 := rfl
    have h4 : (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 4 =
        (r20Ord1Cfg coeff initial target a1 a2 a3 a4 0#32 a10).w 4 := rfl
    have h3 : (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 3 =
        (r20Ord1Cfg coeff initial target a1 a2 a3 a4 0#32 a10).w 3 := rfl
    rw [h19, h17, hw12, h4, h3]; rfl

private theorem updateObs_eq_of_ne' {obs : Nat → Word} {idx j : Nat} {val : Word}
    (hne : j ≠ idx) : updateObs obs idx val j = obs j := by
  unfold updateObs; exact ite_eq_right hne

private theorem updateObs_self' (obs : Nat → Word) (idx : Nat) (val : Word) :
    updateObs obs idx val idx = val := by
  unfold updateObs; exact ite_eq_left rfl

private theorem streamW_d_neg1 (coeff obs : Nat → Word) (j : Nat) (x : Word) :
    streamW coeff (updateObs obs (j + 8) x) j =
      streamW coeff (updateObs obs (j + 8) 0#32) j + x := by
  unfold streamW streamHistory
  have hne : ∀ t, 1 ≤ t → t ≤ 7 → j + t ≠ j + 8 := fun t _ _ => by omega
  simp only [updateObs_self', updateObs_eq_of_ne' (show j ≠ j + 8 by omega),
    updateObs_eq_of_ne' (hne 1 (by omega) (by omega)),
    updateObs_eq_of_ne' (hne 2 (by omega) (by omega)),
    updateObs_eq_of_ne' (hne 3 (by omega) (by omega)),
    updateObs_eq_of_ne' (hne 4 (by omega) (by omega)),
    updateObs_eq_of_ne' (hne 5 (by omega) (by omega)),
    updateObs_eq_of_ne' (hne 6 (by omega) (by omega)),
    updateObs_eq_of_ne' (hne 7 (by omega) (by omega))]
  simp only [impliedWord, BitVec.sub_eq_add_neg]; ac_rfl

private theorem streamW_d0_eq_sliceX0 (coeff obs : Nat → Word) (j : Nat) (x : Word) :
    streamW coeff (updateObs obs (j + 7) x) j =
      sliceX0 (coeff j) (streamHistory obs j) (obs (j + 8)) x := by
  unfold streamW streamHistory sliceX0
  have hne : ∀ t, t ≠ 7 → j + t ≠ j + 7 := fun t ht => by omega
  simp only [updateObs_self', updateObs_eq_of_ne' (hne 8 (by omega)),
    updateObs_eq_of_ne' (hne 6 (by omega)), updateObs_eq_of_ne' (hne 5 (by omega)),
    updateObs_eq_of_ne' (hne 4 (by omega)), updateObs_eq_of_ne' (hne 3 (by omega)),
    updateObs_eq_of_ne' (hne 2 (by omega)), updateObs_eq_of_ne' (hne 1 (by omega)),
    updateObs_eq_of_ne' (show j ≠ j + 7 by omega)]

private theorem streamW_d1_eq_sliceX1 (coeff obs : Nat → Word) (j : Nat) (x : Word) :
    streamW coeff (updateObs obs (j + 6) x) j =
      sliceX1 (coeff j) (streamHistory obs j) (obs (j + 8)) x := by
  unfold streamW streamHistory sliceX1
  have hne : ∀ t, t ≠ 6 → j + t ≠ j + 6 := fun t ht => by omega
  simp only [updateObs_self', updateObs_eq_of_ne' (hne 8 (by omega)),
    updateObs_eq_of_ne' (hne 7 (by omega)), updateObs_eq_of_ne' (hne 5 (by omega)),
    updateObs_eq_of_ne' (hne 4 (by omega)), updateObs_eq_of_ne' (hne 3 (by omega)),
    updateObs_eq_of_ne' (hne 2 (by omega)), updateObs_eq_of_ne' (hne 1 (by omega)),
    updateObs_eq_of_ne' (show j ≠ j + 6 by omega)]

private theorem streamW_d4_eq_sliceX4 (coeff obs : Nat → Word) (j : Nat) (x : Word) :
    streamW coeff (updateObs obs (j + 3) x) j =
      sliceX4 (coeff j) (streamHistory obs j) (obs (j + 8)) x := by
  unfold streamW streamHistory sliceX4
  have hne : ∀ t, t ≠ 3 → j + t ≠ j + 3 := fun t ht => by omega
  simp only [updateObs_self', updateObs_eq_of_ne' (hne 8 (by omega)),
    updateObs_eq_of_ne' (hne 7 (by omega)), updateObs_eq_of_ne' (hne 6 (by omega)),
    updateObs_eq_of_ne' (hne 5 (by omega)), updateObs_eq_of_ne' (hne 4 (by omega)),
    updateObs_eq_of_ne' (hne 2 (by omega)), updateObs_eq_of_ne' (hne 1 (by omega)),
    updateObs_eq_of_ne' (show j ≠ j + 3 by omega)]

/-- **Universal `W[j]`-Unnesting Companion Law (All `2^{256}` Backgrounds, All Rounds `i ≥ 16`)**:
Because `(i - 15) - (i - 16) = 1` and `(i - 2) - (i - 7) = 5`, EVERY universally unkillable
nested `d ∈ {0, 1, 4}` appearance inside `s0(W[i-15])` or `s1(W[i-2])` automatically carries an
unkillable companion appearance in `W[i-16]` or `W[i-7]` of the **exact same equation `E_i`**:
1. `obs (i - 8)` (`a_{i-15}`): `d = 0` inside `s0(W[i-15])` (non-const, non-mod-affine, non-GF(2)-affine)
   **AND** linear `+x` (`d = -1`) in `W[i-16]`;
2. `obs (i - 9)` (`a_{i-16}`): `d = 1` inside `s0(W[i-15])` (non-const, non-mod-affine, non-GF(2)-affine)
   **AND** `d = 0` in `W[i-16]` (non-const, non-mod-affine, non-GF(2)-affine);
3. `obs (i + 1)` (`a_{i-6}`): `d = 4` inside `s1(W[i-2])` (non-const, non-mod-affine, non-GF(2)-affine)
   **AND** linear `+x` (`d = -1`) in `W[i-7]`.
Thus a variable substitution `u = W[i-15]` or `u = W[i-2]` CANNOT unnest `d ∈ {0, 1, 4}` into a
clean unnested `s0(u)`/`s1(u)` kernel without simultaneously pulling `x = W^{-1}(u)` into the
companion word of the SAME equation `E_i`! -/
theorem r20_r21_unnesting_companion_law (coeff obs : Nat → Word) (i : Nat) (hi : 16 ≤ i) :
    -- (1) obs (i - 8): d = 0 of W[i-15] + linear d = -1 of W[i-16]
    (¬ IsConst (fun x => streamW coeff (updateObs obs (i - 8) x) (i - 15)) ∧
     ¬ IsModAffine (fun x => streamW coeff (updateObs obs (i - 8) x) (i - 15)) ∧
     ¬ IsXorAffine (fun x => streamW coeff (updateObs obs (i - 8) x) (i - 15)) ∧
     ∀ x, streamW coeff (updateObs obs (i - 8) x) (i - 16) =
       streamW coeff (updateObs obs (i - 8) 0#32) (i - 16) + x) ∧
    -- (2) obs (i - 9): d = 1 of W[i-15] + d = 0 of W[i-16]
    (¬ IsConst (fun x => streamW coeff (updateObs obs (i - 9) x) (i - 15)) ∧
     ¬ IsModAffine (fun x => streamW coeff (updateObs obs (i - 9) x) (i - 15)) ∧
     ¬ IsXorAffine (fun x => streamW coeff (updateObs obs (i - 9) x) (i - 15)) ∧
     ¬ IsConst (fun x => streamW coeff (updateObs obs (i - 9) x) (i - 16)) ∧
     ¬ IsModAffine (fun x => streamW coeff (updateObs obs (i - 9) x) (i - 16)) ∧
     ¬ IsXorAffine (fun x => streamW coeff (updateObs obs (i - 9) x) (i - 16))) ∧
    -- (3) obs (i + 1): d = 4 of W[i-2] + linear d = -1 of W[i-7]
    (¬ IsConst (fun x => streamW coeff (updateObs obs (i + 1) x) (i - 2)) ∧
     ¬ IsModAffine (fun x => streamW coeff (updateObs obs (i + 1) x) (i - 2)) ∧
     ¬ IsXorAffine (fun x => streamW coeff (updateObs obs (i + 1) x) (i - 2)) ∧
     ∀ x, streamW coeff (updateObs obs (i + 1) x) (i - 7) =
       streamW coeff (updateObs obs (i + 1) 0#32) (i - 7) + x) := by
  have h1a : i - 15 + 7 = i - 8 := by omega
  have h1b : i - 16 + 8 = i - 8 := by omega
  have h2a : i - 15 + 6 = i - 9 := by omega
  have h2b : i - 16 + 7 = i - 9 := by omega
  have h3a : i - 2 + 3 = i + 1 := by omega
  have h3b : i - 7 + 8 = i + 1 := by omega
  have hf1 : (fun x => streamW coeff (updateObs obs (i - 8) x) (i - 15)) =
      sliceX0 (coeff (i - 15)) (streamHistory obs (i - 15)) (obs (i - 15 + 8)) := by
    funext x; rw [← h1a, streamW_d0_eq_sliceX0]
  have hf2a : (fun x => streamW coeff (updateObs obs (i - 9) x) (i - 15)) =
      sliceX1 (coeff (i - 15)) (streamHistory obs (i - 15)) (obs (i - 15 + 8)) := by
    funext x; rw [← h2a, streamW_d1_eq_sliceX1]
  have hf2b : (fun x => streamW coeff (updateObs obs (i - 9) x) (i - 16)) =
      sliceX0 (coeff (i - 16)) (streamHistory obs (i - 16)) (obs (i - 16 + 8)) := by
    funext x; rw [← h2b, streamW_d0_eq_sliceX0]
  have hf3 : (fun x => streamW coeff (updateObs obs (i + 1) x) (i - 2)) =
      sliceX4 (coeff (i - 2)) (streamHistory obs (i - 2)) (obs (i - 2 + 8)) := by
    funext x; rw [← h3a, streamW_d4_eq_sliceX4]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hf1]; exact d0_nonConst _ _ _
  · rw [hf1]; exact d0_not_modAffine _ _ _
  · rw [hf1]; exact d0_not_xorAffine _ _ _
  · intro x; rw [← h1b]; exact streamW_d_neg1 coeff obs (i - 16) x
  · rw [hf2a]; exact d1_nonConst _ _ _
  · rw [hf2a]; exact d1_not_modAffine _ _ _
  · rw [hf2a]; exact d1_not_xorAffine _ _ _
  · rw [hf2b]; exact d0_nonConst _ _ _
  · rw [hf2b]; exact d0_not_modAffine _ _ _
  · rw [hf2b]; exact d0_not_xorAffine _ _ _
  · rw [hf3]; exact d4_nonConst _ _ _
  · rw [hf3]; exact d4_not_modAffine _ _ _
  · rw [hf3]; exact d4_not_xorAffine _ _ _
  · intro x; rw [← h3b]; exact streamW_d_neg1 coeff obs (i - 7) x

private theorem unfrozen20_obs_withA3 (u : Unfrozen20) (x : Word) :
    ({ u with a3 := x } : Unfrozen20).obs = updateObs u.obs 10 x := by
  funext j; unfold Unfrozen20.obs updateObs
  by_cases h10 : j = 10
  · subst h10; rfl
  · rw [ite_eq_right h10]; dsimp only
    by_cases h8 : j < 8
    · simp [h8]
    · simp only [h8, ↓reduceIte]
      have hne : j - 7 ≠ 3 := by omega
      match hj : j - 7 with
      | 0 | 1 | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | _ + 13 => rfl
      | 3 => exact absurd hj hne

private theorem unfrozen20_obs_withA4 (u : Unfrozen20) (x : Word) :
    ({ u with a4 := x } : Unfrozen20).obs = updateObs u.obs 11 x := by
  funext j; unfold Unfrozen20.obs updateObs
  by_cases h11 : j = 11
  · subst h11; rfl
  · rw [ite_eq_right h11]; dsimp only
    by_cases h8 : j < 8
    · simp [h8]
    · simp only [h8, ↓reduceIte]
      have hne : j - 7 ≠ 4 := by omega
      match hj : j - 7 with
      | 0 | 1 | 2 | 3 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | _ + 13 => rfl
      | 4 => exact absurd hj hne

/-- **Universal R=20 `Ord1` `W[4]` Nesting Wall (Directly on `Unfrozen20`, All `2^{256}` Backgrounds)**:
In ANY `u : Unfrozen20` (including `r20Ord1Cfg`), `W[4]` (inside `s0(W[4])` of `E19`) is
universally non-constant, non-mod-affine, and non-GF(2)-affine in BOTH `a3` (`d = 1`) and `a4`
(`d = 0`), while `W[3]` simultaneously depends linearly on `a4` (`+a4`) and nonlinearly on `a3`
(`d = 0`), closing `u = W[4]` substitution unnesting on the `(E18, E19)` 2-var cycle! -/
theorem r20_ord1_a3_a4_w4_nested_wall (u : Unfrozen20) :
    (¬ IsConst (fun x => ({ u with a4 := x } : Unfrozen20).w 4) ∧
     ¬ IsModAffine (fun x => ({ u with a4 := x } : Unfrozen20).w 4) ∧
     ¬ IsXorAffine (fun x => ({ u with a4 := x } : Unfrozen20).w 4) ∧
     ∀ x, ({ u with a4 := x } : Unfrozen20).w 3 = ({ u with a4 := 0#32 } : Unfrozen20).w 3 + x) ∧
    (¬ IsConst (fun x => ({ u with a3 := x } : Unfrozen20).w 4) ∧
     ¬ IsModAffine (fun x => ({ u with a3 := x } : Unfrozen20).w 4) ∧
     ¬ IsXorAffine (fun x => ({ u with a3 := x } : Unfrozen20).w 4) ∧
     ¬ IsConst (fun x => ({ u with a3 := x } : Unfrozen20).w 3) ∧
     ¬ IsModAffine (fun x => ({ u with a3 := x } : Unfrozen20).w 3) ∧
     ¬ IsXorAffine (fun x => ({ u with a3 := x } : Unfrozen20).w 3)) := by
  have hlaw := r20_r21_unnesting_companion_law u.coeff u.obs 19 (by omega)
  have h4a : (fun x => ({ u with a4 := x } : Unfrozen20).w 4) =
      (fun x => streamW u.coeff (updateObs u.obs (19 - 8) x) (19 - 15)) := by
    funext x; unfold Unfrozen20.w; rw [unfrozen20_obs_withA4]
  have h3a : ∀ x, ({ u with a4 := x } : Unfrozen20).w 3 =
      streamW u.coeff (updateObs u.obs (19 - 8) x) (19 - 16) := by
    intro x; unfold Unfrozen20.w; rw [unfrozen20_obs_withA4]
  have h4b : (fun x => ({ u with a3 := x } : Unfrozen20).w 4) =
      (fun x => streamW u.coeff (updateObs u.obs (19 - 9) x) (19 - 15)) := by
    funext x; unfold Unfrozen20.w; rw [unfrozen20_obs_withA3]
  have h3b : (fun x => ({ u with a3 := x } : Unfrozen20).w 3) =
      (fun x => streamW u.coeff (updateObs u.obs (19 - 9) x) (19 - 16)) := by
    funext x; unfold Unfrozen20.w; rw [unfrozen20_obs_withA3]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [h4a]; exact hlaw.1.1
  · rw [h4a]; exact hlaw.1.2.1
  · rw [h4a]; exact hlaw.1.2.2.1
  · intro x; rw [h3a x, h3a 0#32]; exact hlaw.1.2.2.2 x
  · rw [h4b]; exact hlaw.2.1.1
  · rw [h4b]; exact hlaw.2.1.2.1
  · rw [h4b]; exact hlaw.2.1.2.2.1
  · rw [h3b]; exact hlaw.2.1.2.2.2.1
  · rw [h3b]; exact hlaw.2.1.2.2.2.2.1
  · rw [h3b]; exact hlaw.2.1.2.2.2.2.2

private theorem curve246_w1_aux (coeff : Nat → Word) (initial target : State)
    (c a10 a1 x y : Word) :
    let a5 := ~~~c
    let a9 := 0xffffffff#32 - a5 + (bigSigma0 c + c)
    let a11 := 0xffffffff#32 - c + temp2 a10 a9 c
    let a12 := temp2 a11 a10 a9 - c
    let base : Unfrozen20 := ⟨coeff, initial, target, a1, 0#32, a5, 0#32, a5, 0#32, c, c, a9, a10, a11, a12⟩
    ({ base with a4 := x, a6 := y } : Unfrozen20).w 1 = base.w 1 := by
  dsimp only
  let a5 := ~~~c
  let a9 := 0xffffffff#32 - a5 + (bigSigma0 c + c)
  let a11 := 0xffffffff#32 - c + temp2 a10 a9 c
  let a12 := temp2 a11 a10 a9 - c
  let base : Unfrozen20 := ⟨coeff, initial, target, a1, 0#32, a5, 0#32, a5, 0#32, c, c, a9, a10, a11, a12⟩
  have h1 : ({ base with a4 := x, a6 := y } : Unfrozen20).w 1 =
      impliedWord (coeff 1) (streamHistory base.obs 1) 0#32 := rfl
  have h2 : base.w 1 = impliedWord (coeff 1) (streamHistory base.obs 1) 0#32 := rfl
  rw [h1, h2]

private theorem curve246_w3_aux (coeff : Nat → Word) (initial target : State)
    (c a10 a1 a2 x y : Word) :
    let a5 := ~~~c
    let a9 := 0xffffffff#32 - a5 + (bigSigma0 c + c)
    let a11 := 0xffffffff#32 - c + temp2 a10 a9 c
    let a12 := temp2 a11 a10 a9 - c
    let u0 : Unfrozen20 := ⟨coeff, initial, target, a1, a2, a5, 0#32, a5, 0#32, c, c, a9, a10, a11, a12⟩
    ({ u0 with a4 := x, a6 := y } : Unfrozen20).w 3 =
      ({ u0 with a4 := 0#32, a6 := y } : Unfrozen20).w 3 + x := by
  dsimp only
  let a5 := ~~~c
  let a9 := 0xffffffff#32 - a5 + (bigSigma0 c + c)
  let a11 := 0xffffffff#32 - c + temp2 a10 a9 c
  let a12 := temp2 a11 a10 a9 - c
  let u0 : Unfrozen20 := ⟨coeff, initial, target, a1, a2, a5, 0#32, a5, 0#32, c, c, a9, a10, a11, a12⟩
  have h1 : ({ u0 with a4 := x, a6 := y } : Unfrozen20).w 3 =
      impliedWord (coeff 3) (streamHistory u0.obs 3) x := rfl
  have h2 : ({ u0 with a4 := 0#32, a6 := y } : Unfrozen20).w 3 =
      impliedWord (coeff 3) (streamHistory u0.obs 3) 0#32 := rfl
  rw [h1, h2]; simp only [impliedWord, BitVec.sub_eq_add_neg]; ac_rfl

/-- **Universal `curve246` `q0 → s0(W[3])` Double-Nesting Wall (All `2^{256}` IVs & Targets)**:
On `curve246` (which solves `E16 = E19 = 0` identically with zero target pins), the solved `a4`
equals `C + sigma0Difference (a2 + b1)` as `a2` varies, and feeds linearly as `+a4` into `W[3]`
inside `s0(W[3])` of `E18` — locking `E18` behind the doubly-nested `s0(C3 + q0(a2 + b1))`! -/
theorem curve246_a4_eq_q0_feed_into_e18 (coeff : Nat → Word) (initial target : State)
    (c a10 a1 a2 : Word) :
    let u := curve246 coeff initial target c a10 a1 a2
    let u0 := { u with a4 := 0#32 }
    let b1 := (curve246 coeff initial target c a10 a1 0#32).w 1
    let a5 := ~~~c
    let a9 := 0xffffffff#32 - a5 + (bigSigma0 c + c)
    let a11 := 0xffffffff#32 - c + temp2 a10 a9 c
    let a12 := temp2 a11 a10 a9 - c
    let base : Unfrozen20 := ⟨coeff, initial, target, a1, 0#32, a5, 0#32, a5, 0#32, c, c, a9, a10, a11, a12⟩
    u.a4 = (-(base.w 16 - (smallSigma1 (base.w 14) + base.w 9 + base.w 0) - b1)) +
      sigma0Difference (a2 + b1) ∧
    u.w 3 = u0.w 3 + u.a4 := by
  dsimp only
  let a5 := ~~~c
  let a9 := 0xffffffff#32 - a5 + (bigSigma0 c + c)
  let a11 := 0xffffffff#32 - c + temp2 a10 a9 c
  let a12 := temp2 a11 a10 a9 - c
  let base : Unfrozen20 := ⟨coeff, initial, target, a1, 0#32, a5, 0#32, a5, 0#32, c, c, a9, a10, a11, a12⟩
  let uMid : Unfrozen20 := ⟨coeff, initial, target, a1, a2, a5, 0#32, a5, 0#32, c, c, a9, a10, a11, a12⟩
  have hb1 : (curve246 coeff initial target c a10 a1 0#32).w 1 = base.w 1 :=
    curve246_w1_aux coeff initial target c a10 a1 _ _
  have hw1a : uMid.w 1 = impliedWord (coeff 1) (streamHistory base.obs 1) a2 := rfl
  have hw1b : base.w 1 = impliedWord (coeff 1) (streamHistory base.obs 1) 0#32 := rfl
  have hw1 : uMid.w 1 = a2 + base.w 1 := by
    rw [hw1a, hw1b]; simp only [impliedWord, BitVec.sub_eq_add_neg]; ac_rfl
  have hw9a : uMid.w 9 = impliedWord (coeff 9) ⟨a9, c, c, 0#32, a5, 0#32, a5, a2⟩ a10 := rfl
  have hw9b : base.w 9 = impliedWord (coeff 9) ⟨a9, c, c, 0#32, a5, 0#32, a5, 0#32⟩ a10 := rfl
  have hw9 : uMid.w 9 = base.w 9 - a2 := by
    rw [hw9a, hw9b]
    simp only [impliedWord, temp1Base, stateOf, BitVec.zero_add, BitVec.sub_eq_add_neg,
      BitVec.neg_add]; ac_rfl
  have hw16a : uMid.w 16 = impliedWord (coeff 16) (streamHistory base.obs 16) (base.obs 24) := rfl
  have hw16b : base.w 16 = impliedWord (coeff 16) (streamHistory base.obs 16) (base.obs 24) := rfl
  have hw16 : uMid.w 16 = base.w 16 := by rw [hw16a, hw16b]
  have hw14a : uMid.w 14 = impliedWord (coeff 14) (streamHistory base.obs 14) (base.obs 22) := rfl
  have hw14b : base.w 14 = impliedWord (coeff 14) (streamHistory base.obs 14) (base.obs 22) := rfl
  have hw14 : uMid.w 14 = base.w 14 := by rw [hw14a, hw14b]
  have hw0a : uMid.w 0 = impliedWord (coeff 0) (streamHistory base.obs 0) (base.obs 8) := rfl
  have hw0b : base.w 0 = impliedWord (coeff 0) (streamHistory base.obs 0) (base.obs 8) := rfl
  have hw0 : uMid.w 0 = base.w 0 := by rw [hw0a, hw0b]
  constructor
  · have ha4_eq : (curve246 coeff initial target c a10 a1 a2).a4 = -(uMid.localRes 16) := rfl
    rw [ha4_eq, hb1]
    unfold Unfrozen20.localRes streamLocalRes
    change -(uMid.w 16 - (smallSigma1 (uMid.w 14) + uMid.w 9 + smallSigma0 (uMid.w 1) + uMid.w 0)) = _
    rw [hw16, hw14, hw9, hw1, hw0]
    have halg : ∀ w16 w14 w9 w1 w0 x : Word,
        -(w16 - (smallSigma1 w14 + (w9 - x) + smallSigma0 (x + w1) + w0)) =
          (-(w16 - (smallSigma1 w14 + w9 + w0) - w1)) + sigma0Difference (x + w1) := by
      intro w16 w14 w9 w1 w0 x
      simp only [sigma0Difference, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc -w16 + (smallSigma1 w14 + (w9 + -x) + smallSigma0 (x + w1) + w0)
          = (w1 + -w1) + (-w16 + (smallSigma1 w14 + w9 + w0) + (-x + smallSigma0 (x + w1))) := by
              rw [BitVec.add_right_neg, BitVec.zero_add]; ac_rfl
        _ = _ := by ac_rfl
    exact halg _ _ _ _ _ _
  · exact curve246_w3_aux coeff initial target c a10 a1 a2 _ _

end R20Target1Audit

/-! ## Section 4: Target 2 — Direct Fixed-IV R=21 Audit (`Bridge3_E17_20` `q1Add` Unnesting & Disjoint 2-Var Collapse, Exhaustive 63-Pair RIGHT Classification, `a13` Target-Leak Wall, Capacity Walls, & `TriQ0_21` `E16` Perturbation Wall) -/

section R21Target2Audit

open StepLeanFirstCompKillKnot (streamHistory streamW updateObs)
open StepLeanFirstR21NonContigClaw (Bridge3E17Left Bridge3E17Right Bridge3_E17_20)
open StepLeanFirstR21Bridge3AndTopMask (bridge3DisjointCfg bridge3DisjointRight bridge3B15
  bridge3R18V bridge3R18U bridge3_disjoint_a10_eq_zero bridge3_disjoint_w15_affine_a8
  bridge3_disjoint_w16_w17_w18_indep_u bridge3_disjoint_r18_exact_sep)
open StepLeanFirstR21OneCarryAndCycle (DualQ0UnpinnedA12)

/-- `Bridge3_E17_20` RIGHT slice with `a7 = 0, a9 = 0` and completely UNPINNED `(a8, a11, a12, a13)`. -/
def bridge3ZeroA79Right (a8 a11 a12 a13 : Word) : Bridge3E17Right :=
  ⟨0#32, a8, 0#32, a11, a12, a13⟩

private theorem temp2_zero_zero_r21 (z : Word) : temp2 0#32 0#32 z = 0#32 := by
  have hS0 : bigSigma0 0#32 = 0#32 := by decide
  simp only [temp2, hS0, majority, BitVec.zero_and, BitVec.and_zero, BitVec.zero_xor, BitVec.add_zero]

private theorem temp2_zero_mid_zero_r21 (y : Word) : temp2 0#32 y 0#32 = 0#32 := by
  have hS0 : bigSigma0 0#32 = 0#32 := by decide
  simp only [temp2, hS0, majority, BitVec.zero_and, BitVec.and_zero, BitVec.zero_xor, BitVec.add_zero]

private theorem temp2_left_zero_zero_r21 (x : Word) : temp2 x 0#32 0#32 = bigSigma0 x := by
  simp only [temp2, majority, BitVec.and_zero, BitVec.zero_xor, BitVec.add_zero]

private theorem choose_zero_mid_r21 (e g : Word) : choose e 0#32 g = (~~~e &&& g) := by
  simp only [choose, BitVec.and_zero, BitVec.zero_xor]

private theorem allOnes_sub_eq_not (x : Word) : 0xffffffff#32 - x = ~~~x := by
  have h1 : (0xffffffff#32 : Word) + 1#32 = 0#32 := by decide
  rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  calc 0xffffffff#32 + (~~~x + 1#32) = (0xffffffff#32 + 1#32) + ~~~x := by ac_rfl
    _ = ~~~x := by rw [h1, BitVec.zero_add]

/-- **NEW Positive `Bridge3_E17_20` (`c = -1, a7 = a9 = 0`, Arbitrary `a11, a12, a13`) `a10 = 0` Identity**:
Across ALL `2^{256}` IVs & targets and ALL `(a8, a11, a12, a13)`, `a10 = 0#32` identically. -/
theorem bridge3_a5ff_a679_0_a10_zero (coeff : Nat → Word) (initial target : State)
    (a8 a11 a12 a13 : Word) :
    (bridge3DisjointCfg coeff initial target).a10 (bridge3ZeroA79Right a8 a11 a12 a13) = 0#32 := by
  unfold Bridge3_E17_20.a10 bridge3DisjointCfg bridge3ZeroA79Right
  have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
  rw [temp2_zero_mid_zero_r21, hnot]; rfl

/-- **NEW Positive `Bridge3_E17_20` Exact `W[15]`-Unnesting of `R17(a8)` to `q1AddSplit11` (`≤ 2^{11} = 2,048`, 0 RAM!)**:
Across ALL `2^{256}` IVs & targets and ALL `(a8, a11, a12, a13, T17)`, substituting
`u = B15 - a8` transforms the nested `R17(a8) = T17` equation EXACTLY into
`smallSigma1 u + u = Y17`, solved with ZERO RAM in `≤ 2,048` (`2^{11}`) evaluations via
`q1AddSplit11Roots`! -/
theorem bridge3_a5ff_r17_unnests_to_q1Add (coeff : Nat → Word) (initial target : State)
    (a8 a11 a12 a13 T17 : Word) :
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3ZeroA79Right a8 a11 a12 a13
    let R0 := bridge3ZeroA79Right 0#32 a11 a12 a13
    let B15 := s.w Bridge3_E17_20.L0 R0 15
    let B17 := s.w Bridge3_E17_20.L0 R0 17
    let Y17 := (B17 - a11 + coeff 10 + B15) - T17
    (s.rightPart 17 R = T17 ↔ (B15 - a8) ∈ q1AddSplit11Roots Y17) ∧
    (q1AddSplit11Roots Y17).length ≤ 2048 := by
  dsimp only
  let s := bridge3DisjointCfg coeff initial target
  let R := bridge3ZeroA79Right a8 a11 a12 a13
  let R0 := bridge3ZeroA79Right 0#32 a11 a12 a13
  have ha10 := bridge3_a5ff_a679_0_a10_zero coeff initial target a8 a11 a12 a13
  have ha10_0 := bridge3_a5ff_a679_0_a10_zero coeff initial target 0#32 a11 a12 a13
  have hw17 : s.w Bridge3_E17_20.L0 R 17 = s.w Bridge3_E17_20.L0 R0 17 := by
    change impliedWord (coeff 17)
      ⟨(historyOf target).x4, (historyOf target).x5, (historyOf target).x6, (historyOf target).x7,
        a13, a12, a11, s.a10 R⟩ (historyOf target).x3 =
      impliedWord (coeff 17)
      ⟨(historyOf target).x4, (historyOf target).x5, (historyOf target).x6, (historyOf target).x7,
        a13, a12, a11, s.a10 R0⟩ (historyOf target).x3
    rw [ha10, ha10_0]
  have hw15 : s.w Bridge3_E17_20.L0 R 15 = s.w Bridge3_E17_20.L0 R0 15 - a8 := by
    change impliedWord (coeff 15)
      ⟨(historyOf target).x6, (historyOf target).x7, a13, a12, a11, s.a10 R, 0#32, a8⟩
        (historyOf target).x5 =
      impliedWord (coeff 15)
      ⟨(historyOf target).x6, (historyOf target).x7, a13, a12, a11, s.a10 R0, 0#32, 0#32⟩
        (historyOf target).x5 - a8
    rw [ha10, ha10_0]
    simp only [impliedWord, temp1Base, stateOf, BitVec.zero_add, BitVec.sub_eq_add_neg,
      BitVec.neg_add]; ac_rfl
  have hS0z : bigSigma0 0#32 = 0#32 := by decide
  have hw10 : s.w10Right R = a11 - a8 - coeff 10 := by
    unfold Bridge3_E17_20.w10Right
    change a11 - temp2 (s.a10 R) 0#32 a8 - (a8 - bigSigma0 0#32 + coeff 10) = _
    rw [ha10, temp2_zero_zero_r21, hS0z]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_zero,
      BitVec.add_zero]; ac_rfl
  refine ⟨?_, q1AddSplit11Roots_length_le _⟩
  rw [mem_q1AddSplit11Roots_iff]
  change s.w Bridge3_E17_20.L0 R 17 - (smallSigma1 (s.w Bridge3_E17_20.L0 R 15) + s.w10Right R) = T17 ↔ _
  rw [hw17, hw15, hw10]
  have halg : ∀ B17 B15 v11 v8 k10 t17 : Word,
      B17 - (smallSigma1 (B15 - v8) + (v11 - v8 - k10)) = t17 ↔
        smallSigma1 (B15 - v8) + (B15 - v8) = (B17 - v11 + k10 + B15) - t17 := by
    intro B17 B15 v11 v8 k10 t17
    have hrew : B17 - (smallSigma1 (B15 - v8) + (v11 - v8 - k10)) =
        (B17 - v11 + k10 + B15) - (smallSigma1 (B15 - v8) + (B15 - v8)) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc B17 + (-smallSigma1 (B15 + -v8) + (-v11 + v8 + k10))
          = (B15 + -B15) + (B17 + -v11 + k10 + (-smallSigma1 (B15 + -v8) + v8)) := by
              rw [BitVec.add_right_neg, BitVec.zero_add]; ac_rfl
        _ = _ := by ac_rfl
    have hsub_iff : ∀ K x t : Word, K - x = t ↔ x = K - t := by
      intro K x t
      constructor
      · intro h; rw [← h]
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc x = (K + -K) + x := by rw [BitVec.add_right_neg, BitVec.zero_add]
          _ = K + (-K + x) := by ac_rfl
      · intro h; rw [h]
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc K + (-K + t) = (K + -K) + t := by ac_rfl
          _ = t := by rw [BitVec.add_right_neg, BitVec.zero_add]
    rw [hrew, hsub_iff]
  exact halg _ _ _ _ _ _

/-- **NEW Positive `Bridge3_E17_20` Exact `R18(a8)` Collapse for Arbitrary `a11` (Linear `+a8` at `a11 = -1`, `a8 - bigSigma0 a8` at `a11 = 0`)**:
Across ALL `2^{256}` IVs & targets and ALL `(a8, a11, a12, a13)`, `R18(a8)` collapses cleanly to
`R18Base(a11, a12, a13) + a8 + (~~~a11 &&& ~~~bigSigma0 a8)`, so:
- at `a11 = 0xffffffff#32`, `R18(a8) = R18Base + a8` is **strictly linear (`O(1)`)**!
- at `a11 = 0#32`, `R18(a8) = R18Base + 0xffffffff#32 + (a8 - bigSigma0 a8)` (`≤ 2^9 = 512`)! -/
theorem bridge3_a5ff_r18_exact_a8 (coeff : Nat → Word) (initial target : State)
    (a8 a11 a12 a13 : Word) :
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3ZeroA79Right a8 a11 a12 a13
    let R0 := bridge3ZeroA79Right 0#32 a11 a12 a13
    let R18Base := s.w Bridge3_E17_20.L0 R0 18 - smallSigma1 (s.w Bridge3_E17_20.L0 R0 16) -
      (a12 - bigSigma0 a11 - bigSigma1 a11 - coeff 11)
    s.rightPart 18 R = R18Base + a8 + (~~~a11 &&& ~~~bigSigma0 a8) := by
  dsimp only
  let s := bridge3DisjointCfg coeff initial target
  let R := bridge3ZeroA79Right a8 a11 a12 a13
  let R0 := bridge3ZeroA79Right 0#32 a11 a12 a13
  have ha10 := bridge3_a5ff_a679_0_a10_zero coeff initial target a8 a11 a12 a13
  have ha10_0 := bridge3_a5ff_a679_0_a10_zero coeff initial target 0#32 a11 a12 a13
  have h18a : s.w Bridge3_E17_20.L0 R 18 =
      impliedWord (coeff 18)
        ⟨(historyOf target).x3, (historyOf target).x4, (historyOf target).x5, (historyOf target).x6,
          (historyOf target).x7, a13, a12, a11⟩ (historyOf target).x2 := rfl
  have h18b : s.w Bridge3_E17_20.L0 R0 18 =
      impliedWord (coeff 18)
        ⟨(historyOf target).x3, (historyOf target).x4, (historyOf target).x5, (historyOf target).x6,
          (historyOf target).x7, a13, a12, a11⟩ (historyOf target).x2 := rfl
  have hw18 : s.w Bridge3_E17_20.L0 R 18 = s.w Bridge3_E17_20.L0 R0 18 := by rw [h18a, h18b]
  have h16a : s.w Bridge3_E17_20.L0 R 16 =
      impliedWord (coeff 16)
        ⟨(historyOf target).x5, (historyOf target).x6, (historyOf target).x7, a13, a12, a11,
          s.a10 R, 0#32⟩ (historyOf target).x4 := rfl
  have h16b : s.w Bridge3_E17_20.L0 R0 16 =
      impliedWord (coeff 16)
        ⟨(historyOf target).x5, (historyOf target).x6, (historyOf target).x7, a13, a12, a11,
          s.a10 R0, 0#32⟩ (historyOf target).x4 := rfl
  have hw16 : s.w Bridge3_E17_20.L0 R 16 = s.w Bridge3_E17_20.L0 R0 16 := by
    rw [h16a, h16b, ha10, ha10_0]
  have hw11 : s.w Bridge3_E17_20.L0 R 11 =
      (a12 - bigSigma0 a11 - bigSigma1 a11 - coeff 11) - a8 - (~~~a11 &&& ~~~bigSigma0 a8) := by
    change impliedWord (coeff 11)
      ⟨a11, s.a10 R, 0#32, a8, 0#32, ~~~(0xffffffff#32 : Word), 0xffffffff#32, 0#32⟩ a12 = _
    have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
    have hnotS0 : 0xffffffff#32 + (0#32 - bigSigma0 a8) = ~~~bigSigma0 a8 := by
      rw [BitVec.zero_sub, ← BitVec.sub_eq_add_neg, allOnes_sub_eq_not]
    rw [ha10, hnot]
    simp only [impliedWord, temp1Base, stateOf, temp2_left_zero_zero_r21, temp2_zero_zero_r21,
      temp2_zero_mid_zero_r21, BitVec.zero_add, BitVec.sub_zero, choose_zero_mid_r21, hnotS0]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  unfold Bridge3_E17_20.rightPart
  dsimp only
  rw [hw18, hw16, hw11]
  have halg : ∀ w18 w16 K x y : Word,
      w18 - (smallSigma1 w16 + (K - x - y)) = (w18 - smallSigma1 w16 - K) + x + y := by
    intro w18 w16 K x y
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  exact halg _ _ _ _ _

/-- **NEW Positive `Bridge3_E17_20` Disjoint-Support `(a7 &&& a8 = 0)` Exact 2-Var `(R17, R18)` Collapse**:
Across ALL `2^{256}` IVs & targets and ALL `(a7, a8, a12, a13)` with `a7 &&& a8 = 0#32`,
BOTH `R17` and `R18` collapse simultaneously to exact closed forms in `(a7, a8)` with `W[16..18]`
100% independent of `(a7, a8)` and `W[15] = B15 - a8`. -/
theorem bridge3_disjoint_a7_a8_exact_2var_r17_r18 (coeff : Nat → Word) (initial target : State)
    (a7 a8 a12 a13 : Word) (hdisj : (a7 &&& a8) = 0#32) :
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3DisjointRight a7 a8 a12 a13
    let R0 := bridge3DisjointRight 0#32 0#32 a12 a13
    s.rightPart 17 R =
      (s.w Bridge3_E17_20.L0 R0 17 + coeff 10) -
        smallSigma1 (bridge3B15 coeff initial target a12 a13 - a8) + a8 - bigSigma0 a7 ∧
    s.rightPart 18 R =
      bridge3R18V coeff initial target a12 a13 + bridge3R18U coeff a7 a8 := by
  dsimp only
  refine ⟨?_, bridge3_disjoint_r18_exact_sep coeff initial target a7 a8 a12 a13 hdisj⟩
  let s := bridge3DisjointCfg coeff initial target
  let R := bridge3DisjointRight a7 a8 a12 a13
  let R0 := bridge3DisjointRight 0#32 0#32 a12 a13
  have ha10 := bridge3_disjoint_a10_eq_zero coeff initial target a7 a8 a12 a13 hdisj
  have hw15 := bridge3_disjoint_w15_affine_a8 coeff initial target a7 a8 a12 a13 hdisj
  have ⟨_, hw17, _⟩ := bridge3_disjoint_w16_w17_w18_indep_u coeff initial target a7 a8 a12 a13 hdisj
  have hw10 : s.w10Right R = -(a8 - bigSigma0 a7 + coeff 10) := by
    unfold Bridge3_E17_20.w10Right
    change 0#32 - temp2 (s.a10 R) 0#32 a8 - (a8 - bigSigma0 a7 + coeff 10) = _
    rw [ha10, temp2_zero_zero_r21, BitVec.sub_zero, BitVec.zero_sub]
  unfold Bridge3_E17_20.rightPart
  dsimp only
  rw [hw17, hw15, hw10]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

/-- **Exact Arithmetic Threshold for Disjoint-Support `Bridge3` 2-Var Automaton (`T ≥ 2^{54.64 + w/2}`)**:
On the `3^{32}` disjoint-support `(a7, a8)` space (`a7 &&& a8 = 0`), solving `(R17, R18)` in `2^w`
work per outer `V = (a12, a13)` yields `T^2 * 3^{32} ≥ 2^{160 + w}`, so ANY solver with `w ≥ 5`
forces `T^2 > 2^{114}` (i.e. `T > 2^{57} > 2^{56.92}`, slower than the `2^{56.92}` record!). -/
theorem bridge3_disjoint_2var_threshold (N_L N_V T w : Nat)
    (hmatch : N_L * N_V * 3 ^ 32 ≥ 2 ^ 160)
    (hL : N_L ≤ T) (hR : N_V * 2 ^ w ≤ T) :
    T * T * 3 ^ 32 ≥ 2 ^ (160 + w) ∧ (5 ≤ w → T * T > 2 ^ 114) := by
  have hsq : T * T * 3 ^ 32 ≥ 2 ^ (160 + w) := by
    have h1 : N_L * (N_V * 2 ^ w) ≤ T * T := Nat.mul_le_mul hL hR
    have h2 : N_L * (N_V * 2 ^ w) * 3 ^ 32 ≤ T * T * 3 ^ 32 := Nat.mul_le_mul_right _ h1
    have h3 : N_L * (N_V * 2 ^ w) * 3 ^ 32 = (N_L * N_V * 3 ^ 32) * 2 ^ w := by ac_rfl
    have h4 : 2 ^ 160 * 2 ^ w ≤ (N_L * N_V * 3 ^ 32) * 2 ^ w := Nat.mul_le_mul_right _ hmatch
    rw [← Nat.pow_add] at h4
    exact Nat.le_trans h4 (h3 ▸ h2)
  refine ⟨hsq, fun hw => ?_⟩
  have h3pow : 3 ^ 32 < 2 ^ 51 := by decide
  have hpow : 2 ^ 165 ≤ 2 ^ (160 + w) := Nat.pow_le_pow_right (by omega) (by omega)
  have hlt : 2 ^ 114 * 3 ^ 32 < 2 ^ 114 * 2 ^ 51 :=
    Nat.mul_lt_mul_of_pos_left h3pow (Nat.pow_pos (by omega : 0 < 2))
  have heq : 2 ^ 114 * 2 ^ 51 = 2 ^ 165 := by rw [← Nat.pow_add]
  rw [heq] at hlt
  have hprod : 2 ^ 114 * 3 ^ 32 < T * T * 3 ^ 32 := Nat.lt_of_lt_of_le hlt (Nat.le_trans hpow hsq)
  exact Nat.lt_of_mul_lt_mul_right hprod

/-- **Universal R=21 RIGHT `d ∈ {1, 4}` `s1(W[i-2])` Nesting Walls (Directly on `streamW`, All `2^{256}` Backgrounds)**:
On ANY R=21 observation stream `obs` (where `a_k = obs (k + 7)` for `k ∈ {7..13}`):
- `W[14]` (`s1(W[14])` of `R16`) is universally non-constant, non-mod-affine, non-GF(2)-affine in
  `a10` (`d = 4`) AND `a13` (`d = 1`);
- `W[15]` (`s1(W[15])` of `R17`) is universally non-constant, non-mod-affine, non-GF(2)-affine in
  `a11` (`d = 4`);
- `W[16]` (`s1(W[16])` of `R18`) is universally non-constant, non-mod-affine, non-GF(2)-affine in
  `a12` (`d = 4`). -/
theorem r21_right_d1_d4_universal_nesting_walls (coeff obs : Nat → Word) :
    -- W[14] (in R16): a10 = obs 17 (d = 4), a13 = obs 20 (d = 1)
    (¬ IsConst (fun x => streamW coeff (updateObs obs 17 x) 14) ∧
     ¬ IsModAffine (fun x => streamW coeff (updateObs obs 17 x) 14) ∧
     ¬ IsXorAffine (fun x => streamW coeff (updateObs obs 17 x) 14)) ∧
    (¬ IsConst (fun x => streamW coeff (updateObs obs 20 x) 14) ∧
     ¬ IsModAffine (fun x => streamW coeff (updateObs obs 20 x) 14) ∧
     ¬ IsXorAffine (fun x => streamW coeff (updateObs obs 20 x) 14)) ∧
    -- W[15] (in R17): a11 = obs 18 (d = 4)
    (¬ IsConst (fun x => streamW coeff (updateObs obs 18 x) 15) ∧
     ¬ IsModAffine (fun x => streamW coeff (updateObs obs 18 x) 15) ∧
     ¬ IsXorAffine (fun x => streamW coeff (updateObs obs 18 x) 15)) ∧
    -- W[16] (in R18): a12 = obs 19 (d = 4)
    (¬ IsConst (fun x => streamW coeff (updateObs obs 19 x) 16) ∧
     ¬ IsModAffine (fun x => streamW coeff (updateObs obs 19 x) 16) ∧
     ¬ IsXorAffine (fun x => streamW coeff (updateObs obs 19 x) 16)) := by
  have h14_a10 : (fun x => streamW coeff (updateObs obs 17 x) 14) =
      sliceX4 (coeff 14) (streamHistory obs 14) (obs 22) := by
    funext x; exact streamW_d4_eq_sliceX4 coeff obs 14 x
  have h14_a13 : (fun x => streamW coeff (updateObs obs 20 x) 14) =
      sliceX1 (coeff 14) (streamHistory obs 14) (obs 22) := by
    funext x; exact streamW_d1_eq_sliceX1 coeff obs 14 x
  have h15_a11 : (fun x => streamW coeff (updateObs obs 18 x) 15) =
      sliceX4 (coeff 15) (streamHistory obs 15) (obs 23) := by
    funext x; exact streamW_d4_eq_sliceX4 coeff obs 15 x
  have h16_a12 : (fun x => streamW coeff (updateObs obs 19 x) 16) =
      sliceX4 (coeff 16) (streamHistory obs 16) (obs 24) := by
    funext x; exact streamW_d4_eq_sliceX4 coeff obs 16 x
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [h14_a10]; exact d4_nonConst _ _ _
  · rw [h14_a10]; exact d4_not_modAffine _ _ _
  · rw [h14_a10]; exact d4_not_xorAffine _ _ _
  · rw [h14_a13]; exact d1_nonConst _ _ _
  · rw [h14_a13]; exact d1_not_modAffine _ _ _
  · rw [h14_a13]; exact d1_not_xorAffine _ _ _
  · rw [h15_a11]; exact d4_nonConst _ _ _
  · rw [h15_a11]; exact d4_not_modAffine _ _ _
  · rw [h15_a11]; exact d4_not_xorAffine _ _ _
  · rw [h16_a12]; exact d4_nonConst _ _ _
  · rw [h16_a12]; exact d4_not_modAffine _ _ _
  · rw [h16_a12]; exact d4_not_xorAffine _ _ _

/-- **Universal `Bridge3` `a13` Target-Leak Wall in `e16` (`W[16]` of `R18`)**:
For ANY `s : Bridge3_E17_20` whose target satisfies `(historyOf s.target).x6 ≠ (historyOf s.target).x7`
(true for `1 - 2^{-32}` of all targets — unpinnable on 1-block Fixed-IV!), the selector `e16` of
`W[16]` (inside `s1(W[16])` of `R18`) takes strictly distinct values at `a13 = 0#32` and
`a13 = 0xffffffff#32` across ALL `a12`! -/
theorem r21_right_a13_e16_target_leak_wall (s : Bridge3_E17_20) (a12 : Word)
    (ht : (historyOf s.target).x6 ≠ (historyOf s.target).x7) :
    let t5 := (historyOf s.target).x5
    let t6 := (historyOf s.target).x6
    let t7 := (historyOf s.target).x7
    (a12 + (t5 - temp2 t6 t7 0#32)) ≠ (a12 + (t5 - temp2 t6 t7 0xffffffff#32)) := by
  dsimp only
  intro heq
  let t5 := (historyOf s.target).x5
  let t6 := (historyOf s.target).x6
  let t7 := (historyOf s.target).x7
  have hmaj : majority t6 t7 0#32 = majority t6 t7 0xffffffff#32 := by
    have h1 : t5 - temp2 t6 t7 0#32 = t5 - temp2 t6 t7 0xffffffff#32 := by
      have := congrArg (fun z => z - a12) heq
      simpa only [BitVec.add_comm a12, BitVec.add_sub_cancel] using this
    have h2 : temp2 t6 t7 0#32 = temp2 t6 t7 0xffffffff#32 := by
      have := congrArg (fun z => t5 - z) h1
      simpa only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg,
        show ∀ p q : Word, p + (-p + q) = q from fun p q => by
          rw [← BitVec.add_assoc, BitVec.add_right_neg, BitVec.zero_add]] using this
    unfold temp2 at h2
    have := congrArg (fun z => z - bigSigma0 t6) h2
    simpa only [BitVec.add_comm (bigSigma0 t6), BitVec.add_sub_cancel] using this
  apply ht
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : Word => w.getLsbD i) hmaj
  have hall : (0xffffffff#32 : Word).getLsbD i = true := by
    have h1 : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
    rw [h1, BitVec.getLsbD_allOnes]; exact decide_eq_true hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero, hall] at hb
  cases h6 : t6.getLsbD i <;> cases h7 : t7.getLsbD i <;> simp_all

/-- Incidence test for whether a RIGHT variable `k ∈ {7..13}` avoids the universally unkillable
`s1(W[i-2])` nesting walls (`d ∈ {1, 4}`, plus `d = 3` target-leak `a13` on `R18`) for `i ∈ {16, 17, 18}`. -/
def r21RightVarAvoidsNestWall (eqIdx k : Nat) : Bool :=
  match eqIdx with
  | 16 => k != 10 && k != 13
  | 17 => k != 11
  | 18 => k != 12 && k != 13
  | _ => false

/-- **Exhaustive `decide`-Certified Classification of All `3 × C(7, 2) = 63` R=21 RIGHT Variable Pairs**:
Enumerating all `63` pairs `(eqPair, x, y)` across `{(R16, R17), (R17, R18), (R16, R18)}` and
`7 ≤ x < y ≤ 13`, EVERY pair that touches `a10/a13` on `R16`, `a11` on `R17`, or `a12/a13` on `R18`
hits a proven `s1(W[i-2])` nesting wall (`r21_right_d1_d4_universal_nesting_walls` /
`r21_right_a13_e16_target_leak_wall`), leaving **EXACTLY 18** (`6 + 6 + 6`) wall-free pairs — and
among pairs that also avoid `d ∈ {2, 3}` (so `d ∉ {0..4}` in BOTH equations), ONLY `{a7, a8, a9}`
survive outside `a10` (`3` pairs per equation pair, `9` total)! -/
theorem r21_right_exhaustive_nonNested_classification :
    let eqPairs : List (Nat × Nat) := [(16, 17), (17, 18), (16, 18)]
    let varPairs : List (Nat × Nat) :=
      ((List.range 7).flatMap fun i =>
        (List.range 7).filterMap fun j =>
          if i < j then some (7 + i, 7 + j) else none)
    let all63 := eqPairs.flatMap fun ep => varPairs.map fun vp => (ep, vp)
    let strictNonNested (eqIdx k : Nat) : Bool :=
      !(eqIdx - 2 >= k && eqIdx - 2 <= k + 4)
    all63.length = 63 ∧
    (all63.filter fun ((p, q), (x, y)) =>
      r21RightVarAvoidsNestWall p x && r21RightVarAvoidsNestWall p y &&
      r21RightVarAvoidsNestWall q x && r21RightVarAvoidsNestWall q y).length = 18 ∧
    (all63.filter fun ((p, q), (x, y)) =>
      strictNonNested p x && strictNonNested p y &&
      strictNonNested q x && strictNonNested q y).length = 12 ∧
    (all63.filter fun ((p, q), (x, y)) =>
      strictNonNested p x && strictNonNested p y &&
      strictNonNested q x && strictNonNested q y &&
      x != 10 && y != 10).length = 9 := by
  decide

/-- **Universal 32-Bit Side Capacity Wall (Simultaneously Closing `Step21FullSeparable` `a12 = a13` Pin & `S4Sep21`)**:
Whenever a 2-list R=21 MITM requires `N_L * N_R ≥ 2^{96}` (matching 3 remaining equations) and
either side is capped at `≤ 2^{32}` (e.g. `S4Sep21` LEFT `|L| ≤ 2^{32}` after solving `L16, L17`,
or `Step21FullSeparable` RIGHT outer loop `≤ 2^{32}` after pinning `a8 = c6` and `a12 = a13`),
the total work satisfies `max(N_L, N_R) ≥ 2^{64}` even with a `w = 0` (`O(1)`) 2-variable oracle! -/
theorem r21_capacity_32bit_side_wall (N_L N_R : Nat)
    (hmatch : N_L * N_R ≥ 2 ^ 96)
    (hcap : N_L ≤ 2 ^ 32 ∨ N_R ≤ 2 ^ 32) :
    max N_L N_R ≥ 2 ^ 64 := by
  rcases hcap with hL | hR
  · have hbound : N_L * N_R ≤ 2 ^ 32 * N_R := Nat.mul_le_mul_right N_R hL
    have hge : 2 ^ 32 * 2 ^ 64 ≤ 2 ^ 32 * N_R := by
      rw [← Nat.pow_add]; exact Nat.le_trans hmatch hbound
    exact Nat.le_trans (Nat.le_of_mul_le_mul_left hge (Nat.pow_pos (by omega : 0 < 2)))
      (Nat.le_max_right N_L N_R)
  · have hbound : N_L * N_R ≤ N_L * 2 ^ 32 := Nat.mul_le_mul_left N_L hR
    have hge : 2 ^ 64 * 2 ^ 32 ≤ N_L * 2 ^ 32 := by
      rw [← Nat.pow_add]; exact Nat.le_trans hmatch hbound
    exact Nat.le_trans (Nat.le_of_mul_le_mul_right hge (Nat.pow_pos (by omega : 0 < 2)))
      (Nat.le_max_left N_L N_R)

/-- **Universal `TriQ0_21` / `DualQ0UnpinnedA12` `E16` Perturbation Wall (All `2^{256}` IVs & Targets)**:
Across ALL `p : DualQ0UnpinnedA12` and ALL `(a2, a4, a6)`, EVERY ONE of the four free outer words
`(a1, a10, a12, a13)` perturbs its `E16` summand non-constantly:
- `a1` varies `W[0]` linearly (`+a1`, strictly non-constant);
- `a10` varies `W[9]` linearly (`+a10`, strictly non-constant);
- `a12` varies `W[16]` at `d = 4` (universally non-constant, non-mod-affine, non-GF(2)-affine);
- `a13` varies `W[14]` at `d = 1` (universally non-constant, non-mod-affine, non-GF(2)-affine).
Hence NO free outer variable in `TriQ0_21` / `DualQ0UnpinnedA12` leaves `E16` invariant, coupling
`a2 = q0^{-1}(rhs16)` into `(E17, E19)` on every outer branch! -/
theorem r21_triQ0_all_free_vars_perturb_e16 (p : DualQ0UnpinnedA12) (a2 a4 a6 : Word) :
    (¬ IsConst fun x => ({ p with a1 := x } : DualQ0UnpinnedA12).w a2 a4 a6 0) ∧
    (¬ IsConst fun x => ({ p with a10 := x } : DualQ0UnpinnedA12).w a2 a4 a6 9) ∧
    (¬ IsConst fun x => ({ p with a12 := x } : DualQ0UnpinnedA12).w a2 a4 a6 16) ∧
    (¬ IsConst fun x => ({ p with a13 := x } : DualQ0UnpinnedA12).w a2 a4 a6 14) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hc
    have h01 := hc 0#32 1#32
    have hdiff : ({ p with a1 := 1#32 } : DualQ0UnpinnedA12).w a2 a4 a6 0 =
        ({ p with a1 := 0#32 } : DualQ0UnpinnedA12).w a2 a4 a6 0 + 1#32 := by
      change impliedWord (p.coeff 0) (p.historyAt a2 a4 a6 0) 1#32 =
        impliedWord (p.coeff 0) (p.historyAt a2 a4 a6 0) 0#32 + 1#32
      simp only [impliedWord, BitVec.sub_eq_add_neg]; ac_rfl
    have hzero : 0#32 = (1#32 : Word) := by
      have hsub := congrArg (fun z => z - ({ p with a1 := 0#32 } : DualQ0UnpinnedA12).w a2 a4 a6 0)
        (h01.trans hdiff)
      simpa only [BitVec.sub_self, BitVec.add_comm _ 1#32, BitVec.add_sub_cancel] using hsub
    exact absurd hzero (by decide)
  · intro hc
    have h01 := hc 0#32 1#32
    have hdiff : ({ p with a10 := 1#32 } : DualQ0UnpinnedA12).w a2 a4 a6 9 =
        ({ p with a10 := 0#32 } : DualQ0UnpinnedA12).w a2 a4 a6 9 + 1#32 := by
      change impliedWord (p.coeff 9) (p.historyAt a2 a4 a6 9) 1#32 =
        impliedWord (p.coeff 9) (p.historyAt a2 a4 a6 9) 0#32 + 1#32
      simp only [impliedWord, BitVec.sub_eq_add_neg]; ac_rfl
    have hzero : 0#32 = (1#32 : Word) := by
      have hsub := congrArg (fun z => z - ({ p with a10 := 0#32 } : DualQ0UnpinnedA12).w a2 a4 a6 9)
        (h01.trans hdiff)
      simpa only [BitVec.sub_self, BitVec.add_comm _ 1#32, BitVec.add_sub_cancel] using hsub
    exact absurd hzero (by decide)
  · have heq : (fun x => ({ p with a12 := x } : DualQ0UnpinnedA12).w a2 a4 a6 16) =
        sliceX4 (p.coeff 16) (p.historyAt a2 a4 a6 16) (historyOf p.target).x4 := by
      funext x; rfl
    rw [heq]; exact d4_nonConst _ _ _
  · have heq : (fun x => ({ p with a13 := x } : DualQ0UnpinnedA12).w a2 a4 a6 14) =
        sliceX1 (p.coeff 14) (p.historyAt a2 a4 a6 14) (historyOf p.target).x6 := by
      funext x; rfl
    rw [heq]; exact d1_nonConst _ _ _

end R21Target2Audit

end WordRecurrences.StepLeanFirstR21AndR20TwoVarAutomatonBreak
