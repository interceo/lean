import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import Step64MeetSplit
import Step64BackwardWindow
import StepSpliceCut
import StepBiclique
import SwanBlockModel
import StepLeanFirstFixedIV2Block44To52Break
import StepLeanFirstR49To52PlusPreimageBreak
import StepLeanFirstR53ZeroRecompAndR58To64FixedIVBreak

/-!
# Certified Cost-Tracking Semantics & Executable `b = 19, L = 4` Biclique Algorithm (`R = 58 / 59 / 64`)

Closes the end-to-end cryptographic verification gap for the `b = 19, L = 4` (`2^{11} × 2^{11} = 2^{22}`,
real 119-byte FIPS 180-4 padding) biclique algorithm from
`StepLeanFirstR53ZeroRecompAndR58To64FixedIVBreak`:

1. **Unified Cost-Tracking Operation Semantics (`OpCounts`, `Costed α`)**:
   Every 32-bit primitive (`+`, `-`, `&&&`, `^^^`, `~~~`, `rotateRight`, `>>>`, `==`) and SHA-256
   building block (`cCh`, `cMaj`, `cBigSigma0`, `cBigSigma1`, `cSmallSigma0`, `cSmallSigma1`,
   `cStep`, `cUnstep`, `cSchedStep`, `cBackSchedStep`, `cFeedForward`) is defined ONCE and shared
   identically between the reference full compression `evalFullCompression` and the biclique
   algorithm (`evalB19Setup`, `evalB19PrecompU`, `evalB19PrecompV`, `evalB19Pair`).
2. **Reference Cost-Tracked Full Compression (`evalFullCompression`)**:
   Proves exact functional agreement with `translateState (state (word seed) coeff iv R) iv`
   and `SwanBlockModel.feedForward`, plus input-independence of `.cost`.
3. **Executable Cost-Tracked `b = 19, L = 4` Biclique (`evalB19Setup`, `evalB19PrecompU`,
   `evalB19PrecompV`, `evalB19Pair`)**:
   Proves 100% completeness (`RingClosed → (evalB19Pair ...).val = true`, zero false negatives),
   universal 119-byte FIPS 180-4 padding across all `2^{22}` pairs, and input-independence of `.cost`.
4. **Exact `2^{22}` Cardinality & Pairwise Message-Block Injectivity**:
   Explicit bijections `Fin 2048 ≃ U` and `Fin 2048 ≃ V` (hence `Fin (2048 * 2048) ≃ V × U`)
   and injectivity of the 16-word message block `b19Seed` across all `4,194,304` pairs.
5. **Machine-Derived Complexity Certificates (Zero Hand-Typed Cost Numbers)**:
   Derives `bicliqueTotalCost R` directly from the `.cost` fields of the executable `Costed`
   programs, includes exact `2^{-32}` false-positive verification overhead, and proves:
   - `R = 58`: strictly `< 1/4` (hence True 2-Block Fixed-IV `< 2^{256}`) in `hwGates`,
     `hwGatesStrict`, and `x86Ops`.
   - `R = 59`: sharp ceiling (`≥ 1/4`).
   - `R = 64`: exact machine-derived pseudo-preimage bounds.

Strictly standard axioms `[propext, Classical.choice, Quot.sound]`:
**0 `sorry`**, **0 `axiom`**, **0 `bv_decide`**, **0 `native_decide`**, **0 `Lean.ofReduceBool`**.
-/

namespace WordRecurrences.StepLeanFirstR58R64CertifiedCostAndAlgorithm

open ReferenceRoundState (state step unstep rewind)
open ReferenceSchedule (word word_seed word_step)
open Step64MeetSplit (seedOfMid midOfSeed word_seedOfMid_at_mid)
open Step64BackwardWindow (stateFrom stateFrom_eq_state_add stepForwardWin advanceWin advanceWin_eq_slice)
open StepSpliceCut (RingClosed removeOffset)
open StepBiclique (ProductGrid)
open StepLeanFirstFixedIV2Block44To52Break
  (IsFips2BlockPad119 suppS1 uStream gapWin gapSched gapSched_v_indep_14 gapSched_sep_right24
   gap4BaseOfFree wordForE zeroState)
open StepLeanFirstR49To52PlusPreimageBreak
  (bwdA1 bwdA2 bwdA3 bwdA4 twoBlock_sub256_iff_pseudo_quarter)
open StepLeanFirstR53ZeroRecompAndR58To64FixedIVBreak
  (Mu4_b19 Mv4_b19 mu4_mv4_b19_fips119_spec b19_zero_s0_schedule_W38_to_W51
   b19_algebraic_bwdA4_exact productGrid4_b19_fips119
   sha256_b19_fips119_partialRecomp_R45_to_R64)

/-! ## Section 1: Unified Cost-Tracking Operation Semantics (`OpCounts` & `Costed`) -/

/-- Exact counts of 32-bit word operations executed by an algorithm. -/
structure OpCounts where
  adds : Nat
  ands : Nat
  xors : Nat
  nots : Nat
  rots : Nat
  cmps : Nat
  deriving DecidableEq, Repr

namespace OpCounts

def zero : OpCounts := ⟨0, 0, 0, 0, 0, 0⟩

def add (x y : OpCounts) : OpCounts :=
  ⟨x.adds + y.adds, x.ands + y.ands, x.xors + y.xors,
   x.nots + y.nots, x.rots + y.rots, x.cmps + y.cmps⟩

def scale (n : Nat) (x : OpCounts) : OpCounts :=
  ⟨n * x.adds, n * x.ands, n * x.xors,
   n * x.nots, n * x.rots, n * x.cmps⟩

/-- Standard 2-input hardware gate count per bit:
    32-bit modular add/sub = 5 gates/bit (ripple full-adder: 2 XOR + 2 AND + 1 OR),
    AND = 1, XOR = 1, 32-bit equality = 1 XOR/bit, NOT / rotate / shift = 0 2-input gates. -/
def hwGates (c : OpCounts) : Nat :=
  5 * c.adds + c.ands + c.xors + c.cmps

/-- Strict conservative hardware gate count per bit:
    additionally charges 1 gate/bit for inverters (`NOT`) and 2 gates/bit for 32-bit equality. -/
def hwGatesStrict (c : OpCounts) : Nat :=
  5 * c.adds + c.ands + c.xors + c.nots + 2 * c.cmps

/-- Exact 32-bit x86 ALU instruction count (every add/sub, and, xor, not, ror/shr, cmp = 1 op). -/
def x86Ops (c : OpCounts) : Nat :=
  c.adds + c.ands + c.xors + c.nots + c.rots + c.cmps

@[simp] theorem add_zero (x : OpCounts) : add x zero = x := by
  cases x; simp [add, zero]

@[simp] theorem zero_add (x : OpCounts) : add zero x = x := by
  cases x; simp [add, zero]

theorem add_assoc (x y z : OpCounts) : add (add x y) z = add x (add y z) := by
  cases x; cases y; cases z; simp [add, Nat.add_assoc]

end OpCounts

/-- A computed value paired with its exact accumulated `OpCounts`. -/
structure Costed (α : Type) where
  val : α
  cost : OpCounts
  deriving DecidableEq, Repr

namespace Costed

@[inline] def pure {α : Type} (a : α) : Costed α :=
  ⟨a, OpCounts.zero⟩

@[inline] def bind {α β : Type} (m : Costed α) (f : α → Costed β) : Costed β :=
  let r := f m.val
  ⟨r.val, OpCounts.add m.cost r.cost⟩

instance : Pure Costed where
  pure := Costed.pure

instance : Bind Costed where
  bind := Costed.bind

@[simp] theorem pure_val {α : Type} (a : α) : (Pure.pure a : Costed α).val = a := rfl
@[simp] theorem pure_cost {α : Type} (a : α) : (Pure.pure a : Costed α).cost = OpCounts.zero := rfl
@[simp] theorem bind_val {α β : Type} (m : Costed α) (f : α → Costed β) :
    (Bind.bind m f).val = (f m.val).val := rfl
@[simp] theorem bind_cost {α β : Type} (m : Costed α) (f : α → Costed β) :
    (Bind.bind m f).cost = OpCounts.add m.cost (f m.val).cost := rfl
@[simp] theorem cPure_val {α : Type} (a : α) : (Costed.pure a).val = a := rfl
@[simp] theorem cPure_cost {α : Type} (a : α) : (Costed.pure a).cost = OpCounts.zero := rfl

end Costed

/-! ### Atomic 32-bit `Costed` Primitives -/

@[inline] def cAdd (x y : Word) : Costed Word := ⟨x + y, ⟨1, 0, 0, 0, 0, 0⟩⟩
@[inline] def cSub (x y : Word) : Costed Word := ⟨x - y, ⟨1, 0, 0, 0, 0, 0⟩⟩
@[inline] def cAnd (x y : Word) : Costed Word := ⟨x &&& y, ⟨0, 1, 0, 0, 0, 0⟩⟩
@[inline] def cXor (x y : Word) : Costed Word := ⟨x ^^^ y, ⟨0, 0, 1, 0, 0, 0⟩⟩
@[inline] def cNot (x : Word) : Costed Word := ⟨~~~x, ⟨0, 0, 0, 1, 0, 0⟩⟩
@[inline] def cOr (x y : Word) : Costed Word := ⟨x ||| y, ⟨0, 1, 0, 0, 0, 0⟩⟩
@[inline] def cRotr (x : Word) (r : Nat) : Costed Word := ⟨x.rotateRight r, ⟨0, 0, 0, 0, 1, 0⟩⟩
@[inline] def cShr (x : Word) (r : Nat) : Costed Word := ⟨x >>> r, ⟨0, 0, 0, 0, 1, 0⟩⟩
@[inline] def cEq (x y : Word) : Costed Bool := ⟨x == y, ⟨0, 0, 0, 0, 0, 1⟩⟩

/-! ### Shared SHA-256 `Costed` Building Blocks (Used Identically by Full & Biclique) -/

def cCh (x y z : Word) : Costed Word := do
  let a ← cAnd x y
  let nx ← cNot x
  let b ← cAnd nx z
  cXor a b

def cMaj (x y z : Word) : Costed Word := do
  let a ← cAnd x y
  let b ← cAnd x z
  let c ← cAnd y z
  let ab ← cXor a b
  cXor ab c

def cBigSigma0 (x : Word) : Costed Word := do
  let r1 ← cRotr x 2
  let r2 ← cRotr x 13
  let r3 ← cRotr x 22
  let t ← cXor r1 r2
  cXor t r3

def cBigSigma1 (x : Word) : Costed Word := do
  let r1 ← cRotr x 6
  let r2 ← cRotr x 11
  let r3 ← cRotr x 25
  let t ← cXor r1 r2
  cXor t r3

def cSmallSigma0 (x : Word) : Costed Word := do
  let r1 ← cRotr x 7
  let r2 ← cRotr x 18
  let r3 ← cShr x 3
  let t ← cXor r1 r2
  cXor t r3

def cSmallSigma1 (x : Word) : Costed Word := do
  let r1 ← cRotr x 17
  let r2 ← cRotr x 19
  let r3 ← cShr x 10
  let t ← cXor r1 r2
  cXor t r3

def cTemp2 (a b c : Word) : Costed Word := do
  let s0 ← cBigSigma0 a
  let mj ← cMaj a b c
  cAdd s0 mj

def cStep (k w : Word) (s : State) : Costed State := do
  let s1 ← cBigSigma1 s.e
  let ch ← cCh s.e s.f s.g
  let t1a ← cAdd s.h s1
  let t1b ← cAdd t1a ch
  let t1c ← cAdd t1b k
  let t1 ← cAdd t1c w
  let t2 ← cTemp2 s.a s.b s.c
  let na ← cAdd t1 t2
  let ne ← cAdd s.d t1
  Costed.pure ⟨na, s.a, s.b, s.c, ne, s.e, s.f, s.g⟩

def cUnstep (k w : Word) (t : State) : Costed State := do
  let t2 ← cTemp2 t.b t.c t.d
  let t1 ← cSub t.a t2
  let s1 ← cBigSigma1 t.f
  let ch ← cCh t.f t.g t.h
  let b1 ← cAdd s1 ch
  let b2 ← cAdd b1 k
  let base ← cAdd b2 w
  let nd ← cSub t.e t1
  let nh ← cSub t1 base
  Costed.pure ⟨t.b, t.c, t.d, nd, t.f, t.g, t.h, nh⟩

def cSchedStep (w2 w7 w15 w16 : Word) : Costed Word := do
  let s1 ← cSmallSigma1 w2
  let a ← cAdd s1 w7
  let s0 ← cSmallSigma0 w15
  let b ← cAdd a s0
  cAdd b w16

def cBackSchedStep (w15 w13 w8 w0 : Word) : Costed Word := do
  let s1 ← cSmallSigma1 w13
  let a ← cAdd s1 w8
  let s0 ← cSmallSigma0 w0
  let b ← cAdd a s0
  cSub w15 b

def cFeedForward (iv s : State) : Costed State := do
  let a ← cAdd s.a iv.a
  let b ← cAdd s.b iv.b
  let c ← cAdd s.c iv.c
  let d ← cAdd s.d iv.d
  let e ← cAdd s.e iv.e
  let f ← cAdd s.f iv.f
  let g ← cAdd s.g iv.g
  let h ← cAdd s.h iv.h
  Costed.pure ⟨a, b, c, d, e, f, g, h⟩

def cRemoveOffset (target offset : State) : Costed State := do
  let a ← cSub target.a offset.a
  let b ← cSub target.b offset.b
  let c ← cSub target.c offset.c
  let d ← cSub target.d offset.d
  let e ← cSub target.e offset.e
  let f ← cSub target.f offset.f
  let g ← cSub target.g offset.g
  let h ← cSub target.h offset.h
  Costed.pure ⟨a, b, c, d, e, f, g, h⟩

@[simp] theorem cCh_val (x y z : Word) : (cCh x y z).val = choose x y z := rfl
@[simp] theorem cCh_cost (x y z : Word) : (cCh x y z).cost = ⟨0, 2, 1, 1, 0, 0⟩ := rfl

@[simp] theorem cMaj_val (x y z : Word) : (cMaj x y z).val = majority x y z := rfl
@[simp] theorem cMaj_cost (x y z : Word) : (cMaj x y z).cost = ⟨0, 3, 2, 0, 0, 0⟩ := rfl

@[simp] theorem cBigSigma0_val (x : Word) : (cBigSigma0 x).val = bigSigma0 x := rfl
@[simp] theorem cBigSigma0_cost (x : Word) : (cBigSigma0 x).cost = ⟨0, 0, 2, 0, 3, 0⟩ := rfl

@[simp] theorem cBigSigma1_val (x : Word) : (cBigSigma1 x).val = bigSigma1 x := rfl
@[simp] theorem cBigSigma1_cost (x : Word) : (cBigSigma1 x).cost = ⟨0, 0, 2, 0, 3, 0⟩ := rfl

@[simp] theorem cSmallSigma0_val (x : Word) : (cSmallSigma0 x).val = smallSigma0 x := rfl
@[simp] theorem cSmallSigma0_cost (x : Word) : (cSmallSigma0 x).cost = ⟨0, 0, 2, 0, 3, 0⟩ := rfl

@[simp] theorem cSmallSigma1_val (x : Word) : (cSmallSigma1 x).val = smallSigma1 x := rfl
@[simp] theorem cSmallSigma1_cost (x : Word) : (cSmallSigma1 x).cost = ⟨0, 0, 2, 0, 3, 0⟩ := rfl

@[simp] theorem cTemp2_val (a b c : Word) : (cTemp2 a b c).val = temp2 a b c := rfl
@[simp] theorem cTemp2_cost (a b c : Word) : (cTemp2 a b c).cost = ⟨1, 3, 4, 0, 3, 0⟩ := rfl

@[simp] theorem cStep_val (k w : Word) (s : State) : (cStep k w s).val = step k w s := rfl
@[simp] theorem cStep_cost (k w : Word) (s : State) : (cStep k w s).cost = ⟨7, 5, 7, 1, 6, 0⟩ := rfl

@[simp] theorem cUnstep_val (k w : Word) (t : State) : (cUnstep k w t).val = unstep k w t := rfl
@[simp] theorem cUnstep_cost (k w : Word) (t : State) : (cUnstep k w t).cost = ⟨7, 5, 7, 1, 6, 0⟩ := rfl

@[simp] theorem cSchedStep_val (w2 w7 w15 w16 : Word) :
    (cSchedStep w2 w7 w15 w16).val = smallSigma1 w2 + w7 + smallSigma0 w15 + w16 := rfl
@[simp] theorem cSchedStep_cost (w2 w7 w15 w16 : Word) :
    (cSchedStep w2 w7 w15 w16).cost = ⟨3, 0, 4, 0, 6, 0⟩ := rfl

@[simp] theorem cBackSchedStep_val (w15 w13 w8 w0 : Word) :
    (cBackSchedStep w15 w13 w8 w0).val = w15 - (smallSigma1 w13 + w8 + smallSigma0 w0) := rfl
@[simp] theorem cBackSchedStep_cost (w15 w13 w8 w0 : Word) :
    (cBackSchedStep w15 w13 w8 w0).cost = ⟨3, 0, 4, 0, 6, 0⟩ := rfl

@[simp] theorem cFeedForward_val (iv s : State) :
    (cFeedForward iv s).val = translateState s iv := rfl
@[simp] theorem cFeedForward_cost (iv s : State) :
    (cFeedForward iv s).cost = ⟨8, 0, 0, 0, 0, 0⟩ := rfl

@[simp] theorem cRemoveOffset_val (target offset : State) :
    (cRemoveOffset target offset).val = removeOffset target offset := rfl
@[simp] theorem cRemoveOffset_cost (target offset : State) :
    (cRemoveOffset target offset).cost = ⟨8, 0, 0, 0, 0, 0⟩ := rfl

/-! ## Section 2: Reference Cost-Tracked Full Compression (`evalFullCompression`) -/

/-- Shift a 16-word rolling schedule window left by 1 and insert `w` at slot 15. -/
def pushWin (win : Vector Word 16) (w : Word) : Vector Word 16 :=
  Vector.ofFn fun i : Fin 16 =>
    if h : i.val < 15 then win[i.val + 1] else w

/-- Shift a 16-word rolling schedule window right by 1 and insert `w` at slot 0. -/
def pushBackWin (win : Vector Word 16) (w : Word) : Vector Word 16 :=
  Vector.ofFn fun i : Fin 16 =>
    if i.val = 0 then w else win[i.val - 1]

/-- First `n` compression rounds using direct seed words `seed[0..n-1]`. -/
def evalSeedRounds (coeff : Nat → Word) (seed : Vector Word 16) : Nat → State → Costed State
  | 0, s => Costed.pure s
  | n + 1, s => do
      let s' ← evalSeedRounds coeff seed n s
      let w := if h : n < 16 then seed[n] else 0#32
      cStep (coeff n) w s'

/-- `m` scheduled compression rounds starting at round `16`, rolling the 16-word window on the fly. -/
def evalSchedRounds (coeff : Nat → Word) : Nat → Vector Word 16 → State → Costed (Vector Word 16 × State)
  | 0, win, s => Costed.pure (win, s)
  | m + 1, win, s => do
      let (win', s') ← evalSchedRounds coeff m win s
      let w ← cSchedStep win'[14] win'[9] win'[1] win'[0]
      let s'' ← cStep (coeff (16 + m)) w s'
      Costed.pure (pushWin win' w, s'')

/-- Reference cost-tracked `R`-round SHA-256 Davies–Meyer compression (`R ≥ 16`):
    16 seed rounds + `(R - 16)` schedule-expanded rounds + 8 Davies–Meyer feed-forward additions. -/
def evalFullCompression (R : Nat) (coeff : Nat → Word) (iv : State) (seed : Vector Word 16) :
    Costed State := do
  let s16 ← evalSeedRounds coeff seed (min R 16) iv
  let (_, sR) ← evalSchedRounds coeff (R - 16) seed s16
  cFeedForward iv sR

private theorem evalSeedRounds_val (coeff : Nat → Word) (seed : Vector Word 16)
    (n : Nat) (hn : n ≤ 16) (iv : State) :
    (evalSeedRounds coeff seed n iv).val = state (word seed) coeff iv n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [evalSeedRounds, Costed.bind_val, cStep_val, ih (by omega), state,
      dite_eq_left (show n < 16 by omega), word_seed seed n (by omega)]

private theorem evalSeedRounds_cost (coeff1 coeff2 : Nat → Word)
    (seed1 seed2 : Vector Word 16) (n : Nat) (iv1 iv2 : State) :
    (evalSeedRounds coeff1 seed1 n iv1).cost = (evalSeedRounds coeff2 seed2 n iv2).cost := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [evalSeedRounds, Costed.bind_cost, cStep_cost, ih]

private theorem pushWin_eq_stepForwardWin (win : Vector Word 16) :
    pushWin win (smallSigma1 win[14] + win[9] + smallSigma0 win[1] + win[0]) =
      stepForwardWin win := rfl

private theorem evalSchedRounds_val (coeff : Nat → Word) (seed : Vector Word 16)
    (iv : State) (m : Nat) :
    (evalSchedRounds coeff m seed (state (word seed) coeff iv 16)).val =
      (advanceWin m seed, state (word seed) coeff iv (16 + m)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [evalSchedRounds, Costed.bind_val, ih, cSchedStep_val, cStep_val, Costed.cPure_val]
    have hwin := advanceWin_eq_slice seed m
    have h14 : (advanceWin m seed)[14] = word seed (m + 14) := by
      rw [hwin]; simp
    have h9 : (advanceWin m seed)[9] = word seed (m + 9) := by
      rw [hwin]; simp
    have h1 : (advanceWin m seed)[1] = word seed (m + 1) := by
      rw [hwin]; simp
    have h0 : (advanceWin m seed)[0] = word seed m := by
      rw [hwin]; simp
    have hw : smallSigma1 (advanceWin m seed)[14] + (advanceWin m seed)[9] +
        smallSigma0 (advanceWin m seed)[1] + (advanceWin m seed)[0] =
        word seed (16 + m) := by
      rw [h14, h9, h1, h0, word_step seed (16 + m) (by omega)]
      simp only [show 16 + m - 2 = m + 14 by omega, show 16 + m - 7 = m + 9 by omega,
        show 16 + m - 15 = m + 1 by omega, show 16 + m - 16 = m by omega]
    apply Prod.ext
    · exact pushWin_eq_stepForwardWin (advanceWin m seed)
    · rw [hw]; rfl

private theorem evalSchedRounds_cost (coeff1 coeff2 : Nat → Word) (m : Nat)
    (win1 win2 : Vector Word 16) (s1 s2 : State) :
    (evalSchedRounds coeff1 m win1 s1).cost = (evalSchedRounds coeff2 m win2 s2).cost := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [evalSchedRounds, Costed.bind_cost, cSchedStep_cost, cStep_cost, Costed.cPure_cost, ih]

/-- Exact functional correctness of `evalFullCompression` against `ReferenceRoundState.state`
    and Davies–Meyer feed-forward `translateState`. -/
theorem evalFullCompression_val_eq (R : Nat) (hR : 16 ≤ R) (coeff : Nat → Word)
    (iv : State) (seed : Vector Word 16) :
    (evalFullCompression R coeff iv seed).val =
      translateState (state (word seed) coeff iv R) iv := by
  simp only [evalFullCompression, Costed.bind_val, cFeedForward_val,
    show min R 16 = 16 by omega,
    evalSeedRounds_val coeff seed 16 (by decide) iv,
    evalSchedRounds_val coeff seed iv (R - 16),
    show 16 + (R - 16) = R by omega]

/-- Serialize a `State` to 256-bit big-endian SHA-256 digest format. -/
def serializeState (s : State) : BitVec 256 :=
  s.a ++ s.b ++ s.c ++ s.d ++ s.e ++ s.f ++ s.g ++ s.h

/-- Exact agreement of serialized `evalFullCompression` with `SwanBlockModel.feedForward`. -/
theorem evalFullCompression_feedForward_eq (R : Nat) (hR : 16 ≤ R) (coeff : Nat → Word)
    (iv : State) (seed : Vector Word 16) :
    serializeState (evalFullCompression R coeff iv seed).val =
      SwanBlockModel.feedForward iv (state (word seed) coeff iv R) := by
  rw [evalFullCompression_val_eq R hR coeff iv seed]
  rfl

/-- Exact input-independence of `(evalFullCompression R coeff iv seed).cost`:
    the operation count depends ONLY on `R`. -/
theorem evalFullCompression_cost_indep (R : Nat) (coeff1 coeff2 : Nat → Word)
    (iv1 iv2 : State) (seed1 seed2 : Vector Word 16) :
    (evalFullCompression R coeff1 iv1 seed1).cost =
      (evalFullCompression R coeff2 iv2 seed2).cost := by
  simp only [evalFullCompression, Costed.bind_cost, cFeedForward_cost]
  rw [evalSeedRounds_cost coeff1 coeff2 seed1 seed2 (min R 16) iv1 iv2,
      evalSchedRounds_cost coeff1 coeff2 (R - 16) seed1 seed2]

/-! ## Section 3: Executable Cost-Tracked `b = 19, L = 4` Biclique Algorithm -/

/-- One-time biclique setup data (computed once per `2^{22}`-pair biclique). -/
structure B19Setup where
  c1   : Word
  base : Vector Word 15
  deriving DecidableEq, Repr

/-- Per-`u` precomputed data (computed `2^{11} = 2048` times per biclique). -/
structure PrecompU where
  s38_u   : State
  wu36    : Word
  wu37    : Word
  wu38    : Word
  cu39_43 : Vector Word 5   -- slot j (0..4): wu(39+j) - smallSigma1(wu(37+j))
  cu44_51 : Vector Word 8   -- slot j (0..7): smallSigma0(wu(29+j)) + wu(28+j)
  deriving DecidableEq, Repr

/-- Per-`v` precomputed data (computed `2^{11} = 2048` times per biclique). -/
structure PrecompV where
  δv          : Word
  w3_0v       : Word
  w2_base     : Word   -- w_0v 2 + smallSigma0 (w_0v 3)
  w1_base     : Word   -- w_0v 1 + smallSigma0 (w_0v 2)
  s3_f        : Word   -- s3_0v.f
  s3_g        : Word   -- s3_0v.g
  s3_h        : Word   -- s3_0v.h
  sR_c        : Word   -- sR_0v.c
  sR_d        : Word   -- sR_0v.d
  a1_v0       : Word
  a2_const    : Word
  a3_const    : Word
  a4_h0_const : Word   -- a4_const - h0_const
  h2_const    : Word
  h1_const    : Word
  deriving DecidableEq, Repr

/-- Cost-tracked biclique setup computing `c1` and `base = gap4BaseOfFree c1 0 Mv4_b19 free12`. -/
def evalB19Setup (coeff : Nat → Word) (free9 : Vector Word 9) (w13_hi : Word) : Costed B19Setup := do
  let w13_a ← cAnd w13_hi 0xffffff00#32
  let w13_pad ← cOr w13_a 0x00000080#32
  let free12 : Vector Word 12 :=
    #v[free9[0], free9[1], free9[2], free9[3], free9[4],
       free9[5], w13_pad, 0x00000000#32, 0x000003b8#32, free9[6], free9[7], free9[8]]
  let targetE ← cNot (suppS1 Mu4_b19)
  let td ← cSub targetE zeroState.d
  let s1z ← cBigSigma1 zeroState.e
  let chz ← cCh zeroState.e zeroState.f zeroState.g
  let hb1 ← cAdd zeroState.h s1z
  let hb2 ← cAdd hb1 chz
  let hb3 ← cAdd hb2 (coeff 20)
  let c1 ← cSub td hb3
  -- gap4BaseOfFree c1 0#32 Mv4_b19 free12:
  let s1_c1 ← cSmallSigma1 c1
  let b2a ← cSub Mv4_b19 s1_c1
  let b2b ← cSub b2a free12[8]
  let s0_f0 ← cSmallSigma0 free12[0]
  let b2 ← cSub b2b s0_f0
  let s1_0 ← cSmallSigma1 0#32
  let b1a ← cSub 0#32 s1_0
  let b1b ← cSub b1a free12[7]
  let s0_b2 ← cSmallSigma0 b2
  let b1 ← cSub b1b s0_b2
  let s1_f11 ← cSmallSigma1 free12[11]
  let b0a ← cSub c1 s1_f11
  let b0b ← cSub b0a free12[6]
  let s0_b1 ← cSmallSigma0 b1
  let b0 ← cSub b0b s0_b1
  let base : Vector Word 15 :=
    #v[b0, b1, b2, free12[0], free12[1], free12[2], free12[3], free12[4], free12[5],
       free12[6], free12[7], free12[8], free12[9], free12[10], free12[11]]
  Costed.pure ⟨c1, base⟩

/-- Advance a 16-word schedule window forward by `n` steps in `Costed`. -/
def cAdvanceWin : Nat → Vector Word 16 → Costed (Vector Word 16)
  | 0, win => Costed.pure win
  | n + 1, win => do
      let win' ← cAdvanceWin n win
      let w ← cSchedStep win'[14] win'[9] win'[1] win'[0]
      Costed.pure (pushWin win' w)

/-- Advance a 16-word window (starting at `start - 16`) and compress `n` rounds in `Costed`. -/
def cAdvanceAndStep (coeff : Nat → Word) (start : Nat) :
    Nat → Vector Word 16 → State → Costed (Vector Word 16 × State)
  | 0, win, s => Costed.pure (win, s)
  | n + 1, win, s => do
      let (win', s') ← cAdvanceAndStep coeff start n win s
      let w ← cSchedStep win'[14] win'[9] win'[1] win'[0]
      let s'' ← cStep (coeff (start + n)) w s'
      Costed.pure (pushWin win' w, s'')

/-- Rewind a 16-word schedule window backward by `n` steps in `Costed`. -/
def cRewindWin : Nat → Vector Word 16 → Costed (Vector Word 16)
  | 0, win => Costed.pure win
  | n + 1, win => do
      let w ← cBackSchedStep win[15] win[13] win[8] win[0]
      cRewindWin n (pushBackWin win w)

/-- Rewind a compression state backward by `n` rounds in `Costed`. -/
def cRewindState (words coeff : Nat → Word) (start : Nat) : Nat → State → Costed State
  | 0, s => Costed.pure s
  | n + 1, s => do
      let s' ← cUnstep (coeff (start + n)) (words (start + n)) s
      cRewindState words coeff start n s'

/-- Helper computing `wu(39+j) - smallSigma1(wu(37+j)) = wu(32+j) + smallSigma0(wu(24+j)) + wu(23+j)`
    directly from `win22 = wu[22..37]`. -/
def cCu39Entry (win22 : Vector Word 16) (j : Fin 5) : Costed Word := do
  let s0 ← cSmallSigma0 (win22[2 + j.val]'(by omega))
  let t ← cAdd (win22[10 + j.val]'(by omega)) s0
  cAdd t (win22[1 + j.val]'(by omega))

/-- Helper computing `smallSigma0(wu(29+j)) + wu(28+j)` directly from `win22 = wu[22..37]`. -/
def cCu44Entry (win22 : Vector Word 16) (j : Fin 8) : Costed Word := do
  let s0 ← cSmallSigma0 (win22[7 + j.val]'(by omega))
  cAdd s0 (win22[6 + j.val]'(by omega))

/-- Cost-tracked right boundary state `rightState u` (rounds 20, 21, 22). -/
def cRightState (coeff : Nat → Word) (c1 u : Word) : Costed State := do
  let s1_u : State := { zeroState with a := u, e := u }
  let s2_u ← cStep (coeff 20) c1 s1_u
  let s1u ← cSmallSigma1 u
  let w21_u ← cAdd 0#32 s1u
  let s3_u ← cStep (coeff 21) w21_u s2_u
  cStep (coeff 22) Mv4_b19 s3_u

/-- Cost-tracked assembly of `PrecompU` from `win22 = wu[22..37]` and `s38_u`. -/
def buildPrecompU (win22 : Vector Word 16) (s38_u : State) : Costed PrecompU := do
  let wu38 ← cSchedStep win22[14] win22[9] win22[1] win22[0]
  let c39 ← cCu39Entry win22 ⟨0, by decide⟩
  let c40 ← cCu39Entry win22 ⟨1, by decide⟩
  let c41 ← cCu39Entry win22 ⟨2, by decide⟩
  let c42 ← cCu39Entry win22 ⟨3, by decide⟩
  let c43 ← cCu39Entry win22 ⟨4, by decide⟩
  let c44 ← cCu44Entry win22 ⟨0, by decide⟩
  let c45 ← cCu44Entry win22 ⟨1, by decide⟩
  let c46 ← cCu44Entry win22 ⟨2, by decide⟩
  let c47 ← cCu44Entry win22 ⟨3, by decide⟩
  let c48 ← cCu44Entry win22 ⟨4, by decide⟩
  let c49 ← cCu44Entry win22 ⟨5, by decide⟩
  let c50 ← cCu44Entry win22 ⟨6, by decide⟩
  let c51 ← cCu44Entry win22 ⟨7, by decide⟩
  Costed.pure
    { s38_u := s38_u
      wu36 := win22[14]
      wu37 := win22[15]
      wu38 := wu38
      cu39_43 := #v[c39, c40, c41, c42, c43]
      cu44_51 := #v[c44, c45, c46, c47, c48, c49, c50, c51] }

/-- Cost-tracked per-`u` precomputation (`2^{11}` executions per biclique). -/
def evalB19PrecompU (coeff : Nat → Word) (base : Vector Word 15) (c1 u : Word) :
    Costed PrecompU := do
  let rightS ← cRightState coeff c1 u
  let win7 ← cAdvanceWin 3 (base.push u)
  let (win22, s38_u) ← cAdvanceAndStep coeff 23 15 win7 rightS
  buildPrecompU win22 s38_u

/-- Cost-tracked construction of `win13_v = gapWin wu0 13 v` from `win13_0`. -/
def cMakeWin13V (win13_0 : Vector Word 16) (v : Word) : Costed (Vector Word 16) := do
  let w13_v ← cAdd win13_0[0] v
  let w22_v ← cSub win13_0[9] v
  Costed.pure (Vector.ofFn fun i : Fin 16 =>
    if i.val = 0 then w13_v else if i.val = 9 then w22_v else win13_0[i.val])

/-- Cost-tracked left boundary state `leftState v`. -/
def cLeftState (coeff : Nat → Word) (v : Word) : Costed State := do
  let s1v ← cBigSigma1 v
  let lh_t ← cAdd s1v (coeff 19)
  let lh ← cSub 0#32 lh_t
  Costed.pure ⟨0#32, 0#32, 0#32, 0#32, v, 0#32, 0#32, lh⟩

/-- Register lookup helper for `w_0v[0..18]` from `win0_v = w_0v[0..15]` and `win13_v = w_0v[13..28]`. -/
def w0vLookup (win0_v win13_v : Vector Word 16) (k : Nat) : Word :=
  if h : k < 16 then win0_v[k]
  else if h2 : k - 13 < 16 then win13_v[k - 13]
  else 0#32

/-- Cost-tracked assembly of `PrecompV` from `win0_v = w_0v[0..15]` and `s3_0v`. -/
def buildPrecompV (coeff : Nat → Word) (target : State) (v : Word)
    (win0_v : Vector Word 16) (s3_0v : State) : Costed PrecompV := do
  let s2_0v ← cUnstep (coeff 2) win0_v[2] s3_0v
  let s1_0v ← cUnstep (coeff 1) win0_v[1] s2_0v
  let s0_0v ← cUnstep (coeff 0) win0_v[0] s1_0v
  let sR_0v ← cRemoveOffset target s0_0v
  let mvSub ← cSub Mv4_b19 v
  let s0_mvSub ← cSmallSigma0 mvSub
  let s0_mv ← cSmallSigma0 Mv4_b19
  let δv ← cSub s0_mvSub s0_mv
  let a1_t1 ← cSub sR_0v.e sR_0v.a
  let a1_t2 ← cTemp2 sR_0v.b sR_0v.c sR_0v.d
  let a1_v0 ← cAdd a1_t1 a1_t2
  let a2_t1 ← cSub target.f sR_0v.b
  let a2_s0 ← cBigSigma0 sR_0v.c
  let a2_const ← cAdd a2_t1 a2_s0
  let a3_t1 ← cSub target.g sR_0v.c
  let a3_s0 ← cBigSigma0 sR_0v.d
  let a3_const ← cAdd a3_t1 a3_s0
  let a4_const ← cSub target.h sR_0v.d
  let s0_w3 ← cSmallSigma0 win0_v[3]
  let s0_w2 ← cSmallSigma0 win0_v[2]
  let s0_w1 ← cSmallSigma0 win0_v[1]
  let w2_base ← cAdd win0_v[2] s0_w3
  let w1_base ← cAdd win0_v[1] s0_w2
  let t2_2 ← cTemp2 s3_0v.b s3_0v.c s3_0v.d
  let t1_2 ← cSub s3_0v.a t2_2
  let s1_f3 ← cBigSigma1 s3_0v.f
  let h2_a ← cAdd s1_f3 (coeff 2)
  let h2_b ← cAdd h2_a win0_v[2]
  let h2_c ← cAdd h2_b s0_w3
  let h2_const ← cSub t1_2 h2_c
  let t2_1 ← cTemp2 s2_0v.b s2_0v.c s2_0v.d
  let t1_1 ← cSub s2_0v.a t2_1
  let s1_g3 ← cBigSigma1 s3_0v.g
  let h1_a ← cAdd s1_g3 (coeff 1)
  let h1_b ← cAdd h1_a win0_v[1]
  let h1_c ← cAdd h1_b s0_w2
  let h1_const ← cSub t1_1 h1_c
  let t2_0 ← cTemp2 s1_0v.b s1_0v.c s1_0v.d
  let t1_0 ← cSub s1_0v.a t2_0
  let h0_a ← cAdd (coeff 0) win0_v[0]
  let h0_b ← cAdd h0_a s0_w1
  let h0_const ← cSub t1_0 h0_b
  let a4_h0_const ← cSub a4_const h0_const
  Costed.pure
    { δv := δv
      w3_0v := win0_v[3]
      w2_base := w2_base
      w1_base := w1_base
      s3_f := s3_0v.f
      s3_g := s3_0v.g
      s3_h := s3_0v.h
      sR_c := sR_0v.c
      sR_d := sR_0v.d
      a1_v0 := a1_v0
      a2_const := a2_const
      a3_const := a3_const
      a4_h0_const := a4_h0_const
      h2_const := h2_const
      h1_const := h1_const }

/-- Cost-tracked per-`v` precomputation (`2^{11}` executions per biclique). -/
def evalB19PrecompV (coeff : Nat → Word) (base : Vector Word 15) (target : State) (v : Word) :
    Costed PrecompV := do
  let win13_0 ← cAdvanceWin 9 (base.push 0#32)
  let win13_v ← cMakeWin13V win13_0 v
  let win0_v ← cRewindWin 13 win13_v
  let leftS ← cLeftState coeff v
  let s3_0v ← cRewindState (w0vLookup win0_v win13_v) coeff 3 16 leftS
  buildPrecompV coeff target v win0_v s3_0v

/-- Compute the schedule word `W[38 + k]` in the inner `(u, v)` forward loop using
    zero-`smallSigma0` updates for `38..51` (`k = 0..13`) and full `cSchedStep` for `52+` (`k ≥ 14`). -/
def cB19FwdWord (pu : PrecompU) (v : Word) (k : Nat) (win : Vector Word 16) : Costed Word :=
  if k = 0 then
    cSub pu.wu38 v
  else if h1 : k ≤ 5 then
    do
      let s1 ← cSmallSigma1 win[14]
      cAdd (pu.cu39_43[k - 1]'(by omega)) s1
  else if h2 : k ≤ 13 then
    do
      let s1 ← cSmallSigma1 win[14]
      let t ← cAdd (pu.cu44_51[k - 6]'(by omega)) s1
      cAdd t win[9]
  else
    cSchedStep win[14] win[9] win[1] win[0]

/-- Execute `m` forward rounds starting at round `38` with exact cost-tracked schedule updates. -/
def evalB19FwdLoop (coeff : Nat → Word) (pu : PrecompU) (v : Word) :
    Nat → Vector Word 16 → State → Costed (Vector Word 16 × State)
  | 0, win, s => Costed.pure (win, s)
  | m + 1, win, s => do
      let (win', s') ← evalB19FwdLoop coeff pu v m win s
      let w ← cB19FwdWord pu v m win'
      let s'' ← cStep (coeff (38 + m)) w s'
      Costed.pure (pushWin win' w, s'')

/-- Cost-tracked inner `(u, v)` test (`2^{22}` executions per biclique):
    computes `s38_uv`, `W[37]`, runs `R - 45` forward rounds (`38 .. R - 8`),
    evaluates exact algebraic `bwdA4`, and compares `fwdA == bwdA4`. -/
def evalB19Pair (R : Nat) (coeff : Nat → Word) (pu : PrecompU) (pv : PrecompV) (u v : Word) :
    Costed Bool := do
  -- 1. State shift s38_uv and w37 = wu37 + δv:
  let a38 ← cAdd pu.s38_u.a pv.δv
  let e38 ← cAdd pu.s38_u.e pv.δv
  let s38_uv : State := { pu.s38_u with a := a38, e := e38 }
  let w37 ← cAdd pu.wu37 pv.δv
  let win0 : Vector Word 16 :=
    #v[0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32,
       0#32, 0#32, 0#32, 0#32, 0#32, 0#32, pu.wu36, w37]
  -- 2. R - 45 forward rounds (38 .. R - 8):
  let (_, sFwd) ← evalB19FwdLoop coeff pu v (R - 45) win0 s38_uv
  -- 3. Exact algebraic bwdA4 (3 Ch + 3 Maj + 3 s0 + 1 Σ₁ + 1 Σ₀):
  let w3_uv ← cAdd pv.w3_0v u
  let s0_w3 ← cSmallSigma0 w3_uv
  let w2_uv ← cSub pv.w2_base s0_w3
  let s0_w2 ← cSmallSigma0 w2_uv
  let w1_uv ← cSub pv.w1_base s0_w2
  let s0_w1 ← cSmallSigma0 w1_uv
  let g2_uv ← cSub pv.s3_h u
  let ch2 ← cCh pv.s3_f pv.s3_g g2_uv
  let h2_t ← cSub pv.h2_const ch2
  let h2_uv ← cAdd h2_t s0_w3
  let ch1 ← cCh pv.s3_g g2_uv h2_uv
  let h1_t ← cSub pv.h1_const ch1
  let h1_uv ← cAdd h1_t s0_w2
  let S1_g2 ← cBigSigma1 g2_uv
  let ch0 ← cCh g2_uv h2_uv h1_uv
  let a1_uv ← cAdd pv.a1_v0 u
  let maj2 ← cMaj pv.sR_c pv.sR_d a1_uv
  let a2_t ← cSub pv.a2_const h2_uv
  let a2_uv ← cAdd a2_t maj2
  let maj3 ← cMaj pv.sR_d a1_uv a2_uv
  let a3_t ← cSub pv.a3_const h1_uv
  let a3_uv ← cAdd a3_t maj3
  let S0_a1 ← cBigSigma0 a1_uv
  let maj4 ← cMaj a1_uv a2_uv a3_uv
  let b0 ← cAdd pv.a4_h0_const S1_g2
  let b1 ← cAdd b0 ch0
  let b2 ← cSub b1 s0_w1
  let b3 ← cAdd b2 S0_a1
  let bwdA4_val ← cAdd b3 maj4
  -- 4. 32-bit exact filter comparison:
  cEq sFwd.a bwdA4_val

/-! ### Cost-Independence Theorems for `evalB19Setup`, `evalB19PrecompU`, `evalB19PrecompV`, `evalB19Pair` -/

private theorem cAdvanceWin_cost (n : Nat) (win : Vector Word 16) :
    (cAdvanceWin n win).cost = (cAdvanceWin n (Vector.replicate 16 0#32)).cost := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cAdvanceWin, Costed.bind_cost, cSchedStep_cost, Costed.cPure_cost, ih]

private theorem cAdvanceAndStep_cost (coeff : Nat → Word) (start n : Nat)
    (win : Vector Word 16) (s : State) :
    (cAdvanceAndStep coeff start n win s).cost =
      (cAdvanceAndStep (fun _ => 0#32) 0 n (Vector.replicate 16 0#32) zeroState).cost := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cAdvanceAndStep, Costed.bind_cost, cSchedStep_cost, cStep_cost, Costed.cPure_cost, ih]

private theorem cRewindWin_cost (n : Nat) (win : Vector Word 16) :
    (cRewindWin n win).cost = (cRewindWin n (Vector.replicate 16 0#32)).cost := by
  induction n generalizing win with
  | zero => rfl
  | succ n ih =>
    simp only [cRewindWin, Costed.bind_cost, cBackSchedStep_cost]
    rw [ih (pushBackWin win _), ih (pushBackWin (Vector.replicate 16 0#32) _)]

private theorem cRewindState_cost (w c : Nat → Word) (start n : Nat) (s : State) :
    (cRewindState w c start n s).cost =
      (cRewindState (fun _ => 0#32) (fun _ => 0#32) 0 n zeroState).cost := by
  induction n generalizing w c start s with
  | zero => rfl
  | succ n ih =>
    simp only [cRewindState, Costed.bind_cost, cUnstep_cost]
    congr 1
    exact (ih w c start _).trans (ih (fun _ => 0#32) (fun _ => 0#32) 0 _).symm

@[simp] private theorem cCu39Entry_cost (win : Vector Word 16) (j : Fin 5) :
    (cCu39Entry win j).cost = ⟨2, 0, 2, 0, 3, 0⟩ := rfl

@[simp] private theorem cCu44Entry_cost (win : Vector Word 16) (j : Fin 8) :
    (cCu44Entry win j).cost = ⟨1, 0, 2, 0, 3, 0⟩ := rfl

private theorem cB19FwdWord_cost (pu1 pu2 : PrecompU) (v1 v2 : Word) (k : Nat)
    (win1 win2 : Vector Word 16) :
    (cB19FwdWord pu1 v1 k win1).cost = (cB19FwdWord pu2 v2 k win2).cost := by
  unfold cB19FwdWord
  split
  · rfl
  · split
    · simp only [Costed.bind_cost, cSmallSigma1_cost, cAdd]
    · split
      · simp only [Costed.bind_cost, cSmallSigma1_cost, cAdd]
      · simp only [cSchedStep_cost]

private theorem evalB19FwdLoop_cost (coeff1 coeff2 : Nat → Word) (pu1 pu2 : PrecompU)
    (v1 v2 : Word) (m : Nat) (win1 win2 : Vector Word 16) (s1 s2 : State) :
    (evalB19FwdLoop coeff1 pu1 v1 m win1 s1).cost =
      (evalB19FwdLoop coeff2 pu2 v2 m win2 s2).cost := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [evalB19FwdLoop, Costed.bind_cost, cStep_cost, Costed.cPure_cost, ih]
    rw [cB19FwdWord_cost pu1 pu2 v1 v2 m]

theorem evalB19Setup_cost_indep (coeff1 coeff2 : Nat → Word) (f1 f2 : Vector Word 9)
    (w1 w2 : Word) :
    (evalB19Setup coeff1 f1 w1).cost = (evalB19Setup coeff2 f2 w2).cost := by
  simp only [evalB19Setup, Costed.bind_cost, Costed.cPure_cost,
    cAnd, cOr, cNot, cSub, cAdd, cBigSigma1_cost, cCh_cost, cSmallSigma1_cost, cSmallSigma0_cost]

@[simp] private theorem cRightState_cost (coeff : Nat → Word) (c1 u : Word) :
    (cRightState coeff c1 u).cost =
      (cRightState (fun _ => 0#32) 0#32 0#32).cost := by
  simp only [cRightState, Costed.bind_cost, cStep_cost, cSmallSigma1_cost, cAdd]

@[simp] private theorem buildPrecompU_cost (win22 : Vector Word 16) (s38_u : State) :
    (buildPrecompU win22 s38_u).cost =
      (buildPrecompU (Vector.replicate 16 0#32) zeroState).cost := by
  simp only [buildPrecompU, Costed.bind_cost, Costed.cPure_cost, cSchedStep_cost,
    cCu39Entry_cost, cCu44Entry_cost]

@[simp] private theorem cMakeWin13V_cost (win13_0 : Vector Word 16) (v : Word) :
    (cMakeWin13V win13_0 v).cost = ⟨2, 0, 0, 0, 0, 0⟩ := rfl

@[simp] private theorem cLeftState_cost (coeff : Nat → Word) (v : Word) :
    (cLeftState coeff v).cost = ⟨2, 0, 2, 0, 3, 0⟩ := rfl

@[simp] private theorem buildPrecompV_cost (coeff : Nat → Word) (target : State) (v : Word)
    (win0_v : Vector Word 16) (s3_0v : State) :
    (buildPrecompV coeff target v win0_v s3_0v).cost =
      (buildPrecompV (fun _ => 0#32) zeroState 0#32 (Vector.replicate 16 0#32) zeroState).cost := by
  simp only [buildPrecompV, Costed.bind_cost, Costed.cPure_cost, cAdd, cSub,
    cUnstep_cost, cRemoveOffset_cost, cSmallSigma0_cost, cTemp2_cost, cBigSigma0_cost, cBigSigma1_cost]

theorem evalB19PrecompU_cost_indep (coeff1 coeff2 : Nat → Word)
    (base1 base2 : Vector Word 15) (c1 c2 u1 u2 : Word) :
    (evalB19PrecompU coeff1 base1 c1 u1).cost = (evalB19PrecompU coeff2 base2 c2 u2).cost := by
  simp only [evalB19PrecompU, Costed.bind_cost, cRightState_cost, cAdvanceWin_cost,
    cAdvanceAndStep_cost, buildPrecompU_cost]

theorem evalB19PrecompV_cost_indep (coeff1 coeff2 : Nat → Word)
    (base1 base2 : Vector Word 15) (t1 t2 : State) (v1 v2 : Word) :
    (evalB19PrecompV coeff1 base1 t1 v1).cost = (evalB19PrecompV coeff2 base2 t2 v2).cost := by
  simp only [evalB19PrecompV, Costed.bind_cost, cAdvanceWin_cost, cMakeWin13V_cost,
    cRewindWin_cost, cLeftState_cost, cRewindState_cost, buildPrecompV_cost]

theorem evalB19Pair_cost_indep (R : Nat) (coeff1 coeff2 : Nat → Word)
    (pu1 pu2 : PrecompU) (pv1 pv2 : PrecompV) (u1 u2 v1 v2 : Word) :
    (evalB19Pair R coeff1 pu1 pv1 u1 v1).cost = (evalB19Pair R coeff2 pu2 pv2 u2 v2).cost := by
  simp only [evalB19Pair, Costed.bind_cost, cAdd, cSub, cEq,
    cSmallSigma0_cost, cBigSigma1_cost, cBigSigma0_cost, cCh_cost, cMaj_cost]
  rw [evalB19FwdLoop_cost coeff1 coeff2 pu1 pu2 v1 v2 (R - 45)]

/-! ### Exact Functional Correctness & 100% Completeness of `evalB19Pair` -/

private theorem advanceWin_add (m n : Nat) (win : Vector Word 16) :
    advanceWin n (advanceWin m win) = advanceWin (m + n) win := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ]
    change stepForwardWin (advanceWin n (advanceWin m win)) = stepForwardWin (advanceWin (m + n) win)
    rw [ih]

private theorem advanceWin_seedOfMid (m : Nat) (win : Vector Word 16) :
    advanceWin m (seedOfMid m win) = win := by
  apply Vector.ext
  intro i hi
  rw [advanceWin_eq_slice, Vector.getElem_ofFn]
  exact word_seedOfMid_at_mid m win ⟨i, hi⟩

private theorem advanceWin_relWord_getElem (m n : Nat) (win : Vector Word 16)
    (i : Nat) (hi : i < 16) :
    (advanceWin n win)[i] = word (seedOfMid m win) (m + n + i) := by
  have h1 : advanceWin n win = advanceWin (m + n) (seedOfMid m win) := by
    rw [← advanceWin_add, advanceWin_seedOfMid]
  rw [h1, advanceWin_eq_slice, Vector.getElem_ofFn]

private theorem cAdvanceWin_val (n : Nat) (win : Vector Word 16) :
    (cAdvanceWin n win).val = advanceWin n win := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cAdvanceWin, Costed.bind_val, ih, cSchedStep_val, Costed.cPure_val]
    exact pushWin_eq_stepForwardWin (advanceWin n win)

private theorem cAdvanceAndStep_val (coeff : Nat → Word) (seed : Vector Word 16)
    (start n : Nat) (hstart : 16 ≤ start) (s : State) :
    (cAdvanceAndStep coeff start n (advanceWin (start - 16) seed) s).val =
      (advanceWin (start - 16 + n) seed, stateFrom (word seed) coeff s start n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cAdvanceAndStep, Costed.bind_val, ih, cSchedStep_val, cStep_val, Costed.cPure_val]
    have hwin := advanceWin_eq_slice seed (start - 16 + n)
    have h14 : (advanceWin (start - 16 + n) seed)[14] = word seed (start + n - 2) := by
      rw [hwin]; simp only [Vector.getElem_ofFn]; congr 1; omega
    have h9 : (advanceWin (start - 16 + n) seed)[9] = word seed (start + n - 7) := by
      rw [hwin]; simp only [Vector.getElem_ofFn]; congr 1; omega
    have h1 : (advanceWin (start - 16 + n) seed)[1] = word seed (start + n - 15) := by
      rw [hwin]; simp only [Vector.getElem_ofFn]; congr 1; omega
    have h0 : (advanceWin (start - 16 + n) seed)[0] = word seed (start + n - 16) := by
      rw [hwin]; simp only [Vector.getElem_ofFn]; congr 1; omega
    have hw : smallSigma1 (advanceWin (start - 16 + n) seed)[14] +
        (advanceWin (start - 16 + n) seed)[9] +
        smallSigma0 (advanceWin (start - 16 + n) seed)[1] +
        (advanceWin (start - 16 + n) seed)[0] = word seed (start + n) := by
      rw [h14, h9, h1, h0, word_step seed (start + n) (by omega)]
    apply Prod.ext
    · rw [Nat.add_succ]
      exact pushWin_eq_stepForwardWin (advanceWin (start - 16 + n) seed)
    · rw [hw]; rfl

private theorem pushBackWin_eq_backStep (win : Vector Word 16) :
    pushBackWin win (win[15] - (smallSigma1 win[13] + win[8] + smallSigma0 win[0])) =
      Step64MeetSplit.backStep win := rfl

private theorem cRewindWin_val (n : Nat) (win : Vector Word 16) :
    (cRewindWin n win).val = seedOfMid n win := by
  induction n generalizing win with
  | zero => rfl
  | succ n ih =>
    simp only [cRewindWin, Costed.bind_val, cBackSchedStep_val]
    rw [pushBackWin_eq_backStep, ih]
    rfl

private theorem cRewindState_val (words coeff : Nat → Word) (start n : Nat) (s : State) :
    (cRewindState words coeff start n s).val = rewind words coeff start n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [cRewindState, Costed.bind_val, cUnstep_val]
    exact ih (unstep (coeff (start + n)) (words (start + n)) s)

private theorem stateFrom_agree_local (w1 w2 coeff : Nat → Word) (s : State) (start n : Nat)
    (h : ∀ i, i < n → w1 (start + i) = w2 (start + i)) :
    stateFrom w1 coeff s start n = stateFrom w2 coeff s start n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step (coeff (start + n)) (w1 (start + n)) (stateFrom w1 coeff s start n) =
      step (coeff (start + n)) (w2 (start + n)) (stateFrom w2 coeff s start n)
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem rewind_agree_local (w1 w2 coeff : Nat → Word) (start n : Nat) (s : State)
    (h : ∀ i, i < n → w1 (start + i) = w2 (start + i)) :
    rewind w1 coeff start n s = rewind w2 coeff start n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [rewind]
    rw [h n (by omega)]
    exact ih _ (fun i hi => h i (by omega))

private theorem uStream_cu39_eq (base : Vector Word 15) (u : Word) (j : Nat) (hj : j < 5) :
    let wu := uStream base 19 u
    wu (32 + j) + smallSigma0 (wu (24 + j)) + wu (23 + j) =
      wu (39 + j) - smallSigma1 (wu (37 + j)) := by
  intro wu
  have hst : wu (39 + j) = smallSigma1 (wu (37 + j)) + wu (32 + j) +
      smallSigma0 (wu (24 + j)) + wu (23 + j) := by
    change word _ (39 + j) = _
    rw [word_step _ (39 + j) (by omega)]
    simp only [show 39 + j - 2 = 37 + j by omega, show 39 + j - 7 = 32 + j by omega,
      show 39 + j - 15 = 24 + j by omega, show 39 + j - 16 = 23 + j by omega]
    rfl
  rw [hst]
  simp only [BitVec.sub_eq_add_neg]
  calc wu (32 + j) + smallSigma0 (wu (24 + j)) + wu (23 + j) =
        (smallSigma1 (wu (37 + j)) + -smallSigma1 (wu (37 + j))) +
          wu (32 + j) + smallSigma0 (wu (24 + j)) + wu (23 + j) := by
            rw [BitVec.add_right_neg, BitVec.zero_add]
    _ = _ := by ac_rfl

private theorem evalB19Setup_val_spec (coeff : Nat → Word) (free9 : Vector Word 9) (w13_hi : Word) :
    let w13_pad : Word := (w13_hi &&& 0xffffff00#32) ||| 0x00000080#32
    let free12 : Vector Word 12 := #v[free9[0], free9[1], free9[2], free9[3], free9[4],
      free9[5], w13_pad, 0x00000000#32, 0x000003b8#32, free9[6], free9[7], free9[8]]
    let c1 := wordForE (coeff 20) zeroState (~~~ suppS1 Mu4_b19)
    let base := gap4BaseOfFree c1 0#32 Mv4_b19 free12
    (evalB19Setup coeff free9 w13_hi).val = ⟨c1, base⟩ := rfl

private theorem b19_uStream_22_eq_Mv (coeff : Nat → Word) (free9 : Vector Word 9) (w13_hi : Word)
    (u : Word) :
    let st := (evalB19Setup coeff free9 w13_hi).val
    uStream st.base 19 u 22 = Mv4_b19 := by
  intro st
  have hw22_0 : uStream st.base 19 0#32 22 = Mv4_b19 := by
    have hstep := word_step (seedOfMid 4 (st.base.push 0#32)) 22 (by decide)
    have hstep20 := word_step (seedOfMid 4 (st.base.push 0#32)) 20 (by decide)
    have hat (i : Nat) (hi : i < 15) :
        word (seedOfMid 4 (st.base.push 0#32)) (4 + i) = st.base[i] := by
      have h := word_seedOfMid_at_mid 4 (st.base.push 0#32) ⟨i, by omega⟩
      exact h.trans (Vector.getElem_push_lt hi)
    have h20 : word (seedOfMid 4 (st.base.push 0#32)) 20 = st.c1 := by
      rw [hstep20]
      change smallSigma1 (word (seedOfMid 4 (st.base.push 0#32)) (4 + 14)) +
        word (seedOfMid 4 (st.base.push 0#32)) (4 + 9) +
        smallSigma0 (word (seedOfMid 4 (st.base.push 0#32)) (4 + 1)) +
        word (seedOfMid 4 (st.base.push 0#32)) (4 + 0) = st.c1
      rw [hat 14 (by decide), hat 9 (by decide), hat 1 (by decide), hat 0 (by decide)]
      dsimp only [st, evalB19Setup, Costed.bind_val, Costed.cPure_val, cAnd, cOr, cNot,
        cSub, cAdd, cBigSigma1_val, cCh_val, cSmallSigma1_val, cSmallSigma0_val]
      simp only [BitVec.sub_eq_add_neg]
      let c1v := (~~~suppS1 Mu4_b19 + -zeroState.d) +
        -(zeroState.h + bigSigma1 zeroState.e + choose zeroState.e zeroState.f zeroState.g + coeff 20)
      let x := smallSigma0 (0#32 + -smallSigma1 0#32 + -0x00000000#32 +
        -smallSigma0 (Mv4_b19 + -smallSigma1 c1v + -0x000003b8#32 + -smallSigma0 free9[0]))
      change smallSigma1 free9[8] + ((w13_hi &&& 0xffffff00#32) ||| 0x00000080#32) + x +
        (c1v + -smallSigma1 free9[8] + -((w13_hi &&& 0xffffff00#32) ||| 0x00000080#32) + -x) = c1v
      calc _ = c1v + (smallSigma1 free9[8] + -smallSigma1 free9[8]) +
            (((w13_hi &&& 0xffffff00#32) ||| 0x00000080#32) +
              -((w13_hi &&& 0xffffff00#32) ||| 0x00000080#32)) + (x + -x) := by ac_rfl
        _ = c1v := by simp [BitVec.add_right_neg]
    change word (seedOfMid 4 (st.base.push 0#32)) 22 = Mv4_b19
    rw [hstep]
    change smallSigma1 (word (seedOfMid 4 (st.base.push 0#32)) 20) +
      word (seedOfMid 4 (st.base.push 0#32)) (4 + 11) +
      smallSigma0 (word (seedOfMid 4 (st.base.push 0#32)) (4 + 3)) +
      word (seedOfMid 4 (st.base.push 0#32)) (4 + 2) = Mv4_b19
    rw [h20, hat 11 (by decide), hat 3 (by decide), hat 2 (by decide)]
    dsimp only [st, evalB19Setup, Costed.bind_val, Costed.cPure_val, cAnd, cOr, cNot,
      cSub, cAdd, cBigSigma1_val, cCh_val, cSmallSigma1_val, cSmallSigma0_val]
    simp only [BitVec.sub_eq_add_neg]
    let c1v := (~~~suppS1 Mu4_b19 + -zeroState.d) +
      -(zeroState.h + bigSigma1 zeroState.e + choose zeroState.e zeroState.f zeroState.g + coeff 20)
    change smallSigma1 c1v + 0x000003b8#32 + smallSigma0 free9[0] +
      (Mv4_b19 + -smallSigma1 c1v + -0x000003b8#32 + -smallSigma0 free9[0]) = Mv4_b19
    calc _ = Mv4_b19 + (smallSigma1 c1v + -smallSigma1 c1v) +
          (0x000003b8#32 + -0x000003b8#32) + (smallSigma0 free9[0] + -smallSigma0 free9[0]) := by ac_rfl
      _ = Mv4_b19 := by simp [BitVec.add_right_neg]
  have hindep : uStream st.base 19 u 22 = uStream st.base 19 0#32 22 := by
    have hat (u' : Word) (i : Nat) (hi : i < 15) :
        uStream st.base 19 u' (4 + i) = st.base[i] := by
      have h := word_seedOfMid_at_mid 4 (st.base.push u') ⟨i, by omega⟩
      exact h.trans (Vector.getElem_push_lt hi)
    have h20 : uStream st.base 19 u 20 = uStream st.base 19 0#32 20 := by
      change word _ 20 = word _ 20
      rw [word_step _ 20 (by decide), word_step _ 20 (by decide)]
      change smallSigma1 (uStream st.base 19 u (4 + 14)) + uStream st.base 19 u (4 + 9) +
        smallSigma0 (uStream st.base 19 u (4 + 1)) + uStream st.base 19 u (4 + 0) =
        smallSigma1 (uStream st.base 19 0#32 (4 + 14)) + uStream st.base 19 0#32 (4 + 9) +
        smallSigma0 (uStream st.base 19 0#32 (4 + 1)) + uStream st.base 19 0#32 (4 + 0)
      rw [hat u 14 (by decide), hat u 9 (by decide), hat u 1 (by decide), hat u 0 (by decide),
          hat 0#32 14 (by decide), hat 0#32 9 (by decide), hat 0#32 1 (by decide), hat 0#32 0 (by decide)]
    change word _ 22 = word _ 22
    rw [word_step _ 22 (by decide), word_step _ 22 (by decide)]
    change smallSigma1 (uStream st.base 19 u 20) + uStream st.base 19 u (4 + 11) +
      smallSigma0 (uStream st.base 19 u (4 + 3)) + uStream st.base 19 u (4 + 2) =
      smallSigma1 (uStream st.base 19 0#32 20) + uStream st.base 19 0#32 (4 + 11) +
      smallSigma0 (uStream st.base 19 0#32 (4 + 3)) + uStream st.base 19 0#32 (4 + 2)
    rw [h20, hat u 11 (by decide), hat u 3 (by decide), hat u 2 (by decide),
        hat 0#32 11 (by decide), hat 0#32 3 (by decide), hat 0#32 2 (by decide)]
  exact hindep.trans hw22_0

private theorem evalB19PrecompU_val_spec (coeff : Nat → Word) (base : Vector Word 15)
    (c1 u : Word) :
    let pu := (evalB19PrecompU coeff base c1 u).val
    let wu := uStream base 19 u
    let s1_u : State := { zeroState with a := u, e := u }
    let rightS : State :=
      step (coeff 22) Mv4_b19 (step (coeff 21) (0#32 + smallSigma1 u) (step (coeff 20) c1 s1_u))
    pu.s38_u = stateFrom wu coeff rightS 23 15 ∧
    pu.wu36 = wu 36 ∧
    pu.wu37 = wu 37 ∧
    pu.wu38 = wu 38 ∧
    (∀ j (hj : j < 5), pu.cu39_43[j] = wu (39 + j) - smallSigma1 (wu (37 + j))) ∧
    (∀ j (hj : j < 8), pu.cu44_51[j] = smallSigma0 (wu (29 + j)) + wu (28 + j)) := by
  intro pu wu s1_u rightS
  have hright : (cRightState coeff c1 u).val = rightS := rfl
  have h3 : (cAdvanceWin 3 (base.push u)).val = advanceWin 7 (seedOfMid 4 (base.push u)) :=
    calc (cAdvanceWin 3 (base.push u)).val
        = advanceWin 3 (base.push u) := cAdvanceWin_val 3 (base.push u)
      _ = advanceWin 3 (advanceWin 4 (seedOfMid 4 (base.push u))) :=
          congrArg (advanceWin 3) (advanceWin_seedOfMid 4 (base.push u)).symm
      _ = advanceWin 7 (seedOfMid 4 (base.push u)) := advanceWin_add 4 3 _
  have hstep15 :
      (cAdvanceAndStep coeff 23 15 (cAdvanceWin 3 (base.push u)).val rightS).val =
        (advanceWin 22 (seedOfMid 4 (base.push u)), stateFrom wu coeff rightS 23 15) := by
    rw [h3]
    have h := cAdvanceAndStep_val coeff (seedOfMid 4 (base.push u)) 23 15 (by decide) rightS
    exact h
  have hpu :
      pu = (buildPrecompU (advanceWin 22 (seedOfMid 4 (base.push u)))
             (stateFrom wu coeff rightS 23 15)).val := by
    unfold pu evalB19PrecompU
    simp only [Costed.bind_val, hright, hstep15]
  rw [hpu]
  -- Abstract win22 so buildPrecompU never unfolds advanceWin 22:
  have hwin22 : ∀ i (hi : i < 16),
      (advanceWin 22 (seedOfMid 4 (base.push u)))[i] = wu (22 + i) := by
    intro i hi
    rw [advanceWin_eq_slice, Vector.getElem_ofFn]; rfl
  generalize advanceWin 22 (seedOfMid 4 (base.push u)) = win22 at hwin22 ⊢
  generalize stateFrom wu coeff rightS 23 15 = s38
  refine ⟨rfl, hwin22 14 (by decide), hwin22 15 (by decide), ?_, ?_, ?_⟩
  · change smallSigma1 win22[14] + win22[9] + smallSigma0 win22[1] + win22[0] = wu 38
    rw [hwin22 14 (by decide), hwin22 9 (by decide), hwin22 1 (by decide), hwin22 0 (by decide)]
    change smallSigma1 (wu 36) + wu 31 + smallSigma0 (wu 23) + wu 22 = word _ 38
    rw [word_step _ 38 (by decide)]
    rfl
  · intro j hj
    have h0 : (buildPrecompU win22 s38).val.cu39_43[j] =
        wu (32 + j) + smallSigma0 (wu (24 + j)) + wu (23 + j) := by
      match j, hj with
      | 0, _ => change win22[10] + smallSigma0 win22[2] + win22[1] = _; rw [hwin22 10 (by decide), hwin22 2 (by decide), hwin22 1 (by decide)]
      | 1, _ => change win22[11] + smallSigma0 win22[3] + win22[2] = _; rw [hwin22 11 (by decide), hwin22 3 (by decide), hwin22 2 (by decide)]
      | 2, _ => change win22[12] + smallSigma0 win22[4] + win22[3] = _; rw [hwin22 12 (by decide), hwin22 4 (by decide), hwin22 3 (by decide)]
      | 3, _ => change win22[13] + smallSigma0 win22[5] + win22[4] = _; rw [hwin22 13 (by decide), hwin22 5 (by decide), hwin22 4 (by decide)]
      | 4, _ => change win22[14] + smallSigma0 win22[6] + win22[5] = _; rw [hwin22 14 (by decide), hwin22 6 (by decide), hwin22 5 (by decide)]
    exact h0.trans (uStream_cu39_eq base u j hj)
  · intro j hj
    match j, hj with
    | 0, _ => change smallSigma0 win22[7] + win22[6] = _; rw [hwin22 7 (by decide), hwin22 6 (by decide)]
    | 1, _ => change smallSigma0 win22[8] + win22[7] = _; rw [hwin22 8 (by decide), hwin22 7 (by decide)]
    | 2, _ => change smallSigma0 win22[9] + win22[8] = _; rw [hwin22 9 (by decide), hwin22 8 (by decide)]
    | 3, _ => change smallSigma0 win22[10] + win22[9] = _; rw [hwin22 10 (by decide), hwin22 9 (by decide)]
    | 4, _ => change smallSigma0 win22[11] + win22[10] = _; rw [hwin22 11 (by decide), hwin22 10 (by decide)]
    | 5, _ => change smallSigma0 win22[12] + win22[11] = _; rw [hwin22 12 (by decide), hwin22 11 (by decide)]
    | 6, _ => change smallSigma0 win22[13] + win22[12] = _; rw [hwin22 13 (by decide), hwin22 12 (by decide)]
    | 7, _ => change smallSigma0 win22[14] + win22[13] = _; rw [hwin22 14 (by decide), hwin22 13 (by decide)]

private theorem evalB19FwdLoop_val_eq (coeff : Nat → Word) (base : Vector Word 15) (u v : Word)
    (pu : PrecompU)
    (hwu36 : pu.wu36 = uStream base 19 u 36)
    (hwu37 : pu.wu37 = uStream base 19 u 37)
    (hwu38 : pu.wu38 = uStream base 19 u 38)
    (hcu39 : ∀ j (hj : j < 5), pu.cu39_43[j] = uStream base 19 u (39 + j) - smallSigma1 (uStream base 19 u (37 + j)))
    (hcu44 : ∀ j (hj : j < 8), pu.cu44_51[j] = smallSigma0 (uStream base 19 u (29 + j)) + uStream base 19 u (28 + j))
    (hw22_Mv : uStream base 19 u 22 = Mv4_b19) (m : Nat) (s38 : State) :
    let w_uv := gapSched base 19 13 u v
    let δv := smallSigma0 (Mv4_b19 - v) - smallSigma0 Mv4_b19
    let win0 : Vector Word 16 :=
      #v[0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32,
         0#32, 0#32, 0#32, 0#32, 0#32, 0#32, pu.wu36, pu.wu37 + δv]
    let res := (evalB19FwdLoop coeff pu v m win0 s38).val
    (∀ j : Fin 16, 14 ≤ m + j.val → res.1[j.val] = w_uv (22 + m + j.val)) ∧
    res.2 = stateFrom w_uv coeff s38 38 m := by
  intro w_uv δv win0
  let wu := uStream base 19 u
  have hw36 : w_uv 36 = wu 36 := by
    simpa only [show 13 + 23 = 36 by decide] using
      gapSched_v_indep_14 base 19 13 u v 23 (by decide) (by decide)
  have hw37 : w_uv 37 = wu 37 + δv := by
    have h24 := gapSched_sep_right24 base 19 13 u v
    dsimp only at h24
    rw [show 13 + 24 = 37 by decide, hw22_Mv] at h24
    exact h24
  have hsched := b19_zero_s0_schedule_W38_to_W51 base u v
  dsimp only at hsched
  induction m with
  | zero =>
    constructor
    · intro j hj
      have hj14 : j.val = 14 ∨ j.val = 15 := by omega
      rcases hj14 with h14 | h15
      · have hj' : j = ⟨14, by decide⟩ := Fin.ext h14
        subst hj'
        exact hwu36.trans hw36.symm
      · have hj' : j = ⟨15, by decide⟩ := Fin.ext h15
        subst hj'
        change pu.wu37 + δv = w_uv 37
        rw [hwu37]; exact hw37.symm
    · rfl
  | succ m ih =>
    rcases ih with ⟨ih_win, ih_st⟩
    simp only [evalB19FwdLoop, Costed.bind_val, cStep_val, Costed.cPure_val]
    let win' := (evalB19FwdLoop coeff pu v m win0 s38).val.1
    have hw_eq : (cB19FwdWord pu v m win').val = w_uv (38 + m) := by
      unfold cB19FwdWord
      by_cases h0 : m = 0
      · subst h0
        simp only [↓reduceIte, cSub]
        rw [hwu38]; exact hsched.1.symm
      · by_cases h5 : m ≤ 5
        · simp only [h0, ↓reduceIte, h5, ↓reduceDIte, Costed.bind_val, cSmallSigma1_val, cAdd]
          rw [hcu39 (m - 1) (by omega), ih_win ⟨14, by decide⟩ (by dsimp; omega)]
          have hr := hsched.2.1 (38 + m) (by omega) (by omega)
          simpa only [show 39 + (m - 1) = 38 + m by omega, show 37 + (m - 1) = 38 + m - 2 by omega,
            show 22 + m + 14 = 38 + m - 2 by omega] using hr.symm
        · by_cases h13 : m ≤ 13
          · simp only [h0, ↓reduceIte, h5, h13, ↓reduceDIte, Costed.bind_val, cSmallSigma1_val, cAdd]
            rw [hcu44 (m - 6) (by omega), ih_win ⟨14, by decide⟩ (by dsimp; omega),
                ih_win ⟨9, by decide⟩ (by dsimp; omega)]
            have hr := hsched.2.2 (38 + m) (by omega) (by omega)
            simpa only [show 29 + (m - 6) = 38 + m - 15 by omega,
              show 28 + (m - 6) = 38 + m - 16 by omega,
              show 22 + m + 14 = 38 + m - 2 by omega,
              show 22 + m + 9 = 38 + m - 7 by omega] using hr.symm
          · simp only [h0, ↓reduceIte, h5, h13, ↓reduceDIte, cSchedStep_val]
            rw [ih_win ⟨14, by decide⟩ (by dsimp; omega), ih_win ⟨9, by decide⟩ (by dsimp; omega),
                ih_win ⟨1, by decide⟩ (by dsimp; omega), ih_win ⟨0, by decide⟩ (by dsimp; omega)]
            change smallSigma1 (w_uv (22 + m + 14)) + w_uv (22 + m + 9) +
              smallSigma0 (w_uv (22 + m + 1)) + w_uv (22 + m + 0) = word _ (38 + m)
            rw [word_step _ (38 + m) (by omega)]
            simp only [show 38 + m - 2 = 22 + m + 14 by omega,
              show 38 + m - 7 = 22 + m + 9 by omega,
              show 38 + m - 15 = 22 + m + 1 by omega,
              show 38 + m - 16 = 22 + m + 0 by omega]
            rfl
    constructor
    · intro j hj
      simp only [pushWin, Vector.getElem_ofFn]
      by_cases hlt : j.val < 15
      · simp only [hlt, ↓reduceDIte]
        have := ih_win ⟨j.val + 1, by omega⟩ (by dsimp; omega)
        simpa only [show 22 + m + (j.val + 1) = 22 + (m + 1) + j.val by omega] using this
      · have hj15 : j.val = 15 := by omega
        simp only [hlt, ↓reduceDIte]
        rw [hj15, show 22 + (m + 1) + 15 = 38 + m by omega]
        exact hw_eq
    · rw [hw_eq, ih_st]; rfl

private theorem buildPrecompV_val_spec (coeff : Nat → Word) (target : State) (v : Word)
    (win0_v : Vector Word 16) (s3_0v : State) (w0 w1 w2 w3 : Word)
    (hw0 : win0_v[0] = w0) (hw1 : win0_v[1] = w1) (hw2 : win0_v[2] = w2) (hw3 : win0_v[3] = w3) :
    let pv := (buildPrecompV coeff target v win0_v s3_0v).val
    let s2_0v := unstep (coeff 2) w2 s3_0v
    let s1_0v := unstep (coeff 1) w1 s2_0v
    let s0_0v := unstep (coeff 0) w0 s1_0v
    let sR_0v := removeOffset target s0_0v
    let a1_v0 := bwdA1 sR_0v
    let a2_const := target.f - sR_0v.b + bigSigma0 sR_0v.c
    let a3_const := target.g - sR_0v.c + bigSigma0 sR_0v.d
    let a4_const := target.h - sR_0v.d
    let t1_2 := s3_0v.a - temp2 s3_0v.b s3_0v.c s3_0v.d
    let h2_const := t1_2 - (bigSigma1 s3_0v.f + coeff 2 + w2 + smallSigma0 w3)
    let t1_1 := s2_0v.a - temp2 s2_0v.b s2_0v.c s2_0v.d
    let h1_const := t1_1 - (bigSigma1 s3_0v.g + coeff 1 + w1 + smallSigma0 w2)
    let t1_0 := s1_0v.a - temp2 s1_0v.b s1_0v.c s1_0v.d
    let h0_const := t1_0 - (coeff 0 + w0 + smallSigma0 w1)
    pv.δv = smallSigma0 (Mv4_b19 - v) - smallSigma0 Mv4_b19 ∧
    pv.w3_0v = w3 ∧
    pv.w2_base = w2 + smallSigma0 w3 ∧
    pv.w1_base = w1 + smallSigma0 w2 ∧
    pv.s3_f = s3_0v.f ∧ pv.s3_g = s3_0v.g ∧ pv.s3_h = s3_0v.h ∧
    pv.sR_c = sR_0v.c ∧ pv.sR_d = sR_0v.d ∧
    pv.a1_v0 = a1_v0 ∧ pv.a2_const = a2_const ∧ pv.a3_const = a3_const ∧
    pv.a4_h0_const = a4_const - h0_const ∧
    pv.h2_const = h2_const ∧ pv.h1_const = h1_const := by
  unfold buildPrecompV
  simp only [Costed.bind_val, Costed.cPure_val, cAdd, cSub,
    cBigSigma1_val, cBigSigma0_val, cSmallSigma0_val, cTemp2_val, cUnstep_val, cRemoveOffset_val]
  rw [hw0, hw1, hw2, hw3]
  refine ⟨trivial, rfl, rfl, rfl, trivial, trivial, trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalB19PrecompV_eq_build (coeff : Nat → Word) (base : Vector Word 15)
    (target : State) (v : Word) :
    let w_0v := gapSched base 19 13 0#32 v
    let leftS : State := ⟨0#32, 0#32, 0#32, 0#32, v, 0#32, 0#32, 0#32 - (bigSigma1 v + coeff 19)⟩
    (evalB19PrecompV coeff base target v).val =
      (buildPrecompV coeff target v
        (seedOfMid 13 (gapWin (uStream base 19 0#32) 13 v))
        (rewind w_0v coeff 3 16 leftS)).val := by
  intro w_0v leftS
  have hwin13_0 : ∀ i (hi : i < 16),
      (cAdvanceWin 9 (base.push 0#32)).val[i] = uStream base 19 0#32 (13 + i) := by
    intro i hi
    rw [cAdvanceWin_val, advanceWin_relWord_getElem 4 9 (base.push 0#32) i hi]
    rfl
  have hwin13_v_eq : (cMakeWin13V (cAdvanceWin 9 (base.push 0#32)).val v).val =
      gapWin (uStream base 19 0#32) 13 v := by
    apply Vector.ext; intro i hi
    simp only [cMakeWin13V, Costed.bind_val, Costed.cPure_val, cAdd, cSub, gapWin, Vector.getElem_ofFn]
    by_cases h0 : i = 0
    · subst h0; simp only [↓reduceIte, Nat.add_zero, hwin13_0 0 (by decide)]
    · by_cases h9 : i = 9
      · subst h9; simp only [h0, ↓reduceIte, hwin13_0 9 (by decide)]
      · simp only [h0, h9, ↓reduceIte, hwin13_0 i hi]
  have hwin0_v_eq : (cRewindWin 13 (gapWin (uStream base 19 0#32) 13 v)).val =
      seedOfMid 13 (gapWin (uStream base 19 0#32) 13 v) :=
    cRewindWin_val 13 (gapWin (uStream base 19 0#32) 13 v)
  have hw0v_seed : ∀ k (hk : k < 16), (seedOfMid 13 (gapWin (uStream base 19 0#32) 13 v))[k] = w_0v k :=
    fun k hk => (word_seed _ k hk).symm
  have hw0v_fn_eq : ∀ k, k < 19 →
      w0vLookup (seedOfMid 13 (gapWin (uStream base 19 0#32) 13 v))
        (gapWin (uStream base 19 0#32) 13 v) k = w_0v k := by
    intro k hk
    unfold w0vLookup
    by_cases h16 : k < 16
    · simp only [h16, ↓reduceDIte]
      exact hw0v_seed k h16
    · have hk2 : k - 13 < 16 := by omega
      simp only [h16, ↓reduceDIte, hk2]
      have hmid := word_seedOfMid_at_mid 13 (gapWin (uStream base 19 0#32) 13 v) ⟨k - 13, hk2⟩
      rw [show 13 + (k - 13) = k by omega] at hmid
      exact hmid.symm
  have hleft : (cLeftState coeff v).val = leftS := rfl
  have hs3_eq :
      (cRewindState (w0vLookup (seedOfMid 13 (gapWin (uStream base 19 0#32) 13 v))
        (gapWin (uStream base 19 0#32) 13 v)) coeff 3 16 leftS).val =
      rewind w_0v coeff 3 16 leftS := by
    rw [cRewindState_val]
    exact rewind_agree_local _ w_0v coeff 3 16 leftS (fun i hi => hw0v_fn_eq (3 + i) (by omega))
  unfold evalB19PrecompV
  rw [Costed.bind_val, Costed.bind_val, hwin13_v_eq,
      Costed.bind_val, hwin0_v_eq,
      Costed.bind_val, hleft,
      Costed.bind_val, hs3_eq]

private theorem evalB19PrecompV_val_spec (coeff : Nat → Word) (base : Vector Word 15)
    (target : State) (v : Word) :
    let pv := (evalB19PrecompV coeff base target v).val
    let w_0v := gapSched base 19 13 0#32 v
    let leftS : State := ⟨0#32, 0#32, 0#32, 0#32, v, 0#32, 0#32, 0#32 - (bigSigma1 v + coeff 19)⟩
    let s3_0v := rewind w_0v coeff 3 16 leftS
    let s2_0v := unstep (coeff 2) (w_0v 2) s3_0v
    let s1_0v := unstep (coeff 1) (w_0v 1) s2_0v
    let s0_0v := unstep (coeff 0) (w_0v 0) s1_0v
    let sR_0v := removeOffset target s0_0v
    let a1_v0 := bwdA1 sR_0v
    let a2_const := target.f - sR_0v.b + bigSigma0 sR_0v.c
    let a3_const := target.g - sR_0v.c + bigSigma0 sR_0v.d
    let a4_const := target.h - sR_0v.d
    let t1_2 := s3_0v.a - temp2 s3_0v.b s3_0v.c s3_0v.d
    let h2_const := t1_2 - (bigSigma1 s3_0v.f + coeff 2 + w_0v 2 + smallSigma0 (w_0v 3))
    let t1_1 := s2_0v.a - temp2 s2_0v.b s2_0v.c s2_0v.d
    let h1_const := t1_1 - (bigSigma1 s3_0v.g + coeff 1 + w_0v 1 + smallSigma0 (w_0v 2))
    let t1_0 := s1_0v.a - temp2 s1_0v.b s1_0v.c s1_0v.d
    let h0_const := t1_0 - (coeff 0 + w_0v 0 + smallSigma0 (w_0v 1))
    pv.δv = smallSigma0 (Mv4_b19 - v) - smallSigma0 Mv4_b19 ∧
    pv.w3_0v = w_0v 3 ∧
    pv.w2_base = w_0v 2 + smallSigma0 (w_0v 3) ∧
    pv.w1_base = w_0v 1 + smallSigma0 (w_0v 2) ∧
    pv.s3_f = s3_0v.f ∧ pv.s3_g = s3_0v.g ∧ pv.s3_h = s3_0v.h ∧
    pv.sR_c = sR_0v.c ∧ pv.sR_d = sR_0v.d ∧
    pv.a1_v0 = a1_v0 ∧ pv.a2_const = a2_const ∧ pv.a3_const = a3_const ∧
    pv.a4_h0_const = a4_const - h0_const ∧
    pv.h2_const = h2_const ∧ pv.h1_const = h1_const := by
  intro pv w_0v leftS s3_0v s2_0v s1_0v s0_0v sR_0v a1_v0 a2_const a3_const a4_const
        t1_2 h2_const t1_1 h1_const t1_0 h0_const
  have hw0v_seed : ∀ k (hk : k < 16), (seedOfMid 13 (gapWin (uStream base 19 0#32) 13 v))[k] = w_0v k :=
    fun k hk => (word_seed _ k hk).symm
  have hpv : pv = (buildPrecompV coeff target v
      (seedOfMid 13 (gapWin (uStream base 19 0#32) 13 v)) s3_0v).val :=
    evalB19PrecompV_eq_build coeff base target v
  rw [hpv]
  exact buildPrecompV_val_spec coeff target v
    (seedOfMid 13 (gapWin (uStream base 19 0#32) 13 v)) s3_0v
    (w_0v 0) (w_0v 1) (w_0v 2) (w_0v 3)
    (hw0v_seed 0 (by decide)) (hw0v_seed 1 (by decide))
    (hw0v_seed 2 (by decide)) (hw0v_seed 3 (by decide))

private theorem evalB19Pair_val_eq (R : Nat) (coeff : Nat → Word) (pu : PrecompU) (pv : PrecompV)
    (u v : Word) :
    (evalB19Pair R coeff pu pv u v).val =
      let sFwd := (evalB19FwdLoop coeff pu v (R - 45)
        #v[0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32,
           0#32, 0#32, 0#32, 0#32, 0#32, 0#32, pu.wu36, pu.wu37 + pv.δv]
        { pu.s38_u with a := pu.s38_u.a + pv.δv, e := pu.s38_u.e + pv.δv }).val.2
      let s0_w3 := smallSigma0 (pv.w3_0v + u)
      let s0_w2 := smallSigma0 (pv.w2_base - s0_w3)
      let s0_w1 := smallSigma0 (pv.w1_base - s0_w2)
      let g2_uv := pv.s3_h - u
      let h2_uv := pv.h2_const - choose pv.s3_f pv.s3_g g2_uv + s0_w3
      let h1_uv := pv.h1_const - choose pv.s3_g g2_uv h2_uv + s0_w2
      let a1_uv := pv.a1_v0 + u
      let a2_uv := pv.a2_const - h2_uv + majority pv.sR_c pv.sR_d a1_uv
      let a3_uv := pv.a3_const - h1_uv + majority pv.sR_d a1_uv a2_uv
      let bwdA4_val := pv.a4_h0_const + bigSigma1 g2_uv + choose g2_uv h2_uv h1_uv - s0_w1 +
        bigSigma0 a1_uv + majority a1_uv a2_uv a3_uv
      (sFwd.a == bwdA4_val) := by
  unfold evalB19Pair
  simp only [Costed.bind_val, cAdd, cSub, cEq,
    cSmallSigma0_val, cBigSigma1_val, cBigSigma0_val, cCh_val, cMaj_val]

private theorem b19_bwdA4_reassoc (a4 h0 s1 ch s0 S0 mj : Word) :
    a4 - (h0 - s1 - ch + s0) + S0 + mj = (a4 - h0) + s1 + ch - s0 + S0 + mj := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  ac_rfl

/-- **100% Completeness (Zero False Negatives) & Real 119-Byte FIPS 180-4 Padding Theorem
    for the Executable Cost-Tracked `b = 19, L = 4` Biclique Algorithm (`R ≥ 45`)**:
    For EVERY `R ≥ 45` (including `R = 58` and `R = 64`), EVERY `coeff`, `free9`, `w13_hi`,
    `target`, and EVERY pair `(v, u)` in the `2^{11} × 2^{11} = 2^{22}` grid:
    1. `IsFips2BlockPad119 w_uv` holds universally.
    2. If `RingClosed w_uv coeff s0_uv target R`, then the executable cost-tracked filter
       `(evalB19Pair R coeff pu pv u.1 v.1).val` returns `true` with probability 1! -/
theorem evalB19Pair_complete (R : Nat) (hR : 45 ≤ R) (coeff : Nat → Word)
    (free9 : Vector Word 9) (w13_hi : Word) (target : State)
    (v : { v : Word // (v &&& Mv4_b19) = v }) (u : { u : Word // (u &&& Mu4_b19) = u }) :
    let st := (evalB19Setup coeff free9 w13_hi).val
    let pu := (evalB19PrecompU coeff st.base st.c1 u.1).val
    let pv := (evalB19PrecompV coeff st.base target v.1).val
    let grid := productGrid4_b19_fips119 coeff free9 w13_hi
    let w_uv := grid.words v u
    let s0_uv := rewind w_uv coeff 0 19 (grid.leftState v)
    IsFips2BlockPad119 w_uv ∧
    (RingClosed w_uv coeff s0_uv target R →
      (evalB19Pair R coeff pu pv u.1 v.1).val = true) := by
  intro st pu pv grid w_uv s0_uv
  have hmaster := sha256_b19_fips119_partialRecomp_R45_to_R64 coeff R hR free9 w13_hi target v u
  dsimp only at hmaster
  refine ⟨hmaster.1, fun hring => ?_⟩
  have hmatch := hmaster.2 hring
  -- 1. Prove pu.s38_u agrees with s38_u in sha256_b19_fips119_partialRecomp_R45_to_R64:
  have hpu_spec := evalB19PrecompU_val_spec coeff st.base st.c1 u.1
  dsimp only at hpu_spec
  have hs38_u_eq : pu.s38_u =
      stateFrom (grid.words ⟨0#32, by decide⟩ u) coeff (grid.rightState u) 23 15 := by
    rw [hpu_spec.1]
    apply stateFrom_agree_local
    intro i hi
    by_cases h14 : i < 14
    · change uStream st.base 19 u.1 (23 + i) = gapSched st.base 19 13 u.1 0#32 (23 + i)
      simpa only [show 13 + (10 + i) = 23 + i by omega] using
        (gapSched_v_indep_14 st.base 19 13 u.1 0#32 (10 + i) (by omega) (by omega)).symm
    · have hi14 : i = 14 := by omega
      subst hi14
      have h24 := gapSched_sep_right24 st.base 19 13 u.1 0#32
      dsimp only at h24
      rw [show 13 + 24 = 23 + 14 by decide, BitVec.sub_zero, BitVec.sub_self, BitVec.add_zero] at h24
      exact h24.symm
  -- 2. Forward state in evalB19Pair equals (stateFrom w_uv coeff s38_uv 38 (R - 45)):
  let δv := smallSigma0 (Mv4_b19 - v.1) - smallSigma0 Mv4_b19
  have hpv := evalB19PrecompV_val_spec coeff st.base target v.1
  dsimp only at hpv
  rcases hpv with ⟨hδv, hw3, hw2b, hw1b, hs3f, hs3g, hs3h, hsRc, hsRd, ha1, ha2, ha3, ha4h0, hh2, hh1⟩
  let s38_uv : State := { pu.s38_u with a := pu.s38_u.a + δv, e := pu.s38_u.e + δv }
  have hfwd_loop := evalB19FwdLoop_val_eq coeff st.base u.1 v.1 pu
    hpu_spec.2.1 hpu_spec.2.2.1 hpu_spec.2.2.2.1 hpu_spec.2.2.2.2.1 hpu_spec.2.2.2.2.2
    (b19_uStream_22_eq_Mv coeff free9 w13_hi u.1) (R - 45) s38_uv
  dsimp only at hfwd_loop
  have hfwdA :
      (evalB19FwdLoop coeff pu v.1 (R - 45)
        #v[0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32,
           0#32, 0#32, 0#32, 0#32, 0#32, 0#32, pu.wu36, pu.wu37 + pv.δv]
        { pu.s38_u with a := pu.s38_u.a + pv.δv, e := pu.s38_u.e + pv.δv }).val.2.a =
      (stateFrom w_uv coeff
        { stateFrom (grid.words ⟨0#32, by decide⟩ u) coeff (grid.rightState u) 23 15 with
          a := (stateFrom (grid.words ⟨0#32, by decide⟩ u) coeff (grid.rightState u) 23 15).a + δv,
          e := (stateFrom (grid.words ⟨0#32, by decide⟩ u) coeff (grid.rightState u) 23 15).e + δv }
        38 (R - 45)).a := by
    rw [hδv, hfwd_loop.2]
    change (stateFrom w_uv coeff s38_uv 38 (R - 45)).a = _
    simp only [s38_uv, hs38_u_eq]
  -- 3. Conclude (evalB19Pair ...).val = true:
  rw [evalB19Pair_val_eq]
  dsimp only
  rw [beq_iff_eq, hfwdA, hmatch]
  rw [hw3, hw2b, hw1b, hs3f, hs3g, hs3h, hsRc, hsRd, ha1, ha2, ha3, ha4h0, hh2, hh1]
  exact b19_bwdA4_reassoc ..

/-! ## Section 4: Exact `2^{22}` Cardinality (`Fin 2048 ≃ U`, `Fin 2048 ≃ V`) & Pairwise Injectivity -/

/-- Subtypes of valid `u` and `v` offsets in the `b = 19, L = 4` biclique. -/
abbrev USpace := { u : Word // (u &&& Mu4_b19) = u }
abbrev VSpace := { v : Word // (v &&& Mv4_b19) = v }

/-- Exact 32-bit popcount. -/
def popcount32 (w : Word) : Nat :=
  (List.range 32).countP (fun i => w.getLsbD i)

theorem popcount32_Mu4_b19 : popcount32 Mu4_b19 = 11 := by decide
theorem popcount32_Mv4_b19 : popcount32 Mv4_b19 = 11 := by decide

/-- Zero-Mathlib explicit bijection between two types. -/
structure Bijection (α β : Type) where
  toFun     : α → β
  invFun    : β → α
  left_inv  : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/-- Exact active bit positions of `Mu4_b19 = 0xc10e3830` (11 bits). -/
def posMu4_b19 : List (Fin 32) :=
  [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩,
   ⟨17, by decide⟩, ⟨18, by decide⟩, ⟨19, by decide⟩, ⟨24, by decide⟩, ⟨30, by decide⟩, ⟨31, by decide⟩]

/-- Exact active bit positions of `Mv4_b19 = 0x38e1c600` (11 bits, all `≥ 9` → FIPS 180-4 `0x80` preserved). -/
def posMv4_b19 : List (Fin 32) :=
  [⟨9, by decide⟩, ⟨10, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩, ⟨16, by decide⟩,
   ⟨21, by decide⟩, ⟨22, by decide⟩, ⟨23, by decide⟩, ⟨27, by decide⟩, ⟨28, by decide⟩, ⟨29, by decide⟩]

private def bitAt (b : Bool) (p : Nat) : Word :=
  if b then (1#32 : Word) <<< p else 0#32

private def encodeBits : List (Fin 32) → Nat → Word
  | [], _ => 0#32
  | p :: ps, idx => bitAt (idx.testBit 0) p.val ||| encodeBits ps (idx / 2)

private def decodeBits : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * decodeBits bs

private def decodeMask (pos : List (Fin 32)) (w : Word) : Nat :=
  decodeBits (pos.map fun p => w.getLsbD p.val)

private theorem bitAt_getLsbD (b : Bool) (p i : Nat) (hp : p < 32) (hi : i < 32) :
    (bitAt b p).getLsbD i = (b && decide (i = p)) := by
  cases b with
  | false => simp [bitAt]
  | true =>
    simp only [bitAt, ↓reduceIte, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one,
      hi, decide_true, Bool.true_and]
    by_cases h : i = p
    · subst h; simp
    · by_cases hlt : i < p
      · have hne : ¬ (p ≤ i) := by omega
        simp [h, hne]
      · have hsub : i - p ≠ 0 := by omega
        simp [h, hsub]

private theorem decodeBits_lt (bs : List Bool) : decodeBits bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    simp only [decodeBits, List.length_cons, Nat.pow_succ]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

private theorem decodeBits_testBit (bs : List Bool) (k : Nat) :
    (decodeBits bs).testBit k = bs.getD k false := by
  induction bs generalizing k with
  | nil => simp [decodeBits]
  | cons b bs ih =>
    cases k with
    | zero =>
      simp only [decodeBits, Nat.testBit_zero, List.getD_cons_zero]
      cases b <;> simp [Nat.add_mod]
    | succ k =>
      simp only [decodeBits, Nat.testBit_succ, List.getD_cons_succ]
      have hdiv : ((if b then 1 else 0) + 2 * decodeBits bs) / 2 = decodeBits bs := by
        cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
      rw [hdiv, ih k]

private theorem encodeBits_getLsbD_not_mem (pos : List (Fin 32)) (idx : Nat) (i : Fin 32)
    (hnot : i ∉ pos) :
    (encodeBits pos idx).getLsbD i.val = false := by
  induction pos generalizing idx with
  | nil => simp [encodeBits]
  | cons p ps ih =>
    have hne : i.val ≠ p.val := fun h => hnot (Fin.ext h ▸ List.mem_cons_self)
    have hnot' : i ∉ ps := fun h => hnot (List.mem_cons_of_mem p h)
    simp only [encodeBits, BitVec.getLsbD_or, bitAt_getLsbD _ p.val i.val p.isLt i.isLt,
      hne, decide_false, Bool.and_false, Bool.false_or, ih (idx / 2) hnot']

private theorem encodeBits_getLsbD_of_nodup (pos : List (Fin 32)) (hnodup : pos.Nodup)
    (idx : Nat) (k : Nat) (hk : k < pos.length) :
    (encodeBits pos idx).getLsbD pos[k].val = idx.testBit k := by
  induction pos generalizing idx k with
  | nil => cases hk
  | cons p ps ih =>
    have hcons := List.nodup_cons.mp hnodup
    cases k with
    | zero =>
      simp only [encodeBits, List.getElem_cons_zero, BitVec.getLsbD_or,
        bitAt_getLsbD _ p.val p.val p.isLt p.isLt, decide_true, Bool.and_true,
        encodeBits_getLsbD_not_mem ps (idx / 2) p hcons.1, Bool.or_false]
    | succ k =>
      have hk' : k < ps.length := Nat.lt_of_succ_lt_succ hk
      have hne : ps[k].val ≠ p.val := fun h => hcons.1 (Fin.ext h ▸ List.getElem_mem hk')
      simp only [encodeBits, List.getElem_cons_succ, BitVec.getLsbD_or,
        bitAt_getLsbD _ p.val ps[k].val p.isLt ps[k].isLt, hne, decide_false, Bool.and_false,
        Bool.false_or, ih hcons.2 (idx / 2) k hk', ← Nat.testBit_succ]

private theorem encodeBits_submask (pos : List (Fin 32)) (mask : Word)
    (hmask : ∀ i : Fin 32, mask.getLsbD i.val = decide (i ∈ pos)) (idx : Nat) :
    (encodeBits pos idx &&& mask) = encodeBits pos idx := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, hmask ⟨i, hi⟩]
  by_cases hmem : (⟨i, hi⟩ : Fin 32) ∈ pos
  · simp [hmem]
  · simp [hmem, encodeBits_getLsbD_not_mem pos idx ⟨i, hi⟩ hmem]

private theorem decodeMask_encodeBits (pos : List (Fin 32)) (hnodup : pos.Nodup)
    (idx : Nat) (hidx : idx < 2 ^ pos.length) :
    decodeMask pos (encodeBits pos idx) = idx := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [decodeMask, decodeBits_testBit]
  by_cases hk : k < pos.length
  · have hlen : k < (pos.map fun p => (encodeBits pos idx).getLsbD p.val).length := by
      simp [hk]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
      List.getElem_map]
    exact encodeBits_getLsbD_of_nodup pos hnodup idx k hk
  · have hge : (pos.map fun p => (encodeBits pos idx).getLsbD p.val).length ≤ k := by
      simp; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
    have hlt : idx < 2 ^ k := Nat.lt_of_lt_of_le hidx (Nat.pow_le_pow_right (by decide) (by omega))
    exact (Nat.testBit_lt_two_pow hlt).symm

private theorem encodeBits_decodeMask (pos : List (Fin 32)) (hnodup : pos.Nodup) (mask : Word)
    (hmask : ∀ i : Fin 32, mask.getLsbD i.val = decide (i ∈ pos))
    (w : Word) (hw : (w &&& mask) = w) :
    encodeBits pos (decodeMask pos w) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hmem : (⟨i, hi⟩ : Fin 32) ∈ pos
  · obtain ⟨k, hk, hpk⟩ := List.getElem_of_mem hmem
    have hki : i = pos[k].val := by
      have := congrArg Fin.val hpk; exact this.symm
    rw [hki, encodeBits_getLsbD_of_nodup pos hnodup (decodeMask pos w) k hk,
        decodeMask, decodeBits_testBit]
    have hlen : k < (pos.map fun p => w.getLsbD p.val).length := by simp [hk]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
      List.getElem_map]
  · rw [encodeBits_getLsbD_not_mem pos _ ⟨i, hi⟩ hmem]
    have h1 := congrArg (fun x : Word => x.getLsbD i) hw
    simp only [BitVec.getLsbD_and, hmask ⟨i, hi⟩, hmem, decide_false, Bool.and_false] at h1
    exact h1

private theorem posMu4_spec :
    posMu4_b19.length = 11 ∧ posMu4_b19.Nodup ∧
    ∀ i : Fin 32, Mu4_b19.getLsbD i.val = decide (i ∈ posMu4_b19) := by
  decide

private theorem posMv4_spec :
    posMv4_b19.length = 11 ∧ posMv4_b19.Nodup ∧
    ∀ i : Fin 32, Mv4_b19.getLsbD i.val = decide (i ∈ posMv4_b19) := by
  decide

/-- Explicit bijection `Fin 2048 ≃ { u : Word // (u &&& Mu4_b19) = u }` (`|U| = 2^{11} = 2048`). -/
def uSpaceBijection : Bijection (Fin 2048) USpace where
  toFun idx := ⟨encodeBits posMu4_b19 idx.val,
    encodeBits_submask posMu4_b19 Mu4_b19 posMu4_spec.2.2 idx.val⟩
  invFun u := ⟨decodeMask posMu4_b19 u.1, by
    have h := decodeBits_lt (posMu4_b19.map fun p => u.1.getLsbD p.val)
    simpa only [decodeMask, List.length_map, posMu4_spec.1] using h⟩
  left_inv idx := Fin.ext (decodeMask_encodeBits posMu4_b19 posMu4_spec.2.1 idx.val (by
    rw [posMu4_spec.1]; exact idx.isLt))
  right_inv u := Subtype.ext (encodeBits_decodeMask posMu4_b19 posMu4_spec.2.1 Mu4_b19
    posMu4_spec.2.2 u.1 u.2)

/-- Explicit bijection `Fin 2048 ≃ { v : Word // (v &&& Mv4_b19) = v }` (`|V| = 2^{11} = 2048`). -/
def vSpaceBijection : Bijection (Fin 2048) VSpace where
  toFun idx := ⟨encodeBits posMv4_b19 idx.val,
    encodeBits_submask posMv4_b19 Mv4_b19 posMv4_spec.2.2 idx.val⟩
  invFun v := ⟨decodeMask posMv4_b19 v.1, by
    have h := decodeBits_lt (posMv4_b19.map fun p => v.1.getLsbD p.val)
    simpa only [decodeMask, List.length_map, posMv4_spec.1] using h⟩
  left_inv idx := Fin.ext (decodeMask_encodeBits posMv4_b19 posMv4_spec.2.1 idx.val (by
    rw [posMv4_spec.1]; exact idx.isLt))
  right_inv v := Subtype.ext (encodeBits_decodeMask posMv4_b19 posMv4_spec.2.1 Mv4_b19
    posMv4_spec.2.2 v.1 v.2)

/-- Explicit bijection `Fin (2048 * 2048) ≃ VSpace × USpace` (`|V × U| = 2^{22} = 4,194,304`). -/
def uvGridBijection : Bijection (Fin (2048 * 2048)) (VSpace × USpace) where
  toFun idx :=
    (vSpaceBijection.toFun ⟨idx.val / 2048, by omega⟩,
     uSpaceBijection.toFun ⟨idx.val % 2048, by omega⟩)
  invFun vu :=
    ⟨(vSpaceBijection.invFun vu.1).val * 2048 + (uSpaceBijection.invFun vu.2).val, by
      have hv := (vSpaceBijection.invFun vu.1).isLt
      have hu := (uSpaceBijection.invFun vu.2).isLt
      omega⟩
  left_inv idx := by
    apply Fin.ext
    simp only [vSpaceBijection.left_inv, uSpaceBijection.left_inv]
    omega
  right_inv vu := by
    apply Prod.ext
    · have hv := (vSpaceBijection.invFun vu.1).isLt
      have hu := (uSpaceBijection.invFun vu.2).isLt
      have hdiv : ((vSpaceBijection.invFun vu.1).val * 2048 + (uSpaceBijection.invFun vu.2).val) / 2048 =
          (vSpaceBijection.invFun vu.1).val := by omega
      simp only [hdiv]
      exact vSpaceBijection.right_inv vu.1
    · have hu := (uSpaceBijection.invFun vu.2).isLt
      have hmod : ((vSpaceBijection.invFun vu.1).val * 2048 + (uSpaceBijection.invFun vu.2).val) % 2048 =
          (uSpaceBijection.invFun vu.2).val := by omega
      simp only [hmod]
      exact uSpaceBijection.right_inv vu.2

/-- The 16-word message block `W[0..15]` associated with biclique pair `(v, u)`. -/
def b19Seed (coeff : Nat → Word) (free9 : Vector Word 9) (w13_hi : Word)
    (v : VSpace) (u : USpace) : Vector Word 16 :=
  Vector.ofFn fun i : Fin 16 => (productGrid4_b19_fips119 coeff free9 w13_hi).words v u i.val

private theorem b19Seed_word_eq (coeff : Nat → Word) (free9 : Vector Word 9) (w13_hi : Word)
    (v : VSpace) (u : USpace) :
    word (b19Seed coeff free9 w13_hi v u) =
      (productGrid4_b19_fips119 coeff free9 w13_hi).words v u := by
  let st := (evalB19Setup coeff free9 w13_hi).val
  have hseed : b19Seed coeff free9 w13_hi v u =
      seedOfMid 13 (gapWin (uStream st.base 19 u.1) 13 v.1) := by
    apply Vector.ext; intro i hi
    simp only [b19Seed, Vector.getElem_ofFn]
    exact word_seed (seedOfMid 13 (gapWin (uStream st.base 19 u.1) 13 v.1)) i hi
  rw [hseed]
  rfl

private theorem gapWin_getElem_6 (wu : Nat → Word) (M : Nat) (v : Word) :
    (gapWin wu M v)[(⟨6, by decide⟩ : Fin 16)] = wu (M + 6) := rfl

private theorem gapWin_getElem_9 (wu : Nat → Word) (M : Nat) (v : Word) :
    (gapWin wu M v)[(⟨9, by decide⟩ : Fin 16)] = wu (M + 9) - v := rfl

private theorem gapSched_b19_at_19 (base : Vector Word 15) (u v : Word) :
    gapSched base 19 13 u v 19 = u := by
  have hmid := word_seedOfMid_at_mid 13 (gapWin (uStream base 19 u) 13 v) ⟨6, by decide⟩
  change word (seedOfMid 13 (gapWin (uStream base 19 u) 13 v)) (13 + 6) = u
  rw [hmid, gapWin_getElem_6]
  have h19 := word_seedOfMid_at_mid 4 (base.push u) ⟨15, by decide⟩
  exact h19.trans Vector.getElem_push_last

private theorem gapSched_b19_at_22 (base : Vector Word 15) (u v : Word) :
    gapSched base 19 13 u v 22 = uStream base 19 u 22 - v := by
  have hmid := word_seedOfMid_at_mid 13 (gapWin (uStream base 19 u) 13 v) ⟨9, by decide⟩
  change word (seedOfMid 13 (gapWin (uStream base 19 u) 13 v)) (13 + 9) = uStream base 19 u 22 - v
  rw [hmid, gapWin_getElem_9]

/-- **Pairwise Injectivity of 16-Word Message Blocks Across All `2^{22}` Biclique Pairs**:
    Distinct `(v, u)` in `VSpace × USpace` generate strictly distinct 16-word message blocks
    `b19Seed coeff free9 w13_hi v u` (and hence distinct Davies–Meyer compression inputs)! -/
theorem b19_grid_seed_injective (coeff : Nat → Word) (free9 : Vector Word 9) (w13_hi : Word)
    (v1 v2 : VSpace) (u1 u2 : USpace)
    (heq : b19Seed coeff free9 w13_hi v1 u1 = b19Seed coeff free9 w13_hi v2 u2) :
    v1 = v2 ∧ u1 = u2 := by
  let st := (evalB19Setup coeff free9 w13_hi).val
  have hw_eq : (productGrid4_b19_fips119 coeff free9 w13_hi).words v1 u1 =
      (productGrid4_b19_fips119 coeff free9 w13_hi).words v2 u2 := by
    rw [← b19Seed_word_eq, ← b19Seed_word_eq, heq]
  have hw19 (v : VSpace) (u : USpace) :
      (productGrid4_b19_fips119 coeff free9 w13_hi).words v u 19 = u.1 :=
    gapSched_b19_at_19 st.base u.1 v.1
  have hw22 (v : VSpace) (u : USpace) :
      (productGrid4_b19_fips119 coeff free9 w13_hi).words v u 22 = Mv4_b19 - v.1 := by
    have h := gapSched_b19_at_22 st.base u.1 v.1
    rw [b19_uStream_22_eq_Mv coeff free9 w13_hi u.1] at h
    exact h
  have hu : u1.1 = u2.1 := by
    rw [← hw19 v1 u1, ← hw19 v2 u2, hw_eq]
  have hv_sub : Mv4_b19 - v1.1 = Mv4_b19 - v2.1 := by
    rw [← hw22 v1 u1, ← hw22 v2 u2, hw_eq]
  have hv : v1.1 = v2.1 := by
    have h1 : Mv4_b19 - (Mv4_b19 - v1.1) = Mv4_b19 - (Mv4_b19 - v2.1) :=
      congrArg (Mv4_b19 - ·) hv_sub
    have hinv (x : Word) : Mv4_b19 - (Mv4_b19 - x) = x := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc Mv4_b19 + (-Mv4_b19 + x) = (Mv4_b19 + -Mv4_b19) + x := by ac_rfl
        _ = x := by rw [BitVec.add_right_neg, BitVec.zero_add]
    rw [hinv, hinv] at h1
    exact h1
  exact ⟨Subtype.ext hv, Subtype.ext hu⟩

/-- Combined cardinality + injectivity + universal FIPS 180-4 validity certificate:
    all `2^{22} = 4,194,304` biclique indices map injectively to pairwise distinct,
    valid 119-byte FIPS 180-4 padded 16-word message blocks. -/
theorem b19_grid_card_and_injective (coeff : Nat → Word) (free9 : Vector Word 9) (w13_hi : Word) :
    popcount32 Mu4_b19 = 11 ∧
    popcount32 Mv4_b19 = 11 ∧
    (∀ i j : Fin (2048 * 2048),
      let vi := (uvGridBijection.toFun i).1
      let ui := (uvGridBijection.toFun i).2
      let vj := (uvGridBijection.toFun j).1
      let uj := (uvGridBijection.toFun j).2
      b19Seed coeff free9 w13_hi vi ui = b19Seed coeff free9 w13_hi vj uj → i = j) ∧
    (∀ i : Fin (2048 * 2048),
      let vi := (uvGridBijection.toFun i).1
      let ui := (uvGridBijection.toFun i).2
      IsFips2BlockPad119 (word (b19Seed coeff free9 w13_hi vi ui))) := by
  refine ⟨popcount32_Mu4_b19, popcount32_Mv4_b19, ?_, ?_⟩
  · intro i j vi ui vj uj heq
    have hvu := b19_grid_seed_injective coeff free9 w13_hi vi vj ui uj heq
    have hpair : uvGridBijection.toFun i = uvGridBijection.toFun j := Prod.ext hvu.1 hvu.2
    have hinv := congrArg uvGridBijection.invFun hpair
    rwa [uvGridBijection.left_inv, uvGridBijection.left_inv] at hinv
  · intro i vi ui
    rw [b19Seed_word_eq]
    exact (sha256_b19_fips119_partialRecomp_R45_to_R64 coeff 58 (by decide) free9 w13_hi zeroState vi ui).1

/-! ## Section 5: End-to-End Machine-Derived Cost Certificates (Zero Hand-Typed Numbers!) -/

private def dummyCoeff : Nat → Word := fun _ => 0#32
private def dummyFree9 : Vector Word 9 := Vector.replicate 9 0#32
private def dummySeed  : Vector Word 16 := Vector.replicate 16 0#32

/-- Exact machine-derived `OpCounts` of `evalFullCompression R` (input-independent). -/
def fullCompressionCost (R : Nat) : OpCounts :=
  (evalFullCompression R dummyCoeff zeroState dummySeed).cost

/-- Exact machine-derived `OpCounts` of `evalB19Setup` (input-independent). -/
def b19SetupCost : OpCounts :=
  (evalB19Setup dummyCoeff dummyFree9 0#32).cost

/-- Exact machine-derived `OpCounts` of `evalB19PrecompU` (input-independent). -/
def b19PrecompUCost : OpCounts :=
  let st := (evalB19Setup dummyCoeff dummyFree9 0#32).val
  (evalB19PrecompU dummyCoeff st.base st.c1 0#32).cost

/-- Exact machine-derived `OpCounts` of `evalB19PrecompV` (input-independent). -/
def b19PrecompVCost : OpCounts :=
  let st := (evalB19Setup dummyCoeff dummyFree9 0#32).val
  (evalB19PrecompV dummyCoeff st.base zeroState 0#32).cost

/-- Exact machine-derived `OpCounts` of `evalB19Pair R` (input-independent, depends only on `R`). -/
def b19PairCost (R : Nat) : OpCounts :=
  let st := (evalB19Setup dummyCoeff dummyFree9 0#32).val
  let pu := (evalB19PrecompU dummyCoeff st.base st.c1 0#32).val
  let pv := (evalB19PrecompV dummyCoeff st.base zeroState 0#32).val
  (evalB19Pair R dummyCoeff pu pv 0#32 0#32).cost

/-- Exact machine-derived total `OpCounts` for one full `2^{22}`-pair biclique:
    `1 × setup + 2048 × precompU + 2048 × precompV + 2^{22} × pair(R)`. -/
def bicliqueTotalCost (R : Nat) : OpCounts :=
  OpCounts.add b19SetupCost
    (OpCounts.add (OpCounts.scale 2048 b19PrecompUCost)
      (OpCounts.add (OpCounts.scale 2048 b19PrecompVCost)
        (OpCounts.scale (2048 * 2048) (b19PairCost R))))

/-- Exact numerator (scaled by `2^{10} = 1024`) of total expected work per `2^{22}`-pair biclique,
    including expected `2^{22} / 2^{32} = 1 / 1024` full `R`-round false-positive verification checks. -/
def bicliqueNumWithFP (metric : OpCounts → Nat) (R : Nat) : Nat :=
  1024 * metric (bicliqueTotalCost R) + metric (fullCompressionCost R)

/-- Exact denominator (scaled by `2^{10} = 1024`) = generic cost of `2^{22}` full `R`-round compressions
    (`1024 * 2048 * 2048 = 2^{32}`). -/
def bicliqueDenWithFP (metric : OpCounts → Nat) (R : Nat) : Nat :=
  (1024 * 2048 * 2048) * metric (fullCompressionCost R)

/-- Link theorem: for ANY inputs, the executed biclique cost equals `bicliqueTotalCost R`
    and the executed reference full compression cost equals `fullCompressionCost R`. -/
theorem biclique_and_full_cost_exact (R : Nat) (coeff : Nat → Word)
    (free9 : Vector Word 9) (w13_hi : Word) (target iv : State) (seed : Vector Word 16)
    (u v : Word) :
    let st := (evalB19Setup coeff free9 w13_hi).val
    let pu := (evalB19PrecompU coeff st.base st.c1 u).val
    let pv := (evalB19PrecompV coeff st.base target v).val
    (evalFullCompression R coeff iv seed).cost = fullCompressionCost R ∧
    OpCounts.add (evalB19Setup coeff free9 w13_hi).cost
      (OpCounts.add (OpCounts.scale 2048 (evalB19PrecompU coeff st.base st.c1 u).cost)
        (OpCounts.add (OpCounts.scale 2048 (evalB19PrecompV coeff st.base target v).cost)
          (OpCounts.scale (2048 * 2048) (evalB19Pair R coeff pu pv u v).cost))) =
      bicliqueTotalCost R := by
  refine ⟨evalFullCompression_cost_indep R coeff dummyCoeff iv zeroState seed dummySeed, ?_⟩
  simp only [bicliqueTotalCost, b19SetupCost, b19PrecompUCost, b19PrecompVCost, b19PairCost]
  rw [evalB19Setup_cost_indep coeff dummyCoeff free9 dummyFree9 w13_hi 0#32,
      evalB19PrecompU_cost_indep coeff dummyCoeff _ _ _ _ u 0#32,
      evalB19PrecompV_cost_indep coeff dummyCoeff _ _ target zeroState v 0#32,
      evalB19Pair_cost_indep R coeff dummyCoeff _ _ _ _ u 0#32 v 0#32]

/-- **End-to-End Machine-Derived `R = 58` TRUE 2-Block Fixed-IV `< 2^{256}` Certificate**:
    Derived 100% from the executable `Costed` programs (ZERO hand-typed cost constants!),
    including full setup + `2048` `precompU` + `2048` `precompV` + `2^{22}` `pair` + `2^{-32}` FP checks:
    strictly `< 1/4` of `evalFullCompression 58` — and hence strictly `< 2^{256}` 2-block Fixed-IV
    preimage via `twoBlock_sub256_iff_pseudo_quarter` — across ALL THREE derived metrics
    (`hwGates`, `hwGatesStrict`, and `x86Ops`)! -/
theorem b19_R58_certified_derived_cost_lt_quarter :
    (4 * bicliqueNumWithFP OpCounts.hwGates 58 < bicliqueDenWithFP OpCounts.hwGates 58) ∧
    (4 * bicliqueNumWithFP OpCounts.hwGatesStrict 58 < bicliqueDenWithFP OpCounts.hwGatesStrict 58) ∧
    (4 * bicliqueNumWithFP OpCounts.x86Ops 58 < bicliqueDenWithFP OpCounts.x86Ops 58) ∧
    (∃ p q : Nat, 0 < p ∧ 0 < q ∧
      p * p * bicliqueNumWithFP OpCounts.hwGates 58 + q * q * bicliqueDenWithFP OpCounts.hwGates 58 <
        p * q * bicliqueDenWithFP OpCounts.hwGates 58) ∧
    (∃ p q : Nat, 0 < p ∧ 0 < q ∧
      p * p * bicliqueNumWithFP OpCounts.hwGatesStrict 58 + q * q * bicliqueDenWithFP OpCounts.hwGatesStrict 58 <
        p * q * bicliqueDenWithFP OpCounts.hwGatesStrict 58) ∧
    (∃ p q : Nat, 0 < p ∧ 0 < q ∧
      p * p * bicliqueNumWithFP OpCounts.x86Ops 58 + q * q * bicliqueDenWithFP OpCounts.x86Ops 58 <
        p * q * bicliqueDenWithFP OpCounts.x86Ops 58) := by
  have h1 : 4 * bicliqueNumWithFP OpCounts.hwGates 58 < bicliqueDenWithFP OpCounts.hwGates 58 := by decide
  have h2 : 4 * bicliqueNumWithFP OpCounts.hwGatesStrict 58 < bicliqueDenWithFP OpCounts.hwGatesStrict 58 := by decide
  have h3 : 4 * bicliqueNumWithFP OpCounts.x86Ops 58 < bicliqueDenWithFP OpCounts.x86Ops 58 := by decide
  exact ⟨h1, h2, h3,
    (twoBlock_sub256_iff_pseudo_quarter ..).mp h1,
    (twoBlock_sub256_iff_pseudo_quarter ..).mp h2,
    (twoBlock_sub256_iff_pseudo_quarter ..).mp h3⟩

/-- **End-to-End Machine-Derived `R = 59` Sharp Ceiling Certificate**:
    At `R = 59`, the exact same `Costed` program crosses `≥ 1/4` on ALL THREE derived metrics
    (`hwGates`, `hwGatesStrict`, and `x86Ops`), so by `twoBlock_sub256_iff_pseudo_quarter`
    NO rational balance `K = p / q` beats `2^{256}` at `R = 59` under `b = 19, L = 4`! -/
theorem b19_R59_certified_derived_cost_ge_quarter :
    (bicliqueDenWithFP OpCounts.hwGates 59 ≤ 4 * bicliqueNumWithFP OpCounts.hwGates 59) ∧
    (bicliqueDenWithFP OpCounts.hwGatesStrict 59 ≤ 4 * bicliqueNumWithFP OpCounts.hwGatesStrict 59) ∧
    (bicliqueDenWithFP OpCounts.x86Ops 59 ≤ 4 * bicliqueNumWithFP OpCounts.x86Ops 59) ∧
    (¬ ∃ p q : Nat, 0 < p ∧ 0 < q ∧
      p * p * bicliqueNumWithFP OpCounts.hwGates 59 + q * q * bicliqueDenWithFP OpCounts.hwGates 59 <
        p * q * bicliqueDenWithFP OpCounts.hwGates 59) ∧
    (¬ ∃ p q : Nat, 0 < p ∧ 0 < q ∧
      p * p * bicliqueNumWithFP OpCounts.hwGatesStrict 59 + q * q * bicliqueDenWithFP OpCounts.hwGatesStrict 59 <
        p * q * bicliqueDenWithFP OpCounts.hwGatesStrict 59) ∧
    (¬ ∃ p q : Nat, 0 < p ∧ 0 < q ∧
      p * p * bicliqueNumWithFP OpCounts.x86Ops 59 + q * q * bicliqueDenWithFP OpCounts.x86Ops 59 <
        p * q * bicliqueDenWithFP OpCounts.x86Ops 59) := by
  have h1 : bicliqueDenWithFP OpCounts.hwGates 59 ≤ 4 * bicliqueNumWithFP OpCounts.hwGates 59 := by decide
  have h2 : bicliqueDenWithFP OpCounts.hwGatesStrict 59 ≤ 4 * bicliqueNumWithFP OpCounts.hwGatesStrict 59 := by decide
  have h3 : bicliqueDenWithFP OpCounts.x86Ops 59 ≤ 4 * bicliqueNumWithFP OpCounts.x86Ops 59 := by decide
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · intro h; have := (twoBlock_sub256_iff_pseudo_quarter ..).mpr h; omega
  · intro h; have := (twoBlock_sub256_iff_pseudo_quarter ..).mpr h; omega
  · intro h; have := (twoBlock_sub256_iff_pseudo_quarter ..).mpr h; omega

/-- **End-to-End Machine-Derived Full `64R` SHA-256 Pseudo-Preimage Bounds**:
    Derived 100% from the executable `Costed` programs (`b = 19, L = 4`, real 119-byte FIPS 180-4):
    - `hwGates`: `5,434,918,400,888 / 17,008,070,492,160` (`31.9549% < 31.96%`, `T_pseudo = 2^{254.354}`)
    - `hwGatesStrict`: `5,533,780,245,432 / 17,282,948,399,104` (`32.0187% < 32.02%`, `T_pseudo = 2^{254.357}`)
    - `x86Ops`: `3,095,975,225,592 / 9,861,244,911,616` (`31.3954% < 31.40%`, `T_pseudo = 2^{254.329}`)! -/
theorem b19_R64_certified_derived_cost_bounds :
    (10000 * bicliqueNumWithFP OpCounts.hwGates 64 < 3196 * bicliqueDenWithFP OpCounts.hwGates 64) ∧
    (10000 * bicliqueNumWithFP OpCounts.hwGatesStrict 64 < 3202 * bicliqueDenWithFP OpCounts.hwGatesStrict 64) ∧
    (10000 * bicliqueNumWithFP OpCounts.x86Ops 64 < 3140 * bicliqueDenWithFP OpCounts.x86Ops 64) := by
  decide

/-- Machine-checked exact `OpCounts` and exact `(bicliqueNumWithFP, bicliqueDenWithFP)`
    values for `R ∈ {58, 59, 64}` across `hwGates`, `hwGatesStrict`, and `x86Ops`. -/
theorem b19_certified_exact_opcounts :
    b19SetupCost = ⟨14, 4, 15, 2, 21, 0⟩ ∧
    b19PrecompUCost = ⟨202, 90, 230, 18, 264, 0⟩ ∧
    b19PrecompVCost = ⟨241, 107, 257, 19, 288, 0⟩ ∧
    fullCompressionCost 58 = ⟨540, 290, 574, 58, 600, 0⟩ ∧
    b19PairCost 58 = ⟨132, 80, 134, 16, 129, 1⟩ ∧
    fullCompressionCost 59 = ⟨550, 295, 585, 59, 612, 0⟩ ∧
    b19PairCost 59 = ⟨141, 85, 143, 17, 138, 1⟩ ∧
    fullCompressionCost 64 = ⟨600, 320, 640, 64, 672, 0⟩ ∧
    b19PairCost 64 = ⟨191, 110, 198, 22, 198, 1⟩ ∧
    bicliqueNumWithFP OpCounts.hwGates 58 = 3764176122348 ∧
    bicliqueDenWithFP OpCounts.hwGates 58 = 15307263442944 ∧
    bicliqueNumWithFP OpCounts.hwGatesStrict 58 = 3837268163110 ∧
    bicliqueDenWithFP OpCounts.hwGatesStrict 58 = 15556371546112 ∧
    bicliqueNumWithFP OpCounts.x86Ops 58 = 2116722681870 ∧
    bicliqueDenWithFP OpCounts.x86Ops 58 = 8856222564352 ∧
    bicliqueNumWithFP OpCounts.hwGates 59 = 4017579192878 ∧
    bicliqueDenWithFP OpCounts.hwGates 59 = 15590731284480 ∧
    bicliqueNumWithFP OpCounts.hwGatesStrict 59 = 4094966200937 ∧
    bicliqueDenWithFP OpCounts.hwGatesStrict 59 = 15844134354944 ∧
    bicliqueNumWithFP OpCounts.x86Ops 59 = 2258456602677 ∧
    bicliqueDenWithFP OpCounts.x86Ops 59 = 9023726288896 ∧
    bicliqueNumWithFP OpCounts.hwGates 64 = 5434918400888 ∧
    bicliqueDenWithFP OpCounts.hwGates 64 = 17008070492160 ∧
    bicliqueNumWithFP OpCounts.hwGatesStrict 64 = 5533780245432 ∧
    bicliqueDenWithFP OpCounts.hwGatesStrict 64 = 17282948399104 ∧
    bicliqueNumWithFP OpCounts.x86Ops 64 = 3095975225592 ∧
    bicliqueDenWithFP OpCounts.x86Ops 64 = 9861244911616 := by
  decide

end WordRecurrences.StepLeanFirstR58R64CertifiedCostAndAlgorithm
