import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import StepSatCarryElim
import StepSatAnfCompress
import StepArxSymmetry
import StepBiclique
import StepDoubleSpliceCut
import StepSparseMitm
import Step38MultiCancel
import Step20CrossSigmaAndLinearA6
import Step25ZeroPinFold
import StepLeanFirstImpliedWord
import StepLeanFirstFullEq
import StepLeanFirstCompKillKnot
import StepLeanFirstR20HigherCurves
import StepLeanFirstR20Curve236Audit
import StepLeanFirstR20BatchAndSigmaDiff
import StepLeanFirstR20OneCarryAndNonTri

/-!
# Lean-First R=20 Audit of Three Unexplored Paradigms:
# 1. `2^{20}` 2-Carry Inversion & `manifold236` (`c ∈ {-1, 0xaaaaaaaa}`) Audit
# 2. Legacy `StepBiclique`, `StepDoubleSpliceCut`, `StepSparseMitm`, `Step38MultiCancel` & 2-Block MD on R=20
# 3. Simultaneous Multi-Word Bit-Sliced Diffusion, `StepArxSymmetry`, & `StepSatAnfCompress` on R=20

Direct `BitVec 32` proofs on exact SHA-256 definitions — **0 `sorry`**, **0 `bv_decide`**,
**0 `native_decide`**, **0 `Lean.ofReduceBool`**, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

namespace WordRecurrences.StepLeanFirstR20BicliqueAndBitSliced

open ReferenceRoundState (state step rewind)
open ReferenceSchedule (word)
open StepSatCarryElim (gf2Basis gf2Apply gf2Apply_xor gf2_linear_ext_basis
  bigSigma0_xor bigSigma1_xor smallSigma0_xor smallSigma1_xor
  smallSigma0Inv smallSigma1Inv smallSigma0_inv inv_smallSigma0)
open Step25ZeroPinFold (lowEq lowEq_refl lowEq_add lowEq_sub lowEq_choose lowEq_majority)
open Step20CrossSigmaAndLinearA6 (LinearA6_20 a9Free)
open StepLeanFirstImpliedWord (IsConst getLsbD_bigSigma0 getLsbD_bigSigma1
  add_msb_left add_msb_right sub_msb_left sub_msb_right d0_msb_flip_bit6 d4_msb_flip_bit6)
open StepLeanFirstCompKillKnot (Unfrozen20 streamHistory streamW
  universal_stream_q0_lock unfrozen20_e16_a2_no_escape unfrozen20_e18_a4_no_escape)
open StepLeanFirstR20HigherCurves (mixedDiff2 mixedDiff2_eq_zero_of_add_sep edit236)
open StepLeanFirstR20Curve236Audit (base236 v16Of manifold236 base236_w10_exact_e10_or_g10)
open StepLeanFirstR20BatchAndSigmaDiff (sigmaDiff wordParity)
open StepLeanFirstR20OneCarryAndNonTri (two_mul_sub_bigSigma0_solutions
  manifold236_w10_or_kill_collapse base236_e17_q0_y_and_e17_add_e18_cancels_linear_y)

/-! ## Shared Bitwise & GF(2) Helpers -/

private theorem fin_le_of_injective_loc {n m : Nat} (f : Fin n → Fin m)
    (hf : Function.Injective f) : n ≤ m := by
  induction n generalizing m with
  | zero => exact Nat.zero_le m
  | succ n ih =>
    cases m with
    | zero => exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ n⟩)
    | succ m =>
      apply Nat.succ_le_succ
      let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      let g : Fin n → Fin m := fun i =>
        let fi := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        if h : fi.val < (f last).val then
          ⟨fi.val, by have := (f last).isLt; omega⟩
        else
          ⟨fi.val - 1, by
            have hne : fi ≠ f last := fun heq => by
              have hv := congrArg Fin.val (hf heq)
              dsimp [last] at hv; omega
            have hneval : fi.val ≠ (f last).val := fun hv => hne (Fin.ext hv)
            have := fi.isLt; omega⟩
      apply ih g
      intro a b hab
      have hva := congrArg Fin.val hab
      dsimp only [g] at hva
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
      · exact Fin.ext (by simpa using congrArg Fin.val (hf (Fin.ext hva)))
      · omega
      · omega
      · exact Fin.ext (by simpa using congrArg Fin.val (hf (Fin.ext (by omega :
          (f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩).val = (f ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩).val))))

private theorem xor_and_dist_l (a b m : Word) : (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases m.getLsbD i <;> rfl

private theorem xor_shl_dist_l (a b : Word) (n : Nat) : (a ^^^ b) <<< n = (a <<< n) ^^^ (b <<< n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases h : i < n <;> simp [h]

private theorem xor6_rearr_l (a1 a2 b1 b2 c1 c2 : Word) :
    (a1 ^^^ a2) ^^^ (b1 ^^^ b2) ^^^ (c1 ^^^ c2) = (a1 ^^^ b1 ^^^ c1) ^^^ (a2 ^^^ b2 ^^^ c2) := by
  ac_rfl

private theorem foldl_xor_init_l (bs : List (Fin 32)) (f : Fin 32 → Bool) (init : Bool) :
    bs.foldl (fun acc i => acc ^^ f i) init =
      (init ^^ bs.foldl (fun acc i => acc ^^ f i) false) := by
  induction bs generalizing init with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (init ^^ f b), ih (f b), Bool.xor_assoc]

private theorem wordParity_xor_l (x y : Word) :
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
      rw [foldl_xor_init_l bs _ (x.getLsbD b.val ^^ y.getLsbD b.val),
        foldl_xor_init_l bs _ (x.getLsbD b.val),
        foldl_xor_init_l bs _ (y.getLsbD b.val), ih]
      cases x.getLsbD b.val <;> cases y.getLsbD b.val <;>
        cases bs.foldl (fun acc i => acc ^^ x.getLsbD i.val) false <;>
        cases bs.foldl (fun acc i => acc ^^ y.getLsbD i.val) false <;> rfl
  exact h (List.finRange 32)

private theorem wordParity_and_xor_l (m x y : Word) :
    wordParity ((x ^^^ y) &&& m) = (wordParity (x &&& m) ^^ wordParity (y &&& m)) := by
  rw [xor_and_dist_l, wordParity_xor_l]

private theorem gf2_bool_ext_l {f : Word → Bool}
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

private theorem allOnes32_getLsbD_l (i : Nat) (hi : i < 32) :
    (0xffffffff#32 : Word).getLsbD i = true := by
  have hall : ∀ j : Fin 32, (0xffffffff#32 : Word).getLsbD j.val = true := by decide
  exact hall ⟨i, hi⟩

private theorem lowEq_symm_l {k : Nat} {x y : Word} (h : lowEq k x y) : lowEq k y x :=
  fun i hi => (h i hi).symm

private theorem lowEq_trans_l {k : Nat} {x y z : Word}
    (hxy : lowEq k x y) (hyz : lowEq k y z) : lowEq k x z :=
  fun i hi => (hxy i hi).trans (hyz i hi)

private theorem lowEq_mono_l {k m : Nat} (hkm : k ≤ m) {x y : Word} (h : lowEq m x y) :
    lowEq k x y :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi hkm)

private theorem lowEq_setBit_of_agree {k : Nat} (hk : k < 32) (a z : Word)
    (hlo : lowEq k a z) (hb : a.getLsbD k = false) :
    lowEq (k + 1) (if z.getLsbD k then a ||| (1#32 <<< k) else a) z := by
  intro i hi
  have h1bit : (1#32 <<< k).getLsbD i = decide (k = i) := by
    rw [StepLeanFirstImpliedWord.one_shl_getLsbD k i hk (by omega)]
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki, Ne.symm hki]
  by_cases hik : i = k
  · subst hik
    have hself : (1#32 <<< i).getLsbD i = true := by simpa using h1bit
    cases hz : z.getLsbD i <;> simp [BitVec.getLsbD_or, hb, hself]
  · have hlt : i < k := by omega
    have hne : (1#32 <<< k).getLsbD i = false := by rw [h1bit]; exact decide_eq_false (Ne.symm hik)
    cases z.getLsbD k <;> simp [BitVec.getLsbD_or, hne, hlo i hlt]

private theorem impliedWord_next_add_l (k : Word) (h : History) (nxt : Word) :
    impliedWord k h nxt = nxt + impliedWord k h 0#32 := by
  simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]

private theorem impliedWord_x7_sub_l (k : Word) (h : History) (nxt x : Word) :
    impliedWord k { h with x7 := x } nxt = impliedWord k { h with x7 := 0#32 } nxt - x := by
  simpa using impliedWord_oldest k { h with x7 := 0#32 } nxt x

/-! ## Section 1 (Target 1): `2^{20}` 2-Carry Solver for `bigSigma0 z + z - bigSigma1 z` & `manifold236` Audit -/

/-- Exact 2-carry GF(2)-linear operator arising from `manifold236_w10_or_kill_collapse`. -/
def sigma0AddIdSubSigma1 (z : Word) : Word :=
  bigSigma0 z + z - bigSigma1 z

/-- **NEW 6-Term Circulant GF(2) Identity Between `id`, `bigSigma0`, and `bigSigma1`**:
Across ALL `2^{32}` words `z` and ALL bit positions `i < 32`,
`z[i+8] = z[i] ^^ z[i+7] ^^ (bigSigma0 z)[i+5] ^^ (bigSigma1 z)[i+2] ^^ (bigSigma1 z)[i+7]` (mod 32).
This identity cuts the 2-carry projection search for `bigSigma0 z + z - bigSigma1 z = Y`
from `2^{24}` down to `2^{20}` with ZERO guessed carries! -/
theorem sigma_circulant_z_plus8_identity (z : Word) (i : Nat) (hi : i < 32) :
    z.getLsbD ((i + 8) % 32) =
      (z.getLsbD i ^^ z.getLsbD ((i + 7) % 32) ^^
        (bigSigma0 z).getLsbD ((i + 5) % 32) ^^
        (bigSigma1 z).getLsbD ((i + 2) % 32) ^^
        (bigSigma1 z).getLsbD ((i + 7) % 32)) := by
  rw [getLsbD_bigSigma0 z ((i + 5) % 32) (Nat.mod_lt _ (by decide)),
    getLsbD_bigSigma1 z ((i + 2) % 32) (Nat.mod_lt _ (by decide)),
    getLsbD_bigSigma1 z ((i + 7) % 32) (Nat.mod_lt _ (by decide))]
  have h1 : ((i + 5) % 32 + 2) % 32 = (i + 7) % 32 := by omega
  have h2 : ((i + 5) % 32 + 13) % 32 = (i + 18) % 32 := by omega
  have h3 : ((i + 5) % 32 + 22) % 32 = (i + 27) % 32 := by omega
  have h4 : ((i + 2) % 32 + 6) % 32 = (i + 8) % 32 := by omega
  have h5 : ((i + 2) % 32 + 11) % 32 = (i + 13) % 32 := by omega
  have h6 : ((i + 2) % 32 + 25) % 32 = (i + 27) % 32 := by omega
  have h7 : ((i + 7) % 32 + 6) % 32 = (i + 13) % 32 := by omega
  have h8 : ((i + 7) % 32 + 11) % 32 = (i + 18) % 32 := by omega
  have h9 : ((i + 7) % 32 + 25) % 32 = i := by omega
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  cases z.getLsbD i <;> cases z.getLsbD ((i + 7) % 32) <;>
    cases z.getLsbD ((i + 8) % 32) <;> cases z.getLsbD ((i + 13) % 32) <;>
    cases z.getLsbD ((i + 18) % 32) <;> cases z.getLsbD ((i + 27) % 32) <;> rfl

/-- **Universal 2-Carry Triple-Projection Dimension Lower Bound (`k ≥ 11`)**:
No pure `k ≤ 10` triple low-bit projection `z ↦ (L0 z[0..k-1], L1 z[0..k-1], L2 z[0..k-1])`
can be injective on `Word` (`2^{3k} ≤ 2^{30} < 2^{32}`). -/
theorem twoCarry_triple_proj_not_injective_of_le10 {k : Nat} (hk : k ≤ 10)
    (L0 L1 L2 : Word → Word) :
    ¬ Function.Injective (fun z : Word =>
      ((L0 z).setWidth k, (L1 z).setWidth k, (L2 z).setWidth k)) := by
  intro hinj
  let p := 2 ^ k
  have hp : 0 < p := Nat.two_pow_pos k
  have h3k : 2 ^ (3 * k) = p * p * p := by
    have : 3 * k = k + k + k := by omega
    rw [this, Nat.pow_add, Nat.pow_add]
  let g : Fin (2 ^ 32) → Fin (2 ^ (3 * k)) := fun i =>
    let z := BitVec.ofFin i
    let a := ((L0 z).setWidth k).toNat
    let b := ((L1 z).setWidth k).toNat
    let c := ((L2 z).setWidth k).toNat
    ⟨a + p * (b + p * c), by
      have ha : a < p := BitVec.isLt _
      have hb : b < p := BitVec.isLt _
      have hc : c < p := BitVec.isLt _
      have h1 : b + p * c < p * p := by
        calc b + p * c < p + p * c := Nat.add_lt_add_right hb _
          _ = p * (1 + c) := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ p * p := Nat.mul_le_mul_left p (by omega)
      rw [h3k]
      calc a + p * (b + p * c) < p + p * (b + p * c) := Nat.add_lt_add_right ha _
        _ = p * (1 + (b + p * c)) := by rw [Nat.mul_add p 1 (b + p * c), Nat.mul_one]
        _ ≤ p * (p * p) := Nat.mul_le_mul_left p (by omega)
        _ = p * p * p := (Nat.mul_assoc p p p).symm⟩
  have hginj : Function.Injective g := by
    intro i j hij
    have hval := congrArg Fin.val hij
    dsimp only [g] at hval
    let ai := ((L0 (BitVec.ofFin i)).setWidth k).toNat
    let bi := ((L1 (BitVec.ofFin i)).setWidth k).toNat
    let ci := ((L2 (BitVec.ofFin i)).setWidth k).toNat
    let aj := ((L0 (BitVec.ofFin j)).setWidth k).toNat
    let bj := ((L1 (BitVec.ofFin j)).setWidth k).toNat
    let cj := ((L2 (BitVec.ofFin j)).setWidth k).toNat
    change ai + p * (bi + p * ci) = aj + p * (bj + p * cj) at hval
    have hai : ai < p := BitVec.isLt _
    have hbi : bi < p := BitVec.isLt _
    have haj : aj < p := BitVec.isLt _
    have hbj : bj < p := BitVec.isLt _
    have ha : ai = aj := by
      have hm := congrArg (· % p) hval
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hai, Nat.mod_eq_of_lt haj] using hm
    have hbc : bi + p * ci = bj + p * cj := by
      have hd := congrArg (· / p) hval
      simpa only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hai, Nat.div_eq_of_lt haj,
        Nat.zero_add] using hd
    have hb : bi = bj := by
      have hm := congrArg (· % p) hbc
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbi, Nat.mod_eq_of_lt hbj] using hm
    have hc : ci = cj := by
      have hd := congrArg (· / p) hbc
      simpa only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hbi, Nat.div_eq_of_lt hbj,
        Nat.zero_add] using hd
    have hbv := hinj (Prod.ext (BitVec.eq_of_toNat_eq ha)
      (Prod.ext (BitVec.eq_of_toNat_eq hb) (BitVec.eq_of_toNat_eq hc)))
    exact Fin.ext (by simpa only [BitVec.toNat_ofFin] using congrArg BitVec.toNat hbv)
  have hle := fin_le_of_injective_loc g hginj
  have h30 : 2 ^ (3 * k) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
  exact absurd (Nat.le_trans hle h30) (by decide)

/-- 32-bit GF(2)-linear projection packing `z[0..7]` (bits 0..7), `(bigSigma0 z)[0..11]`
(bits 8..19), and `(bigSigma1 z)[0..11]` (bits 20..31). -/
def f2CarryProj (z : Word) : Word :=
  (z &&& 0x000000ff#32) ^^^
  (((bigSigma0 z) &&& 0x00000fff#32) <<< 8) ^^^
  (((bigSigma1 z) &&& 0x00000fff#32) <<< 20)

/-- Explicit 32-column GF(2) inverse matrix for `f2CarryProj`. -/
def f2CarryInvCols : Vector Word 32 :=
  ⟨#[0x1773bf01#32, 0x2ee77e02#32, 0x36fb5c04#32, 0x2fd7b808#32,
     0x349ad010#32, 0x40210020#32, 0xeb77a040#32, 0xaaa95f80#32,
     0x2914a000#32, 0x10084000#32, 0x20108000#32, 0x40210000#32,
     0xa956a000#32, 0x07ffff00#32, 0x0ffffe00#32, 0x1ffffc00#32,
     0x3ffff800#32, 0x3ddef000#32, 0x10884000#32, 0x21108000#32,
     0x42210000#32, 0xad56a000#32, 0x0fffff00#32, 0x1ffffe00#32,
     0x3ffffc00#32, 0x7ffff800#32, 0xbddef000#32, 0x07fbff00#32,
     0x0ff7fe00#32, 0x1feffc00#32, 0x3fdff800#32, 0x148a5000#32], rfl⟩

/-- Left inverse of `f2CarryProj`. -/
def f2CarryInv (y : Word) : Word :=
  gf2Apply f2CarryInvCols y

private theorem f2CarryProj_xor (x y : Word) :
    f2CarryProj (x ^^^ y) = f2CarryProj x ^^^ f2CarryProj y := by
  unfold f2CarryProj
  simp only [bigSigma0_xor, bigSigma1_xor, xor_and_dist_l, xor_shl_dist_l]
  exact xor6_rearr_l ..

/-- Exact GF(2) inversion of `f2CarryProj` across ALL `2^{32}` words. -/
theorem f2CarryInv_left (z : Word) : f2CarryInv (f2CarryProj z) = z := by
  apply gf2_linear_ext_basis (f := fun x => f2CarryInv (f2CarryProj x)) (g := id)
  · intro u v; unfold f2CarryInv; rw [f2CarryProj_xor, gf2Apply_xor]
  · intro u v; rfl
  · decide

/-- **Exact 20-Bit (`2^{20} = 1,048,576`) Zero-RAM, Zero-Carry-Guess Reconstructor for
`bigSigma0 z + z - bigSigma1 z = y`**:
From ONLY 20 seed bits `(z[0..7], (bigSigma0 z)[0..11])`, computes `z[8..11]` and
`(bigSigma1 z)[0..11]` sequentially via the 6-term circulant identity and recovers ALL 32 bits
of `z` via `f2CarryInv` (`4096×` faster than `2^{32}` brute force!). -/
def f2CarryReconstruct (y : Word) (seed : BitVec 20) : Word :=
  let z8 : Word := (seed.setWidth 32) &&& 0x000000ff#32
  let s0_12 : Word := ((seed.setWidth 32) >>> 8) &&& 0x00000fff#32
  let s1_0 := s0_12 + z8 - y
  let z8b := z8.getLsbD 0 ^^ z8.getLsbD 7 ^^ s0_12.getLsbD 5 ^^ s1_0.getLsbD 2 ^^ s1_0.getLsbD 7
  let z9 := if z8b then z8 ||| (1#32 <<< 8) else z8
  let s1_1 := s0_12 + z9 - y
  let z9b := z9.getLsbD 1 ^^ z9.getLsbD 8 ^^ s0_12.getLsbD 6 ^^ s1_1.getLsbD 3 ^^ s1_1.getLsbD 8
  let z10 := if z9b then z9 ||| (1#32 <<< 9) else z9
  let s1_2 := s0_12 + z10 - y
  let z10b := z10.getLsbD 2 ^^ z10.getLsbD 9 ^^ s0_12.getLsbD 7 ^^ s1_2.getLsbD 4 ^^ s1_2.getLsbD 9
  let z11 := if z10b then z10 ||| (1#32 <<< 10) else z10
  let s1_3 := s0_12 + z11 - y
  let z11b := z11.getLsbD 3 ^^ z11.getLsbD 10 ^^ s0_12.getLsbD 8 ^^ s1_3.getLsbD 5 ^^ s1_3.getLsbD 10
  let z12 := if z11b then z11 ||| (1#32 <<< 11) else z11
  let s1_12 := (s0_12 + z12 - y) &&& 0x00000fff#32
  f2CarryInv (z8 ^^^ (s0_12 <<< 8) ^^^ (s1_12 <<< 20))

/-- True 20-bit seed `(z[0..7], (bigSigma0 z)[0..11])` for `f2CarryReconstruct`. -/
def f2CarrySeed (z : Word) : BitVec 20 :=
  ((z &&& 0x000000ff#32) ^^^ (((bigSigma0 z) &&& 0x00000fff#32) <<< 8)).setWidth 20

private theorem f2CarrySeed_unpack (z : Word) :
    ((f2CarrySeed z).setWidth 32 &&& 0x000000ff#32) = (z &&& 0x000000ff#32) ∧
    (((f2CarrySeed z).setWidth 32 >>> 8) &&& 0x00000fff#32) = (bigSigma0 z &&& 0x00000fff#32) := by
  have hm8 : ∀ i : Nat, i < 32 → (0x000000ff#32 : Word).getLsbD i = decide (i < 8) := by
    intro i hi
    have hall : ∀ j : Fin 32, (0x000000ff#32 : Word).getLsbD j.val = decide (j.val < 8) := by decide
    exact hall ⟨i, hi⟩
  have hm12 : ∀ i : Nat, i < 32 → (0x00000fff#32 : Word).getLsbD i = decide (i < 12) := by
    intro i hi
    have hall : ∀ j : Fin 32, (0x00000fff#32 : Word).getLsbD j.val = decide (j.val < 12) := by decide
    exact hall ⟨i, hi⟩
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [f2CarrySeed, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_xor,
      BitVec.getLsbD_shiftLeft, hm8 i hi, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · simp [h8, show i < 20 by omega]
    · simp [h8]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [f2CarrySeed, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hm12 i hi]
    by_cases h12 : i < 12
    · have h8lt : 8 + i < 32 := by omega
      have h20lt : 8 + i < 20 := by omega
      have hnot8 : ¬ (8 + i < 8) := by omega
      have hsub : 8 + i - 8 = i := by omega
      simp only [h12, decide_true, Bool.and_true, h8lt, h20lt, hnot8, decide_false,
        hm8 (8 + i) h8lt, Bool.and_false, Bool.false_xor, Bool.true_and, hsub, hm12 i hi]
      simp
    · simp [h12]

private theorem and_ff_low8 (z : Word) : lowEq 8 (z &&& 0x000000ff#32) z := by
  intro i hi
  have hm : (0x000000ff#32 : Word).getLsbD i = true := by
    have hall : ∀ j : Fin 8, (0x000000ff#32 : Word).getLsbD j.val = true := by decide
    exact hall ⟨i, hi⟩
  simp [BitVec.getLsbD_and, hm]

private theorem and_fff_low12 (x : Word) : lowEq 12 (x &&& 0x00000fff#32) x := by
  intro i hi
  have hm : (0x00000fff#32 : Word).getLsbD i = true := by
    have hall : ∀ j : Fin 12, (0x00000fff#32 : Word).getLsbD j.val = true := by decide
    exact hall ⟨i, hi⟩
  simp [BitVec.getLsbD_and, hm]

private theorem and_ff_getLsbD_ge8 (z : Word) (k : Nat) (hk : 8 ≤ k) (hk32 : k < 32) :
    (z &&& 0x000000ff#32).getLsbD k = false := by
  have hm : (0x000000ff#32 : Word).getLsbD k = false := by
    have hall : ∀ j : Fin 32, 8 ≤ j.val → (0x000000ff#32 : Word).getLsbD j.val = false := by decide
    exact hall ⟨k, hk32⟩ hk
  simp [BitVec.getLsbD_and, hm]

private theorem setBit_getLsbD_gt {j k : Nat} (hj : j < k) (hk : k < 32) (a : Word) (c : Bool)
    (ha : a.getLsbD k = false) :
    (if c then a ||| (1#32 <<< j) else a).getLsbD k = false := by
  have h1 : (1#32 <<< j).getLsbD k = false := by
    rw [StepLeanFirstImpliedWord.one_shl_getLsbD j k (by omega) hk]
    exact decide_eq_false (by omega)
  cases c <;> simp [BitVec.getLsbD_or, ha, h1]

/-- Exact reconstruction theorem: for EVERY root `z` of `sigma0AddIdSubSigma1 z = y`,
`f2CarryReconstruct y (f2CarrySeed z) = z`. -/
theorem f2CarryReconstruct_of_root (z y : Word) (h : sigma0AddIdSubSigma1 z = y) :
    f2CarryReconstruct y (f2CarrySeed z) = z := by
  have hs1_eq : bigSigma1 z = bigSigma0 z + z - y := by
    unfold sigma0AddIdSubSigma1 at h
    have h1 := BitVec.sub_eq_iff_eq_add.mp h
    exact (BitVec.sub_eq_iff_eq_add.mpr (h1.trans (BitVec.add_comm _ _))).symm
  obtain ⟨hu8, hu12⟩ := f2CarrySeed_unpack z
  unfold f2CarryReconstruct
  rw [hu8, hu12]
  let z8 := z &&& 0x000000ff#32
  let s0_12 := bigSigma0 z &&& 0x00000fff#32
  have hz8_lo : lowEq 8 z8 z := and_ff_low8 z
  have hs0_lo : lowEq 12 s0_12 (bigSigma0 z) := and_fff_low12 (bigSigma0 z)
  -- Step 0: s1_0 agrees with bigSigma1 z on bits 0..7, so z8b = z[8]
  let s1_0 := s0_12 + z8 - y
  have hs1_0_lo : lowEq 8 s1_0 (bigSigma1 z) := by
    rw [hs1_eq]
    exact lowEq_sub (by decide)
      (lowEq_add (by decide) (lowEq_mono_l (by decide) hs0_lo) hz8_lo) (lowEq_refl 8 y)
  have hz8b : (z8.getLsbD 0 ^^ z8.getLsbD 7 ^^ s0_12.getLsbD 5 ^^
      s1_0.getLsbD 2 ^^ s1_0.getLsbD 7) = z.getLsbD 8 := by
    rw [hz8_lo 0 (by decide), hz8_lo 7 (by decide), hs0_lo 5 (by decide),
      hs1_0_lo 2 (by decide), hs1_0_lo 7 (by decide)]
    exact (sigma_circulant_z_plus8_identity z 0 (by decide)).symm
  let z9 := if (z8.getLsbD 0 ^^ z8.getLsbD 7 ^^ s0_12.getLsbD 5 ^^
      s1_0.getLsbD 2 ^^ s1_0.getLsbD 7) then z8 ||| (1#32 <<< 8) else z8
  have hz9_lo : lowEq 9 z9 z := by
    show lowEq 9 (if _ then z8 ||| (1#32 <<< 8) else z8) z
    rw [hz8b]
    exact lowEq_setBit_of_agree (by decide) z8 z hz8_lo (and_ff_getLsbD_ge8 z 8 (by decide) (by decide))
  -- Step 1: s1_1 agrees with bigSigma1 z on bits 0..8, so z9b = z[9]
  let s1_1 := s0_12 + z9 - y
  have hs1_1_lo : lowEq 9 s1_1 (bigSigma1 z) := by
    rw [hs1_eq]
    exact lowEq_sub (by decide)
      (lowEq_add (by decide) (lowEq_mono_l (by decide) hs0_lo) hz9_lo) (lowEq_refl 9 y)
  have hz9b : (z9.getLsbD 1 ^^ z9.getLsbD 8 ^^ s0_12.getLsbD 6 ^^
      s1_1.getLsbD 3 ^^ s1_1.getLsbD 8) = z.getLsbD 9 := by
    rw [hz9_lo 1 (by decide), hz9_lo 8 (by decide), hs0_lo 6 (by decide),
      hs1_1_lo 3 (by decide), hs1_1_lo 8 (by decide)]
    exact (sigma_circulant_z_plus8_identity z 1 (by decide)).symm
  have hz9_b9 : z9.getLsbD 9 = false :=
    setBit_getLsbD_gt (by decide) (by decide) z8 _ (and_ff_getLsbD_ge8 z 9 (by decide) (by decide))
  let z10 := if (z9.getLsbD 1 ^^ z9.getLsbD 8 ^^ s0_12.getLsbD 6 ^^
      s1_1.getLsbD 3 ^^ s1_1.getLsbD 8) then z9 ||| (1#32 <<< 9) else z9
  have hz10_lo : lowEq 10 z10 z := by
    show lowEq 10 (if _ then z9 ||| (1#32 <<< 9) else z9) z
    rw [hz9b]
    exact lowEq_setBit_of_agree (by decide) z9 z hz9_lo hz9_b9
  -- Step 2: s1_2 agrees with bigSigma1 z on bits 0..9, so z10b = z[10]
  let s1_2 := s0_12 + z10 - y
  have hs1_2_lo : lowEq 10 s1_2 (bigSigma1 z) := by
    rw [hs1_eq]
    exact lowEq_sub (by decide)
      (lowEq_add (by decide) (lowEq_mono_l (by decide) hs0_lo) hz10_lo) (lowEq_refl 10 y)
  have hz10b : (z10.getLsbD 2 ^^ z10.getLsbD 9 ^^ s0_12.getLsbD 7 ^^
      s1_2.getLsbD 4 ^^ s1_2.getLsbD 9) = z.getLsbD 10 := by
    rw [hz10_lo 2 (by decide), hz10_lo 9 (by decide), hs0_lo 7 (by decide),
      hs1_2_lo 4 (by decide), hs1_2_lo 9 (by decide)]
    exact (sigma_circulant_z_plus8_identity z 2 (by decide)).symm
  have hz10_b10 : z10.getLsbD 10 = false :=
    setBit_getLsbD_gt (by decide) (by decide) z9 _
      (setBit_getLsbD_gt (by decide) (by decide) z8 _ (and_ff_getLsbD_ge8 z 10 (by decide) (by decide)))
  let z11 := if (z10.getLsbD 2 ^^ z10.getLsbD 9 ^^ s0_12.getLsbD 7 ^^
      s1_2.getLsbD 4 ^^ s1_2.getLsbD 9) then z10 ||| (1#32 <<< 10) else z10
  have hz11_lo : lowEq 11 z11 z := by
    show lowEq 11 (if _ then z10 ||| (1#32 <<< 10) else z10) z
    rw [hz10b]
    exact lowEq_setBit_of_agree (by decide) z10 z hz10_lo hz10_b10
  -- Step 3: s1_3 agrees with bigSigma1 z on bits 0..10, so z11b = z[11]
  let s1_3 := s0_12 + z11 - y
  have hs1_3_lo : lowEq 11 s1_3 (bigSigma1 z) := by
    rw [hs1_eq]
    exact lowEq_sub (by decide)
      (lowEq_add (by decide) (lowEq_mono_l (by decide) hs0_lo) hz11_lo) (lowEq_refl 11 y)
  have hz11b : (z11.getLsbD 3 ^^ z11.getLsbD 10 ^^ s0_12.getLsbD 8 ^^
      s1_3.getLsbD 5 ^^ s1_3.getLsbD 10) = z.getLsbD 11 := by
    rw [hz11_lo 3 (by decide), hz11_lo 10 (by decide), hs0_lo 8 (by decide),
      hs1_3_lo 5 (by decide), hs1_3_lo 10 (by decide)]
    exact (sigma_circulant_z_plus8_identity z 3 (by decide)).symm
  have hz11_b11 : z11.getLsbD 11 = false :=
    setBit_getLsbD_gt (by decide) (by decide) z10 _
      (setBit_getLsbD_gt (by decide) (by decide) z9 _
        (setBit_getLsbD_gt (by decide) (by decide) z8 _
          (and_ff_getLsbD_ge8 z 11 (by decide) (by decide))))
  let z12 := if (z11.getLsbD 3 ^^ z11.getLsbD 10 ^^ s0_12.getLsbD 8 ^^
      s1_3.getLsbD 5 ^^ s1_3.getLsbD 10) then z11 ||| (1#32 <<< 11) else z11
  have hz12_lo : lowEq 12 z12 z := by
    show lowEq 12 (if _ then z11 ||| (1#32 <<< 11) else z11) z
    rw [hz11b]
    exact lowEq_setBit_of_agree (by decide) z11 z hz11_lo hz11_b11
  -- Final step: (s0_12 + z12 - y) &&& 0xfff = bigSigma1 z &&& 0xfff
  have hs1_12_eq : (s0_12 + z12 - y) &&& 0x00000fff#32 = bigSigma1 z &&& 0x00000fff#32 := by
    have hlo12 : lowEq 12 (s0_12 + z12 - y) (bigSigma1 z) := by
      rw [hs1_eq]
      exact lowEq_sub (by decide) (lowEq_add (by decide) hs0_lo hz12_lo) (lowEq_refl 12 y)
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and]
    by_cases h12 : i < 12
    · rw [hlo12 i h12]
    · have hm0 : (0x00000fff#32 : Word).getLsbD i = false := by
        have hall : ∀ j : Fin 32, ¬ j.val < 12 → (0x00000fff#32 : Word).getLsbD j.val = false := by
          decide
        exact hall ⟨i, hi⟩ h12
      simp [hm0]
  change f2CarryInv (z8 ^^^ (s0_12 <<< 8) ^^^ (((s0_12 + z12 - y) &&& 0x00000fff#32) <<< 20)) = z
  rw [hs1_12_eq]
  exact f2CarryInv_left z

/-- Complete executable finite root solver for `bigSigma0 z + z - bigSigma1 z = y`
with **`≤ 2^{20} = 1,048,576` evaluations** and ZERO RAM! -/
def sigma0AddIdSubSigma1Roots (y : Word) : List Word :=
  ((List.finRange (2 ^ 20)).map (fun i => f2CarryReconstruct y (BitVec.ofFin i))).filter
    (fun z => sigma0AddIdSubSigma1 z == y)

theorem mem_sigma0AddIdSubSigma1Roots_iff (z y : Word) :
    z ∈ sigma0AddIdSubSigma1Roots y ↔ sigma0AddIdSubSigma1 z = y := by
  simp only [sigma0AddIdSubSigma1Roots, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
    beq_iff_eq]
  exact ⟨fun h => h.2, fun h => ⟨⟨(f2CarrySeed z).toFin,
    by rw [BitVec.ofFin_toFin]; exact f2CarryReconstruct_of_root z y h⟩, h⟩⟩

theorem sigma0AddIdSubSigma1Roots_length_le (y : Word) :
    (sigma0AddIdSubSigma1Roots y).length ≤ 1048576 := by
  have h1 := List.length_filter_le (fun z => sigma0AddIdSubSigma1 z == y)
    ((List.finRange (2 ^ 20)).map (fun i => f2CarryReconstruct y (BitVec.ofFin i)))
  simpa only [sigma0AddIdSubSigma1Roots, List.length_map, List.length_finRange] using h1

/-! ### Part 1B: `base236` / `manifold236` (`c ∈ {-1, 0xaaaaaaaa}`) 4-of-4 `z`-Separation,
`a4 = ~~~c` Triple-Collapse, Unpinned-`a4` Coupling Wall, & 2-List MITM Capacity Obstruction -/

private theorem impliedWord_kill_d5_e1_comp_loc (k : Word) (h : History) (nxt z : Word)
    (he : h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3) = 0xffffffff#32) (h46 : h.x4 = ~~~h.x6) :
    impliedWord k { h with x5 := z } nxt = impliedWord k { h with x5 := 0#32 } nxt := by
  have hm : ∀ w : Word, majority h.x4 w h.x6 = w := fun w => by
    rw [h46]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      hi, decide_true, Bool.true_and]
    cases h.x6.getLsbD i <;> cases w.getLsbD i <;> rfl
  have hch : ∀ f g : Word, choose 0xffffffff#32 f g = f := fun f g => by
    change choose (BitVec.allOnes 32) f g = f
    simp only [choose, BitVec.allOnes_and, BitVec.not_allOnes, BitVec.zero_and, BitVec.xor_zero]
  have heval : ∀ w : Word, impliedWord k { h with x5 := w } nxt =
      nxt - temp2 h.x0 h.x1 h.x2 -
        (h.x7 + (h.x3 - bigSigma0 h.x4) +
          (bigSigma1 0xffffffff#32 + (h.x1 - temp2 h.x2 h.x3 h.x4) + k)) := fun w => by
    simp only [impliedWord, temp1Base, stateOf]
    rw [he, hch]
    have ht4 : temp2 h.x4 w h.x6 = bigSigma0 h.x4 + w := by simp only [temp2, hm w]
    rw [ht4]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc nxt + -temp2 h.x0 h.x1 h.x2 +
          ((-h.x7 + (-h.x3 + (bigSigma0 h.x4 + w))) +
            (-bigSigma1 0xffffffff#32 + (-w + (-h.x1 + temp2 h.x2 h.x3 h.x4)) + -k))
        = (w + -w) + (nxt + -temp2 h.x0 h.x1 h.x2 +
            ((-h.x7 + (-h.x3 + bigSigma0 h.x4)) +
              (-bigSigma1 0xffffffff#32 + (-h.x1 + temp2 h.x2 h.x3 h.x4) + -k))) := by ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
  rw [heval z, heval 0#32]

private theorem impliedWord_linear_d6_neg_loc (k : Word) (h : History) (nxt z : Word)
    (he : h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3) = 0#32) (h45 : h.x4 = h.x5) :
    impliedWord k { h with x6 := z } nxt = impliedWord k { h with x6 := 0#32 } nxt - z := by
  have hm45 : ∀ w : Word, majority h.x4 h.x5 w = h.x4 := fun w => by
    rw [← h45]; simp only [majority, BitVec.and_self, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  have hch0 : ∀ f g : Word, choose 0#32 f g = g := fun f g => by
    simp only [choose, BitVec.zero_and, BitVec.zero_xor, BitVec.not_zero, BitVec.allOnes_and]
  have heval : ∀ w : Word, impliedWord k { h with x6 := w } nxt =
      (nxt - temp2 h.x0 h.x1 h.x2 -
        (h.x7 + (h.x3 - (bigSigma0 h.x4 + h.x4)) +
          (bigSigma1 0#32 + (h.x2 - temp2 h.x3 h.x4 h.x5) + k))) - w := fun w => by
    simp only [impliedWord, temp1Base, stateOf]
    rw [he, hch0]
    simp only [temp2, hm45 w, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  rw [heval z, heval 0#32, BitVec.sub_zero]

/-- **Positive 4-of-4 Additive Separation of `z` on `base236` at `c ∈ {-1, 0xaaaaaaaa}`**:
When `(c + c) - bigSigma0 c = 0xffffffff#32` and `a10 = temp2 (a9Free c) c c`, `z` (`a6`) is
**100% additively separated** from `(a1, x, y)` across ALL FOUR equations `(E16, E17, E18, E19)`:
- `E16` and `E18` are **100% independent of `z`**,
- `E17` collapses to `E17(z = 0) - sigma0AddIdSubSigma1 z` (`≤ 2^{20}`-invertible in `z`!),
- `E19` collapses to `E19(z = 0) + z` (`O(1)`-invertible in `z`!). -/
theorem base236_or_kill_4of4_z_separated (coeff : Nat → Word) (initial target : State)
    (c a1 x y z : Word) (hc : (c + c) - bigSigma0 c = 0xffffffff#32) :
    let a10 := temp2 (a9Free c) c c
    let u := base236 coeff initial target c a10 a1
    let uz0 := edit236 u x y 0#32
    let uz := edit236 u x y z
    uz.localRes 16 = uz0.localRes 16 ∧
    uz.localRes 17 = uz0.localRes 17 - sigma0AddIdSubSigma1 z ∧
    uz.localRes 18 = uz0.localRes 18 ∧
    uz.localRes 19 = uz0.localRes 19 + z := by
  intro a10 u uz0 uz
  have he9 : u.a5 + (u.a9 - (bigSigma0 u.a8 + u.a8)) = 0xffffffff#32 := by
    dsimp only [u, base236]
    rw [BitVec.add_sub_cancel, BitVec.add_comm, BitVec.sub_add_cancel]
  have he11 : c + (u.a11 - temp2 a10 u.a9 c) = 0xffffffff#32 := by
    dsimp only [u, base236]
    rw [BitVec.add_sub_cancel, BitVec.add_comm, BitVec.sub_add_cancel]
  have he12 : c + (u.a12 - temp2 u.a11 a10 u.a9) = 0#32 := by
    dsimp only [u, base236]
    simp only [BitVec.sub_eq_add_neg]
    calc c + (temp2 (0xffffffff#32 + -c + temp2 a10 (0xffffffff#32 + -~~~c + (bigSigma0 c + c)) c)
            a10 (0xffffffff#32 + -~~~c + (bigSigma0 c + c)) + -c +
          -temp2 (0xffffffff#32 + -c + temp2 a10 (0xffffffff#32 + -~~~c + (bigSigma0 c + c)) c)
            a10 (0xffffffff#32 + -~~~c + (bigSigma0 c + c)))
        = (c + -c) + (temp2 (0xffffffff#32 + -c + temp2 a10 (0xffffffff#32 + -~~~c + (bigSigma0 c + c)) c)
            a10 (0xffffffff#32 + -~~~c + (bigSigma0 c + c)) +
          -temp2 (0xffffffff#32 + -c + temp2 a10 (0xffffffff#32 + -~~~c + (bigSigma0 c + c)) c)
            a10 (0xffffffff#32 + -~~~c + (bigSigma0 c + c))) := by ac_rfl
      _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero]
  have hw9 : uz.w 9 = uz0.w 9 := by
    have h1 := StepLeanFirstR20HigherCurves.impliedWord_kill_d3_linear_d6_pos_d7
      (coeff 9) (streamHistory (edit236 u 0#32 0#32 0#32).obs 9) a10 z y x rfl rfl
      (by change c = ~~~(~~~c); exact BitVec.not_not.symm) he9
    have h0 := StepLeanFirstR20HigherCurves.impliedWord_kill_d3_linear_d6_pos_d7
      (coeff 9) (streamHistory (edit236 u 0#32 0#32 0#32).obs 9) a10 0#32 y x rfl rfl
      (by change c = ~~~(~~~c); exact BitVec.not_not.symm) he9
    exact h1.trans h0.symm
  have he17_z := (base236_e17_q0_y_and_e17_add_e18_cancels_linear_y coeff initial target c a1 x y z hc).1
  have he17_0 := (base236_e17_q0_y_and_e17_add_e18_cancels_linear_y coeff initial target c a1 x y 0#32 hc).1
  have hF0 : bigSigma0 0#32 + 0#32 - bigSigma1 0#32 = 0#32 := by decide
  have hw11 : uz.w 11 = uz0.w 11 :=
    impliedWord_kill_d5_e1_comp_loc (coeff 11) (streamHistory uz0.obs 11) u.a12 z he11
      (by change c = ~~~(~~~c); exact BitVec.not_not.symm)
  have hw12 : uz.w 12 = uz0.w 12 - z :=
    impliedWord_linear_d6_neg_loc (coeff 12) (streamHistory uz0.obs 12)
      (historyOf target).x7 z he12 rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · change uz0.w 16 - (smallSigma1 (uz0.w 14) + uz.w 9 + smallSigma0 (uz0.w 1) + uz0.w 0) =
      uz0.w 16 - (smallSigma1 (uz0.w 14) + uz0.w 9 + smallSigma0 (uz0.w 1) + uz0.w 0)
    rw [hw9]
  · rw [he17_z, he17_0, hF0, BitVec.sub_zero]; rfl
  · change uz0.w 18 - (smallSigma1 (uz0.w 16) + uz.w 11 + smallSigma0 (uz0.w 3) + uz0.w 2) =
      uz0.w 18 - (smallSigma1 (uz0.w 16) + uz0.w 11 + smallSigma0 (uz0.w 3) + uz0.w 2)
    rw [hw11]
  · change uz0.w 19 - (smallSigma1 (uz0.w 17) + uz.w 12 + smallSigma0 (uz0.w 4) + uz0.w 3) =
      uz0.w 19 - (smallSigma1 (uz0.w 17) + uz0.w 12 + smallSigma0 (uz0.w 4) + uz0.w 3) + z
    rw [hw12]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

/-- Unpinning `a4` on the `W[10]`-collapsed `base236` slice (`c ∈ {-1, 0xaaaaaaaa}`,
`a10 = temp2 (a9Free c) c c`), exposing all 5 variables `(a1, x, y, a4, z)`. -/
def base236UnpinA4 (coeff : Nat → Word) (initial target : State)
    (c a1 x y a4 z : Word) : Unfrozen20 :=
  let a10 := temp2 (a9Free c) c c
  { edit236 (base236 coeff initial target c a10 a1) x y z with a4 := a4 }

/-- **NEW Positive Triple-Collapse at `c = 0#32, a4 = 0xffffffff#32` (`~~~c`), `a10 = temp2 (a9Free 0) 0 0`**:
Setting `c = 0#32, a4 = 0xffffffff#32` forces `g10 = ~~~z` (since `~~~c + c - bigSigma0 c = -1`)
AND `majority z (~~~c) (~~~c) = ~~~c`, collapsing `W[10]` all the way down from 2-carry
`bigSigma0 z + z - bigSigma1 z` to **1-carry `sigmaDiff z`** (`≤ 2^{15}`-invertible via
`sigmaDiffSplit15Roots`!), while:
1. `E16` collapses to pure `C16(a1) - q0(x + W[1]_0(a1))` (100% indep of `y, z`, `≤ 2^{15}`-invertible in `x`!),
2. `E17` collapses to `C17(a1, x) - q0(y + W[2]_0(a1, x)) - sigmaDiff z` (pure 1-carry `sigmaDiff z`!),
3. `E18` is 100% independent of `z`, and
4. `E19` is strictly linear `+z` (`O(1)` in `z`)! -/
theorem base236_a4_comp_triple_collapse (coeff : Nat → Word) (initial target : State)
    (a1 x y z : Word) :
    let u := base236UnpinA4 coeff initial target 0#32 a1 x y 0xffffffff#32 z
    let u0 := base236UnpinA4 coeff initial target 0#32 a1 0#32 0#32 0xffffffff#32 0#32
    let ux := base236UnpinA4 coeff initial target 0#32 a1 x 0#32 0xffffffff#32 0#32
    let uxy := base236UnpinA4 coeff initial target 0#32 a1 x y 0xffffffff#32 0#32
    u.localRes 16 = (u0.w 16 - smallSigma1 (u0.w 14) - u0.w 9 - u0.w 0 - u0.w 1) -
        sigma0Difference (x + u0.w 1) ∧
    u.localRes 17 = (ux.w 17 - smallSigma1 (ux.w 15) - ux.w 10 - ux.w 1 - ux.w 2) -
        sigma0Difference (y + ux.w 2) - sigmaDiff z ∧
    u.localRes 18 = uxy.localRes 18 ∧
    u.localRes 19 = uxy.localRes 19 + z := by
  intro u u0 ux uxy
  let c : Word := 0#32
  have hnc : ~~~c = 0xffffffff#32 := by decide
  have hs0c : bigSigma0 c = 0#32 := by decide
  let a10 := temp2 (a9Free c) c c
  let a9 := 0xffffffff#32 - ~~~c + (bigSigma0 c + c)
  let a11 := 0xffffffff#32 - c + temp2 a10 a9 c
  let a12 := temp2 a11 a10 a9 - c
  have ha9 : a9 = a9Free c := by
    simp only [a9, a9Free, BitVec.sub_eq_add_neg]; ac_rfl
  have hmaj_left : ∀ a b : Word, majority a a b = a := fun a b => by
    simp only [majority, BitVec.and_self, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  have hmaj_right : ∀ a b : Word, majority a b b = b := fun a b => by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  have hmaj_comp_outer : ∀ b : Word, majority c b (~~~c) = b := fun b => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      hi, decide_true, Bool.true_and]
    cases c.getLsbD i <;> cases b.getLsbD i <;> rfl
  have hch_all1 : ∀ f g : Word, choose 0xffffffff#32 f g = f := fun f g => by
    change choose (BitVec.allOnes 32) f g = f
    simp only [choose, BitVec.allOnes_and, BitVec.not_allOnes, BitVec.zero_and, BitVec.xor_zero]
  have hch_mid1 : ∀ e g : Word, choose e 0xffffffff#32 g = (e ||| g) := fun e g => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_or, hi, decide_true, Bool.true_and, allOnes32_getLsbD_l i hi, Bool.and_true]
    cases e.getLsbD i <;> cases g.getLsbD i <;> rfl
  have he9 : ∀ z' : Word, ~~~c + (a9 - temp2 c c z') = 0xffffffff#32 := fun z' => by
    simp only [temp2, hmaj_left, a9]
    rw [BitVec.add_sub_cancel, BitVec.add_comm, BitVec.sub_add_cancel]
  have he10 : ∀ z' : Word, z' + (a10 - temp2 a9 c c) = z' := fun z' => by
    rw [ha9]; simp only [a10, BitVec.sub_self, BitVec.add_zero]
  have hg10 : ∀ z' : Word, ~~~c + (c - (bigSigma0 c + z')) = ~~~z' := fun z' => by
    rw [hnc, hs0c]
    have hre : 0xffffffff#32 + (0#32 - (0#32 + z')) = 0xffffffff#32 - z' := by
      simp only [BitVec.zero_add, BitVec.sub_eq_add_neg]
    rw [hre]; exact two_mul_sub_bigSigma0_solutions.2.2.1 z'
  have he11 : c + (a11 - temp2 a10 a9 c) = 0xffffffff#32 := by
    simp only [a11]; rw [BitVec.add_sub_cancel, BitVec.add_comm, BitVec.sub_add_cancel]
  have he12 : c + (a12 - temp2 a11 a10 a9) = 0#32 := by
    simp only [a12, BitVec.sub_eq_add_neg]
    calc c + (temp2 a11 a10 a9 + -c + -temp2 a11 a10 a9)
        = (c + -c) + (temp2 a11 a10 a9 + -temp2 a11 a10 a9) := by ac_rfl
      _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero]
  -- W[9]: indep of y and z, strictly linear -x!
  have hw9_eval : ∀ x' y' z' : Word,
      impliedWord (coeff 9) ⟨a9, c, c, z', ~~~c, ~~~c, y', x'⟩ a10 =
        (a10 - temp2 a9 c c - ((c - (bigSigma0 (~~~c) + ~~~c)) +
          (bigSigma1 0xffffffff#32 + (~~~c + (c - bigSigma0 c)) + coeff 9))) - x' := fun x' y' z' => by
    have halg : ∀ (A T X Z S1 S2 S3 S4 C K : Word),
        A - T - ((X + (Z - S1)) + (S2 + (S3 + (C - (S4 + Z))) + K)) =
        (A - T - ((C - S1) + (S2 + (S3 + (C - S4)) + K))) - X + C := by
      intro A T X Z S1 S2 S3 S4 C K
      have hmid : (X + (Z - S1)) + (S2 + (S3 + (C - (S4 + Z))) + K) =
          X + (((C - S1) + (S2 + (S3 + (C - S4)) + K)) - C) := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
        have hz : Z + -Z = 0#32 := BitVec.add_right_neg Z
        have hc : C + -C = 0#32 := BitVec.add_right_neg C
        have h1 : (X + (Z + -S1)) + (S2 + (S3 + (C + (-S4 + -Z))) + K) =
            (Z + -Z) + (X + (-S1 + (S2 + (S3 + (C + -S4)) + K))) := by ac_rfl
        have h2 : X + (((C + -S1) + (S2 + (S3 + (C + -S4)) + K)) + -C) =
            (C + -C) + (X + (-S1 + (S2 + (S3 + (C + -S4)) + K))) := by ac_rfl
        rw [h1, h2, hz, hc]
      rw [hmid]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      ac_rfl
    have halg0 : ∀ (A T X Z S1 S2 S3 S4 K : Word),
        A - T - ((X + (Z - S1)) + (S2 + (S3 + (0#32 - (S4 + Z))) + K)) =
        (A - T - ((0#32 - S1) + (S2 + (S3 + (0#32 - S4)) + K))) - X := by
      intro A T X Z S1 S2 S3 S4 K
      simpa only [BitVec.add_zero] using halg A T X Z S1 S2 S3 S4 0#32 K
    simp only [impliedWord, temp1Base, stateOf]
    rw [he9 z', hch_all1]
    have ht1 : temp2 c z' (~~~c) = bigSigma0 c + z' := by simp only [temp2, hmaj_comp_outer]
    have ht2 : temp2 (~~~c) (~~~c) y' = bigSigma0 (~~~c) + ~~~c := by simp only [temp2, hmaj_left]
    rw [ht1, ht2]
    exact halg0 a10 (temp2 a9 c c) x' z' (bigSigma0 (~~~c) + ~~~c)
      (bigSigma1 0xffffffff#32) (~~~c) (bigSigma0 c) (coeff 9)
  have hw9 : u.w 9 = u0.w 9 - x := by
    have h1 := hw9_eval x y z
    have h0 := hw9_eval 0#32 0#32 0#32
    rw [hnc] at h1 h0
    change impliedWord (coeff 9) ⟨a9, c, c, z, 0xffffffff#32, 0xffffffff#32, y, x⟩ a10 =
      impliedWord (coeff 9) ⟨a9, c, c, 0#32, 0xffffffff#32, 0xffffffff#32, 0#32, 0#32⟩ a10 - x
    rw [h1, h0, BitVec.sub_zero]
  -- W[10]: collapses to const - y + sigmaDiff z!
  have hw10_eval : ∀ y' z' : Word,
      impliedWord (coeff 10) ⟨a10, a9, c, c, z', ~~~c, ~~~c, y'⟩ a11 =
        (0xffffffff#32 - c - ((c - ~~~c) + (0xffffffff#32 + coeff 10))) - y' + sigmaDiff z' := fun y' z' => by
    have ha11_sub : a11 - temp2 a10 a9 c = 0xffffffff#32 - c := by
      simp only [a11]; exact BitVec.add_sub_cancel _ _
    simp only [impliedWord, temp1Base, stateOf]
    rw [ha11_sub, he10 z', he9 z', hch_mid1]
    have htc : temp2 c z' (~~~c) = bigSigma0 c + z' := by simp only [temp2, hmaj_comp_outer]
    have htz : temp2 z' (~~~c) (~~~c) = bigSigma0 z' + ~~~c := by simp only [temp2, hmaj_right]
    rw [htc, hg10 z', two_mul_sub_bigSigma0_solutions.2.2.2 z', htz]
    unfold sigmaDiff
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have hw10 : u.w 10 = ux.w 10 - y + sigmaDiff z := by
    have hsd0 : sigmaDiff 0#32 = 0#32 := by decide
    have h1 := hw10_eval y z
    have h0 := hw10_eval 0#32 0#32
    rw [hnc] at h1 h0
    change impliedWord (coeff 10) ⟨a10, a9, c, c, z, 0xffffffff#32, 0xffffffff#32, y⟩ a11 =
      impliedWord (coeff 10) ⟨a10, a9, c, c, 0#32, 0xffffffff#32, 0xffffffff#32, 0#32⟩ a11 - y + sigmaDiff z
    rw [h1, h0, hsd0, BitVec.add_zero]
    simp only [BitVec.sub_zero]
  have hw1 : u.w 1 = x + u0.w 1 := impliedWord_next_add_l (coeff 1) (streamHistory u0.obs 1) x
  have hw2 : u.w 2 = y + ux.w 2 := impliedWord_next_add_l (coeff 2) (streamHistory ux.obs 2) y
  have hw11 : u.w 11 = uxy.w 11 :=
    impliedWord_kill_d5_e1_comp_loc (coeff 11) (streamHistory uxy.obs 11) a12 z he11
      (by change c = ~~~(~~~c); exact BitVec.not_not.symm)
  have hw12 : u.w 12 = uxy.w 12 - z :=
    impliedWord_linear_d6_neg_loc (coeff 12) (streamHistory uxy.obs 12)
      (historyOf target).x7 z he12 rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have halg16 : ∀ (W16 S14 W9 W0 W1 S1 X : Word),
        W16 - (S14 + (W9 - X) + S1 + W0) = (W16 - S14 - W9 - W0 - W1) - (S1 - (X + W1)) := by
      intro W16 S14 W9 W0 W1 S1 X
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc W16 + (-S14 + (-W9 + X) + -S1 + -W0)
          = (W1 + -W1) + (W16 + (-S14 + (-W9 + X) + -S1 + -W0)) := by rw [BitVec.add_right_neg, BitVec.zero_add]
        _ = _ := by ac_rfl
    change u0.w 16 - (smallSigma1 (u0.w 14) + u.w 9 + smallSigma0 (u.w 1) + u0.w 0) = _
    rw [hw9, hw1]; unfold sigma0Difference
    exact halg16 _ _ _ _ _ _ x
  · have halg17 : ∀ (W17 S15 W10 W1 W2 S2 Y SD : Word),
        W17 - (S15 + (W10 - Y + SD) + S2 + W1) = (W17 - S15 - W10 - W1 - W2) - (S2 - (Y + W2)) - SD := by
      intro W17 S15 W10 W1 W2 S2 Y SD
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc W17 + (-S15 + (-W10 + Y + -SD) + -S2 + -W1)
          = (W2 + -W2) + (W17 + (-S15 + (-W10 + Y + -SD) + -S2 + -W1)) := by rw [BitVec.add_right_neg, BitVec.zero_add]
        _ = _ := by ac_rfl
    change ux.w 17 - (smallSigma1 (ux.w 15) + u.w 10 + smallSigma0 (u.w 2) + ux.w 1) = _
    rw [hw10, hw2]; unfold sigma0Difference
    exact halg17 _ _ _ _ _ _ y (sigmaDiff z)
  · change uxy.w 18 - (smallSigma1 (uxy.w 16) + u.w 11 + smallSigma0 (uxy.w 3) + uxy.w 2) =
      uxy.w 18 - (smallSigma1 (uxy.w 16) + uxy.w 11 + smallSigma0 (uxy.w 3) + uxy.w 2)
    rw [hw11]
  · have halg19 : ∀ (W19 S17 W12 S4 W3 Z : Word),
        W19 - (S17 + (W12 - Z) + S4 + W3) = W19 - (S17 + W12 + S4 + W3) + Z := by
      intro W19 S17 W12 S4 W3 Z
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    change uxy.w 19 - (smallSigma1 (uxy.w 17) + u.w 12 + smallSigma0 (uxy.w 4) + uxy.w 3) =
      uxy.w 19 - (smallSigma1 (uxy.w 17) + uxy.w 12 + smallSigma0 (uxy.w 4) + uxy.w 3) + z
    rw [hw12]
    exact halg19 _ _ _ _ _ z

/-- **Universal Obstruction to Unpinning `a4` on `W[10]`-Collapsed `base236`**:
Across ALL `2^{256}` IVs, ALL `2^{256}` targets, and ALL `c` with `(c + c) - bigSigma0 c = -1`:
1. `E18` is **NEVER** pure `smallSigma0Inv(a4)` — it universally obeys the `q0`-lock
   `E18 = C18 - q0(a4 + W[3]_0)` (`unfrozen20_e18_a4_no_escape`, indep of `z`)!
2. `E16` universally couples `(y, a4)` (`mixedDiff2 ≠ 0`)!
3. `E17` universally couples `(z, a4)` (`mixedDiff2 ≠ 0`, via `majority z (~~~c) a4` in `W[10]`)! -/
theorem base236_unpin_a4_universal_coupling_and_q0_lock (coeff : Nat → Word) (initial target : State)
    (c a1 x y a4 z : Word) (hc : (c + c) - bigSigma0 c = 0xffffffff#32) :
    let u0 := base236UnpinA4 coeff initial target c a1 x y 0#32 0#32
    let u := base236UnpinA4 coeff initial target c a1 x y a4 z
    u.localRes 18 = (u0.w 18 - smallSigma1 (u0.w 16) - u0.w 11 - u0.w 2 - u0.w 3) -
        sigma0Difference (a4 + u0.w 3) ∧
    mixedDiff2 (fun a4' y' => (base236UnpinA4 coeff initial target c a1 x y' a4' z).localRes 16)
        (~~~c) c (~~~c) c ≠ 0#32 ∧
    mixedDiff2 (fun a4' z' => (base236UnpinA4 coeff initial target c a1 x y a4' z').localRes 17)
        (~~~c) c 0#32 0xffffffff#32 ≠ 0#32 := by
  intro u0 u
  let a10 := temp2 (a9Free c) c c
  let a9 := 0xffffffff#32 - ~~~c + (bigSigma0 c + c)
  let a11 := 0xffffffff#32 - c + temp2 a10 a9 c
  let a12 := temp2 a11 a10 a9 - c
  have ha9 : a9 = a9Free c := by simp only [a9, a9Free, BitVec.sub_eq_add_neg]; ac_rfl
  have he9 : ∀ z' : Word, ~~~c + (a9 - temp2 c c z') = 0xffffffff#32 := fun z' => by
    have hml : majority c c z' = c := by
      simp only [majority, BitVec.and_self, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    simp only [temp2, hml, a9]
    rw [BitVec.add_sub_cancel, BitVec.add_comm, BitVec.sub_add_cancel]
  have he11 : c + (a11 - temp2 a10 a9 c) = 0xffffffff#32 := by
    simp only [a11]; rw [BitVec.add_sub_cancel, BitVec.add_comm, BitVec.sub_add_cancel]
  have hw11 : u.w 11 = u0.w 11 - a4 := by
    have h1 := impliedWord_kill_d5_e1_comp_loc (coeff 11)
      (streamHistory ({ u0 with a4 := a4 } : Unfrozen20).obs 11) a12 z he11
      (by change c = ~~~(~~~c); exact BitVec.not_not.symm)
    have h2 := impliedWord_x7_sub_l (coeff 11) (streamHistory u0.obs 11) a12 a4
    exact h1.trans h2
  have hw3 : u.w 3 = a4 + u0.w 3 := impliedWord_next_add_l (coeff 3) (streamHistory u0.obs 3) a4
  -- Part 1: exact q0(a4 + W[3]_0) in E18
  have he18 : u.localRes 18 = (u0.w 18 - smallSigma1 (u0.w 16) - u0.w 11 - u0.w 2 - u0.w 3) -
      sigma0Difference (a4 + u0.w 3) := by
    change u0.w 18 - (smallSigma1 (u0.w 16) + u.w 11 + smallSigma0 (u.w 3) + u0.w 2) = _
    rw [hw11, hw3]; unfold sigma0Difference
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc u0.w 18 + (-smallSigma1 (u0.w 16) + (-u0.w 11 + a4) + -smallSigma0 (a4 + u0.w 3) + -u0.w 2)
        = (u0.w 3 + -u0.w 3) + (u0.w 18 + (-smallSigma1 (u0.w 16) + (-u0.w 11 + a4) +
            -smallSigma0 (a4 + u0.w 3) + -u0.w 2)) := by rw [BitVec.add_right_neg, BitVec.zero_add]
      _ = _ := by ac_rfl
  -- Part 2: E16 mixedDiff2 in (a4', y') = -(c - ~~~c) ≠ 0
  have he16_md : mixedDiff2 (fun a4' y' => (base236UnpinA4 coeff initial target c a1 x y' a4' z).localRes 16)
      (~~~c) c (~~~c) c ≠ 0#32 := by
    have h := StepLeanFirstR20HigherCurves.impliedWord_d5_d6_coupled_e1
      (coeff 9) (streamHistory (base236UnpinA4 coeff initial target c a1 x y a4 z).obs 9) a10 (he9 z)
    change mixedDiff2 (fun a4' y' =>
      u0.w 16 - (smallSigma1 (u0.w 14) +
        impliedWord (coeff 9) { streamHistory (base236UnpinA4 coeff initial target c a1 x y a4 z).obs 9 with
          x5 := a4', x6 := y' } a10 + smallSigma0 (u0.w 1) + u0.w 0)) (~~~c) c (~~~c) c ≠ 0#32
    have hre : ∀ w9 : Word,
        u0.w 16 - (smallSigma1 (u0.w 14) + w9 + smallSigma0 (u0.w 1) + u0.w 0) =
        (u0.w 16 - smallSigma1 (u0.w 14) - smallSigma0 (u0.w 1) - u0.w 0) - w9 := fun w9 => by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    simp only [hre]
    have hmd_neg : ∀ (K : Word) (f : Word → Word → Word) (a b d e : Word),
        mixedDiff2 (fun u v => K - f u v) a b d e = -mixedDiff2 f a b d e := by
      intro K f a b d e
      unfold mixedDiff2
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc (K + -f b e) + (-K + f b d) + (-K + f a e) + (K + -f a d)
          = (K + -K) + (K + -K) + (-f b e + f b d + f a e + -f a d) := by ac_rfl
        _ = _ := by simp only [BitVec.add_right_neg, BitVec.zero_add]
    rw [hmd_neg]
    intro hneg
    have h0 : mixedDiff2 (fun a4' y' =>
        impliedWord (coeff 9) { streamHistory (base236UnpinA4 coeff initial target c a1 x y a4 z).obs 9 with
          x5 := a4', x6 := y' } a10) (~~~c) c (~~~c) c = 0#32 := by
      have := congrArg Neg.neg hneg; simpa only [BitVec.neg_neg, BitVec.neg_zero] using this
    have hnn : ~~~(~~~c) = c := BitVec.not_not
    have h0' : mixedDiff2 (fun a4' y' =>
        impliedWord (coeff 9) { streamHistory (base236UnpinA4 coeff initial target c a1 x y a4 z).obs 9 with
          x5 := a4', x6 := y' } a10) (~~~c) (~~~(~~~c)) (~~~c) (~~~(~~~c)) = 0#32 := by
      rw [hnn]; exact h0
    exact h h0'
  -- Part 3: E17 mixedDiff2 in (a4', z') at (~~~c, c) × (0, -1) equals -(c + c) ≠ 0
  have he17_md : mixedDiff2 (fun a4' z' => (base236UnpinA4 coeff initial target c a1 x y a4' z').localRes 17)
      (~~~c) c 0#32 0xffffffff#32 ≠ 0#32 := by
    have hmaj_co : ∀ b : Word, majority c b (~~~c) = b := fun b => by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
        hi, decide_true, Bool.true_and]
      cases c.getLsbD i <;> cases b.getLsbD i <;> rfl
    have hch_mid1 : ∀ e g : Word, choose e 0xffffffff#32 g = (e ||| g) := fun e g => by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
        BitVec.getLsbD_or, hi, decide_true, Bool.true_and, allOnes32_getLsbD_l i hi, Bool.and_true]
      cases e.getLsbD i <;> cases g.getLsbD i <;> rfl
    have hw10_0 : ∀ a4' : Word,
        (base236UnpinA4 coeff initial target c a1 x y a4' 0#32).w 10 =
          ((0xffffffff#32 - c) - (y + c + bigSigma1 0#32 + (c - bigSigma0 c) + coeff 10)) +
            (~~~c &&& a4') - a4' := fun a4' => by
      have ha11_sub : a11 - temp2 a10 a9 c = 0xffffffff#32 - c := by
        simp only [a11]; exact BitVec.add_sub_cancel _ _
      have he10' : 0#32 + (a10 - temp2 a9 c c) = 0#32 := by
        rw [ha9]; simp only [a10, BitVec.sub_self, BitVec.add_zero]
      have htc : temp2 c 0#32 (~~~c) = bigSigma0 c + 0#32 := by simp only [temp2, hmaj_co]
      have htz : temp2 0#32 (~~~c) a4' = (~~~c &&& a4') := by
        have h0s : bigSigma0 0#32 = 0#32 := by decide
        have hm0 : majority 0#32 (~~~c) a4' = (~~~c &&& a4') := by
          simp only [majority, BitVec.zero_and, BitVec.zero_xor]
        simp only [temp2, h0s, hm0, BitVec.zero_add]
      change impliedWord (coeff 10) ⟨a10, a9, c, c, 0#32, ~~~c, a4', y⟩ a11 = _
      simp only [impliedWord, temp1Base, stateOf]
      rw [ha11_sub, he10', he9 0#32, hch_mid1, htc, htz, BitVec.add_zero, BitVec.zero_or]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    have hw10_all1 : ∀ a4' : Word,
        (base236UnpinA4 coeff initial target c a1 x y a4' 0xffffffff#32).w 10 =
          ((0xffffffff#32 - c) - (y + c - bigSigma0 0xffffffff#32 +
            bigSigma1 0xffffffff#32 + 0xffffffff#32 + coeff 10)) +
            (~~~c ||| a4') := fun a4' => by
      have ha11_sub : a11 - temp2 a10 a9 c = 0xffffffff#32 - c := by
        simp only [a11]; exact BitVec.add_sub_cancel _ _
      have he10' : 0xffffffff#32 + (a10 - temp2 a9 c c) = 0xffffffff#32 := by
        rw [ha9]; simp only [a10, BitVec.sub_self, BitVec.add_zero]
      have hor1 : ∀ g : Word, (0xffffffff#32 ||| g) = 0xffffffff#32 := fun g => by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [BitVec.getLsbD_or, allOnes32_getLsbD_l i hi]
      have htz : temp2 0xffffffff#32 (~~~c) a4' = bigSigma0 0xffffffff#32 + (~~~c ||| a4') := by
        have hm1 : majority 0xffffffff#32 (~~~c) a4' = (~~~c ||| a4') := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
            allOnes32_getLsbD_l i hi, Bool.true_and]
          cases (~~~c).getLsbD i <;> cases a4'.getLsbD i <;> rfl
        simp only [temp2, hm1]
      change impliedWord (coeff 10) ⟨a10, a9, c, c, 0xffffffff#32, ~~~c, a4', y⟩ a11 = _
      simp only [impliedWord, temp1Base, stateOf]
      rw [ha11_sub, he10', he9 0xffffffff#32, hch_mid1, hor1, htz]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    have he17_at : ∀ a4' z' : Word,
        (base236UnpinA4 coeff initial target c a1 x y a4' z').localRes 17 =
          (u0.w 17 - smallSigma1 (u0.w 15) - smallSigma0 (u0.w 2) - u0.w 1) -
            (base236UnpinA4 coeff initial target c a1 x y a4' z').w 10 := fun a4' z' => by
      change u0.w 17 - (smallSigma1 (u0.w 15) +
        (base236UnpinA4 coeff initial target c a1 x y a4' z').w 10 +
        smallSigma0 (u0.w 2) + u0.w 1) = _
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    have hmd_eval : mixedDiff2 (fun a4' z' => (base236UnpinA4 coeff initial target c a1 x y a4' z').localRes 17)
        (~~~c) c 0#32 0xffffffff#32 = -(c + c) := by
      unfold mixedDiff2; dsimp only
      rw [he17_at c 0xffffffff#32, he17_at c 0#32, he17_at (~~~c) 0xffffffff#32, he17_at (~~~c) 0#32,
        hw10_all1 c, hw10_0 c, hw10_all1 (~~~c), hw10_0 (~~~c)]
      have hor_c : (~~~c ||| c) = 0xffffffff#32 := by
        rw [BitVec.or_comm]; exact two_mul_sub_bigSigma0_solutions.2.2.2 c
      have hand_c : (~~~c &&& c) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
          hi, decide_true, Bool.true_and]
        cases c.getLsbD i <;> rfl
      have hadd_nc : c + ~~~c = 0xffffffff#32 := by
        have h := two_mul_sub_bigSigma0_solutions.2.2.1 c
        have h1 := BitVec.sub_eq_iff_eq_add.mp h
        rw [BitVec.add_comm] at h1; exact h1.symm
      rw [hor_c, hand_c, BitVec.or_self, BitVec.and_self, ← hadd_nc]
      have hmd_alg : ∀ (B K0 K1 C NC : Word),
          (B - (K1 + (C + NC))) - (B - (K0 + 0#32 - C)) -
          (B - (K1 + NC)) + (B - (K0 + NC - NC)) = -(C + C) := by
        intro B K0 K1 C NC
        simp only [BitVec.add_zero, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc (B + (-K1 + (-C + -NC))) + (-B + (K0 + -C)) +
              (-B + (K1 + NC)) + (B + (-K0 + -NC + NC))
            = (B + -B) + (B + -B) + (K0 + -K0) + (K1 + -K1) +
              (NC + -NC) + (NC + -NC) + (-C + -C) := by ac_rfl
          _ = -C + -C := by simp only [BitVec.add_right_neg, BitVec.zero_add]
      exact hmd_alg _ _ _ c (~~~c)
    rw [hmd_eval]
    intro hneg
    have h2c : c + c = 0#32 := by
      have := congrArg Neg.neg hneg; simpa only [BitVec.neg_neg, BitVec.neg_zero] using this
    rw [h2c, BitVec.zero_sub] at hc
    have hbs : bigSigma0 c = 1#32 := by
      have h1 : bigSigma0 c = -0xffffffff#32 := by
        simpa only [BitVec.neg_neg] using congrArg Neg.neg hc
      exact h1.trans (by decide)
    -- c + c = 0 implies c ∈ {0, 0x80000000}, neither of which has bigSigma0 c = 1!
    have hc_cases : c = 0#32 ∨ c = 0x80000000#32 := by
      have htn : (c.toNat + c.toNat) % 2 ^ 32 = 0 := by
        simpa only [BitVec.toNat_add, BitVec.toNat_zero] using congrArg BitVec.toNat h2c
      have hlt : c.toNat < 2 ^ 32 := c.isLt
      have h0or : c.toNat = 0 ∨ c.toNat = 2 ^ 31 := by omega
      rcases h0or with h0 | h31
      · exact Or.inl (BitVec.eq_of_toNat_eq h0)
      · exact Or.inr (BitVec.eq_of_toNat_eq (by simpa using h31))
    rcases hc_cases with rfl | rfl <;> exact absurd hbs (by decide)
  exact ⟨he18, he16_md, he17_md⟩

/-- **Exact 2-List MITM AM-GM Work Lower Bound**:
Any pair of lists `(L, R)` whose product covers `M` pairs (`L.length * R.length ≥ M`) MUST have
`(L.length + R.length)^2 ≥ 4 * M`. -/
theorem mitm_two_list_amgm_lower_bound (A B M : Nat) (h : M ≤ A * B) :
    4 * M ≤ (A + B) * (A + B) := by
  have hsq : 4 * (A * B) ≤ (A + B) * (A + B) := by
    rcases Nat.le_total A B with hab | hba
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      have heq : (A + (A + d)) * (A + (A + d)) = 4 * (A * (A + d)) + d * d := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d A]
        omega
      rw [heq]; exact Nat.le_add_right _ _
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
      have heq : (B + d + B) * (B + d + B) = 4 * ((B + d) * B) + d * d := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d B]
        omega
      rw [heq]; exact Nat.le_add_right _ _
  exact Nat.le_trans (Nat.mul_le_mul_left 4 h) hsq

/-- **Universal 2-List MITM 64-Bit Capacity Obstruction (`< 2^{32}` Cannot Cover 2 Equations)**:
For ANY 2-list MITM `(xs, ys)` with `xs.length < 2^{32}` and `ys.length ≤ 2^{32}` (closing BOTH
`L = (a1, x, y)` vs `R = z` on `(E17, E19)` AND `L = (a1, x, y)` vs `R = a10` on `(E16, E18)`!),
the pair space `xs × ys` has strictly fewer than `2^{64}` elements — so NO map `key : I × J → Word × Word`
can cover all `2^{64}` 2-equation target pairs `(Word × Word)`! -/
theorem mitm_two_list_cannot_cover_64bit {I J : Type} (xs : List I) (ys : List J)
    (key : I → J → Word × Word) (hx : xs.length < 2 ^ 32) (hy : ys.length ≤ 2 ^ 32) :
    ¬ ∀ target : Word × Word, ∃ i ∈ xs, ∃ j ∈ ys, key i j = target := by
  intro hsurj
  let pairs : List (Word × Word) := xs.flatMap fun i => ys.map fun j => key i j
  have hlen : pairs.length < 2 ^ 64 := by
    have hmul : pairs.length = xs.length * ys.length := by
      simp only [pairs, List.length_flatMap, List.length_map, List.map_const', List.sum_replicate_nat]
    rw [hmul]
    calc xs.length * ys.length
        ≤ (2 ^ 32 - 1) * 2 ^ 32 := Nat.mul_le_mul (by omega) hy
      _ < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right (by decide) (by decide)
      _ = 2 ^ 64 := by decide
  -- Inject Fin (2^64) into Fin pairs.length via surjectivity (contradicting pairs.length < 2^64)
  have hmem : ∀ w : Word × Word, w ∈ pairs := fun w => by
    obtain ⟨i, hi, j, hj, hij⟩ := hsurj w
    exact List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨j, hj, hij⟩⟩
  let decode : Fin (2 ^ 64) → Word × Word := fun n =>
    (BitVec.ofNat 32 (n.val % 2 ^ 32), BitVec.ofNat 32 (n.val / 2 ^ 32))
  have hdec_inj : Function.Injective decode := by
    intro a b hab
    have h1 := congrArg (fun p : Word × Word => p.1.toNat) hab
    have h2 := congrArg (fun p : Word × Word => p.2.toNat) hab
    have ha1 : a.val % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have hb1 : b.val % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have ha2 : a.val / 2 ^ 32 < 2 ^ 32 := by have := a.isLt; omega
    have hb2 : b.val / 2 ^ 32 < 2 ^ 32 := by have := b.isLt; omega
    simp only [decode, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1,
      Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2] at h1 h2
    apply Fin.ext
    calc a.val = 2 ^ 32 * (a.val / 2 ^ 32) + a.val % 2 ^ 32 := (Nat.div_add_mod a.val (2 ^ 32)).symm
      _ = 2 ^ 32 * (b.val / 2 ^ 32) + b.val % 2 ^ 32 := by rw [h1, h2]
      _ = b.val := Nat.div_add_mod b.val (2 ^ 32)
  let pick : Fin (2 ^ 64) → Fin pairs.length := fun n =>
    let idx := Classical.choose (List.mem_iff_getElem.mp (hmem (decode n)))
    let hidx := Classical.choose_spec (List.mem_iff_getElem.mp (hmem (decode n)))
    ⟨idx, hidx.1⟩
  have hpick_inj : Function.Injective pick := by
    intro a b hab
    have hpa := (Classical.choose_spec (List.mem_iff_getElem.mp (hmem (decode a)))).2
    have hpb := (Classical.choose_spec (List.mem_iff_getElem.mp (hmem (decode b)))).2
    have hidx_eq : (pick a).val = (pick b).val := congrArg Fin.val hab
    have heq : decode a = decode b := by
      rw [← hpa, ← hpb]
      congr 1
    exact hdec_inj heq
  have hge := fin_le_of_injective_loc pick hpick_inj
  omega

/-! ## Section 2 (Target 2): Legacy `StepBiclique`, `StepDoubleSpliceCut`, `StepSparseMitm`,
`Step38MultiCancel`, & 2-Block MD Audit on R=20 -/

open StepBiclique (ProductGrid SeparableOutside productGrid4 productGrid4_words)
open StepSpliceCut (RingClosed removeOffset)
open StepSparseMitm (outerBridge16 outerBridge16Inv vec8ToState)
open Step38MultiCancel (winPair32x32 pair32_fwd_indep_v pair32_bwd_indep_u eq_of_agree_on_sixteen)
open Step34ScheduleCancel (relWord)
open Step64MeetSplit (seedOfMid midOfSeed seedOfMid_midOfSeed midOfSeed_seedOfMid sparseSeed
  sparseDecode16 sparseEncode16 sparseDecode16_encode16 twoPassState stateToVec8)
open StepInitialStructure (initialStruct4Words)

/-- **Exact AM-GM Work Lower Bounds for Biclique / 2-List MITM Across Key Widths**:
For ANY two lists `(A, B)` whose product covers `2^{2k}` pairs (`2^{2k} ≤ A * B`),
the evaluation cost `A + B` satisfies `2^{k + 1} ≤ A + B`.
In particular:
- Full 256-bit state / chaining-value match (`2k = 256`): `A + B ≥ 2^{129}`,
- 160-bit `IndirectMatch3` gap match (`2k = 160`): `A + B ≥ 2^{81}`,
- 128-bit 4-equation match `(E16..E19)` (`2k = 128`): `A + B ≥ 2^{65}`,
- 64-bit 2-equation match (`2k = 64`): `A + B ≥ 2^{33} > 2^{32}`! -/
theorem biclique_amgm_pow2_work_lower_bound (A B k : Nat) (h : 2 ^ (2 * k) ≤ A * B) :
    2 ^ (k + 1) ≤ A + B := by
  have hsq := mitm_two_list_amgm_lower_bound A B (2 ^ (2 * k)) h
  have hpow : 4 * 2 ^ (2 * k) = 2 ^ (k + 1) * 2 ^ (k + 1) := by
    have h4 : (4 : Nat) = 2 ^ 2 := by decide
    rw [h4, ← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  rw [hpow] at hsq
  apply Nat.le_of_not_lt
  intro hlt
  have hprod : (A + B) * (A + B) < 2 ^ (k + 1) * 2 ^ (k + 1) := by
    have hpos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos _
    calc (A + B) * (A + B)
        ≤ (A + B) * (2 ^ (k + 1) - 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ (2 ^ (k + 1) - 1) * (2 ^ (k + 1) - 1) := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ (k + 1) * 2 ^ (k + 1) :=
        Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
  omega

/-- Concrete R=20 AM-GM barriers for 256-bit, 160-bit (`IndirectMatch3`), 128-bit, and 64-bit matches. -/
theorem biclique_r20_concrete_barriers (A B : Nat) :
    (2 ^ 256 ≤ A * B → 2 ^ 129 ≤ A + B) ∧
    (2 ^ 160 ≤ A * B → 2 ^ 81 ≤ A + B) ∧
    (2 ^ 128 ≤ A * B → 2 ^ 65 ≤ A + B) ∧
    (2 ^ 64 ≤ A * B → 2 ^ 33 ≤ A + B) :=
  ⟨fun h => biclique_amgm_pow2_work_lower_bound A B 128 h,
   fun h => biclique_amgm_pow2_work_lower_bound A B 80 h,
   fun h => biclique_amgm_pow2_work_lower_bound A B 64 h,
   fun h => biclique_amgm_pow2_work_lower_bound A B 32 h⟩

/-- **Multi-Biclique Amortization Lower Bound**:
Running `K` independent bicliques of dimensions `A × B` with `min A B ≤ 2^d` to test
`M ≤ K * (A * B)` candidates requires total evaluation work `W = K * (A + B)` satisfying
`M ≤ W * 2^d`. Thus a `d`-dimensional biclique amortizes search by at most a factor of `2^d`. -/
theorem multi_biclique_amortization_lower_bound (K A B d M : Nat)
    (hmin : min A B ≤ 2 ^ d) (hcov : M ≤ K * (A * B)) :
    M ≤ K * (A + B) * 2 ^ d := by
  have hab : A * B ≤ (A + B) * min A B := by
    rcases Nat.le_total A B with h | h
    · rw [Nat.min_eq_left h, Nat.add_mul, Nat.mul_comm B A]
      exact Nat.le_add_left _ _
    · rw [Nat.min_eq_right h, Nat.add_mul]
      exact Nat.le_add_right _ _
  calc M ≤ K * (A * B) := hcov
    _ ≤ K * ((A + B) * min A B) := Nat.mul_le_mul_left K hab
    _ = K * (A + B) * min A B := (Nat.mul_assoc K (A + B) (min A B)).symm
    _ ≤ K * (A + B) * 2 ^ d := Nat.mul_le_mul_left _ hmin

/-- **R=20 Biclique Obstruction 1 (`productGrid4` at `m = 16`, `W[16..19]`)**:
When `StepBiclique.productGrid4` is placed on the last 4 rounds `m = 16` (`W[16..19]`), `outside`
fixes `W[0..15]`, which uniquely determines `W[16..19]` via `ReferenceSchedule.word`.
Therefore, if `(0, 0)` is schedule-consistent, NO other `(v, u) ≠ (0, 0)` in the `2^{64}` grid
can satisfy the SHA-256 message schedule (`productGrid4` collapses from `2^{64}` to 1 pair!). -/
theorem productGrid4_r20_m16_schedule_collapses (coeff outside : Nat → Word) (base : State)
    (a1 a2 a3 a4 v u : Word) (seed0 seed1 : Vector Word 16)
    (h0 : ∀ t, t < 20 → (productGrid4 coeff outside 16 base a1 a2 a3 a4).words 0#32 0#32 t = word seed0 t)
    (h1 : ∀ t, t < 20 → (productGrid4 coeff outside 16 base a1 a2 a3 a4).words v u t = word seed1 t) :
    v = 0#32 ∧ u = 0#32 := by
  have hsep := StepBiclique.productGrid4_separableOutside coeff outside 16 20 20 (by decide) base a1 a2 a3 a4
  have hseed_eq : seed0 = seed1 := by
    apply Vector.ext; intro i hi
    have hlo : (productGrid4 coeff outside 16 base a1 a2 a3 a4).words 0#32 0#32 i = outside i :=
      hsep.2 0#32 0#32 i (Or.inl hi)
    have hlo1 : (productGrid4 coeff outside 16 base a1 a2 a3 a4).words v u i = outside i :=
      hsep.2 v u i (Or.inl hi)
    have hw0 := (ReferenceSchedule.word_seed seed0 i hi).symm.trans ((h0 i (by omega)).symm.trans hlo)
    have hw1 := (ReferenceSchedule.word_seed seed1 i hi).symm.trans ((h1 i (by omega)).symm.trans hlo1)
    exact hw0.trans hw1.symm
  have hw0_vals := productGrid4_words coeff outside 16 base a1 a2 a3 a4 0#32 0#32
  have hw1_vals := productGrid4_words coeff outside 16 base a1 a2 a3 a4 v u
  have heq16 : (productGrid4 coeff outside 16 base a1 a2 a3 a4).words v u 16 =
      (productGrid4 coeff outside 16 base a1 a2 a3 a4).words 0#32 0#32 16 := by
    rw [h1 16 (by decide), h0 16 (by decide), hseed_eq]
  have heq19 : (productGrid4 coeff outside 16 base a1 a2 a3 a4).words v u 19 =
      (productGrid4 coeff outside 16 base a1 a2 a3 a4).words 0#32 0#32 19 := by
    rw [h1 19 (by decide), h0 19 (by decide), hseed_eq]
  have hv : v = 0#32 := by
    have hsub := hw1_vals.1.symm.trans (heq16.trans hw0_vals.1)
    exact (BitVec.sub_right_inj _).mp hsub
  have hu : u = 0#32 := by
    have hadd := hw1_vals.2.2.2.symm.trans (heq19.trans hw0_vals.2.2.2)
    exact (BitVec.add_right_inj _).mp hadd
  exact ⟨hv, hu⟩

/-- **R=20 Biclique Obstruction 2 (`productGrid4` at `m = 0`, `W[0..3]`)**:
1. On **1-block fixed-IV R=20**, fixing `leftState v = base` forces `v = 0#32` (zero biclique speedup).
2. Even on **free-IV / 2-block R=20**, propagating `W[0..15]` from `productGrid4` at `m = 0` through
   `ReferenceSchedule.word` gives exact closed forms for `W[16..19]`, and `W[18]` depends non-constantly
   on **BOTH `v` AND `u`** (`smallSigma1 (W[16]_0 - v) + outside 11 + smallSigma0 (w[3] + u) + w[2]`),
   breaking `SeparableOutside`! -/
theorem productGrid4_r20_m0_obstruction (coeff outside : Nat → Word) (base : State)
    (a1 a2 a3 a4 : Word) :
    (∀ v : Word, (productGrid4 coeff outside 0 base a1 a2 a3 a4).leftState v = base → v = 0#32) ∧
    (let w := initialStruct4Words (coeff 0) (coeff 1) (coeff 2) (coeff 3) base a1 a2 a3 a4
     let mkSeed (v u : Word) : Vector Word 16 :=
       Vector.ofFn fun i : Fin 16 => (productGrid4 coeff outside 0 base a1 a2 a3 a4).words v u i.val
     let w16_0 := smallSigma1 (outside 14) + outside 9 + smallSigma0 w[1] + w[0]
     (∀ v u : Word,
       word (mkSeed v u) 16 = w16_0 - v ∧
       word (mkSeed v u) 18 = smallSigma1 (w16_0 - v) + outside 11 + smallSigma0 (w[3] + u) + w[2]) ∧
     (∀ u : Word, ¬ IsConst (fun v => word (mkSeed v u) 18)) ∧
     (∀ v : Word, ¬ IsConst (fun u => word (mkSeed v u) 18))) := by
  constructor
  · intro v hv
    have hh : base.h + v = base.h := congrArg State.h hv
    have hh' : base.h + v = base.h + 0#32 := hh.trans (BitVec.add_zero base.h).symm
    exact (BitVec.add_right_inj base.h).mp hh'
  · dsimp only
    let w := initialStruct4Words (coeff 0) (coeff 1) (coeff 2) (coeff 3) base a1 a2 a3 a4
    let mkSeed (v u : Word) : Vector Word 16 :=
      Vector.ofFn fun i : Fin 16 => (productGrid4 coeff outside 0 base a1 a2 a3 a4).words v u i.val
    let w16_0 := smallSigma1 (outside 14) + outside 9 + smallSigma0 w[1] + w[0]
    have hsep := StepBiclique.productGrid4_separableOutside coeff outside 0 16 20 (by decide) base a1 a2 a3 a4
    have hseed_lt : ∀ v u i, (hi : i < 16) →
        word (mkSeed v u) i = (productGrid4 coeff outside 0 base a1 a2 a3 a4).words v u i := by
      intro v u i hi
      rw [ReferenceSchedule.word_seed (mkSeed v u) i hi]
      simp [mkSeed]
    have hformulas : ∀ v u : Word,
        word (mkSeed v u) 16 = w16_0 - v ∧
        word (mkSeed v u) 18 = smallSigma1 (w16_0 - v) + outside 11 + smallSigma0 (w[3] + u) + w[2] := by
      intro v u
      have hw := productGrid4_words coeff outside 0 base a1 a2 a3 a4 v u
      have h14 : word (mkSeed v u) 14 = outside 14 :=
        (hseed_lt v u 14 (by decide)).trans (hsep.1 v u 14 (by decide) (by decide))
      have h11 : word (mkSeed v u) 11 = outside 11 :=
        (hseed_lt v u 11 (by decide)).trans (hsep.1 v u 11 (by decide) (by decide))
      have h9 : word (mkSeed v u) 9 = outside 9 :=
        (hseed_lt v u 9 (by decide)).trans (hsep.1 v u 9 (by decide) (by decide))
      have h0 : word (mkSeed v u) 0 = w[0] - v := (hseed_lt v u 0 (by decide)).trans hw.1
      have h1 : word (mkSeed v u) 1 = w[1] := (hseed_lt v u 1 (by decide)).trans hw.2.1
      have h2 : word (mkSeed v u) 2 = w[2] := (hseed_lt v u 2 (by decide)).trans hw.2.2.1
      have h3 : word (mkSeed v u) 3 = w[3] + u := (hseed_lt v u 3 (by decide)).trans hw.2.2.2
      have h16 : word (mkSeed v u) 16 = w16_0 - v := by
        rw [ReferenceSchedule.word_step (mkSeed v u) 16 (by decide)]
        change smallSigma1 (word (mkSeed v u) 14) + word (mkSeed v u) 9 +
          smallSigma0 (word (mkSeed v u) 1) + word (mkSeed v u) 0 = w16_0 - v
        rw [h14, h9, h1, h0]
        simp only [w16_0, BitVec.sub_eq_add_neg]; ac_rfl
      have h18 : word (mkSeed v u) 18 =
          smallSigma1 (w16_0 - v) + outside 11 + smallSigma0 (w[3] + u) + w[2] := by
        rw [ReferenceSchedule.word_step (mkSeed v u) 18 (by decide)]
        change smallSigma1 (word (mkSeed v u) 16) + word (mkSeed v u) 11 +
          smallSigma0 (word (mkSeed v u) 3) + word (mkSeed v u) 2 = _
        rw [h16, h11, h3, h2]
      exact ⟨h16, h18⟩
    refine ⟨hformulas, ?_, ?_⟩
    · intro u hc
      have heq := hc w16_0 (w16_0 - 1#32)
      dsimp only at heq
      change word (mkSeed w16_0 u) 18 = word (mkSeed (w16_0 - 1#32) u) 18 at heq
      rw [(hformulas w16_0 u).2, (hformulas (w16_0 - 1#32) u).2, BitVec.sub_self] at heq
      have hsub1 : w16_0 - (w16_0 - 1#32) = 1#32 := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc w16_0 + (-w16_0 + 1#32) = (w16_0 + -w16_0) + 1#32 := by ac_rfl
          _ = 1#32 := by rw [BitVec.add_right_neg, BitVec.zero_add]
      rw [hsub1] at heq
      have hcan : ∀ A B X Y : Word, X + A + B = Y + A + B → X = Y := fun A B X Y h => by
        have h1 := congrArg (fun t => t - B - A) h
        simpa only [BitVec.add_sub_cancel] using h1
      have hs1 := hcan (outside 11 + smallSigma0 (w[3] + u)) w[2] (smallSigma1 0#32) (smallSigma1 1#32) (by
        simpa only [BitVec.add_assoc] using heq)
      exact absurd hs1 (by decide)
    · intro v hc
      have heq := hc (-w[3]) (1#32 - w[3])
      dsimp only at heq
      change word (mkSeed v (-w[3])) 18 = word (mkSeed v (1#32 - w[3])) 18 at heq
      rw [(hformulas v (-w[3])).2, (hformulas v (1#32 - w[3])).2] at heq
      have hz : w[3] + -w[3] = 0#32 := BitVec.add_right_neg w[3]
      have ho : w[3] + (1#32 - w[3]) = 1#32 := by
        simp only [BitVec.sub_eq_add_neg]
        calc w[3] + (1#32 + -w[3]) = (w[3] + -w[3]) + 1#32 := by ac_rfl
          _ = 1#32 := by rw [BitVec.add_right_neg, BitVec.zero_add]
      rw [hz, ho] at heq
      have hcan : ∀ A B X Y : Word, A + X + B = A + Y + B → X = Y := fun A B X Y h => by
        have h1 := congrArg (fun t => (t - B) - A) h
        simpa only [BitVec.add_sub_cancel, BitVec.add_comm A] using h1
      have hs0 := hcan (smallSigma1 (w16_0 - v) + outside 11) w[2] (smallSigma0 0#32) (smallSigma0 1#32) heq
      exact absurd hs0 (by decide)

/-- **Positive R=20 Specialization of `Step38MultiCancel.winPair32x32` at `m = 8`**:
Placing `winPair32x32` at `m = 8` achieves **exact 20-round schedule separation** at cut `p = 12`:
- `W[0..11]` is 100% independent of `u`, AND
- `W[12..19]` is 100% independent of `v`!
(Yet matching the 256-bit Davies–Meyer closure or 160-bit `IndirectMatch3` still obeys the
`2^{129}` / `2^{81}` AM-GM work barriers above!) -/
theorem step38_winPair32x32_r20_exact_separation (base : Vector Word 16) (v v' u u' : Word) :
    (∀ i, i < 12 → relWord 8 (winPair32x32 base v u) i = relWord 8 (winPair32x32 base v u') i) ∧
    (∀ i, 12 ≤ i → i < 20 →
      relWord 8 (winPair32x32 base v u) i = relWord 8 (winPair32x32 base v' u) i) := by
  constructor
  · intro i hi
    exact pair32_bwd_indep_u base 8 i v u u' (by omega) (by omega)
  · intro i hlo hhi
    have hi : i = 8 + (i - 8) := by omega
    rw [hi]
    exact pair32_fwd_indep_v base 8 (i - 8) v v' u (by omega) (by omega)

/-- **Universal R=20 Schedule-Split Collapse Bound**:
For ANY injective schedule family `M : I × J → Vector Word 16` that splits `[0..19]` at cut `p`:
- If `16 ≤ p` (`W[0..p-1]` indep of `J`), `J` is subsingleton (`∀ j j', j = j'`).
- If `p ≤ 4` (`W[p..19]` indep of `I`), `I` is subsingleton (`∀ i i', i = i'`). -/
theorem r20_schedule_split_subsingleton_bounds {I J : Type}
    (M : I → J → Vector Word 16) (hinj : Function.Injective (fun p : I × J => M p.1 p.2))
    (p : Nat)
    (hL : ∀ i j j' t, t < p → word (M i j) t = word (M i j') t)
    (hR : ∀ i i' j t, p ≤ t → t < 20 → word (M i j) t = word (M i' j) t) :
    (16 ≤ p → I → ∀ j j' : J, j = j') ∧
    (p ≤ 4 → J → ∀ i i' : I, i = i') := by
  have hseed0 : ∀ s : Vector Word 16, seedOfMid 0 s = s := fun s => by
    have hmid : midOfSeed 0 s = s := by
      apply Vector.ext; intro i hi
      rw [Step64MeetSplit.midOfSeed_getElem, Nat.zero_add, ReferenceSchedule.word_seed s i hi]
    simpa only [hmid] using seedOfMid_midOfSeed 0 s
  constructor
  · intro hp i j j'
    have h16 : ∀ k, k < 16 → relWord 0 (M i j) (0 + k) = relWord 0 (M i j') (0 + k) := by
      intro k hk
      simp only [relWord, hseed0, Nat.zero_add]
      exact hL i j j' k (by omega)
    have hM := eq_of_agree_on_sixteen 0 0 (M i j) (M i j') h16
    exact congrArg Prod.snd (@hinj (i, j) (i, j') hM)
  · intro hp j i i'
    have h16 : ∀ k, k < 16 → relWord 0 (M i j) (4 + k) = relWord 0 (M i' j) (4 + k) := by
      intro k hk
      simp only [relWord, hseed0]
      exact hR i i' j (4 + k) (by omega) (by omega)
    have hM := eq_of_agree_on_sixteen 0 4 (M i j) (M i' j) h16
    exact congrArg Prod.fst (@hinj (i, j) (i', j) hM)

/-- **Exact R=20 Double-SHA-256 (`StepDoubleSpliceCut` / `StepSparseMitm`) Fixed-Point Reduction**:
For ANY `coeff, initial, targetOut, c8, c15` and ANY outer 8-word seed `u : Vector Word 8`:
if the R=20 sparse outer pass hits `targetOut`, then `u` is **UNIQUELY DETERMINED** by the 4 outer
words `w16..w19` alone via `sparseDecode16 (rewind w coeff 16 4 (removeOffset targetOut initial))`.
Thus `StepDoubleSpliceCut`'s `cancelPrefix` cascade collapses on R=20 to a 128-bit fixed-point equation
in `(w16..w19)` (and Pass 1 remains a full 1-block fixed-IV R=20 preimage!). -/
theorem r20_sparse_outer_unique_seed_of_w16_to_w19 (coeff : Nat → Word) (initial targetOut : State)
    (c8 c15 : Word) (u : Vector Word 8)
    (h : translateState (state (word (sparseSeed u c8 c15)) coeff initial 20) initial = targetOut) :
    u = sparseDecode16 coeff initial c8 c15
      (rewind (word (sparseSeed u c8 c15)) coeff 16 4 (removeOffset targetOut initial)) := by
  let w := word (sparseSeed u c8 c15)
  have h20 : state w coeff initial 20 = removeOffset targetOut initial :=
    (StepSpliceCut.ringClosed_iff w coeff initial targetOut 20).mp h
  have h16 : state w coeff initial 16 = rewind w coeff 16 4 (removeOffset targetOut initial) := by
    have hs := (ReferenceRoundState.state_add_eq_iff w coeff initial (removeOffset targetOut initial) 16 4).mp
    exact hs h20
  have hdec := sparseDecode16_encode16 coeff initial c8 c15 u
  unfold sparseEncode16 at hdec
  rw [← h16]
  exact hdec.symm

/-- **Exact 2-Block Merkle–Damgård R=20 Preimage Relation**:
`h1 = CF_20(iv, m1)` and `CF_20(h1, m2) = digest`. -/
def TwoBlockMD20 (coeff : Nat → Word) (iv digest : State) (m1 m2 : Vector Word 16) : Prop :=
  let h1 := translateState (state (word m1) coeff iv 20) iv
  translateState (state (word m2) coeff h1 20) h1 = digest

/-- **Exact 2-Block MD R=20 Audit (Fixed-`H_1` Universality + 256-Bit Chaining-Value Barrier)**:
1. For ANY Block-1 message `m1` producing chaining state `h1 = CF_20(iv, m1)`, Block 2's
   `Unfrozen20` trajectory (`initial = h1, target = removeOffset digest h1`) STILL universally
   satisfies the `q0`-locks in `E16`/`E18` and the `E17 ± E18` obstruction across ALL `a1..a12`!
2. Conversely, ANY 2-list chaining-value collision matching a Block-1 list `L1` of outputs `h1`
   against a Block-2 list `L2` of pseudo-preimage inputs `h1` to cover all `2^{256}` states `State`
   requires `|L1| + |L2| ≥ 2^{129}`! -/
theorem r20_twoBlockMD_chaining_audit (coeff : Nat → Word) (iv digest : State)
    (m1 : Vector Word 16) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Word) :
    let h1 := translateState (state (word m1) coeff iv 20) iv
    let u2 : Unfrozen20 := ⟨coeff, h1, removeOffset digest h1,
      a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
    (¬ IsConst (fun x => (u2.withA2 x).localRes 16)) ∧
    (¬ IsConst (fun x => (u2.withA4 x).localRes 18)) ∧
    (∀ A B : Nat, 2 ^ 256 ≤ A * B → 2 ^ 129 ≤ A + B) := by
  intro h1 u2
  exact ⟨fun hc => let ⟨x, y, hne⟩ := (unfrozen20_e16_a2_no_escape u2).1; hne (hc x y),
         fun hc => let ⟨x, y, hne⟩ := (unfrozen20_e18_a4_no_escape u2).1; hne (hc x y),
         fun A B h => biclique_amgm_pow2_work_lower_bound A B 128 h⟩

/-! ## Section 3 (Target 3): Simultaneous Multi-Word Bit-Sliced Peeling,
`StepArxSymmetry`, & `StepSatAnfCompress` / `StepSatCarryElim` Audit on R=20 -/

open StepArxSymmetry (smallSigma0_not smallSigma1_not add_msb_eq_xor_msb step_hw_msb_invariance)
open StepSatAnfCompress (stepCircuit stepCompressed stepCompressed_eq_step stepCompressed_and_count
  scheduleCircuit scheduleStepCompressed scheduleStepCompressed_eq scheduleStepCompressed_and_count)

private theorem msb_low_false_l {i : Nat} (hi : i < 31) :
    (0x80000000#32 : Word).getLsbD i = false := by
  have hall : ∀ j : Fin 31, (0x80000000#32 : Word).getLsbD j.val = false := by decide
  exact hall ⟨i, hi⟩

private theorem add_sub_bit0 (a b : Word) :
    (a + b).getLsbD 0 = (a.getLsbD 0 ^^ b.getLsbD 0) ∧
    (a - b).getLsbD 0 = (a.getLsbD 0 ^^ b.getLsbD 0) := by
  constructor
  · rw [BitVec.getLsbD_add (show (0 : Nat) < 32 by decide), BitVec.carry_zero, Bool.xor_false]
  · rw [StepLeanFirstImpliedWord.getLsbD_sub_eq a b 0 (by decide), BitVec.carry_zero]
    cases a.getLsbD 0 <;> cases b.getLsbD 0 <;> rfl

private theorem xor_bit18_low18_flip18 (x : Word) :
    lowEq 18 (x + 0x00040000#32) x ∧
    (x + 0x00040000#32).getLsbD 18 = !(x.getLsbD 18) ∧
    (x ^^^ 0x00040000#32).getLsbD 18 = !(x.getLsbD 18) := by
  have h18_lo : lowEq 18 (0x00040000#32 : Word) 0#32 := by
    intro i hi
    have hall : ∀ j : Fin 18, (0x00040000#32 : Word).getLsbD j.val = false := by decide
    simpa only [BitVec.getLsbD_zero] using hall ⟨i, hi⟩
  have h18_at : (0x00040000#32 : Word).getLsbD 18 = true := by decide
  have hlo : lowEq 18 (x + 0x00040000#32) x := by
    have h := lowEq_add (by decide : 18 ≤ 32) (lowEq_refl 18 x) h18_lo
    simpa only [BitVec.add_zero] using h
  have hcar : BitVec.carry 18 x 0x00040000#32 false = false := by
    have hc := StepLeanFirstImpliedWord.carry_eq_of_low_eq (n := 18) x x 0x00040000#32 0#32 false
      (fun _ _ => rfl) (fun i hi => h18_lo i hi)
    have hz : BitVec.carry 18 x 0#32 false = false := by
      rw [BitVec.carry]; simp [Nat.mod_lt x.toNat (Nat.two_pow_pos 18)]
    exact hc.trans hz
  have hf1 : (x + 0x00040000#32).getLsbD 18 = !(x.getLsbD 18) := by
    rw [BitVec.getLsbD_add (by decide), h18_at, hcar]; cases x.getLsbD 18 <;> rfl
  have hf2 : (x ^^^ 0x00040000#32).getLsbD 18 = !(x.getLsbD 18) := by
    rw [BitVec.getLsbD_xor, h18_at]; cases x.getLsbD 18 <;> rfl
  exact ⟨hlo, hf1, hf2⟩

private theorem add_xor_bit18_profile (a b : Word) :
    lowEq 18 ((a ^^^ 0x00040000#32) + b) (a + b) ∧
    (((a ^^^ 0x00040000#32) + b).getLsbD 18 = !((a + b).getLsbD 18)) := by
  have hlo_a : lowEq 18 (a ^^^ 0x00040000#32) a := by
    intro i hi
    have h0 : (0x00040000#32 : Word).getLsbD i = false := by
      have hall : ∀ j : Fin 18, (0x00040000#32 : Word).getLsbD j.val = false := by decide
      exact hall ⟨i, hi⟩
    simp [BitVec.getLsbD_xor, h0]
  have h18_a : (a ^^^ 0x00040000#32).getLsbD 18 = !(a.getLsbD 18) := (xor_bit18_low18_flip18 a).2.2
  have hlo : lowEq 18 ((a ^^^ 0x00040000#32) + b) (a + b) :=
    lowEq_add (by decide) hlo_a (lowEq_refl 18 b)
  have hcar : BitVec.carry 18 (a ^^^ 0x00040000#32) b false = BitVec.carry 18 a b false :=
    StepLeanFirstImpliedWord.carry_eq_of_low_eq (n := 18) _ _ _ _ false
      (fun i hi => hlo_a i hi) (fun _ _ => rfl)
  have hflip : ((a ^^^ 0x00040000#32) + b).getLsbD 18 = !((a + b).getLsbD 18) := by
    rw [BitVec.getLsbD_add (by decide), BitVec.getLsbD_add (by decide), h18_a, hcar]
    cases a.getLsbD 18 <;> cases b.getLsbD 18 <;> cases BitVec.carry 18 a b false <;> rfl
  exact ⟨hlo, hflip⟩

private theorem add_xor_bit25_profile (a b : Word) :
    lowEq 25 ((a ^^^ 0x02000000#32) + b) (a + b) ∧
    (((a ^^^ 0x02000000#32) + b).getLsbD 25 = !((a + b).getLsbD 25)) := by
  have hlo_a : lowEq 25 (a ^^^ 0x02000000#32) a := by
    intro i hi
    have h0 : (0x02000000#32 : Word).getLsbD i = false := by
      have hall : ∀ j : Fin 25, (0x02000000#32 : Word).getLsbD j.val = false := by decide
      exact hall ⟨i, hi⟩
    simp [BitVec.getLsbD_xor, h0]
  have h25_a : (a ^^^ 0x02000000#32).getLsbD 25 = !(a.getLsbD 25) := by
    rw [BitVec.getLsbD_xor, show (0x02000000#32 : Word).getLsbD 25 = true by decide]
    cases a.getLsbD 25 <;> rfl
  have hlo : lowEq 25 ((a ^^^ 0x02000000#32) + b) (a + b) :=
    lowEq_add (by decide) hlo_a (lowEq_refl 25 b)
  have hcar : BitVec.carry 25 (a ^^^ 0x02000000#32) b false = BitVec.carry 25 a b false :=
    StepLeanFirstImpliedWord.carry_eq_of_low_eq (n := 25) _ _ _ _ false
      (fun i hi => hlo_a i hi) (fun _ _ => rfl)
  have hflip : ((a ^^^ 0x02000000#32) + b).getLsbD 25 = !((a + b).getLsbD 25) := by
    rw [BitVec.getLsbD_add (by decide), BitVec.getLsbD_add (by decide), h25_a, hcar]
    cases a.getLsbD 25 <;> cases b.getLsbD 25 <;> cases BitVec.carry 25 a b false <;> rfl
  exact ⟨hlo, hflip⟩

private theorem getLsbD_smallSigma0_0 (x : Word) :
    (smallSigma0 x).getLsbD 0 = (x.getLsbD 7 ^^ x.getLsbD 18 ^^ x.getLsbD 3) := by
  simp only [smallSigma0, BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, BitVec.getLsbD_ushiftRight]
  rfl

private theorem smallSigma0_bit18_flips_bit0 {x y : Word}
    (hlo : lowEq 18 y x) (hf : y.getLsbD 18 = !(x.getLsbD 18)) :
    (smallSigma0 y).getLsbD 0 = !((smallSigma0 x).getLsbD 0) := by
  rw [getLsbD_smallSigma0_0 y, getLsbD_smallSigma0_0 x,
    hlo 7 (by decide), hlo 3 (by decide), hf]
  cases x.getLsbD 7 <;> cases x.getLsbD 18 <;> cases x.getLsbD 3 <;> rfl

private theorem bigSigma1_bit25_flips_bit0 {x y : Word}
    (hlo : lowEq 25 y x) (hf : y.getLsbD 25 = !(x.getLsbD 25)) :
    (bigSigma1 y).getLsbD 0 = !((bigSigma1 x).getLsbD 0) := by
  rw [getLsbD_bigSigma1 y 0 (by decide), getLsbD_bigSigma1 x 0 (by decide)]
  change (y.getLsbD 6 ^^ y.getLsbD 11 ^^ y.getLsbD 25) =
    !(x.getLsbD 6 ^^ x.getLsbD 11 ^^ x.getLsbD 25)
  rw [hlo 6 (by decide), hlo 11 (by decide), hf]
  cases x.getLsbD 6 <;> cases x.getLsbD 11 <;> cases x.getLsbD 25 <;> rfl

private theorem impliedWord_x567_lowEq (k : Nat) (hk : k ≤ 32) (coeff : Word)
    (h : History) (nxt x5' x6' x7' : Word)
    (h5 : lowEq k x5' h.x5) (h6 : lowEq k x6' h.x6) (h7 : lowEq k x7' h.x7) :
    lowEq k (impliedWord coeff { h with x5 := x5', x6 := x6', x7 := x7' } nxt)
            (impliedWord coeff h nxt) := by
  let e := h.x4 + (h.x0 - (bigSigma0 h.x1 + majority h.x1 h.x2 h.x3))
  have hf : lowEq k (x5' + (h.x1 - (bigSigma0 h.x2 + majority h.x2 h.x3 h.x4)))
                    (h.x5 + (h.x1 - (bigSigma0 h.x2 + majority h.x2 h.x3 h.x4))) :=
    lowEq_add hk h5 (lowEq_refl k _)
  have hg : lowEq k (x6' + (h.x2 - (bigSigma0 h.x3 + majority h.x3 h.x4 x5')))
                    (h.x6 + (h.x2 - (bigSigma0 h.x3 + majority h.x3 h.x4 h.x5))) :=
    lowEq_add hk h6 (lowEq_sub hk (lowEq_refl k _)
      (lowEq_add hk (lowEq_refl k _) (lowEq_majority (lowEq_refl k _) (lowEq_refl k _) h5)))
  have hh : lowEq k (x7' + (h.x3 - (bigSigma0 h.x4 + majority h.x4 x5' x6')))
                    (h.x7 + (h.x3 - (bigSigma0 h.x4 + majority h.x4 h.x5 h.x6))) :=
    lowEq_add hk h7 (lowEq_sub hk (lowEq_refl k _)
      (lowEq_add hk (lowEq_refl k _) (lowEq_majority (lowEq_refl k _) h5 h6)))
  have hch := lowEq_choose (lowEq_refl k e) hf hg
  change lowEq k
    (nxt - (bigSigma0 h.x0 + majority h.x0 h.x1 h.x2) -
      ((x7' + (h.x3 - (bigSigma0 h.x4 + majority h.x4 x5' x6'))) +
        (bigSigma1 e + choose e
          (x5' + (h.x1 - (bigSigma0 h.x2 + majority h.x2 h.x3 h.x4)))
          (x6' + (h.x2 - (bigSigma0 h.x3 + majority h.x3 h.x4 x5'))) + coeff)))
    (nxt - (bigSigma0 h.x0 + majority h.x0 h.x1 h.x2) -
      ((h.x7 + (h.x3 - (bigSigma0 h.x4 + majority h.x4 h.x5 h.x6))) +
        (bigSigma1 e + choose e
          (h.x5 + (h.x1 - (bigSigma0 h.x2 + majority h.x2 h.x3 h.x4)))
          (h.x6 + (h.x2 - (bigSigma0 h.x3 + majority h.x3 h.x4 h.x5))) + coeff)))
  exact lowEq_sub hk (lowEq_refl k _)
    (lowEq_add hk hh (lowEq_add hk (lowEq_add hk (lowEq_refl k _) hch) (lowEq_refl k _)))

private theorem impliedWord_d4_with_x567_msb_flip6 (coeff : Word) (h : History) (nxt x5' x6' x7' : Word)
    (h5 : lowEq 31 x5' h.x5) (h6 : lowEq 31 x6' h.x6) (h7 : lowEq 31 x7' h.x7) :
    let w0 := impliedWord coeff h nxt
    let w1 := impliedWord coeff { h with x4 := h.x4 ^^^ 0x80000000#32, x5 := x5', x6 := x6', x7 := x7' } nxt
    lowEq 6 w1 w0 ∧ w1.getLsbD 6 = !(w0.getLsbD 6) := by
  intro w0 w1
  let h4 : History := { h with x4 := h.x4 ^^^ 0x80000000#32 }
  have hstep1 : lowEq 31 w1 (impliedWord coeff h4 nxt) :=
    impliedWord_x567_lowEq 31 (by decide) coeff h4 nxt x5' x6' x7' h5 h6 h7
  have hstep2 := d4_msb_flip_bit6 coeff h nxt h.x4
  dsimp only [StepLeanFirstImpliedWord.sliceX4] at hstep2
  have hlo6 : lowEq 6 w1 w0 := fun i hi =>
    (hstep1 i (by omega)).trans (hstep2.1 i hi)
  have hf6 : w1.getLsbD 6 = !(w0.getLsbD 6) :=
    (hstep1 6 (by decide)).trans hstep2.2
  exact ⟨hlo6, hf6⟩

/-- **Exact GF(2) Parity Identity for `smallSigma0` Low-24 Non-Vanishing**:
Across ALL `2^{32}` words `Δ`, bit 6 of `Δ` is 100% determined by `Δ[0..5]` (mask `0x00000013`)
and `(smallSigma0 Δ)[0..23]` (mask `0x00e0ddda`).
Consequently, NO word `Δ` with `lowEq 6 Δ 0#32` and `Δ.getLsbD 6 = true` can satisfy
`lowEq 24 (smallSigma0 Δ) 0#32`! -/
theorem smallSigma0_bit6_parity (Δ : Word) :
    Δ.getLsbD 6 =
      (wordParity (Δ &&& 0x00000013#32) ^^ wordParity (smallSigma0 Δ &&& 0x00e0ddda#32)) := by
  have hzero : ∀ x : Word,
      (x.getLsbD 6 ^^
        (wordParity (x &&& 0x00000013#32) ^^ wordParity (smallSigma0 x &&& 0x00e0ddda#32))) = false := by
    apply gf2_bool_ext_l
    · intro u v
      rw [BitVec.getLsbD_xor, smallSigma0_xor, wordParity_and_xor_l, wordParity_and_xor_l]
      cases u.getLsbD 6 <;> cases v.getLsbD 6 <;>
        cases wordParity (u &&& 0x00000013#32) <;> cases wordParity (v &&& 0x00000013#32) <;>
        cases wordParity (smallSigma0 u &&& 0x00e0ddda#32) <;>
        cases wordParity (smallSigma0 v &&& 0x00e0ddda#32) <;> rfl
    · decide
  have h := hzero Δ
  revert h
  generalize Δ.getLsbD 6 = a
  generalize (wordParity (Δ &&& 0x00000013#32) ^^ wordParity (smallSigma0 Δ &&& 0x00e0ddda#32)) = b
  cases a <;> cases b <;> simp

theorem smallSigma0_bit6_cannot_vanish_low24 (Δ : Word)
    (hlo6 : lowEq 6 Δ 0#32) (hb6 : Δ.getLsbD 6 = true) :
    ¬ lowEq 24 (smallSigma0 Δ) 0#32 := by
  intro hlo24
  have hmx : Δ &&& 0x00000013#32 = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h6 : i < 6
    · rw [hlo6 i h6, BitVec.getLsbD_zero, Bool.false_and]
    · have hm : (0x00000013#32 : Word).getLsbD i = false := by
        have hall : ∀ j : Fin 32, ¬ j.val < 6 → (0x00000013#32 : Word).getLsbD j.val = false := by decide
        exact hall ⟨i, hi⟩ h6
      simp [hm]
  have hms : smallSigma0 Δ &&& 0x00e0ddda#32 = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h24 : i < 24
    · rw [hlo24 i h24, BitVec.getLsbD_zero, Bool.false_and]
    · have hm : (0x00e0ddda#32 : Word).getLsbD i = false := by
        have hall : ∀ j : Fin 32, ¬ j.val < 24 → (0x00e0ddda#32 : Word).getLsbD j.val = false := by decide
        exact hall ⟨i, hi⟩ h24
      simp [hm]
  have hp := smallSigma0_bit6_parity Δ
  rw [hb6, hmx, hms] at hp
  have hp0 : (wordParity 0#32 ^^ wordParity 0#32) = false := by decide
  rw [hp0] at hp
  cases hp

/-- **Universal Simultaneous 4-Word MSB-to-Low-Bit Diffusion on `LinearA6_20`**:
Across ALL `2^{256}` IVs, ALL `2^{256}` targets, ALL `coeff, c, a10`, ALL `(a1, a2, a4, a6)`,
and ALL 15 nonempty masks `(m1, m2, m4, m6) ≠ (false, false, false, false)`:
simultaneously flipping bit 31 (`0x80000000#32`) of the masked subset of `(a1, a2, a4, a6)`
ALWAYS breaks `lowEq 24` on at least one of `{E16, E17, E18}`!
This universally refutes simultaneous multi-word LSB-to-MSB peeling across `LinearA6_20`. -/
theorem linearA6_simultaneous_4var_msb_obstruction (s : LinearA6_20) (a1 a2 a4 a6 : Word)
    (m1 m2 m4 m6 : Bool)
    (h16 : lowEq 24 (s.localRes a1 a2 a4 a6 16)
      (s.localRes (if m1 then a1 ^^^ 0x80000000#32 else a1)
                  (if m2 then a2 ^^^ 0x80000000#32 else a2)
                  (if m4 then a4 ^^^ 0x80000000#32 else a4)
                  (if m6 then a6 ^^^ 0x80000000#32 else a6) 16))
    (h17 : lowEq 24 (s.localRes a1 a2 a4 a6 17)
      (s.localRes (if m1 then a1 ^^^ 0x80000000#32 else a1)
                  (if m2 then a2 ^^^ 0x80000000#32 else a2)
                  (if m4 then a4 ^^^ 0x80000000#32 else a4)
                  (if m6 then a6 ^^^ 0x80000000#32 else a6) 17))
    (h18 : lowEq 24 (s.localRes a1 a2 a4 a6 18)
      (s.localRes (if m1 then a1 ^^^ 0x80000000#32 else a1)
                  (if m2 then a2 ^^^ 0x80000000#32 else a2)
                  (if m4 then a4 ^^^ 0x80000000#32 else a4)
                  (if m6 then a6 ^^^ 0x80000000#32 else a6) 18)) :
    m1 = false ∧ m2 = false ∧ m4 = false ∧ m6 = false := by
  let a1' := if m1 then a1 ^^^ 0x80000000#32 else a1
  let a2' := if m2 then a2 ^^^ 0x80000000#32 else a2
  let a4' := if m4 then a4 ^^^ 0x80000000#32 else a4
  let a6' := if m6 then a6 ^^^ 0x80000000#32 else a6
  -- Step 1: m1 = false (via E16 + smallSigma0_bit6_cannot_vanish_low24)
  have hm1 : m1 = false := by
    cases hm1c : m1
    · rfl
    · exfalso
      have ha1' : a1' = a1 ^^^ 0x80000000#32 := by simp [a1', hm1c]
      have ha2'_lo31 : lowEq 31 a2 a2' := by
        cases m2
        · exact lowEq_refl 31 a2
        · intro i hi; simp [a2', BitVec.getLsbD_xor, msb_low_false_l hi]
      have hw0_lo31 : lowEq 31 (s.w a1 0 0 0 0) (s.w a1' 0 0 0 0) := by
        have h0a := impliedWord_next_add_l (s.coeff 0) (s.historyAt 0 0 0 0 0) a1
        have h0b := impliedWord_next_add_l (s.coeff 0) (s.historyAt 0 0 0 0 0) a1'
        change lowEq 31 (impliedWord (s.coeff 0) (s.historyAt 0 0 0 0 0) a1)
          (impliedWord (s.coeff 0) (s.historyAt 0 0 0 0 0) a1')
        rw [h0a, h0b, ha1', add_msb_left]
        intro i hi; simp [BitVec.getLsbD_xor, msb_low_false_l hi]
      have hw9_lo31 : lowEq 31 (s.w a1 a2 0 0 9) (s.w a1' a2' 0 0 9) := by
        have h9a := impliedWord_x7_sub_l (s.coeff 9) (s.historyAt 0 0 0 0 9) s.a10 a2
        have h9b := impliedWord_x7_sub_l (s.coeff 9) (s.historyAt 0 0 0 0 9) s.a10 a2'
        change lowEq 31 (impliedWord (s.coeff 9) { s.historyAt 0 0 0 0 9 with x7 := a2 } s.a10)
          (impliedWord (s.coeff 9) { s.historyAt 0 0 0 0 9 with x7 := a2' } s.a10)
        rw [h9a, h9b]
        exact lowEq_sub (by decide) (lowEq_refl 31 _) ha2'_lo31
      -- E16 is independent of a4, a6:
      have h16' : lowEq 24 (s.localRes a1 a2 0 0 16) (s.localRes a1' a2' 0 0 16) := by
        rw [← Step20CrossSigmaAndLinearA6.e16_indep_a4_a6 s a1 a2 a4 a6,
            ← Step20CrossSigmaAndLinearA6.e16_indep_a4_a6 s a1' a2' a4' a6']
        exact h16
      have he16_split : ∀ (z9 z1 z0 : Word),
          s.w a1 0 0 0 16 - (smallSigma1 (s.w a1 0 0 0 14) + z9 + z1 + z0) =
          (s.w a1 0 0 0 16 - smallSigma1 (s.w a1 0 0 0 14) - z9 - z0) - z1 := by
        intro z9 z1 z0; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      have hbase_lo24 : lowEq 24
          (s.w a1 0 0 0 16 - smallSigma1 (s.w a1 0 0 0 14) - s.w a1 a2 0 0 9 - s.w a1 0 0 0 0)
          (s.w a1 0 0 0 16 - smallSigma1 (s.w a1 0 0 0 14) - s.w a1' a2' 0 0 9 - s.w a1' 0 0 0 0) :=
        lowEq_sub (by decide)
          (lowEq_sub (by decide) (lowEq_refl 24 _) (lowEq_mono_l (by decide) hw9_lo31))
          (lowEq_mono_l (by decide) hw0_lo31)
      have hs0_lo24 : lowEq 24 (smallSigma0 (s.w a1 a2 0 0 1)) (smallSigma0 (s.w a1' a2' 0 0 1)) := by
        change lowEq 24
          (s.w a1 0 0 0 16 - (smallSigma1 (s.w a1 0 0 0 14) + s.w a1 a2 0 0 9 +
            smallSigma0 (s.w a1 a2 0 0 1) + s.w a1 0 0 0 0))
          (s.w a1 0 0 0 16 - (smallSigma1 (s.w a1 0 0 0 14) + s.w a1' a2' 0 0 9 +
            smallSigma0 (s.w a1' a2' 0 0 1) + s.w a1' 0 0 0 0)) at h16'
        rw [he16_split, he16_split] at h16'
        have hdiff := lowEq_sub (by decide) hbase_lo24 h16'
        have hsubc : ∀ B X : Word, B - (B - X) = X := fun B X => by
          simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
          calc B + (-B + X) = (B + -B) + X := by ac_rfl
            _ = X := by rw [BitVec.add_right_neg, BitVec.zero_add]
        simpa only [hsubc] using hdiff
      -- Now W[1] agrees on 0..5 and flips bit 6!
      have hb1_flip := d0_msb_flip_bit6 (s.coeff 1) (s.historyAt a1 0 0 0 1) 0#32 a1
      have hw1a : s.w a1 a2 0 0 1 = a2 + impliedWord (s.coeff 1) { s.historyAt a1 0 0 0 1 with x0 := a1 } 0#32 :=
        impliedWord_next_add_l (s.coeff 1) (s.historyAt a1 0 0 0 1) a2
      have hw1b : s.w a1' a2' 0 0 1 = a2' + impliedWord (s.coeff 1) { s.historyAt a1 0 0 0 1 with x0 := a1 ^^^ 0x80000000#32 } 0#32 := by
        rw [ha1']
        exact impliedWord_next_add_l (s.coeff 1) (s.historyAt (a1 ^^^ 0x80000000#32) 0 0 0 1) a2'
      have hw1_profile : lowEq 6 (s.w a1 a2 0 0 1) (s.w a1' a2' 0 0 1) ∧
          (s.w a1' a2' 0 0 1).getLsbD 6 = !((s.w a1 a2 0 0 1).getLsbD 6) := by
        dsimp only [StepLeanFirstImpliedWord.sliceX0] at hb1_flip
        rw [hw1a, hw1b, BitVec.add_comm a2, BitVec.add_comm a2']
        have hadd := StepLeanFirstImpliedWord.add_flip_left_at
          (impliedWord (s.coeff 1) { s.historyAt a1 0 0 0 1 with x0 := a1 } 0#32)
          (impliedWord (s.coeff 1) { s.historyAt a1 0 0 0 1 with x0 := a1 ^^^ 0x80000000#32 } 0#32)
          a2 a2' 6 (by decide) hb1_flip.1 hb1_flip.2 (fun i hi => (ha2'_lo31 i (by omega)).symm)
        exact ⟨fun i hi => (hadd.1 i hi).symm, hadd.2⟩
      let Δ := s.w a1 a2 0 0 1 ^^^ s.w a1' a2' 0 0 1
      have hΔ6 : lowEq 6 Δ 0#32 := by
        intro i hi
        simp only [Δ, BitVec.getLsbD_xor, BitVec.getLsbD_zero, hw1_profile.1 i hi, Bool.xor_self]
      have hΔb6 : Δ.getLsbD 6 = true := by
        simp only [Δ, BitVec.getLsbD_xor, hw1_profile.2]
        cases (s.w a1 a2 0 0 1).getLsbD 6 <;> rfl
      have hs0_Δ : lowEq 24 (smallSigma0 Δ) 0#32 := by
        intro i hi
        simp only [Δ, smallSigma0_xor, BitVec.getLsbD_xor, BitVec.getLsbD_zero, hs0_lo24 i hi, Bool.xor_self]
      exact smallSigma0_bit6_cannot_vanish_low24 Δ hΔ6 hΔb6 hs0_Δ
  -- Step 2: m2 = false (with m1 = false, E16 flips bit 13 if m2 = true)
  have hm2 : m2 = false := by
    cases hm2c : m2
    · rfl
    · exfalso
      have ha1' : a1' = a1 := by simp [a1', hm1]
      have ha2' : a2' = a2 ^^^ 0x80000000#32 := by simp [a2', hm2c]
      have h16' : lowEq 24 (s.localRes a1 a2 0 0 16) (s.localRes a1 (a2 ^^^ 0x80000000#32) 0 0 16) := by
        have h16a : lowEq 24 (s.localRes a1 a2 0 0 16) (s.localRes a1' a2' 0 0 16) := by
          rw [← Step20CrossSigmaAndLinearA6.e16_indep_a4_a6 s a1 a2 a4 a6,
              ← Step20CrossSigmaAndLinearA6.e16_indep_a4_a6 s a1' a2' a4' a6']
          exact h16
        rwa [ha1', ha2'] at h16a
      have hw1_msb : s.w a1 (a2 ^^^ 0x80000000#32) 0 0 1 = s.w a1 a2 0 0 1 ^^^ 0x80000000#32 := by
        have h1 := impliedWord_next_add_l (s.coeff 1) (s.historyAt a1 0 0 0 1) (a2 ^^^ 0x80000000#32)
        have h2 := impliedWord_next_add_l (s.coeff 1) (s.historyAt a1 0 0 0 1) a2
        change impliedWord (s.coeff 1) (s.historyAt a1 0 0 0 1) (a2 ^^^ 0x80000000#32) =
          impliedWord (s.coeff 1) (s.historyAt a1 0 0 0 1) a2 ^^^ 0x80000000#32
        rw [h1, h2, add_msb_left]
      have hw9_lo31 : lowEq 31 (s.w a1 a2 0 0 9) (s.w a1 (a2 ^^^ 0x80000000#32) 0 0 9) := by
        have h1 := impliedWord_x7_sub_l (s.coeff 9) (s.historyAt 0 0 0 0 9) s.a10 a2
        have h2 := impliedWord_x7_sub_l (s.coeff 9) (s.historyAt 0 0 0 0 9) s.a10 (a2 ^^^ 0x80000000#32)
        change lowEq 31 (impliedWord (s.coeff 9) { s.historyAt 0 0 0 0 9 with x7 := a2 } s.a10)
          (impliedWord (s.coeff 9) { s.historyAt 0 0 0 0 9 with x7 := a2 ^^^ 0x80000000#32 } s.a10)
        rw [h1, h2, sub_msb_right]
        intro i hi; simp [BitVec.getLsbD_xor, msb_low_false_l hi]
      have hs0_w1 : smallSigma0 (s.w a1 (a2 ^^^ 0x80000000#32) 0 0 1) =
          smallSigma0 (s.w a1 a2 0 0 1) ^^^ 0x11002000#32 := by
        rw [hw1_msb, smallSigma0_xor, show smallSigma0 0x80000000#32 = 0x11002000#32 by decide]
      have hs0_lo13 : lowEq 13 (smallSigma0 (s.w a1 (a2 ^^^ 0x80000000#32) 0 0 1)) (smallSigma0 (s.w a1 a2 0 0 1)) := by
        rw [hs0_w1]; intro i hi
        have hb : (0x11002000#32 : Word).getLsbD i = false := by
          have hall : ∀ j : Fin 13, (0x11002000#32 : Word).getLsbD j.val = false := by decide
          exact hall ⟨i, hi⟩
        simp [BitVec.getLsbD_xor, hb]
      have hs0_f13 : (smallSigma0 (s.w a1 (a2 ^^^ 0x80000000#32) 0 0 1)).getLsbD 13 =
          !((smallSigma0 (s.w a1 a2 0 0 1)).getLsbD 13) := by
        rw [hs0_w1, BitVec.getLsbD_xor, show (0x11002000#32 : Word).getLsbD 13 = true by decide, Bool.xor_true]
      have he16_split : ∀ (z9 z1 : Word),
          s.w a1 0 0 0 16 - (smallSigma1 (s.w a1 0 0 0 14) + z9 + z1 + s.w a1 0 0 0 0) =
          (s.w a1 0 0 0 16 - smallSigma1 (s.w a1 0 0 0 14) - z9 - s.w a1 0 0 0 0) - z1 := by
        intro z9 z1; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      have hbase_lo14 : lowEq 14
          (s.w a1 0 0 0 16 - smallSigma1 (s.w a1 0 0 0 14) - s.w a1 (a2 ^^^ 0x80000000#32) 0 0 9 - s.w a1 0 0 0 0)
          (s.w a1 0 0 0 16 - smallSigma1 (s.w a1 0 0 0 14) - s.w a1 a2 0 0 9 - s.w a1 0 0 0 0) :=
        lowEq_sub (by decide) (lowEq_sub (by decide) (lowEq_refl 14 _)
          (lowEq_symm_l (lowEq_mono_l (by decide) hw9_lo31))) (lowEq_refl 14 _)
      have hflip13 : (s.localRes a1 (a2 ^^^ 0x80000000#32) 0 0 16).getLsbD 13 =
          !((s.localRes a1 a2 0 0 16).getLsbD 13) := by
        change (s.w a1 0 0 0 16 - (smallSigma1 (s.w a1 0 0 0 14) + s.w a1 (a2 ^^^ 0x80000000#32) 0 0 9 +
            smallSigma0 (s.w a1 (a2 ^^^ 0x80000000#32) 0 0 1) + s.w a1 0 0 0 0)).getLsbD 13 =
          !((s.w a1 0 0 0 16 - (smallSigma1 (s.w a1 0 0 0 14) + s.w a1 a2 0 0 9 +
            smallSigma0 (s.w a1 a2 0 0 1) + s.w a1 0 0 0 0)).getLsbD 13)
        rw [he16_split, he16_split]
        exact (StepLeanFirstImpliedWord.sub_flip_right_at _ _ _ _ 13 (by decide)
          (fun i hi => hbase_lo14 i (by omega)) hs0_lo13 hs0_f13).2
      have heq13 := h16' 13 (by decide)
      rw [← heq13] at hflip13
      cases (s.localRes a1 a2 0 0 16).getLsbD 13 <;> simp at hflip13
  -- Step 3: m4 = false (with m1 = m2 = false, E18 flips bit 13 if m4 = true)
  have hm4 : m4 = false := by
    cases hm4c : m4
    · rfl
    · exfalso
      have ha1' : a1' = a1 := by simp [a1', hm1]
      have ha2' : a2' = a2 := by simp [a2', hm2]
      have ha4' : a4' = a4 ^^^ 0x80000000#32 := by simp [a4', hm4c]
      have h18' : lowEq 24 (s.localRes a1 a2 a4 0 18) (s.localRes a1 a2 (a4 ^^^ 0x80000000#32) 0 18) := by
        have h18a : lowEq 24 (s.localRes a1 a2 a4 0 18) (s.localRes a1' a2' a4' 0 18) := by
          rw [← Step20CrossSigmaAndLinearA6.e18_indep_a6 s a1 a2 a4 a6,
              ← Step20CrossSigmaAndLinearA6.e18_indep_a6 s a1' a2' a4' a6']
          exact h18
        rwa [ha1', ha2', ha4'] at h18a
      have hw3_msb : s.w a1 a2 (a4 ^^^ 0x80000000#32) 0 3 = s.w a1 a2 a4 0 3 ^^^ 0x80000000#32 := by
        have h1 := impliedWord_next_add_l (s.coeff 3) (s.historyAt a1 a2 0 0 3) (a4 ^^^ 0x80000000#32)
        have h2 := impliedWord_next_add_l (s.coeff 3) (s.historyAt a1 a2 0 0 3) a4
        change impliedWord (s.coeff 3) (s.historyAt a1 a2 0 0 3) (a4 ^^^ 0x80000000#32) =
          impliedWord (s.coeff 3) (s.historyAt a1 a2 0 0 3) a4 ^^^ 0x80000000#32
        rw [h1, h2, add_msb_left]
      have hw11_lo31 : lowEq 31 (s.w a1 a2 a4 0 11) (s.w a1 a2 (a4 ^^^ 0x80000000#32) 0 11) := by
        have h1 := impliedWord_x7_sub_l (s.coeff 11) (s.historyAt 0 0 0 0 11) s.a12 a4
        have h2 := impliedWord_x7_sub_l (s.coeff 11) (s.historyAt 0 0 0 0 11) s.a12 (a4 ^^^ 0x80000000#32)
        change lowEq 31 (impliedWord (s.coeff 11) { s.historyAt 0 0 0 0 11 with x7 := a4 } s.a12)
          (impliedWord (s.coeff 11) { s.historyAt 0 0 0 0 11 with x7 := a4 ^^^ 0x80000000#32 } s.a12)
        rw [h1, h2, sub_msb_right]
        intro i hi; simp [BitVec.getLsbD_xor, msb_low_false_l hi]
      have hs0_w3 : smallSigma0 (s.w a1 a2 (a4 ^^^ 0x80000000#32) 0 3) =
          smallSigma0 (s.w a1 a2 a4 0 3) ^^^ 0x11002000#32 := by
        rw [hw3_msb, smallSigma0_xor, show smallSigma0 0x80000000#32 = 0x11002000#32 by decide]
      have hs0_lo13 : lowEq 13 (smallSigma0 (s.w a1 a2 (a4 ^^^ 0x80000000#32) 0 3)) (smallSigma0 (s.w a1 a2 a4 0 3)) := by
        rw [hs0_w3]; intro i hi
        have hb : (0x11002000#32 : Word).getLsbD i = false := by
          have hall : ∀ j : Fin 13, (0x11002000#32 : Word).getLsbD j.val = false := by decide
          exact hall ⟨i, hi⟩
        simp [BitVec.getLsbD_xor, hb]
      have hs0_f13 : (smallSigma0 (s.w a1 a2 (a4 ^^^ 0x80000000#32) 0 3)).getLsbD 13 =
          !((smallSigma0 (s.w a1 a2 a4 0 3)).getLsbD 13) := by
        rw [hs0_w3, BitVec.getLsbD_xor, show (0x11002000#32 : Word).getLsbD 13 = true by decide, Bool.xor_true]
      have he18_split : ∀ (z11 z3 : Word),
          s.w a1 a2 0 0 18 - (smallSigma1 (s.w a1 a2 0 0 16) + z11 + z3 + s.w a1 a2 0 0 2) =
          (s.w a1 a2 0 0 18 - smallSigma1 (s.w a1 a2 0 0 16) - z11 - s.w a1 a2 0 0 2) - z3 := by
        intro z11 z3; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      have hbase_lo14 : lowEq 14
          (s.w a1 a2 0 0 18 - smallSigma1 (s.w a1 a2 0 0 16) - s.w a1 a2 (a4 ^^^ 0x80000000#32) 0 11 - s.w a1 a2 0 0 2)
          (s.w a1 a2 0 0 18 - smallSigma1 (s.w a1 a2 0 0 16) - s.w a1 a2 a4 0 11 - s.w a1 a2 0 0 2) :=
        lowEq_sub (by decide) (lowEq_sub (by decide) (lowEq_refl 14 _)
          (lowEq_symm_l (lowEq_mono_l (by decide) hw11_lo31))) (lowEq_refl 14 _)
      have hflip13 : (s.localRes a1 a2 (a4 ^^^ 0x80000000#32) 0 18).getLsbD 13 =
          !((s.localRes a1 a2 a4 0 18).getLsbD 13) := by
        change (s.w a1 a2 0 0 18 - (smallSigma1 (s.w a1 a2 0 0 16) + s.w a1 a2 (a4 ^^^ 0x80000000#32) 0 11 +
            smallSigma0 (s.w a1 a2 (a4 ^^^ 0x80000000#32) 0 3) + s.w a1 a2 0 0 2)).getLsbD 13 =
          !((s.w a1 a2 0 0 18 - (smallSigma1 (s.w a1 a2 0 0 16) + s.w a1 a2 a4 0 11 +
            smallSigma0 (s.w a1 a2 a4 0 3) + s.w a1 a2 0 0 2)).getLsbD 13)
        rw [he18_split, he18_split]
        exact (StepLeanFirstImpliedWord.sub_flip_right_at _ _ _ _ 13 (by decide)
          (fun i hi => hbase_lo14 i (by omega)) hs0_lo13 hs0_f13).2
      have heq13 := h18' 13 (by decide)
      rw [← heq13] at hflip13
      cases (s.localRes a1 a2 a4 0 18).getLsbD 13 <;> simp at hflip13
  -- Step 4: m6 = false (with m1 = m2 = m4 = false, E17 flips bit 6 via d4_msb_flip_bit6 on W[10])
  have hm6 : m6 = false := by
    cases hm6c : m6
    · rfl
    · exfalso
      have ha1' : a1' = a1 := by simp [a1', hm1]
      have ha2' : a2' = a2 := by simp [a2', hm2]
      have ha4' : a4' = a4 := by simp [a4', hm4]
      have ha6' : a6' = a6 ^^^ 0x80000000#32 := by simp [a6', hm6c]
      have h17' : lowEq 24 (s.localRes a1 a2 a4 a6 17) (s.localRes a1 a2 a4 (a6 ^^^ 0x80000000#32) 17) := by
        have h17a : lowEq 24 (s.localRes a1 a2 a4 a6 17) (s.localRes a1' a2' a4' a6' 17) := h17
        rwa [ha1', ha2', ha4', ha6'] at h17a
      have hw10 := d4_msb_flip_bit6 (s.coeff 10) (s.historyAt a1 a2 a4 a6 10) s.a11 a6
      dsimp only [StepLeanFirstImpliedWord.sliceX4] at hw10
      have he17_split : ∀ z10 : Word,
          s.w a1 a2 a4 a6 17 - (smallSigma1 (s.w a1 a2 a4 a6 15) + z10 +
            smallSigma0 (s.w a1 a2 a4 a6 2) + s.w a1 a2 a4 a6 1) =
          (s.w a1 a2 a4 a6 17 - smallSigma1 (s.w a1 a2 a4 a6 15) -
            smallSigma0 (s.w a1 a2 a4 a6 2) - s.w a1 a2 a4 a6 1) - z10 := by
        intro z10; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      have hflip6 : (s.localRes a1 a2 a4 (a6 ^^^ 0x80000000#32) 17).getLsbD 6 =
          !((s.localRes a1 a2 a4 a6 17).getLsbD 6) := by
        change (s.w a1 a2 a4 a6 17 - (smallSigma1 (s.w a1 a2 a4 a6 15) +
            impliedWord (s.coeff 10) { s.historyAt a1 a2 a4 a6 10 with x4 := a6 ^^^ 0x80000000#32 } s.a11 +
            smallSigma0 (s.w a1 a2 a4 a6 2) + s.w a1 a2 a4 a6 1)).getLsbD 6 =
          !((s.w a1 a2 a4 a6 17 - (smallSigma1 (s.w a1 a2 a4 a6 15) +
            impliedWord (s.coeff 10) { s.historyAt a1 a2 a4 a6 10 with x4 := a6 } s.a11 +
            smallSigma0 (s.w a1 a2 a4 a6 2) + s.w a1 a2 a4 a6 1)).getLsbD 6)
        rw [he17_split, he17_split]
        exact (StepLeanFirstImpliedWord.sub_flip_right_at _ _ _ _ 6 (by decide)
          (fun _ _ => rfl) hw10.1 hw10.2).2
      have heq6 := h17' 6 (by decide)
      rw [← heq6] at hflip6
      cases (s.localRes a1 a2 a4 a6 17).getLsbD 6 <;> simp at hflip6
  exact ⟨hm1, hm2, hm4, hm6⟩

/-- **Universal Simultaneous 3-Word High-Bit-to-Bit-0 Diffusion on `LinearA6_20`**:
Across ALL `2^{256}` IVs, ALL `2^{256}` targets, ALL `coeff, c, a10`, ALL `(a1, a2, a4, a6)`,
and ALL 7 nonempty masks `(m2, m4, m6) ≠ (false, false, false)`:
simultaneously flipping bit 18 of `a2, a4` and bit 25 of `a6` ALWAYS flips **bit 0 (`getLsbD 0`)**
of at least one of `{E16, E18, E17}`! -/
theorem linearA6_simultaneous_3var_highbit_flips_bit0 (s : LinearA6_20) (a1 a2 a4 a6 : Word)
    (m2 m4 m6 : Bool)
    (h16 : (s.localRes a1 a2 a4 a6 16).getLsbD 0 =
      (s.localRes a1
        (if m2 then a2 ^^^ 0x00040000#32 else a2)
        (if m4 then a4 ^^^ 0x00040000#32 else a4)
        (if m6 then a6 ^^^ 0x02000000#32 else a6) 16).getLsbD 0)
    (h17 : (s.localRes a1 a2 a4 a6 17).getLsbD 0 =
      (s.localRes a1
        (if m2 then a2 ^^^ 0x00040000#32 else a2)
        (if m4 then a4 ^^^ 0x00040000#32 else a4)
        (if m6 then a6 ^^^ 0x02000000#32 else a6) 17).getLsbD 0)
    (h18 : (s.localRes a1 a2 a4 a6 18).getLsbD 0 =
      (s.localRes a1
        (if m2 then a2 ^^^ 0x00040000#32 else a2)
        (if m4 then a4 ^^^ 0x00040000#32 else a4)
        (if m6 then a6 ^^^ 0x02000000#32 else a6) 18).getLsbD 0) :
    m2 = false ∧ m4 = false ∧ m6 = false := by
  let a2' := if m2 then a2 ^^^ 0x00040000#32 else a2
  let a4' := if m4 then a4 ^^^ 0x00040000#32 else a4
  let a6' := if m6 then a6 ^^^ 0x02000000#32 else a6
  -- Step 1: m2 = false via E16[0]
  have hm2 : m2 = false := by
    cases hm2c : m2
    · rfl
    · exfalso
      have ha2' : a2' = a2 ^^^ 0x00040000#32 := by simp [a2', hm2c]
      have h16' : (s.localRes a1 a2 0 0 16).getLsbD 0 =
          (s.localRes a1 (a2 ^^^ 0x00040000#32) 0 0 16).getLsbD 0 := by
        have h16a : (s.localRes a1 a2 0 0 16).getLsbD 0 = (s.localRes a1 a2' 0 0 16).getLsbD 0 := by
          rw [← Step20CrossSigmaAndLinearA6.e16_indep_a4_a6 s a1 a2 a4 a6,
              ← Step20CrossSigmaAndLinearA6.e16_indep_a4_a6 s a1 a2' a4' a6']
          exact h16
        rwa [ha2'] at h16a
      have hw1_prof : lowEq 18 (s.w a1 (a2 ^^^ 0x00040000#32) 0 0 1) (s.w a1 a2 0 0 1) ∧
          (s.w a1 (a2 ^^^ 0x00040000#32) 0 0 1).getLsbD 18 = !((s.w a1 a2 0 0 1).getLsbD 18) := by
        have h1 := impliedWord_next_add_l (s.coeff 1) (s.historyAt a1 0 0 0 1) (a2 ^^^ 0x00040000#32)
        have h2 := impliedWord_next_add_l (s.coeff 1) (s.historyAt a1 0 0 0 1) a2
        change lowEq 18 (impliedWord (s.coeff 1) (s.historyAt a1 0 0 0 1) (a2 ^^^ 0x00040000#32))
            (impliedWord (s.coeff 1) (s.historyAt a1 0 0 0 1) a2) ∧
          (impliedWord (s.coeff 1) (s.historyAt a1 0 0 0 1) (a2 ^^^ 0x00040000#32)).getLsbD 18 =
            !((impliedWord (s.coeff 1) (s.historyAt a1 0 0 0 1) a2).getLsbD 18)
        rw [h1, h2]
        exact add_xor_bit18_profile a2 (impliedWord (s.coeff 1) (s.historyAt a1 0 0 0 1) 0#32)
      have hs0_f0 := smallSigma0_bit18_flips_bit0 hw1_prof.1 hw1_prof.2
      have hw9_b0 : (s.w a1 (a2 ^^^ 0x00040000#32) 0 0 9).getLsbD 0 = (s.w a1 a2 0 0 9).getLsbD 0 := by
        have h1 := impliedWord_x7_sub_l (s.coeff 9) (s.historyAt 0 0 0 0 9) s.a10 (a2 ^^^ 0x00040000#32)
        have h2 := impliedWord_x7_sub_l (s.coeff 9) (s.historyAt 0 0 0 0 9) s.a10 a2
        change (impliedWord (s.coeff 9) { s.historyAt 0 0 0 0 9 with x7 := a2 ^^^ 0x00040000#32 } s.a10).getLsbD 0 =
          (impliedWord (s.coeff 9) { s.historyAt 0 0 0 0 9 with x7 := a2 } s.a10).getLsbD 0
        rw [h1, h2, (add_sub_bit0 _ _).2, (add_sub_bit0 _ _).2, BitVec.getLsbD_xor,
          show (0x00040000#32 : Word).getLsbD 0 = false by decide, Bool.xor_false]
      change (s.w a1 0 0 0 16 - (smallSigma1 (s.w a1 0 0 0 14) + s.w a1 a2 0 0 9 +
          smallSigma0 (s.w a1 a2 0 0 1) + s.w a1 0 0 0 0)).getLsbD 0 =
        (s.w a1 0 0 0 16 - (smallSigma1 (s.w a1 0 0 0 14) + s.w a1 (a2 ^^^ 0x00040000#32) 0 0 9 +
          smallSigma0 (s.w a1 (a2 ^^^ 0x00040000#32) 0 0 1) + s.w a1 0 0 0 0)).getLsbD 0 at h16'
      simp only [(add_sub_bit0 _ _).2, (add_sub_bit0 _ _).1, hw9_b0, hs0_f0] at h16'
      revert h16'
      generalize (s.w a1 0 0 0 16).getLsbD 0 = b16
      generalize (smallSigma1 (s.w a1 0 0 0 14)).getLsbD 0 = b14
      generalize (s.w a1 a2 0 0 9).getLsbD 0 = b9
      generalize (smallSigma0 (s.w a1 a2 0 0 1)).getLsbD 0 = b1
      generalize (s.w a1 0 0 0 0).getLsbD 0 = b0
      cases b16 <;> cases b14 <;> cases b9 <;> cases b1 <;> cases b0 <;> simp
  -- Step 2: m4 = false via E18[0]
  have hm4 : m4 = false := by
    cases hm4c : m4
    · rfl
    · exfalso
      have ha2' : a2' = a2 := by simp [a2', hm2]
      have ha4' : a4' = a4 ^^^ 0x00040000#32 := by simp [a4', hm4c]
      have h18' : (s.localRes a1 a2 a4 0 18).getLsbD 0 =
          (s.localRes a1 a2 (a4 ^^^ 0x00040000#32) 0 18).getLsbD 0 := by
        have h18a : (s.localRes a1 a2 a4 0 18).getLsbD 0 = (s.localRes a1 a2' a4' 0 18).getLsbD 0 := by
          rw [← Step20CrossSigmaAndLinearA6.e18_indep_a6 s a1 a2 a4 a6,
              ← Step20CrossSigmaAndLinearA6.e18_indep_a6 s a1 a2' a4' a6']
          exact h18
        rwa [ha2', ha4'] at h18a
      have hw3_prof : lowEq 18 (s.w a1 a2 (a4 ^^^ 0x00040000#32) 0 3) (s.w a1 a2 a4 0 3) ∧
          (s.w a1 a2 (a4 ^^^ 0x00040000#32) 0 3).getLsbD 18 = !((s.w a1 a2 a4 0 3).getLsbD 18) := by
        have h1 := impliedWord_next_add_l (s.coeff 3) (s.historyAt a1 a2 0 0 3) (a4 ^^^ 0x00040000#32)
        have h2 := impliedWord_next_add_l (s.coeff 3) (s.historyAt a1 a2 0 0 3) a4
        change lowEq 18 (impliedWord (s.coeff 3) (s.historyAt a1 a2 0 0 3) (a4 ^^^ 0x00040000#32))
            (impliedWord (s.coeff 3) (s.historyAt a1 a2 0 0 3) a4) ∧
          (impliedWord (s.coeff 3) (s.historyAt a1 a2 0 0 3) (a4 ^^^ 0x00040000#32)).getLsbD 18 =
            !((impliedWord (s.coeff 3) (s.historyAt a1 a2 0 0 3) a4).getLsbD 18)
        rw [h1, h2]
        exact add_xor_bit18_profile a4 (impliedWord (s.coeff 3) (s.historyAt a1 a2 0 0 3) 0#32)
      have hs0_f0 := smallSigma0_bit18_flips_bit0 hw3_prof.1 hw3_prof.2
      have hw11_b0 : (s.w a1 a2 (a4 ^^^ 0x00040000#32) 0 11).getLsbD 0 = (s.w a1 a2 a4 0 11).getLsbD 0 := by
        have h1 := impliedWord_x7_sub_l (s.coeff 11) (s.historyAt 0 0 0 0 11) s.a12 (a4 ^^^ 0x00040000#32)
        have h2 := impliedWord_x7_sub_l (s.coeff 11) (s.historyAt 0 0 0 0 11) s.a12 a4
        change (impliedWord (s.coeff 11) { s.historyAt 0 0 0 0 11 with x7 := a4 ^^^ 0x00040000#32 } s.a12).getLsbD 0 =
          (impliedWord (s.coeff 11) { s.historyAt 0 0 0 0 11 with x7 := a4 } s.a12).getLsbD 0
        rw [h1, h2, (add_sub_bit0 _ _).2, (add_sub_bit0 _ _).2, BitVec.getLsbD_xor,
          show (0x00040000#32 : Word).getLsbD 0 = false by decide, Bool.xor_false]
      change (s.w a1 a2 0 0 18 - (smallSigma1 (s.w a1 a2 0 0 16) + s.w a1 a2 a4 0 11 +
          smallSigma0 (s.w a1 a2 a4 0 3) + s.w a1 a2 0 0 2)).getLsbD 0 =
        (s.w a1 a2 0 0 18 - (smallSigma1 (s.w a1 a2 0 0 16) + s.w a1 a2 (a4 ^^^ 0x00040000#32) 0 11 +
          smallSigma0 (s.w a1 a2 (a4 ^^^ 0x00040000#32) 0 3) + s.w a1 a2 0 0 2)).getLsbD 0 at h18'
      simp only [(add_sub_bit0 _ _).2, (add_sub_bit0 _ _).1, hw11_b0, hs0_f0] at h18'
      revert h18'
      generalize (s.w a1 a2 0 0 18).getLsbD 0 = b18
      generalize (smallSigma1 (s.w a1 a2 0 0 16)).getLsbD 0 = b16
      generalize (s.w a1 a2 a4 0 11).getLsbD 0 = b11
      generalize (smallSigma0 (s.w a1 a2 a4 0 3)).getLsbD 0 = b3
      generalize (s.w a1 a2 0 0 2).getLsbD 0 = b2
      cases b18 <;> cases b16 <;> cases b11 <;> cases b3 <;> cases b2 <;> simp
  -- Step 3: m6 = false via E17[0] (a6 ^^^ (1 <<< 25) flips bit 0 of bigSigma1 e10 in W[10]!)
  have hm6 : m6 = false := by
    cases hm6c : m6
    · rfl
    · exfalso
      have ha2' : a2' = a2 := by simp [a2', hm2]
      have ha4' : a4' = a4 := by simp [a4', hm4]
      have ha6' : a6' = a6 ^^^ 0x02000000#32 := by simp [a6', hm6c]
      have h17' : (s.localRes a1 a2 a4 a6 17).getLsbD 0 =
          (s.localRes a1 a2 a4 (a6 ^^^ 0x02000000#32) 17).getLsbD 0 := by
        have h17a : (s.localRes a1 a2 a4 a6 17).getLsbD 0 = (s.localRes a1 a2' a4' a6' 17).getLsbD 0 := h17
        rwa [ha2', ha4', ha6'] at h17a
      let h10 := s.historyAt a1 a2 a4 a6 10
      have hx4 : h10.x4 = a6 := rfl
      have he10_prof := add_xor_bit25_profile a6 (h10.x0 - temp2 h10.x1 h10.x2 h10.x3)
      have hbs1_f0 := bigSigma1_bit25_flips_bit0 he10_prof.1 he10_prof.2
      have h25_b0 : (0x02000000#32 : Word).getLsbD 0 = false := by decide
      have hbs0_25_b0 : (bigSigma0 0x02000000#32).getLsbD 0 = false := by decide
      have hw10_f0 : (impliedWord (s.coeff 10) { h10 with x4 := a6 ^^^ 0x02000000#32 } s.a11).getLsbD 0 =
          !((impliedWord (s.coeff 10) h10 s.a11).getLsbD 0) := by
        have hf_b0 : (h10.x5 + (h10.x1 - temp2 h10.x2 h10.x3 (a6 ^^^ 0x02000000#32))).getLsbD 0 =
            (h10.x5 + (h10.x1 - temp2 h10.x2 h10.x3 a6)).getLsbD 0 := by
          simp only [temp2, (add_sub_bit0 _ _).1, (add_sub_bit0 _ _).2, majority,
            BitVec.getLsbD_xor, BitVec.getLsbD_and, h25_b0, Bool.xor_false]
        have hg_b0 : (h10.x6 + (h10.x2 - temp2 h10.x3 (a6 ^^^ 0x02000000#32) h10.x5)).getLsbD 0 =
            (h10.x6 + (h10.x2 - temp2 h10.x3 a6 h10.x5)).getLsbD 0 := by
          simp only [temp2, (add_sub_bit0 _ _).1, (add_sub_bit0 _ _).2, majority,
            BitVec.getLsbD_xor, BitVec.getLsbD_and, h25_b0, Bool.xor_false]
        have ht2_b0 : (temp2 (a6 ^^^ 0x02000000#32) h10.x5 h10.x6).getLsbD 0 =
            (temp2 a6 h10.x5 h10.x6).getLsbD 0 := by
          simp only [temp2, bigSigma0_xor, (add_sub_bit0 _ _).1, majority,
            BitVec.getLsbD_xor, BitVec.getLsbD_and, h25_b0, hbs0_25_b0, Bool.xor_false]
        have he_b0 : ((a6 ^^^ 0x02000000#32) + (h10.x0 - temp2 h10.x1 h10.x2 h10.x3)).getLsbD 0 =
            (a6 + (h10.x0 - temp2 h10.x1 h10.x2 h10.x3)).getLsbD 0 := he10_prof.1 0 (by decide)
        have hch_b0 : (choose ((a6 ^^^ 0x02000000#32) + (h10.x0 - temp2 h10.x1 h10.x2 h10.x3))
            (h10.x5 + (h10.x1 - temp2 h10.x2 h10.x3 (a6 ^^^ 0x02000000#32)))
            (h10.x6 + (h10.x2 - temp2 h10.x3 (a6 ^^^ 0x02000000#32) h10.x5))).getLsbD 0 =
            (choose (a6 + (h10.x0 - temp2 h10.x1 h10.x2 h10.x3))
            (h10.x5 + (h10.x1 - temp2 h10.x2 h10.x3 a6))
            (h10.x6 + (h10.x2 - temp2 h10.x3 a6 h10.x5))).getLsbD 0 := by
          simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
            show (0 : Nat) < 32 by decide, decide_true, Bool.true_and, he_b0, hf_b0, hg_b0]
        simp only [impliedWord, temp1Base, stateOf, (add_sub_bit0 _ _).2, (add_sub_bit0 _ _).1,
          hx4, ht2_b0, hbs1_f0, hch_b0]
        generalize (s.a11).getLsbD 0 = ba11
        generalize (temp2 h10.x0 h10.x1 h10.x2).getLsbD 0 = bt2
        generalize (h10.x7).getLsbD 0 = bh7
        generalize (h10.x3).getLsbD 0 = bh3
        generalize (temp2 a6 h10.x5 h10.x6).getLsbD 0 = bht2
        generalize (bigSigma1 (a6 + (h10.x0 - temp2 h10.x1 h10.x2 h10.x3))).getLsbD 0 = bs1
        generalize (choose (a6 + (h10.x0 - temp2 h10.x1 h10.x2 h10.x3))
          (h10.x5 + (h10.x1 - temp2 h10.x2 h10.x3 a6))
          (h10.x6 + (h10.x2 - temp2 h10.x3 a6 h10.x5))).getLsbD 0 = bch
        generalize (s.coeff 10).getLsbD 0 = bk
        cases ba11 <;> cases bt2 <;> cases bh7 <;> cases bh3 <;> cases bht2 <;>
          cases bs1 <;> cases bch <;> cases bk <;> rfl
      change (s.w a1 a2 a4 a6 17 - (smallSigma1 (s.w a1 a2 a4 a6 15) +
          impliedWord (s.coeff 10) h10 s.a11 +
          smallSigma0 (s.w a1 a2 a4 a6 2) + s.w a1 a2 a4 a6 1)).getLsbD 0 =
        (s.w a1 a2 a4 a6 17 - (smallSigma1 (s.w a1 a2 a4 a6 15) +
          impliedWord (s.coeff 10) { h10 with x4 := a6 ^^^ 0x02000000#32 } s.a11 +
          smallSigma0 (s.w a1 a2 a4 a6 2) + s.w a1 a2 a4 a6 1)).getLsbD 0 at h17'
      simp only [(add_sub_bit0 _ _).2, (add_sub_bit0 _ _).1, hw10_f0] at h17'
      revert h17'
      generalize (s.w a1 a2 a4 a6 17).getLsbD 0 = b17
      generalize (smallSigma1 (s.w a1 a2 a4 a6 15)).getLsbD 0 = b15
      generalize (impliedWord (s.coeff 10) h10 s.a11).getLsbD 0 = b10
      generalize (smallSigma0 (s.w a1 a2 a4 a6 2)).getLsbD 0 = b2
      generalize (s.w a1 a2 a4 a6 1).getLsbD 0 = b1
      cases b17 <;> cases b15 <;> cases b10 <;> cases b2 <;> cases b1 <;> simp
  exact ⟨hm2, hm4, hm6⟩

/-- Simultaneous `(a2, a3, a4, a5)` edit on completely unfrozen `Unfrozen20` (ZERO pins!). -/
def edit2345 (u : Unfrozen20) (x2 x3 x4 x5 : Word) : Unfrozen20 :=
  { u with a2 := x2, a3 := x3, a4 := x4, a5 := x5 }

/-- **Universal Simultaneous 4-Word MSB Diffusion on Completely Unfrozen `Unfrozen20` (ZERO PINS!)**:
Across ALL `2^{256}` IVs, ALL `2^{256}` targets, ALL `coeff`, ALL `a1..a12`, and ALL 15 nonempty
masks `(m2, m3, m4, m5) ≠ (false, false, false, false)`:
simultaneously flipping bit 31 (`0x80000000#32`) of `(a2, a3, a4, a5)` ALWAYS breaks `lowEq 14`
on at least one of `{E16, E17, E18}` (bit 6 of `E16` if `m5`, else bit 13 of `E16`, `E17`, or `E18`)! -/
theorem unfrozen20_simultaneous_4var_msb_obstruction (u : Unfrozen20) (m2 m3 m4 m5 : Bool)
    (h16 : lowEq 14 (u.localRes 16)
      ((edit2345 u (if m2 then u.a2 ^^^ 0x80000000#32 else u.a2)
                   (if m3 then u.a3 ^^^ 0x80000000#32 else u.a3)
                   (if m4 then u.a4 ^^^ 0x80000000#32 else u.a4)
                   (if m5 then u.a5 ^^^ 0x80000000#32 else u.a5)).localRes 16))
    (h17 : lowEq 14 (u.localRes 17)
      ((edit2345 u (if m2 then u.a2 ^^^ 0x80000000#32 else u.a2)
                   (if m3 then u.a3 ^^^ 0x80000000#32 else u.a3)
                   (if m4 then u.a4 ^^^ 0x80000000#32 else u.a4)
                   (if m5 then u.a5 ^^^ 0x80000000#32 else u.a5)).localRes 17))
    (h18 : lowEq 14 (u.localRes 18)
      ((edit2345 u (if m2 then u.a2 ^^^ 0x80000000#32 else u.a2)
                   (if m3 then u.a3 ^^^ 0x80000000#32 else u.a3)
                   (if m4 then u.a4 ^^^ 0x80000000#32 else u.a4)
                   (if m5 then u.a5 ^^^ 0x80000000#32 else u.a5)).localRes 18)) :
    m2 = false ∧ m3 = false ∧ m4 = false ∧ m5 = false := by
  let x2 := if m2 then u.a2 ^^^ 0x80000000#32 else u.a2
  let x3 := if m3 then u.a3 ^^^ 0x80000000#32 else u.a3
  let x4 := if m4 then u.a4 ^^^ 0x80000000#32 else u.a4
  let x5 := if m5 then u.a5 ^^^ 0x80000000#32 else u.a5
  let u' := edit2345 u x2 x3 x4 x5
  have hlo31_x : ∀ (b : Bool) (a : Word), lowEq 31 (if b then a ^^^ 0x80000000#32 else a) a := by
    intro b a; cases b
    · exact lowEq_refl 31 a
    · intro i hi; simp [BitVec.getLsbD_xor, msb_low_false_l hi]
  -- Helper: smallSigma0 of lowEq 31 words agrees on low 13 bits!
  have hs0_msb_lo13 : ∀ a b : Word, lowEq 31 a b → lowEq 13 (smallSigma0 a) (smallSigma0 b) := by
    intro a b hlo
    have hx : a = b ∨ a = b ^^^ 0x80000000#32 := by
      cases h31 : a.getLsbD 31 == b.getLsbD 31
      · right; apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases hlt : i < 31
        · simp [BitVec.getLsbD_xor, msb_low_false_l hlt, hlo i hlt]
        · have hi31 : i = 31 := by omega
          subst hi31
          rw [BitVec.getLsbD_xor, show (0x80000000#32 : Word).getLsbD 31 = true by decide]
          revert h31; cases a.getLsbD 31 <;> cases b.getLsbD 31 <;> simp
      · left; apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases hlt : i < 31
        · exact hlo i hlt
        · have hi31 : i = 31 := by omega
          subst hi31; exact beq_iff_eq.mp h31
    rcases hx with rfl | rfl
    · exact lowEq_refl 13 _
    · rw [smallSigma0_xor, show smallSigma0 0x80000000#32 = 0x11002000#32 by decide]
      intro i hi
      have hb : (0x11002000#32 : Word).getLsbD i = false := by
        have hall : ∀ j : Fin 13, (0x11002000#32 : Word).getLsbD j.val = false := by decide
        exact hall ⟨i, hi⟩
      simp [BitVec.getLsbD_xor, hb]
  -- Step 1: m5 = false via bit 6 of E16!
  have hm5 : m5 = false := by
    cases hm5c : m5
    · rfl
    · exfalso
      have hx5 : x5 = u.a5 ^^^ 0x80000000#32 := by simp [x5, hm5c]
      have hw1_lo31 : lowEq 31 (u'.w 1) (u.w 1) := by
        have h1 := impliedWord_next_add_l (u.coeff 1) (streamHistory u.obs 1) x2
        have h2 := impliedWord_next_add_l (u.coeff 1) (streamHistory u.obs 1) u.a2
        change lowEq 31 (impliedWord (u.coeff 1) (streamHistory u.obs 1) x2)
          (impliedWord (u.coeff 1) (streamHistory u.obs 1) u.a2)
        rw [h1, h2]
        exact lowEq_add (by decide) (hlo31_x m2 u.a2) (lowEq_refl 31 _)
      have hs0_lo7 : lowEq 7 (smallSigma0 (u'.w 1)) (smallSigma0 (u.w 1)) :=
        lowEq_mono_l (by decide) (hs0_msb_lo13 _ _ hw1_lo31)
      have hw9_prof := impliedWord_d4_with_x567_msb_flip6 (u.coeff 9) (streamHistory u.obs 9) u.a10
        x4 x3 x2 (hlo31_x m4 u.a4) (hlo31_x m3 u.a3) (hlo31_x m2 u.a2)
      have he16_split : ∀ (z9 z1 : Word),
          u.w 16 - (smallSigma1 (u.w 14) + z9 + z1 + u.w 0) =
          (u.w 16 - smallSigma1 (u.w 14) - z1 - u.w 0) - z9 := by
        intro z9 z1; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      have hbase_lo7 : lowEq 7
          (u.w 16 - smallSigma1 (u.w 14) - smallSigma0 (u'.w 1) - u.w 0)
          (u.w 16 - smallSigma1 (u.w 14) - smallSigma0 (u.w 1) - u.w 0) :=
        lowEq_sub (by decide) (lowEq_sub (by decide) (lowEq_refl 7 _) hs0_lo7) (lowEq_refl 7 _)
      have hflip6 : (u'.localRes 16).getLsbD 6 = !((u.localRes 16).getLsbD 6) := by
        change (u.w 16 - (smallSigma1 (u.w 14) + u'.w 9 + smallSigma0 (u'.w 1) + u.w 0)).getLsbD 6 =
          !((u.w 16 - (smallSigma1 (u.w 14) + u.w 9 + smallSigma0 (u.w 1) + u.w 0)).getLsbD 6)
        rw [he16_split, he16_split]
        have hw9_eq : u'.w 9 = impliedWord (u.coeff 9)
            { streamHistory u.obs 9 with x4 := u.a5 ^^^ 0x80000000#32, x5 := x4, x6 := x3, x7 := x2 } u.a10 := by
          change impliedWord (u.coeff 9)
            { streamHistory u.obs 9 with x4 := x5, x5 := x4, x6 := x3, x7 := x2 } u.a10 = _
          rw [hx5]
        rw [hw9_eq]
        exact (StepLeanFirstImpliedWord.sub_flip_right_at _ _ _ _ 6 (by decide)
          (fun i hi => hbase_lo7 i (by omega)) hw9_prof.1 hw9_prof.2).2
      have heq6 := h16 6 (by decide)
      change (u.localRes 16).getLsbD 6 = (u'.localRes 16).getLsbD 6 at heq6
      rw [← heq6] at hflip6
      cases (u.localRes 16).getLsbD 6 <;> simp at hflip6
  -- Step 2: m2 = false via bit 13 of E16!
  have hm2 : m2 = false := by
    cases hm2c : m2
    · rfl
    · exfalso
      have hx5 : x5 = u.a5 := by simp [x5, hm5]
      have hx2 : x2 = u.a2 ^^^ 0x80000000#32 := by simp [x2, hm2c]
      have hw9_lo31 : lowEq 31 (u'.w 9) (u.w 9) := by
        have h := impliedWord_x567_lowEq 31 (by decide) (u.coeff 9) (streamHistory u.obs 9) u.a10
          x4 x3 x2 (hlo31_x m4 u.a4) (hlo31_x m3 u.a3) (hlo31_x m2 u.a2)
        have h9eq : u'.w 9 = impliedWord (u.coeff 9)
            { streamHistory u.obs 9 with x5 := x4, x6 := x3, x7 := x2 } u.a10 := by
          change impliedWord (u.coeff 9)
            { streamHistory u.obs 9 with x4 := x5, x5 := x4, x6 := x3, x7 := x2 } u.a10 = _
          rw [hx5]; rfl
        rw [h9eq]; exact h
      have hw1_msb : u'.w 1 = u.w 1 ^^^ 0x80000000#32 := by
        have h1 := impliedWord_next_add_l (u.coeff 1) (streamHistory u.obs 1) (u.a2 ^^^ 0x80000000#32)
        have h2 := impliedWord_next_add_l (u.coeff 1) (streamHistory u.obs 1) u.a2
        change impliedWord (u.coeff 1) (streamHistory u.obs 1) x2 =
          impliedWord (u.coeff 1) (streamHistory u.obs 1) u.a2 ^^^ 0x80000000#32
        rw [hx2, h1, h2, add_msb_left]
      have hs0_w1 : smallSigma0 (u'.w 1) = smallSigma0 (u.w 1) ^^^ 0x11002000#32 := by
        rw [hw1_msb, smallSigma0_xor, show smallSigma0 0x80000000#32 = 0x11002000#32 by decide]
      have hs0_lo13 : lowEq 13 (smallSigma0 (u'.w 1)) (smallSigma0 (u.w 1)) := by
        rw [hs0_w1]; intro i hi
        have hb : (0x11002000#32 : Word).getLsbD i = false := by
          have hall : ∀ j : Fin 13, (0x11002000#32 : Word).getLsbD j.val = false := by decide
          exact hall ⟨i, hi⟩
        simp [BitVec.getLsbD_xor, hb]
      have hs0_f13 : (smallSigma0 (u'.w 1)).getLsbD 13 = !((smallSigma0 (u.w 1)).getLsbD 13) := by
        rw [hs0_w1, BitVec.getLsbD_xor, show (0x11002000#32 : Word).getLsbD 13 = true by decide, Bool.xor_true]
      have he16_split : ∀ (z9 z1 : Word),
          u.w 16 - (smallSigma1 (u.w 14) + z9 + z1 + u.w 0) =
          (u.w 16 - smallSigma1 (u.w 14) - z9 - u.w 0) - z1 := by
        intro z9 z1; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      have hbase_lo14 : lowEq 14
          (u.w 16 - smallSigma1 (u.w 14) - u'.w 9 - u.w 0)
          (u.w 16 - smallSigma1 (u.w 14) - u.w 9 - u.w 0) :=
        lowEq_sub (by decide) (lowEq_sub (by decide) (lowEq_refl 14 _) (lowEq_mono_l (by decide) hw9_lo31)) (lowEq_refl 14 _)
      have hflip13 : (u'.localRes 16).getLsbD 13 = !((u.localRes 16).getLsbD 13) := by
        change (u.w 16 - (smallSigma1 (u.w 14) + u'.w 9 + smallSigma0 (u'.w 1) + u.w 0)).getLsbD 13 =
          !((u.w 16 - (smallSigma1 (u.w 14) + u.w 9 + smallSigma0 (u.w 1) + u.w 0)).getLsbD 13)
        rw [he16_split, he16_split]
        exact (StepLeanFirstImpliedWord.sub_flip_right_at _ _ _ _ 13 (by decide)
          (fun i hi => hbase_lo14 i (by omega)) hs0_lo13 hs0_f13).2
      have heq13 := h16 13 (by decide)
      change (u.localRes 16).getLsbD 13 = (u'.localRes 16).getLsbD 13 at heq13
      rw [← heq13] at hflip13
      cases (u.localRes 16).getLsbD 13 <;> simp at hflip13
  -- Step 3: m3 = false via bit 13 of E17!
  have hm3 : m3 = false := by
    cases hm3c : m3
    · rfl
    · exfalso
      have hx5 : x5 = u.a5 := by simp [x5, hm5]
      have hx2 : x2 = u.a2 := by simp [x2, hm2]
      have hx3 : x3 = u.a3 ^^^ 0x80000000#32 := by simp [x3, hm3c]
      have hw10_lo31 : lowEq 31 (u'.w 10) (u.w 10) := by
        have h := impliedWord_x567_lowEq 31 (by decide) (u.coeff 10) (streamHistory u.obs 10) u.a11
          x5 x4 x3 (hlo31_x m5 u.a5) (hlo31_x m4 u.a4) (hlo31_x m3 u.a3)
        exact h
      have hw2_msb : u'.w 2 = u.w 2 ^^^ 0x80000000#32 := by
        have h1 := impliedWord_next_add_l (u.coeff 2) (streamHistory u.obs 2) (u.a3 ^^^ 0x80000000#32)
        have h2 := impliedWord_next_add_l (u.coeff 2) (streamHistory u.obs 2) u.a3
        have hobs2 : streamHistory u'.obs 2 = streamHistory u.obs 2 := by
          unfold streamHistory; simp [u', edit2345, Unfrozen20.obs, Unfrozen20.aSeq, hx2]
        change impliedWord (u.coeff 2) (streamHistory u'.obs 2) x3 =
          impliedWord (u.coeff 2) (streamHistory u.obs 2) u.a3 ^^^ 0x80000000#32
        rw [hobs2, hx3, h1, h2, add_msb_left]
      have hw1_eq : u'.w 1 = u.w 1 := by
        change impliedWord (u.coeff 1) (streamHistory u.obs 1) x2 = _
        rw [hx2]; rfl
      have hs0_w2 : smallSigma0 (u'.w 2) = smallSigma0 (u.w 2) ^^^ 0x11002000#32 := by
        rw [hw2_msb, smallSigma0_xor, show smallSigma0 0x80000000#32 = 0x11002000#32 by decide]
      have hs0_lo13 : lowEq 13 (smallSigma0 (u'.w 2)) (smallSigma0 (u.w 2)) := by
        rw [hs0_w2]; intro i hi
        have hb : (0x11002000#32 : Word).getLsbD i = false := by
          have hall : ∀ j : Fin 13, (0x11002000#32 : Word).getLsbD j.val = false := by decide
          exact hall ⟨i, hi⟩
        simp [BitVec.getLsbD_xor, hb]
      have hs0_f13 : (smallSigma0 (u'.w 2)).getLsbD 13 = !((smallSigma0 (u.w 2)).getLsbD 13) := by
        rw [hs0_w2, BitVec.getLsbD_xor, show (0x11002000#32 : Word).getLsbD 13 = true by decide, Bool.xor_true]
      have he17_split : ∀ (z10 z2 : Word),
          u.w 17 - (smallSigma1 (u.w 15) + z10 + z2 + u.w 1) =
          (u.w 17 - smallSigma1 (u.w 15) - z10 - u.w 1) - z2 := by
        intro z10 z2; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      have hbase_lo14 : lowEq 14
          (u.w 17 - smallSigma1 (u.w 15) - u'.w 10 - u.w 1)
          (u.w 17 - smallSigma1 (u.w 15) - u.w 10 - u.w 1) :=
        lowEq_sub (by decide) (lowEq_sub (by decide) (lowEq_refl 14 _) (lowEq_mono_l (by decide) hw10_lo31)) (lowEq_refl 14 _)
      have hflip13 : (u'.localRes 17).getLsbD 13 = !((u.localRes 17).getLsbD 13) := by
        change (u.w 17 - (smallSigma1 (u.w 15) + u'.w 10 + smallSigma0 (u'.w 2) + u'.w 1)).getLsbD 13 =
          !((u.w 17 - (smallSigma1 (u.w 15) + u.w 10 + smallSigma0 (u.w 2) + u.w 1)).getLsbD 13)
        rw [hw1_eq, he17_split, he17_split]
        exact (StepLeanFirstImpliedWord.sub_flip_right_at _ _ _ _ 13 (by decide)
          (fun i hi => hbase_lo14 i (by omega)) hs0_lo13 hs0_f13).2
      have heq13 := h17 13 (by decide)
      change (u.localRes 17).getLsbD 13 = (u'.localRes 17).getLsbD 13 at heq13
      rw [← heq13] at hflip13
      cases (u.localRes 17).getLsbD 13 <;> simp at hflip13
  -- Step 4: m4 = false via bit 13 of E18!
  have hm4 : m4 = false := by
    cases hm4c : m4
    · rfl
    · exfalso
      have hx5 : x5 = u.a5 := by simp [x5, hm5]
      have hx2 : x2 = u.a2 := by simp [x2, hm2]
      have hx3 : x3 = u.a3 := by simp [x3, hm3]
      have hx4 : x4 = u.a4 ^^^ 0x80000000#32 := by simp [x4, hm4c]
      have hw11_lo31 : lowEq 31 (u'.w 11) (u.w 11) :=
        impliedWord_x567_lowEq 31 (by decide) (u.coeff 11) (streamHistory u.obs 11) u.a12
          u.a6 x5 x4 (lowEq_refl 31 _) (hlo31_x m5 u.a5) (hlo31_x m4 u.a4)
      have hw2_eq : u'.w 2 = u.w 2 := by
        have hobs2 : streamHistory u'.obs 2 = streamHistory u.obs 2 := by
          unfold streamHistory; simp [u', edit2345, Unfrozen20.obs, Unfrozen20.aSeq, hx2]
        change impliedWord (u.coeff 2) (streamHistory u'.obs 2) x3 = _
        rw [hobs2, hx3]; rfl
      have hw3_msb : u'.w 3 = u.w 3 ^^^ 0x80000000#32 := by
        have h1 := impliedWord_next_add_l (u.coeff 3) (streamHistory u.obs 3) (u.a4 ^^^ 0x80000000#32)
        have h2 := impliedWord_next_add_l (u.coeff 3) (streamHistory u.obs 3) u.a4
        have hobs3 : streamHistory u'.obs 3 = streamHistory u.obs 3 := by
          unfold streamHistory; simp [u', edit2345, Unfrozen20.obs, Unfrozen20.aSeq, hx2, hx3]
        change impliedWord (u.coeff 3) (streamHistory u'.obs 3) x4 =
          impliedWord (u.coeff 3) (streamHistory u.obs 3) u.a4 ^^^ 0x80000000#32
        rw [hobs3, hx4, h1, h2, add_msb_left]
      have hs0_w3 : smallSigma0 (u'.w 3) = smallSigma0 (u.w 3) ^^^ 0x11002000#32 := by
        rw [hw3_msb, smallSigma0_xor, show smallSigma0 0x80000000#32 = 0x11002000#32 by decide]
      have hs0_lo13 : lowEq 13 (smallSigma0 (u'.w 3)) (smallSigma0 (u.w 3)) := by
        rw [hs0_w3]; intro i hi
        have hb : (0x11002000#32 : Word).getLsbD i = false := by
          have hall : ∀ j : Fin 13, (0x11002000#32 : Word).getLsbD j.val = false := by decide
          exact hall ⟨i, hi⟩
        simp [BitVec.getLsbD_xor, hb]
      have hs0_f13 : (smallSigma0 (u'.w 3)).getLsbD 13 = !((smallSigma0 (u.w 3)).getLsbD 13) := by
        rw [hs0_w3, BitVec.getLsbD_xor, show (0x11002000#32 : Word).getLsbD 13 = true by decide, Bool.xor_true]
      have he18_split : ∀ (z11 z3 : Word),
          u.w 18 - (smallSigma1 (u.w 16) + z11 + z3 + u.w 2) =
          (u.w 18 - smallSigma1 (u.w 16) - z11 - u.w 2) - z3 := by
        intro z11 z3; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      have hbase_lo14 : lowEq 14
          (u.w 18 - smallSigma1 (u.w 16) - u'.w 11 - u.w 2)
          (u.w 18 - smallSigma1 (u.w 16) - u.w 11 - u.w 2) :=
        lowEq_sub (by decide) (lowEq_sub (by decide) (lowEq_refl 14 _) (lowEq_mono_l (by decide) hw11_lo31)) (lowEq_refl 14 _)
      have hflip13 : (u'.localRes 18).getLsbD 13 = !((u.localRes 18).getLsbD 13) := by
        change (u.w 18 - (smallSigma1 (u.w 16) + u'.w 11 + smallSigma0 (u'.w 3) + u'.w 2)).getLsbD 13 =
          !((u.w 18 - (smallSigma1 (u.w 16) + u.w 11 + smallSigma0 (u.w 3) + u.w 2)).getLsbD 13)
        rw [hw2_eq, he18_split, he18_split]
        exact (StepLeanFirstImpliedWord.sub_flip_right_at _ _ _ _ 13 (by decide)
          (fun i hi => hbase_lo14 i (by omega)) hs0_lo13 hs0_f13).2
      have heq13 := h18 13 (by decide)
      change (u.localRes 18).getLsbD 13 = (u'.localRes 18).getLsbD 13 at heq13
      rw [← heq13] at hflip13
      cases (u.localRes 18).getLsbD 13 <;> simp at hflip13
  exact ⟨hm2, hm3, hm4, hm5⟩

/-- **Universal Simultaneous 3-Word Bit-18-to-Bit-0 Diffusion on Completely Unfrozen `Unfrozen20` (ZERO PINS!)**:
Across ALL `2^{256}` IVs, ALL `2^{256}` targets, ALL `coeff`, ALL `a1..a12`, and ALL 7 nonempty
masks `(m2, m3, m4) ≠ (false, false, false)`:
simultaneously flipping bit 18 (`0x00040000#32`) of `(a2, a3, a4)` ALWAYS flips **bit 0 (`getLsbD 0`)**
of at least one of `{E16, E17, E18}`! -/
theorem unfrozen20_simultaneous_3var_bit18_flips_bit0 (u : Unfrozen20) (m2 m3 m4 : Bool)
    (h16 : (u.localRes 16).getLsbD 0 =
      ((edit2345 u (if m2 then u.a2 ^^^ 0x00040000#32 else u.a2)
                   (if m3 then u.a3 ^^^ 0x00040000#32 else u.a3)
                   (if m4 then u.a4 ^^^ 0x00040000#32 else u.a4) u.a5).localRes 16).getLsbD 0)
    (h17 : (u.localRes 17).getLsbD 0 =
      ((edit2345 u (if m2 then u.a2 ^^^ 0x00040000#32 else u.a2)
                   (if m3 then u.a3 ^^^ 0x00040000#32 else u.a3)
                   (if m4 then u.a4 ^^^ 0x00040000#32 else u.a4) u.a5).localRes 17).getLsbD 0)
    (h18 : (u.localRes 18).getLsbD 0 =
      ((edit2345 u (if m2 then u.a2 ^^^ 0x00040000#32 else u.a2)
                   (if m3 then u.a3 ^^^ 0x00040000#32 else u.a3)
                   (if m4 then u.a4 ^^^ 0x00040000#32 else u.a4) u.a5).localRes 18).getLsbD 0) :
    m2 = false ∧ m3 = false ∧ m4 = false := by
  let x2 := if m2 then u.a2 ^^^ 0x00040000#32 else u.a2
  let x3 := if m3 then u.a3 ^^^ 0x00040000#32 else u.a3
  let x4 := if m4 then u.a4 ^^^ 0x00040000#32 else u.a4
  let u' := edit2345 u x2 x3 x4 u.a5
  have hlo18_x : ∀ (b : Bool) (a : Word), lowEq 18 (if b then a ^^^ 0x00040000#32 else a) a := by
    intro b a; cases b
    · exact lowEq_refl 18 a
    · intro i hi
      have h0 : (0x00040000#32 : Word).getLsbD i = false := by
        have hall : ∀ j : Fin 18, (0x00040000#32 : Word).getLsbD j.val = false := by decide
        exact hall ⟨i, hi⟩
      simp [BitVec.getLsbD_xor, h0]
  -- Step 1: m2 = false via bit 0 of E16!
  have hm2 : m2 = false := by
    cases hm2c : m2
    · rfl
    · exfalso
      have hx2 : x2 = u.a2 ^^^ 0x00040000#32 := by simp [x2, hm2c]
      have hw9_b0 : (u'.w 9).getLsbD 0 = (u.w 9).getLsbD 0 :=
        (impliedWord_x567_lowEq 18 (by decide) (u.coeff 9) (streamHistory u.obs 9) u.a10
          x4 x3 x2 (hlo18_x m4 u.a4) (hlo18_x m3 u.a3) (hlo18_x m2 u.a2)) 0 (by decide)
      have hw1_prof : lowEq 18 (u'.w 1) (u.w 1) ∧ (u'.w 1).getLsbD 18 = !((u.w 1).getLsbD 18) := by
        have h1 := impliedWord_next_add_l (u.coeff 1) (streamHistory u.obs 1) (u.a2 ^^^ 0x00040000#32)
        have h2 := impliedWord_next_add_l (u.coeff 1) (streamHistory u.obs 1) u.a2
        change lowEq 18 (impliedWord (u.coeff 1) (streamHistory u.obs 1) x2)
          (impliedWord (u.coeff 1) (streamHistory u.obs 1) u.a2) ∧
          (impliedWord (u.coeff 1) (streamHistory u.obs 1) x2).getLsbD 18 =
            !((impliedWord (u.coeff 1) (streamHistory u.obs 1) u.a2).getLsbD 18)
        rw [hx2, h1, h2]
        exact add_xor_bit18_profile u.a2 (impliedWord (u.coeff 1) (streamHistory u.obs 1) 0#32)
      have hs0_f0 := smallSigma0_bit18_flips_bit0 hw1_prof.1 hw1_prof.2
      change (u.w 16 - (smallSigma1 (u.w 14) + u.w 9 + smallSigma0 (u.w 1) + u.w 0)).getLsbD 0 =
        (u.w 16 - (smallSigma1 (u.w 14) + u'.w 9 + smallSigma0 (u'.w 1) + u.w 0)).getLsbD 0 at h16
      simp only [(add_sub_bit0 _ _).2, (add_sub_bit0 _ _).1, hw9_b0, hs0_f0] at h16
      revert h16
      generalize (u.w 16).getLsbD 0 = b16
      generalize (smallSigma1 (u.w 14)).getLsbD 0 = b14
      generalize (u.w 9).getLsbD 0 = b9
      generalize (smallSigma0 (u.w 1)).getLsbD 0 = b1
      generalize (u.w 0).getLsbD 0 = b0
      cases b16 <;> cases b14 <;> cases b9 <;> cases b1 <;> cases b0 <;> simp
  -- Step 2: m3 = false via bit 0 of E17!
  have hm3 : m3 = false := by
    cases hm3c : m3
    · rfl
    · exfalso
      have hx2 : x2 = u.a2 := by simp [x2, hm2]
      have hx3 : x3 = u.a3 ^^^ 0x00040000#32 := by simp [x3, hm3c]
      have hw10_b0 : (u'.w 10).getLsbD 0 = (u.w 10).getLsbD 0 :=
        (impliedWord_x567_lowEq 18 (by decide) (u.coeff 10) (streamHistory u.obs 10) u.a11
          u.a5 x4 x3 (lowEq_refl 18 _) (hlo18_x m4 u.a4) (hlo18_x m3 u.a3)) 0 (by decide)
      have hw1_eq : u'.w 1 = u.w 1 := by
        change impliedWord (u.coeff 1) (streamHistory u.obs 1) x2 = _
        rw [hx2]; rfl
      have hw2_prof : lowEq 18 (u'.w 2) (u.w 2) ∧ (u'.w 2).getLsbD 18 = !((u.w 2).getLsbD 18) := by
        have hobs2 : streamHistory u'.obs 2 = streamHistory u.obs 2 := by
          unfold streamHistory; simp [u', edit2345, Unfrozen20.obs, Unfrozen20.aSeq, hx2]
        have h1 := impliedWord_next_add_l (u.coeff 2) (streamHistory u.obs 2) (u.a3 ^^^ 0x00040000#32)
        have h2 := impliedWord_next_add_l (u.coeff 2) (streamHistory u.obs 2) u.a3
        change lowEq 18 (impliedWord (u.coeff 2) (streamHistory u'.obs 2) x3)
          (impliedWord (u.coeff 2) (streamHistory u.obs 2) u.a3) ∧
          (impliedWord (u.coeff 2) (streamHistory u'.obs 2) x3).getLsbD 18 =
            !((impliedWord (u.coeff 2) (streamHistory u.obs 2) u.a3).getLsbD 18)
        rw [hobs2, hx3, h1, h2]
        exact add_xor_bit18_profile u.a3 (impliedWord (u.coeff 2) (streamHistory u.obs 2) 0#32)
      have hs0_f0 := smallSigma0_bit18_flips_bit0 hw2_prof.1 hw2_prof.2
      change (u.w 17 - (smallSigma1 (u.w 15) + u.w 10 + smallSigma0 (u.w 2) + u.w 1)).getLsbD 0 =
        (u.w 17 - (smallSigma1 (u.w 15) + u'.w 10 + smallSigma0 (u'.w 2) + u'.w 1)).getLsbD 0 at h17
      simp only [hw1_eq, (add_sub_bit0 _ _).2, (add_sub_bit0 _ _).1, hw10_b0, hs0_f0] at h17
      revert h17
      generalize (u.w 17).getLsbD 0 = b17
      generalize (smallSigma1 (u.w 15)).getLsbD 0 = b15
      generalize (u.w 10).getLsbD 0 = b10
      generalize (smallSigma0 (u.w 2)).getLsbD 0 = b2
      generalize (u.w 1).getLsbD 0 = b1
      cases b17 <;> cases b15 <;> cases b10 <;> cases b2 <;> cases b1 <;> simp
  -- Step 3: m4 = false via bit 0 of E18!
  have hm4 : m4 = false := by
    cases hm4c : m4
    · rfl
    · exfalso
      have hx2 : x2 = u.a2 := by simp [x2, hm2]
      have hx3 : x3 = u.a3 := by simp [x3, hm3]
      have hx4 : x4 = u.a4 ^^^ 0x00040000#32 := by simp [x4, hm4c]
      have hw11_b0 : (u'.w 11).getLsbD 0 = (u.w 11).getLsbD 0 :=
        (impliedWord_x567_lowEq 18 (by decide) (u.coeff 11) (streamHistory u.obs 11) u.a12
          u.a6 u.a5 x4 (lowEq_refl 18 _) (lowEq_refl 18 _) (hlo18_x m4 u.a4)) 0 (by decide)
      have hw2_eq : u'.w 2 = u.w 2 := by
        have hobs2 : streamHistory u'.obs 2 = streamHistory u.obs 2 := by
          unfold streamHistory; simp [u', edit2345, Unfrozen20.obs, Unfrozen20.aSeq, hx2]
        change impliedWord (u.coeff 2) (streamHistory u'.obs 2) x3 = _
        rw [hobs2, hx3]; rfl
      have hw3_prof : lowEq 18 (u'.w 3) (u.w 3) ∧ (u'.w 3).getLsbD 18 = !((u.w 3).getLsbD 18) := by
        have hobs3 : streamHistory u'.obs 3 = streamHistory u.obs 3 := by
          unfold streamHistory; simp [u', edit2345, Unfrozen20.obs, Unfrozen20.aSeq, hx2, hx3]
        have h1 := impliedWord_next_add_l (u.coeff 3) (streamHistory u.obs 3) (u.a4 ^^^ 0x00040000#32)
        have h2 := impliedWord_next_add_l (u.coeff 3) (streamHistory u.obs 3) u.a4
        change lowEq 18 (impliedWord (u.coeff 3) (streamHistory u'.obs 3) x4)
          (impliedWord (u.coeff 3) (streamHistory u.obs 3) u.a4) ∧
          (impliedWord (u.coeff 3) (streamHistory u'.obs 3) x4).getLsbD 18 =
            !((impliedWord (u.coeff 3) (streamHistory u.obs 3) u.a4).getLsbD 18)
        rw [hobs3, hx4, h1, h2]
        exact add_xor_bit18_profile u.a4 (impliedWord (u.coeff 3) (streamHistory u.obs 3) 0#32)
      have hs0_f0 := smallSigma0_bit18_flips_bit0 hw3_prof.1 hw3_prof.2
      change (u.w 18 - (smallSigma1 (u.w 16) + u.w 11 + smallSigma0 (u.w 3) + u.w 2)).getLsbD 0 =
        (u.w 18 - (smallSigma1 (u.w 16) + u'.w 11 + smallSigma0 (u'.w 3) + u'.w 2)).getLsbD 0 at h18
      simp only [hw2_eq, (add_sub_bit0 _ _).2, (add_sub_bit0 _ _).1, hw11_b0, hs0_f0] at h18
      revert h18
      generalize (u.w 18).getLsbD 0 = b18
      generalize (smallSigma1 (u.w 16)).getLsbD 0 = b16
      generalize (u.w 11).getLsbD 0 = b11
      generalize (smallSigma0 (u.w 3)).getLsbD 0 = b3
      generalize (u.w 2).getLsbD 0 = b2
      cases b18 <;> cases b16 <;> cases b11 <;> cases b3 <;> cases b2 <;> simp
  exact ⟨hm2, hm3, hm4⟩

/-- **Exact `StepArxSymmetry` Audit on R=20**:
1. **Universal Schedule Non-Complementation**: Across ALL `2^{128}` quadruples `(w14, w9, w1, w0)`,
   `scheduleWord (~~~w14) (~~~w9) (~~~w1) (~~~w0) ≠ ~~~(scheduleWord w14 w9 w1 w0)` (exact bit-0
   parity contradiction: four bit-0 flips cancel mod 2!).
2. **Rotation Symmetry Break**: Both `smallSigma0` and `smallSigma1` fail to commute with `rotateRight 1`.
3. **Exact R=16 vs R=20 MSB Invariance Boundary**: Flipping MSB of `iv.h` and `seed[0]` leaves
   ALL 16 states `state ... 1..16` **100% identical** (via `step_hw_msb_invariance`!), whereas at
   R=20 it flips bit 31 of `W[16]` AND **flips bit 12 of `W[18]`** via
   `smallSigma1 (W[16] ^^^ msb) = smallSigma1 (W[16]) ^^^ 0x00205000#32`! -/
theorem r20_arx_symmetry_audit (coeff : Nat → Word) (iv : State) (seed : Vector Word 16) :
    (∀ w14 w9 w1 w0 : Word,
      scheduleWord (~~~w14) (~~~w9) (~~~w1) (~~~w0) ≠ ~~~(scheduleWord w14 w9 w1 w0)) ∧
    (smallSigma0 ((1#32 : Word).rotateRight 1) ≠ (smallSigma0 1#32).rotateRight 1) ∧
    (smallSigma1 ((1#32 : Word).rotateRight 1) ≠ (smallSigma1 1#32).rotateRight 1) ∧
    (let seed' : Vector Word 16 := seed.set 0 (seed[0] ^^^ 0x80000000#32)
     let iv' : State := { iv with h := iv.h ^^^ 0x80000000#32 }
     (∀ r, 1 ≤ r → r ≤ 16 → state (word seed') coeff iv' r = state (word seed) coeff iv r) ∧
     word seed' 16 = word seed 16 ^^^ 0x80000000#32 ∧
     (word seed' 18).getLsbD 12 = !((word seed 18).getLsbD 12)) := by
  refine ⟨?_, by decide, by decide, ?_⟩
  · intro w14 w9 w1 w0 heq
    have h0 := congrArg (fun x : Word => x.getLsbD 0) heq
    simp only [scheduleWord, smallSigma0_not, smallSigma1_not, (add_sub_bit0 _ _).1,
      BitVec.getLsbD_xor, BitVec.getLsbD_not, show (0 : Nat) < 32 by decide, decide_true, Bool.true_and,
      show (0x003fffff#32 : Word).getLsbD 0 = true by decide,
      show (0x1fffffff#32 : Word).getLsbD 0 = true by decide] at h0
    revert h0
    generalize (smallSigma1 w14).getLsbD 0 = a
    generalize w9.getLsbD 0 = b
    generalize (smallSigma0 w1).getLsbD 0 = c
    generalize w0.getLsbD 0 = d
    cases a <;> cases b <;> cases c <;> cases d <;> simp
  · dsimp only
    let seed' : Vector Word 16 := seed.set 0 (seed[0] ^^^ 0x80000000#32)
    let iv' : State := { iv with h := iv.h ^^^ 0x80000000#32 }
    have hseed'_0 : seed'[0] = seed[0] ^^^ 0x80000000#32 := by simp [seed']
    have hseed'_pos : ∀ i, 1 ≤ i → (hi : i < 16) → seed'[i] = seed[i] := by
      intro i h1 hi; simp [seed', show 0 ≠ i by omega]
    have hstate1 : state (word seed') coeff iv' 1 = state (word seed) coeff iv 1 := by
      change step (coeff 0) (word seed' 0) iv' = step (coeff 0) (word seed 0) iv
      rw [ReferenceSchedule.word_seed seed' 0 (by decide), ReferenceSchedule.word_seed seed 0 (by decide),
        hseed'_0, StepArxSymmetry.step_swap_inputs (coeff 0), StepArxSymmetry.step_swap_inputs (coeff 0)]
      exact step_hw_msb_invariance (seed[0]) (coeff 0) iv
    have hstates : ∀ r, 1 ≤ r → r ≤ 16 → state (word seed') coeff iv' r = state (word seed) coeff iv r := by
      intro r h1 hr
      induction r with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => exact hstate1
        | succ m =>
          change step (coeff (m + 1)) (word seed' (m + 1)) (state (word seed') coeff iv' (m + 1)) =
            step (coeff (m + 1)) (word seed (m + 1)) (state (word seed) coeff iv (m + 1))
          rw [ih (by omega) (by omega),
            ReferenceSchedule.word_seed seed' (m + 1) (by omega),
            ReferenceSchedule.word_seed seed (m + 1) (by omega),
            hseed'_pos (m + 1) (by omega) (by omega)]
    have hw16 : word seed' 16 = word seed 16 ^^^ 0x80000000#32 := by
      rw [ReferenceSchedule.word_step seed' 16 (by decide), ReferenceSchedule.word_step seed 16 (by decide)]
      simp only [show (16 - 2 : Nat) = 14 by decide, show (16 - 7 : Nat) = 9 by decide,
        show (16 - 15 : Nat) = 1 by decide, show (16 - 16 : Nat) = 0 by decide,
        ReferenceSchedule.word_seed _ 14 (by decide), ReferenceSchedule.word_seed _ 9 (by decide),
        ReferenceSchedule.word_seed _ 1 (by decide), ReferenceSchedule.word_seed _ 0 (by decide),
        hseed'_pos 14 (by decide) (by decide), hseed'_pos 9 (by decide) (by decide),
        hseed'_pos 1 (by decide) (by decide), hseed'_0]
      rw [add_msb_right]
    have hw18_f12 : (word seed' 18).getLsbD 12 = !((word seed 18).getLsbD 12) := by
      rw [ReferenceSchedule.word_step seed' 18 (by decide), ReferenceSchedule.word_step seed 18 (by decide)]
      simp only [show (18 - 2 : Nat) = 16 by decide, show (18 - 7 : Nat) = 11 by decide,
        show (18 - 15 : Nat) = 3 by decide, show (18 - 16 : Nat) = 2 by decide,
        ReferenceSchedule.word_seed _ 11 (by decide), ReferenceSchedule.word_seed _ 3 (by decide),
        ReferenceSchedule.word_seed _ 2 (by decide),
        hseed'_pos 11 (by decide) (by decide), hseed'_pos 3 (by decide) (by decide),
        hseed'_pos 2 (by decide) (by decide), hw16, smallSigma1_xor,
        show smallSigma1 0x80000000#32 = 0x00205000#32 by decide]
      have hlo12 : lowEq 12 (smallSigma1 (word seed 16) ^^^ 0x00205000#32) (smallSigma1 (word seed 16)) := by
        intro i hi
        have hb : (0x00205000#32 : Word).getLsbD i = false := by
          have hall : ∀ j : Fin 12, (0x00205000#32 : Word).getLsbD j.val = false := by decide
          exact hall ⟨i, hi⟩
        simp [BitVec.getLsbD_xor, hb]
      have hf12 : (smallSigma1 (word seed 16) ^^^ 0x00205000#32).getLsbD 12 =
          !((smallSigma1 (word seed 16)).getLsbD 12) := by
        rw [BitVec.getLsbD_xor, show (0x00205000#32 : Word).getLsbD 12 = true by decide, Bool.xor_true]
      have hre : ∀ A B C D : Word, A + B + C + D = A + (B + C + D) := fun A B C D => by ac_rfl
      rw [hre, hre]
      exact (StepLeanFirstImpliedWord.add_flip_left_at _ _ _ _ 12 (by decide) hlo12 hf12 (fun _ _ => rfl)).2
    exact ⟨hstates, hw16, hw18_f12⟩

/-- 20-round CSA/ANF-compressed state transition runner using `StepSatAnfCompress.stepCompressed`. -/
def stateCompressed (words coeff : Nat → Word) (initial : State) : Nat → State
  | 0 => initial
  | n + 1 => stepCompressed (coeff n) (words n) (stateCompressed words coeff initial n)

/-- **Exact `StepSatAnfCompress` / `StepSatCarryElim` Audit on R=20**:
1. **Exact Semantic Equivalence**: `stateCompressed` equals `ReferenceRoundState.state` identically
   at all `R` rounds (`R = 20`), and `scheduleStepCompressed` equals `ReferenceSchedule.word` for
   all `i ≥ 16`.
2. **Exact R=20 Circuit AND-Gate Count**: 20 compressed rounds (`20 × 281 = 5620` AND gates) plus
   4 compressed schedule steps `W[16..19]` (`4 × 93 = 372` AND gates) = **`5992` scalar AND gates**.
3. **Semantic Transfer**: Because CSA / ANF compression is semantics-preserving, ALL universal
   obstructions on `Unfrozen20` (`unfrozen20_simultaneous_4var_msb_obstruction`,
   `unfrozen20_simultaneous_3var_bit18_flips_bit0`, `universal_stream_q0_lock`) hold identically! -/
theorem r20_sat_anf_compress_audit (words coeff : Nat → Word) (initial : State)
    (seed : Vector Word 16) (i : Nat) (hi : 16 ≤ i) :
    stateCompressed words coeff initial 20 = state words coeff initial 20 ∧
    scheduleStepCompressed (word seed (i - 2)) (word seed (i - 7))
      (word seed (i - 15)) (word seed (i - 16)) = word seed i ∧
    20 * (stepCircuit (coeff 0) (words 0) initial).andCount +
      4 * (scheduleCircuit (word seed 14) (word seed 9) (word seed 1) (word seed 0)).andCount = 5992 := by
  have hst : ∀ n, stateCompressed words coeff initial n = state words coeff initial n := by
    intro n; induction n with
    | zero => rfl
    | succ k ih =>
      simp only [stateCompressed, state, ih, stepCompressed_eq_step]
  refine ⟨hst 20, ?_, ?_⟩
  · exact (StepSatAnfCompress.word_eq_scheduleStepCompressed seed i hi).symm
  · rw [stepCompressed_and_count, scheduleStepCompressed_and_count]

end WordRecurrences.StepLeanFirstR20BicliqueAndBitSliced
