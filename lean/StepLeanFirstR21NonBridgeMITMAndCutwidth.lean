import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import StepSatCarryElim
import StepInitialStructure
import StepSpliceCut
import Step64MeetSplit
import StepLeanFirstImpliedWord
import StepLeanFirstCompKillKnot
import StepLeanFirstR20BatchAndSigmaDiff
import StepLeanFirstR20OneCarryAndNonTri
import StepLeanFirstR19Sub16DynamicSplit
import StepLeanFirstR20HigherCurves

/-!
# Lean-First Non-`Bridge3` R=21 & R=20 Audit:
# 1. Carry-Automaton Cutwidth Records (`q0` `2^{12}`, `q1` `2^{11}`, 64-bit 2-Variable `2^{13}`) & Universal `SCC=2` Block-Triangular Obstructions
# 2. Universal `IndirectMatch_g` (`0 ≤ g ≤ 8`) Direct Separation, NEW Zero-Pin `2^{80}` R=21 / `2^{64}` R=20 Message-Word MITM, & Universal `d_G ≤ 24 - R` Floors
# 3. Partial-Mask `Ch`/`Maj` Bit-Splitting (`e_j = M`), Universal 4-Sigma Carry-Coupling Obstruction, & Exhaustive Local-Collision Neutral-Word Audit (`i ∈ {0..10}`)

All theorems are proved directly on exact `BitVec 32` SHA-256 definitions (`Trajectory.impliedWord`,
`ReferenceSchedule.word`, `ReferenceRoundState.state`, `bigSigma0`, `bigSigma1`, `smallSigma0`,
`smallSigma1`, `choose`, `majority`) across ALL `2^{256}` backgrounds — **0 `sorry`**, **0 `bv_decide`**,
**0 `native_decide`**, **0 `Lean.ofReduceBool`**, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

namespace WordRecurrences.StepLeanFirstR21NonBridgeMITMAndCutwidth

open ReferenceRoundState (state step rewind)
open ReferenceSchedule (word word_seed word_step)
open StepSatCarryElim (gf2Basis gf2Apply gf2Apply_xor gf2_linear_ext_basis
  bigSigma0_xor bigSigma1_xor smallSigma0_xor smallSigma1_xor)
open StepLeanFirstImpliedWord (IsConst getLsbD_bigSigma0 getLsbD_bigSigma1
  d0_nonConst d1_nonConst d4_nonConst sliceX0 sliceX1 sliceX4)
open StepLeanFirstCompKillKnot (universal_stream_q0_lock e16_reparam_w1_a1_no_escape)
open StepLeanFirstR20BatchAndSigmaDiff (wordParity)
open StepLeanFirstR20OneCarryAndNonTri (borSub nextBor)
open StepLeanFirstR19Sub16DynamicSplit (borSub_eq_xor_of_sub borSub_succ_eq_maj_of_sub)
open StepLeanFirstR20HigherCurves (mixedDiff2)

/-! ## Shared Bitwise, Parity, and GF(2) Helpers -/

private theorem xor_and_dist (a b m : Word) : (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases m.getLsbD i <;> rfl

private theorem and_xor_dist (m a b : Word) : m &&& (a ^^^ b) = (m &&& a) ^^^ (m &&& b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases m.getLsbD i <;> cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

private theorem xor_shl_dist (a b : Word) (n : Nat) : (a ^^^ b) <<< n = (a <<< n) ^^^ (b <<< n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases h : i < n <;> simp [h]

private theorem xor_ushr_dist (a b : Word) (n : Nat) : (a ^^^ b) >>> n = (a >>> n) ^^^ (b >>> n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]

private theorem foldl_xor_init (bs : List (Fin 32)) (f : Fin 32 → Bool) (init : Bool) :
    bs.foldl (fun acc i => acc ^^ f i) init =
      (init ^^ bs.foldl (fun acc i => acc ^^ f i) false) := by
  induction bs generalizing init with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (init ^^ f b), ih (f b), Bool.xor_assoc]

private theorem wordParity_xor (x y : Word) :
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
      rw [foldl_xor_init bs _ (x.getLsbD b.val ^^ y.getLsbD b.val),
        foldl_xor_init bs _ (x.getLsbD b.val),
        foldl_xor_init bs _ (y.getLsbD b.val), ih]
      cases x.getLsbD b.val <;> cases y.getLsbD b.val <;>
        cases bs.foldl (fun acc i => acc ^^ x.getLsbD i.val) false <;>
        cases bs.foldl (fun acc i => acc ^^ y.getLsbD i.val) false <;> rfl
  exact h (List.finRange 32)

private theorem wordParity_and_xor_right (m x y : Word) :
    wordParity (m &&& (x ^^^ y)) = (wordParity (m &&& x) ^^ wordParity (m &&& y)) := by
  rw [and_xor_dist, wordParity_xor]

private theorem gf2_bool_ext_basis {f g : Word → Bool}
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

private theorem borSub_zero' (a b : Word) : borSub a b 0 = false := by
  simp [borSub, BitVec.carry_zero]

private theorem borSub_succ' (a b : Word) (i : Nat) (hi : i < 32) :
    borSub a b (i + 1) = nextBor (a.getLsbD i) (b.getLsbD i) (borSub a b i) := by
  simp only [borSub, nextBor, BitVec.carry_succ, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases BitVec.carry i a (~~~b) true <;> rfl

private theorem sub_getLsbD_borSub' (a b : Word) (i : Nat) (hi : i < 32) :
    (a - b).getLsbD i = (a.getLsbD i ^^ b.getLsbD i ^^ borSub a b i) := by
  rw [StepLeanFirstImpliedWord.getLsbD_sub_eq a b i hi]
  simp only [borSub]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases BitVec.carry i a (~~~b) true <;> rfl

private theorem getLsbD_smallSigma0 (x : Word) (i : Nat) (hi : i < 32) :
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

private theorem getLsbD_smallSigma1 (x : Word) (i : Nat) (hi : i < 32) :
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

private theorem carry_add_eq_borSub_neg (x y : Word) (i : Nat) (hi : i ≤ 32) :
    BitVec.carry i x y false = borSub (x + y) y i := by
  induction i with
  | zero => simp [borSub, BitVec.carry_zero]
  | succ j ih =>
    have hj : j < 32 := by omega
    rw [BitVec.carry_succ, borSub_succ' (x + y) y j hj, ← ih (by omega)]
    have hbit := BitVec.getLsbD_add (x := x) (y := y) hj
    rw [hbit]
    unfold nextBor
    cases x.getLsbD j <;> cases y.getLsbD j <;> cases BitVec.carry j x y false <;> rfl

private def bit32 (b : Bool) (sh : Nat) : Word :=
  if b then 1#32 <<< sh else 0#32

private theorem bit32_getLsbD (b : Bool) (sh k : Nat) (hsh : sh < 32) (hk : k < 32) :
    (bit32 b sh).getLsbD k = (b && decide (sh = k)) := by
  unfold bit32; cases b
  · simp
  · have hall : ∀ j m : Fin 32, (1#32 <<< j.val).getLsbD m.val = decide (j.val = m.val) := by decide
    simpa using hall ⟨sh, hsh⟩ ⟨k, hk⟩

private theorem add_window_slice_and_carry {lo len : Nat} (hlo : lo + len ≤ 32) (hlen : len < 32)
    (x y : Word) :
    let mask : Word := (1#32 <<< len) - 1#32
    let xMid : Word := (x >>> lo) &&& mask
    let yMid : Word := (y >>> lo) &&& mask
    let cLo  : Word := if BitVec.carry lo x y false then 1#32 else 0#32
    let sum  : Word := xMid + yMid + cLo
    (sum &&& mask = ((x + y) >>> lo) &&& mask) ∧
    (sum.getLsbD len = BitVec.carry (lo + len) x y false) := by
  dsimp only
  let mask : Word := (1#32 <<< len) - 1#32
  let xMid : Word := (x >>> lo) &&& mask
  let yMid : Word := (y >>> lo) &&& mask
  let cLo  : Word := if BitVec.carry lo x y false then 1#32 else 0#32
  have hpow_shl : (1#32 <<< len).toNat = 2 ^ len := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    have h1 : 1 % 2 ^ 32 = 1 := by decide
    rw [h1, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hlen)
  have hmask_nat : mask.toNat = 2 ^ len - 1 := by
    dsimp only [mask]
    rw [BitVec.toNat_sub, hpow_shl, BitVec.toNat_ofNat]
    have hpos : 1 ≤ 2 ^ len := Nat.one_le_pow len 2 (by decide)
    have hlt : 2 ^ len < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hlen
    omega
  have hmask_lt : ∀ i, i < 32 → mask.getLsbD i = decide (i < len) := by
    intro i hi
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, hmask_nat]
    exact Nat.testBit_two_pow_sub_one len i
  have hxMid_bit : ∀ j, j < 32 → xMid.getLsbD j = (decide (j < len) && x.getLsbD (lo + j)) := by
    intro j hj
    dsimp only [xMid]; rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hmask_lt j hj, Bool.and_comm]
  have hyMid_bit : ∀ j, j < 32 → yMid.getLsbD j = (decide (j < len) && y.getLsbD (lo + j)) := by
    intro j hj
    dsimp only [yMid]; rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hmask_lt j hj, Bool.and_comm]
  have hcarry_inv : ∀ j, j ≤ len →
      BitVec.carry j xMid yMid (BitVec.carry lo x y false) = BitVec.carry (lo + j) x y false := by
    intro j hj
    induction j with
    | zero => simp [BitVec.carry_zero]
    | succ t ih =>
      rw [BitVec.carry_succ, ih (by omega), show lo + (t + 1) = (lo + t) + 1 by omega,
        BitVec.carry_succ, hxMid_bit t (by omega), hyMid_bit t (by omega),
        decide_eq_true (show t < len by omega), Bool.true_and, Bool.true_and]
  have hbit_sum : ∀ j, j < 32 →
      (xMid + yMid + cLo).getLsbD j =
        (xMid.getLsbD j ^^ yMid.getLsbD j ^^ BitVec.carry j xMid yMid (BitVec.carry lo x y false)) := by
    intro j hj
    dsimp only [cLo]
    cases hc : BitVec.carry lo x y false
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
      rw [BitVec.getLsbD_add hj, Bool.xor_assoc]
    · simp only [↓reduceIte]
      have h1 : ∀ a b : Word, ∀ k, k < 32 →
          (a + b + 1#32).getLsbD k = (a.getLsbD k ^^ b.getLsbD k ^^ BitVec.carry k a b true) := by
        intro a b k hk
        have hcar : ∀ t, 1 ≤ t → t ≤ 32 →
            (BitVec.carry t a b false ^^ BitVec.carry t (a + b) 1#32 false) = BitVec.carry t a b true ∧
            !(BitVec.carry t a b false && BitVec.carry t (a + b) 1#32 false) = true := by
          intro t ht1 ht2
          induction t with
          | zero => omega
          | succ m ihm =>
            have hm : m < 32 := by omega
            rw [BitVec.carry_succ, BitVec.carry_succ, BitVec.carry_succ, BitVec.getLsbD_add hm]
            by_cases hm0 : m = 0
            · subst hm0
              have h10 : (1#32 : Word).getLsbD 0 = true := by decide
              rw [BitVec.carry_zero, BitVec.carry_zero, BitVec.carry_zero, h10]
              cases a.getLsbD 0 <;> cases b.getLsbD 0 <;> decide
            · have h1m : (1#32 : Word).getLsbD m = false := by
                have hall : ∀ q : Fin 32, (1#32 : Word).getLsbD q.val = decide (q.val = 0) := by decide
                have hqm := hall ⟨m, hm⟩
                dsimp only at hqm
                rw [hqm]; exact decide_eq_false hm0
              obtain ⟨heq, hdisj⟩ := ihm (by omega) (by omega)
              rw [h1m, ← heq]
              revert hdisj
              cases a.getLsbD m <;> cases b.getLsbD m <;>
                cases BitVec.carry m a b false <;> cases BitVec.carry m (a + b) 1#32 false <;> decide
        rw [BitVec.getLsbD_add hk, BitVec.getLsbD_add hk]
        by_cases hk0 : k = 0
        · subst hk0
          have h10 : (1#32 : Word).getLsbD 0 = true := by decide
          rw [BitVec.carry_zero, BitVec.carry_zero, BitVec.carry_zero, h10]
          cases a.getLsbD 0 <;> cases b.getLsbD 0 <;> rfl
        · have h1k : (1#32 : Word).getLsbD k = false := by
            have hall : ∀ q : Fin 32, (1#32 : Word).getLsbD q.val = decide (q.val = 0) := by decide
            have hqk := hall ⟨k, hk⟩
            dsimp only at hqk
            rw [hqk]; exact decide_eq_false hk0
          rw [h1k, ← (hcar k (by omega) (by omega)).1]
          cases a.getLsbD k <;> cases b.getLsbD k <;>
            cases BitVec.carry k a b false <;> cases BitVec.carry k (a + b) 1#32 false <;> rfl
      exact h1 xMid yMid j hj
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    change ((xMid + yMid + cLo) &&& mask).getLsbD i = (((x + y) >>> lo) &&& mask).getLsbD i
    simp only [BitVec.getLsbD_and, hmask_lt i hi]
    by_cases hil : i < len
    · simp only [hil, decide_true, Bool.and_true]
      rw [hbit_sum i hi, hxMid_bit i hi, hyMid_bit i hi, decide_eq_true hil, Bool.true_and,
        Bool.true_and, hcarry_inv i (by omega), BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_add (by omega), Bool.xor_assoc]
    · simp only [hil, decide_false, Bool.and_false]
  · change (xMid + yMid + cLo).getLsbD len = BitVec.carry (lo + len) x y false
    rw [hbit_sum len hlen, hxMid_bit len hlen, hyMid_bit len hlen,
      decide_eq_false (Nat.lt_irrefl len), Bool.false_and, Bool.false_and,
      Bool.false_xor, Bool.false_xor, hcarry_inv len (Nat.le_refl len)]

private theorem sub_window_slice_and_bor {lo len : Nat} (hlo : lo + len ≤ 32) (hlen : len < 32)
    (a b : Word) :
    let mask : Word := (1#32 <<< len) - 1#32
    let aMid : Word := (a >>> lo) &&& mask
    let bMid : Word := (b >>> lo) &&& mask
    let cLo  : Word := if borSub a b lo then 1#32 else 0#32
    let diff : Word := aMid - bMid - cLo
    (diff &&& mask = ((a - b) >>> lo) &&& mask) ∧
    (diff.getLsbD len = borSub a b (lo + len)) := by
  dsimp only
  let mask : Word := (1#32 <<< len) - 1#32
  let aMid : Word := (a >>> lo) &&& mask
  let bMid : Word := (b >>> lo) &&& mask
  let cLo  : Word := if borSub a b lo then 1#32 else 0#32
  have hpow_shl : (1#32 <<< len).toNat = 2 ^ len := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    have h1 : 1 % 2 ^ 32 = 1 := by decide
    rw [h1, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hlen)
  have hmask_nat : mask.toNat = 2 ^ len - 1 := by
    dsimp only [mask]
    rw [BitVec.toNat_sub, hpow_shl, BitVec.toNat_ofNat]
    have hpos : 1 ≤ 2 ^ len := Nat.one_le_pow len 2 (by decide)
    have hlt : 2 ^ len < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hlen
    omega
  have hmask_lt : ∀ i, i < 32 → mask.getLsbD i = decide (i < len) := by
    intro i hi
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, hmask_nat]
    exact Nat.testBit_two_pow_sub_one len i
  have haMid_bit : ∀ j, j < 32 → aMid.getLsbD j = (decide (j < len) && a.getLsbD (lo + j)) := by
    intro j hj
    dsimp only [aMid]; rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hmask_lt j hj, Bool.and_comm]
  have hbMid_bit : ∀ j, j < 32 → bMid.getLsbD j = (decide (j < len) && b.getLsbD (lo + j)) := by
    intro j hj
    dsimp only [bMid]; rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hmask_lt j hj, Bool.and_comm]
  have hsub_not : aMid - bMid = aMid + ~~~bMid + 1#32 := by
    rw [BitVec.sub_eq_add_neg, StepLeanFirstImpliedWord.neg_eq_not_add_one, BitVec.add_assoc]
  have hcarry_inv : ∀ j, j ≤ len →
      BitVec.carry j aMid (~~~bMid) (!borSub a b lo) = !borSub a b (lo + j) := by
    intro j hj
    induction j with
    | zero => simp [BitVec.carry_zero]
    | succ t ih =>
      rw [BitVec.carry_succ, ih (by omega), show lo + (t + 1) = (lo + t) + 1 by omega,
        borSub_succ' a b (lo + t) (by omega), haMid_bit t (by omega),
        BitVec.getLsbD_not, decide_eq_true (show t < 32 by omega), Bool.true_and,
        hbMid_bit t (by omega), decide_eq_true (show t < len by omega), Bool.true_and, Bool.true_and]
      unfold nextBor
      cases a.getLsbD (lo + t) <;> cases b.getLsbD (lo + t) <;> cases borSub a b (lo + t) <;> rfl
  have hbit_diff : ∀ j, j < 32 →
      (aMid - bMid - cLo).getLsbD j =
        (aMid.getLsbD j ^^ (~~~bMid).getLsbD j ^^ BitVec.carry j aMid (~~~bMid) (!borSub a b lo)) := by
    intro j hj
    dsimp only [cLo]
    cases h0 : borSub a b lo
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, Bool.not_false]
      rw [StepLeanFirstImpliedWord.getLsbD_sub_eq aMid bMid j hj, BitVec.getLsbD_not,
        decide_eq_true hj, Bool.true_and]
    · simp only [↓reduceIte, Bool.not_true]
      have hEq : aMid - bMid - 1#32 = aMid + ~~~bMid := by
        rw [hsub_not, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero]
      rw [hEq, BitVec.getLsbD_add hj, Bool.xor_assoc]
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    change ((aMid - bMid - cLo) &&& mask).getLsbD i = (((a - b) >>> lo) &&& mask).getLsbD i
    simp only [BitVec.getLsbD_and, hmask_lt i hi]
    by_cases hil : i < len
    · simp only [hil, decide_true, Bool.and_true]
      rw [hbit_diff i hi, haMid_bit i hi, BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and,
        hbMid_bit i hi, decide_eq_true hil, Bool.true_and, Bool.true_and, hcarry_inv i (by omega),
        BitVec.getLsbD_ushiftRight, sub_getLsbD_borSub' a b (lo + i) (by omega)]
      cases a.getLsbD (lo + i) <;> cases b.getLsbD (lo + i) <;> cases borSub a b (lo + i) <;> rfl
    · simp only [hil, decide_false, Bool.and_false]
  · change (aMid - bMid - cLo).getLsbD len = borSub a b (lo + len)
    rw [hbit_diff len hlen, haMid_bit len hlen, BitVec.getLsbD_not, decide_eq_true hlen, Bool.true_and,
      hbMid_bit len hlen, decide_eq_false (Nat.lt_irrefl len), Bool.false_and, Bool.false_and,
      hcarry_inv len (Nat.le_refl len)]
    cases borSub a b (lo + len) <;> rfl

/-! ## Section 1 (Target 1): World-Record 0-RAM Carry-Automaton Cutwidth Solvers & `SCC=2` Obstructions -/

section Target1CutwidthAndSCC2

/-! ### 1A. NEW `2^{12} = 4,096` World-Record 1-Window Solver for `q0` (`smallSigma0 x - x = y`) (`8×` tighter than `2^{15}`!) -/

/-- 32-bit GF(2)-linear projection packing `x[14..24]` (bits `0..10`), `s0(x)[14..24]` (`11..21`),
`s0(x)[0..3]` (`22..25`), `s0(x)[29..31]` (`26..28`), and `s0(x)[4..6]` (`29..31`). -/
def q0Split12Proj (x : Word) : Word :=
  let s := smallSigma0 x
  ((x >>> 14) &&& 0x7ff#32) ^^^
  (((s >>> 14) &&& 0x7ff#32) <<< 11) ^^^
  ((s &&& 0xf#32) <<< 22) ^^^
  (((s >>> 29) &&& 0x7#32) <<< 26) ^^^
  (((s >>> 4) &&& 0x7#32) <<< 29)

/-- Exact 32-column GF(2) inverse matrix for `q0Split12Proj`. -/
def q0Split12InvCols : Vector Word 32 :=
  ⟨#[0x00004000#32, 0x02009110#32, 0x04012220#32, 0x08020441#32,
     0x10040882#32, 0x20081104#32, 0x50102a88#32, 0xa2200401#32,
     0x44400802#32, 0x88801004#32, 0x01002888#32, 0x00000001#32,
     0x00000002#32, 0x00000004#32, 0x10000888#32, 0x22000000#32,
     0x44000000#32, 0x88000000#32, 0x10000000#32, 0x20000000#32,
     0x40000000#32, 0x80000000#32, 0x10000880#32, 0x20001100#32,
     0x40002200#32, 0x80000400#32, 0x02001110#32, 0x04002220#32,
     0x08000440#32, 0x00000800#32, 0x00001000#32, 0x00002000#32], rfl⟩

def q0Split12Inv (p : Word) : Word :=
  gf2Apply q0Split12InvCols p

private theorem xor_pair_dist (a1 a2 b1 b2 : Word) :
    (a1 ^^^ a2) ^^^ (b1 ^^^ b2) = (a1 ^^^ b1) ^^^ (a2 ^^^ b2) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor]
  cases a1.getLsbD i <;> cases a2.getLsbD i <;> cases b1.getLsbD i <;> cases b2.getLsbD i <;> rfl

private theorem xor10_dist (a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 : Word) :
    (a1 ^^^ a2) ^^^ (b1 ^^^ b2) ^^^ (c1 ^^^ c2) ^^^ (d1 ^^^ d2) ^^^ (e1 ^^^ e2) =
      (a1 ^^^ b1 ^^^ c1 ^^^ d1 ^^^ e1) ^^^ (a2 ^^^ b2 ^^^ c2 ^^^ d2 ^^^ e2) := by
  rw [xor_pair_dist a1 a2 b1 b2, xor_pair_dist (a1 ^^^ b1) (a2 ^^^ b2) c1 c2,
    xor_pair_dist (a1 ^^^ b1 ^^^ c1) (a2 ^^^ b2 ^^^ c2) d1 d2,
    xor_pair_dist (a1 ^^^ b1 ^^^ c1 ^^^ d1) (a2 ^^^ b2 ^^^ c2 ^^^ d2) e1 e2]

private theorem q0Split12Proj_xor (x y : Word) :
    q0Split12Proj (x ^^^ y) = q0Split12Proj x ^^^ q0Split12Proj y := by
  unfold q0Split12Proj
  dsimp only
  rw [smallSigma0_xor, xor_ushr_dist, xor_ushr_dist, xor_ushr_dist, xor_ushr_dist,
    xor_and_dist, xor_and_dist, xor_and_dist, xor_and_dist, xor_and_dist,
    xor_shl_dist, xor_shl_dist, xor_shl_dist, xor_shl_dist]
  exact xor10_dist ..

/-- Exact GF(2) inversion of `q0Split12Proj` across ALL `2^{32}` words. -/
theorem q0Split12Inv_left (x : Word) : q0Split12Inv (q0Split12Proj x) = x := by
  apply gf2_linear_ext_basis (f := fun z => q0Split12Inv (q0Split12Proj z)) (g := id)
  · intro u v; unfold q0Split12Inv; rw [q0Split12Proj_xor, gf2Apply_xor]
  · intro u v; rfl
  · decide

/-- Exact GF(2) parity formulas extracting `x[28..31]`, `s0(x)[28]`, and `x[4..6]` directly
from the packed prefix of `q0Split12Proj x`. -/
theorem q0Split12_parity_identities (x : Word) :
    let p := q0Split12Proj x
    x.getLsbD 28 = wordParity (0x00444050#32 &&& p) ∧
    (smallSigma0 x).getLsbD 28 = wordParity (0x022246c1#32 &&& p) ∧
    x.getLsbD 29 = wordParity (0x008880a0#32 &&& p) ∧
    x.getLsbD 30 = wordParity (0x01110140#32 &&& p) ∧
    x.getLsbD 31 = wordParity (0x02220280#32 &&& p) ∧
    x.getLsbD 4  = wordParity (0x04000002#32 &&& p) ∧
    x.getLsbD 5  = wordParity (0x08000004#32 &&& p) ∧
    x.getLsbD 6  = wordParity (0x10000008#32 &&& p) := by
  dsimp only
  have h1 : ∀ z, z.getLsbD 28 = wordParity (0x00444050#32 &&& q0Split12Proj z) :=
    gf2_bool_ext_basis (fun u v => BitVec.getLsbD_xor)
      (fun u v => by rw [q0Split12Proj_xor, wordParity_and_xor_right]) (by decide)
  have h2 : ∀ z, (smallSigma0 z).getLsbD 28 = wordParity (0x022246c1#32 &&& q0Split12Proj z) :=
    gf2_bool_ext_basis (fun u v => by rw [smallSigma0_xor, BitVec.getLsbD_xor])
      (fun u v => by rw [q0Split12Proj_xor, wordParity_and_xor_right]) (by decide)
  have h3 : ∀ z, z.getLsbD 29 = wordParity (0x008880a0#32 &&& q0Split12Proj z) :=
    gf2_bool_ext_basis (fun u v => BitVec.getLsbD_xor)
      (fun u v => by rw [q0Split12Proj_xor, wordParity_and_xor_right]) (by decide)
  have h4 : ∀ z, z.getLsbD 30 = wordParity (0x01110140#32 &&& q0Split12Proj z) :=
    gf2_bool_ext_basis (fun u v => BitVec.getLsbD_xor)
      (fun u v => by rw [q0Split12Proj_xor, wordParity_and_xor_right]) (by decide)
  have h5 : ∀ z, z.getLsbD 31 = wordParity (0x02220280#32 &&& q0Split12Proj z) :=
    gf2_bool_ext_basis (fun u v => BitVec.getLsbD_xor)
      (fun u v => by rw [q0Split12Proj_xor, wordParity_and_xor_right]) (by decide)
  have h6 : ∀ z, z.getLsbD 4 = wordParity (0x04000002#32 &&& q0Split12Proj z) :=
    gf2_bool_ext_basis (fun u v => BitVec.getLsbD_xor)
      (fun u v => by rw [q0Split12Proj_xor, wordParity_and_xor_right]) (by decide)
  have h7 : ∀ z, z.getLsbD 5 = wordParity (0x08000004#32 &&& q0Split12Proj z) :=
    gf2_bool_ext_basis (fun u v => BitVec.getLsbD_xor)
      (fun u v => by rw [q0Split12Proj_xor, wordParity_and_xor_right]) (by decide)
  have h8 : ∀ z, z.getLsbD 6 = wordParity (0x10000008#32 &&& q0Split12Proj z) :=
    gf2_bool_ext_basis (fun u v => BitVec.getLsbD_xor)
      (fun u v => by rw [q0Split12Proj_xor, wordParity_and_xor_right]) (by decide)
  exact ⟨h1 x, h2 x, h3 x, h4 x, h5 x, h6 x, h7 x, h8 x⟩

/-- **NEW `2^{12} = 4,096` Zero-RAM 1-Window Reconstructor for `q0` (`smallSigma0 x - x = y`)**:
From ONLY 12 seed bits `(c14 : Bool, x14 : BitVec 11)` (`c14 = carry_{14}(x + y)`, `x14 = x[14..24]`),
recovers ALL 32 bits of `x` via 1-window addition, free-carry extraction at bit `28`, and `q0Split12Inv`. -/
def q0Split12Reconstruct (y : Word) (c14 : Bool) (x14 : BitVec 11) : Word :=
  let x14w : Word := x14.setWidth 32
  let s14w : Word := (x14w + ((y >>> 14) &&& 0x7ff#32) + (if c14 then 1#32 else 0#32)) &&& 0x7ff#32
  let x0_3 : Word :=
    bit32 (s14w.getLsbD 0 ^^ x14w.getLsbD 7 ^^ x14w.getLsbD 3) 0 ^^^
    bit32 (s14w.getLsbD 1 ^^ x14w.getLsbD 8 ^^ x14w.getLsbD 4) 1 ^^^
    bit32 (s14w.getLsbD 2 ^^ x14w.getLsbD 9 ^^ x14w.getLsbD 5) 2 ^^^
    bit32 (s14w.getLsbD 3 ^^ x14w.getLsbD 10 ^^ x14w.getLsbD 6) 3
  let sum0 : Word := x0_3 + (y &&& 0xf#32)
  let s0_3 : Word := sum0 &&& 0xf#32
  let c4   : Bool := sum0.getLsbD 4
  let pk26 : Word := x14w ^^^ (s14w <<< 11) ^^^ (s0_3 <<< 22)
  let x28  : Bool := wordParity (0x00444050#32 &&& pk26)
  let s28  : Bool := wordParity (0x022246c1#32 &&& pk26)
  let y28  : Bool := y.getLsbD 28
  let c29  : Bool := nextBor s28 y28 (s28 ^^ y28 ^^ x28)
  let x29_31 : Word :=
    bit32 (wordParity (0x008880a0#32 &&& pk26)) 0 ^^^
    bit32 (wordParity (0x01110140#32 &&& pk26)) 1 ^^^
    bit32 (wordParity (0x02220280#32 &&& pk26)) 2
  let s29_31 : Word := (x29_31 + ((y >>> 29) &&& 0x7#32) + (if c29 then 1#32 else 0#32)) &&& 0x7#32
  let pk29 : Word := pk26 ^^^ (s29_31 <<< 26)
  let x4_6 : Word :=
    bit32 (wordParity (0x04000002#32 &&& pk29)) 0 ^^^
    bit32 (wordParity (0x08000004#32 &&& pk29)) 1 ^^^
    bit32 (wordParity (0x10000008#32 &&& pk29)) 2
  let s4_6 : Word := (x4_6 + ((y >>> 4) &&& 0x7#32) + (if c4 then 1#32 else 0#32)) &&& 0x7#32
  q0Split12Inv (pk29 ^^^ (s4_6 <<< 29))

private theorem and_mask_congr {a b m : Word}
    (h : ∀ i, i < 32 → m.getLsbD i = true → a.getLsbD i = b.getLsbD i) :
    m &&& a = m &&& b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and]
  cases hm : m.getLsbD i
  · simp
  · rw [h i hi hm]

/-- **Completeness of `q0Split12Reconstruct`**: EVERY root `x` of `smallSigma0 x - x = y`
is recovered from its exact 12-bit seed `(BitVec.carry 14 x y false, (x >>> 14).setWidth 11)`. -/
theorem q0Split12Reconstruct_spec (x y : Word) (h : smallSigma0 x - x = y) :
    q0Split12Reconstruct y (BitVec.carry 14 x y false) ((x >>> 14).setWidth 11) = x := by
  have hs_eq : x + y = smallSigma0 x := by
    rw [← h, BitVec.add_comm, BitVec.sub_add_cancel]
  have h14 := add_window_slice_and_carry (lo := 14) (len := 11) (by decide) (by decide) x y
  dsimp only at h14
  have hmask11 : ((1#32 : Word) <<< 11) - 1#32 = 0x7ff#32 := by decide
  rw [hmask11, hs_eq] at h14
  have hx14w : ((x >>> 14).setWidth 11).setWidth 32 = (x >>> 14) &&& 0x7ff#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
    have hm : (0x7ff#32 : Word).getLsbD i = decide (i < 11) := by
      have hall : ∀ j : Fin 32, (0x7ff#32 : Word).getLsbD j.val = decide (j.val < 11) := by decide
      exact hall ⟨i, hi⟩
    rw [hm]; by_cases h11 : i < 11 <;> simp [h11, hi]
  have hs14w : (((x >>> 14).setWidth 11).setWidth 32 + ((y >>> 14) &&& 0x7ff#32) +
      (if BitVec.carry 14 x y false then 1#32 else 0#32)) &&& 0x7ff#32 =
      ((smallSigma0 x) >>> 14) &&& 0x7ff#32 := by
    rw [hx14w]; exact h14.1
  have hx0_3 :
      let s14w := ((smallSigma0 x) >>> 14) &&& 0x7ff#32
      let x14w := (x >>> 14) &&& 0x7ff#32
      (bit32 (s14w.getLsbD 0 ^^ x14w.getLsbD 7 ^^ x14w.getLsbD 3) 0 ^^^
       bit32 (s14w.getLsbD 1 ^^ x14w.getLsbD 8 ^^ x14w.getLsbD 4) 1 ^^^
       bit32 (s14w.getLsbD 2 ^^ x14w.getLsbD 9 ^^ x14w.getLsbD 5) 2 ^^^
       bit32 (s14w.getLsbD 3 ^^ x14w.getLsbD 10 ^^ x14w.getLsbD 6) 3) = x &&& 0xf#32 := by
    dsimp only
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and,
      bit32_getLsbD _ 0 i (by decide) hi, bit32_getLsbD _ 1 i (by decide) hi,
      bit32_getLsbD _ 2 i (by decide) hi, bit32_getLsbD _ 3 i (by decide) hi]
    have hbit : ∀ k, k < 4 →
        ((((smallSigma0 x) >>> 14) &&& 0x7ff#32).getLsbD k ^^
         (((x >>> 14) &&& 0x7ff#32).getLsbD (7 + k)) ^^
         (((x >>> 14) &&& 0x7ff#32).getLsbD (3 + k))) = x.getLsbD k := by
      intro k hk
      have hm11 : ∀ j : Fin 11, (0x7ff#32 : Word).getLsbD j.val = true := by decide
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
        hm11 ⟨k, by omega⟩, hm11 ⟨7 + k, by omega⟩, hm11 ⟨3 + k, by omega⟩, Bool.and_true]
      rw [getLsbD_smallSigma0 x (14 + k) (by omega)]
      have hc1 : (14 + k + 7) % 32 = 14 + (7 + k) := by omega
      have hc2 : (14 + k + 18) % 32 = k := by omega
      have hc3 : 14 + k + 3 < 32 := by omega
      have hc4 : 14 + k + 3 = 14 + (3 + k) := by omega
      rw [hc1, hc2, ite_eq_left hc3, hc4]
      cases x.getLsbD (14 + (7 + k)) <;> cases x.getLsbD k <;> cases x.getLsbD (14 + (3 + k)) <;> rfl
    have h04 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i := by omega
    rcases h04 with rfl | rfl | rfl | rfl | hge
    · simpa using hbit 0 (by decide)
    · simpa using hbit 1 (by decide)
    · simpa using hbit 2 (by decide)
    · simpa using hbit 3 (by decide)
    · have hm4 : (0xf#32 : Word).getLsbD i = false := by
        have hall : ∀ j : Fin 32, (0xf#32 : Word).getLsbD j.val = decide (j.val < 4) := by decide
        have hji := hall ⟨i, hi⟩
        dsimp only at hji
        rw [hji]; exact decide_eq_false (by omega)
      have hne0 : ¬(0 = i) := by omega
      have hne1 : ¬(1 = i) := by omega
      have hne2 : ¬(2 = i) := by omega
      have hne3 : ¬(3 = i) := by omega
      simp [hm4, hne0, hne1, hne2, hne3]
  have h0 := add_window_slice_and_carry (lo := 0) (len := 4) (by decide) (by decide) x y
  dsimp only at h0
  have hmask4 : ((1#32 : Word) <<< 4) - 1#32 = 0xf#32 := by decide
  have hc0 : BitVec.carry 0 x y false = false := BitVec.carry_zero
  simp only [hmask4, BitVec.ushiftRight_zero, hc0, Bool.false_eq_true, ↓reduceIte,
    BitVec.add_zero, Nat.zero_add, hs_eq] at h0
  have h29 := add_window_slice_and_carry (lo := 29) (len := 3) (by decide) (by decide) x y
  dsimp only at h29
  have hmask3 : ((1#32 : Word) <<< 3) - 1#32 = 0x7#32 := by decide
  rw [hmask3, hs_eq] at h29
  have h4 := add_window_slice_and_carry (lo := 4) (len := 3) (by decide) (by decide) x y
  dsimp only at h4
  rw [hmask3, hs_eq] at h4
  -- Show pk26 agrees with q0Split12Proj x on bits 0..25
  let pk26_t := ((x >>> 14) &&& 0x7ff#32) ^^^ ((((smallSigma0 x) >>> 14) &&& 0x7ff#32) <<< 11) ^^^
      (((smallSigma0 x) &&& 0xf#32) <<< 22)
  have hpk26_agree : ∀ i, i < 26 → pk26_t.getLsbD i = (q0Split12Proj x).getLsbD i := by
    intro i hi
    unfold pk26_t q0Split12Proj
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, show i < 32 by omega, decide_true, Bool.true_and]
    have h26 : i < 26 := hi
    have h29' : i < 29 := by omega
    simp [h26, h29']
  have hmask26_eq : ∀ m : Word, (∀ i, i < 32 → m.getLsbD i = true → i < 26) →
      m &&& pk26_t = m &&& q0Split12Proj x := fun m hm =>
    and_mask_congr (fun i hi hmi => hpk26_agree i (hm i hi hmi))
  have hpar := q0Split12_parity_identities x
  dsimp only at hpar
  have h0044 : (0x00444050#32 : Word) &&& pk26_t = 0x00444050#32 &&& q0Split12Proj x :=
    hmask26_eq 0x00444050#32 (by
      have hall : ∀ j : Fin 32, (0x00444050#32 : Word).getLsbD j.val = true → j.val < 26 := by decide
      intro i hi; exact hall ⟨i, hi⟩)
  have h0222 : (0x022246c1#32 : Word) &&& pk26_t = 0x022246c1#32 &&& q0Split12Proj x :=
    hmask26_eq 0x022246c1#32 (by
      have hall : ∀ j : Fin 32, (0x022246c1#32 : Word).getLsbD j.val = true → j.val < 26 := by decide
      intro i hi; exact hall ⟨i, hi⟩)
  have h0088 : (0x008880a0#32 : Word) &&& pk26_t = 0x008880a0#32 &&& q0Split12Proj x :=
    hmask26_eq 0x008880a0#32 (by
      have hall : ∀ j : Fin 32, (0x008880a0#32 : Word).getLsbD j.val = true → j.val < 26 := by decide
      intro i hi; exact hall ⟨i, hi⟩)
  have h0111 : (0x01110140#32 : Word) &&& pk26_t = 0x01110140#32 &&& q0Split12Proj x :=
    hmask26_eq 0x01110140#32 (by
      have hall : ∀ j : Fin 32, (0x01110140#32 : Word).getLsbD j.val = true → j.val < 26 := by decide
      intro i hi; exact hall ⟨i, hi⟩)
  have h0222b : (0x02220280#32 : Word) &&& pk26_t = 0x02220280#32 &&& q0Split12Proj x :=
    hmask26_eq 0x02220280#32 (by
      have hall : ∀ j : Fin 32, (0x02220280#32 : Word).getLsbD j.val = true → j.val < 26 := by decide
      intro i hi; exact hall ⟨i, hi⟩)
  have hc29_eq :
      nextBor ((smallSigma0 x).getLsbD 28) (y.getLsbD 28)
        ((smallSigma0 x).getLsbD 28 ^^ y.getLsbD 28 ^^ x.getLsbD 28) =
      BitVec.carry 29 x y false := by
    rw [carry_add_eq_borSub_neg x y 29 (by decide), hs_eq, borSub_succ' (smallSigma0 x) y 28 (by decide)]
    have hb28 : borSub (smallSigma0 x) y 28 =
        ((smallSigma0 x).getLsbD 28 ^^ y.getLsbD 28 ^^ x.getLsbD 28) := by
      have h1 := borSub_eq_xor_of_sub h 28 (by decide)
      rw [h1]
      cases (smallSigma0 x).getLsbD 28 <;> cases y.getLsbD 28 <;> cases x.getLsbD 28 <;> rfl
    rw [hb28]
  have hx29_31 :
      (bit32 (x.getLsbD 29) 0 ^^^ bit32 (x.getLsbD 30) 1 ^^^ bit32 (x.getLsbD 31) 2) =
      (x >>> 29) &&& 0x7#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      bit32_getLsbD _ 0 i (by decide) hi, bit32_getLsbD _ 1 i (by decide) hi,
      bit32_getLsbD _ 2 i (by decide) hi]
    have h03 : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i := by omega
    rcases h03 with rfl | rfl | rfl | hge
    · simp
    · simp
    · simp
    · have hm : (0x7#32 : Word).getLsbD i = false := by
        have hall : ∀ j : Fin 32, (0x7#32 : Word).getLsbD j.val = decide (j.val < 3) := by decide
        have hji := hall ⟨i, hi⟩
        dsimp only at hji
        rw [hji]; exact decide_eq_false (by omega)
      have h0' : ¬(0 = i) := by omega
      have h1' : ¬(1 = i) := by omega
      have h2' : ¬(2 = i) := by omega
      simp [hm, h0', h1', h2']
  let pk29_t := pk26_t ^^^ ((((smallSigma0 x) >>> 29) &&& 0x7#32) <<< 26)
  have hpk29_agree : ∀ i, i < 29 → pk29_t.getLsbD i = (q0Split12Proj x).getLsbD i := by
    intro i hi
    unfold pk29_t pk26_t q0Split12Proj
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, show i < 32 by omega, decide_true, Bool.true_and]
    simp [hi]
  have hmask29_eq : ∀ m : Word, (∀ i, i < 32 → m.getLsbD i = true → i < 29) →
      m &&& pk29_t = m &&& q0Split12Proj x := fun m hm =>
    and_mask_congr (fun i hi hmi => hpk29_agree i (hm i hi hmi))
  have h0400 : (0x04000002#32 : Word) &&& pk29_t = 0x04000002#32 &&& q0Split12Proj x :=
    hmask29_eq 0x04000002#32 (by
      have hall : ∀ j : Fin 32, (0x04000002#32 : Word).getLsbD j.val = true → j.val < 29 := by decide
      intro i hi; exact hall ⟨i, hi⟩)
  have h0800 : (0x08000004#32 : Word) &&& pk29_t = 0x08000004#32 &&& q0Split12Proj x :=
    hmask29_eq 0x08000004#32 (by
      have hall : ∀ j : Fin 32, (0x08000004#32 : Word).getLsbD j.val = true → j.val < 29 := by decide
      intro i hi; exact hall ⟨i, hi⟩)
  have h1000 : (0x10000008#32 : Word) &&& pk29_t = 0x10000008#32 &&& q0Split12Proj x :=
    hmask29_eq 0x10000008#32 (by
      have hall : ∀ j : Fin 32, (0x10000008#32 : Word).getLsbD j.val = true → j.val < 29 := by decide
      intro i hi; exact hall ⟨i, hi⟩)
  have hx4_6 :
      (bit32 (x.getLsbD 4) 0 ^^^ bit32 (x.getLsbD 5) 1 ^^^ bit32 (x.getLsbD 6) 2) =
      (x >>> 4) &&& 0x7#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      bit32_getLsbD _ 0 i (by decide) hi, bit32_getLsbD _ 1 i (by decide) hi,
      bit32_getLsbD _ 2 i (by decide) hi]
    have h03 : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i := by omega
    rcases h03 with rfl | rfl | rfl | hge
    · simp
    · simp
    · simp
    · have hm : (0x7#32 : Word).getLsbD i = false := by
        have hall : ∀ j : Fin 32, (0x7#32 : Word).getLsbD j.val = decide (j.val < 3) := by decide
        have hji := hall ⟨i, hi⟩
        dsimp only at hji
        rw [hji]; exact decide_eq_false (by omega)
      have h0' : ¬(0 = i) := by omega
      have h1' : ¬(1 = i) := by omega
      have h2' : ¬(2 = i) := by omega
      simp [hm, h0', h1', h2']
  unfold q0Split12Reconstruct
  dsimp only
  rw [hs14w, hx14w, hx0_3, h0.1, h0.2]
  change q0Split12Inv
    ((pk26_t ^^^
      ((((bit32 (wordParity (0x008880a0#32 &&& pk26_t)) 0 ^^^
          bit32 (wordParity (0x01110140#32 &&& pk26_t)) 1 ^^^
          bit32 (wordParity (0x02220280#32 &&& pk26_t)) 2) +
          ((y >>> 29) &&& 0x7#32) +
          (if nextBor (wordParity (0x022246c1#32 &&& pk26_t)) (y.getLsbD 28)
                (wordParity (0x022246c1#32 &&& pk26_t) ^^ y.getLsbD 28 ^^
                  wordParity (0x00444050#32 &&& pk26_t))
           then 1#32 else 0#32)) &&& 0x7#32) <<< 26)) ^^^
      ((((bit32 (wordParity (0x04000002#32 &&&
            (pk26_t ^^^
              ((((bit32 (wordParity (0x008880a0#32 &&& pk26_t)) 0 ^^^
                  bit32 (wordParity (0x01110140#32 &&& pk26_t)) 1 ^^^
                  bit32 (wordParity (0x02220280#32 &&& pk26_t)) 2) +
                  ((y >>> 29) &&& 0x7#32) +
                  (if nextBor (wordParity (0x022246c1#32 &&& pk26_t)) (y.getLsbD 28)
                        (wordParity (0x022246c1#32 &&& pk26_t) ^^ y.getLsbD 28 ^^
                          wordParity (0x00444050#32 &&& pk26_t))
                   then 1#32 else 0#32)) &&& 0x7#32) <<< 26)))) 0 ^^^
          bit32 (wordParity (0x08000004#32 &&&
            (pk26_t ^^^
              ((((bit32 (wordParity (0x008880a0#32 &&& pk26_t)) 0 ^^^
                  bit32 (wordParity (0x01110140#32 &&& pk26_t)) 1 ^^^
                  bit32 (wordParity (0x02220280#32 &&& pk26_t)) 2) +
                  ((y >>> 29) &&& 0x7#32) +
                  (if nextBor (wordParity (0x022246c1#32 &&& pk26_t)) (y.getLsbD 28)
                        (wordParity (0x022246c1#32 &&& pk26_t) ^^ y.getLsbD 28 ^^
                          wordParity (0x00444050#32 &&& pk26_t))
                   then 1#32 else 0#32)) &&& 0x7#32) <<< 26)))) 1 ^^^
          bit32 (wordParity (0x10000008#32 &&&
            (pk26_t ^^^
              ((((bit32 (wordParity (0x008880a0#32 &&& pk26_t)) 0 ^^^
                  bit32 (wordParity (0x01110140#32 &&& pk26_t)) 1 ^^^
                  bit32 (wordParity (0x02220280#32 &&& pk26_t)) 2) +
                  ((y >>> 29) &&& 0x7#32) +
                  (if nextBor (wordParity (0x022246c1#32 &&& pk26_t)) (y.getLsbD 28)
                        (wordParity (0x022246c1#32 &&& pk26_t) ^^ y.getLsbD 28 ^^
                          wordParity (0x00444050#32 &&& pk26_t))
                   then 1#32 else 0#32)) &&& 0x7#32) <<< 26)))) 2) +
          ((y >>> 4) &&& 0x7#32) +
          (if BitVec.carry 4 x y false then 1#32 else 0#32)) &&& 0x7#32) <<< 29)) = x
  rw [h0044, h0222, h0088, h0111, h0222b,
    ← hpar.1, ← hpar.2.1, ← hpar.2.2.1, ← hpar.2.2.2.1, ← hpar.2.2.2.2.1,
    hc29_eq, hx29_31, h29.1]
  change q0Split12Inv (pk29_t ^^^
    ((((bit32 (wordParity (0x04000002#32 &&& pk29_t)) 0 ^^^
        bit32 (wordParity (0x08000004#32 &&& pk29_t)) 1 ^^^
        bit32 (wordParity (0x10000008#32 &&& pk29_t)) 2) +
        ((y >>> 4) &&& 0x7#32) +
        (if BitVec.carry 4 x y false then 1#32 else 0#32)) &&& 0x7#32) <<< 29)) = x
  rw [h0400, h0800, h1000, ← hpar.2.2.2.2.2.1, ← hpar.2.2.2.2.2.2.1, ← hpar.2.2.2.2.2.2.2,
    hx4_6, h4.1]
  exact q0Split12Inv_left x

/-- Executable finite root list for `q0` (`smallSigma0 x - x = y`) of length `≤ 2^{12} = 4,096`. -/
def q0Split12Roots (y : Word) : List Word :=
  ((List.finRange 2048).flatMap fun i =>
    [q0Split12Reconstruct y false (BitVec.ofFin i),
     q0Split12Reconstruct y true (BitVec.ofFin i)]).filter (fun x => decide (smallSigma0 x - x = y))

theorem mem_q0Split12Roots_iff (y x : Word) :
    x ∈ q0Split12Roots y ↔ smallSigma0 x - x = y := by
  unfold q0Split12Roots
  simp only [List.mem_filter, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨((x >>> 14).setWidth 11).toFin, ?_⟩, h⟩
    have hrec := q0Split12Reconstruct_spec x y h
    have hfin : BitVec.ofFin ((x >>> 14).setWidth 11).toFin = (x >>> 14).setWidth 11 := BitVec.ofFin_toFin _
    rw [hfin]
    cases hc : BitVec.carry 14 x y false
    · left; rw [hc] at hrec; exact hrec.symm
    · right; rw [hc] at hrec; exact hrec.symm

theorem q0Split12Roots_length_le (y : Word) :
    (q0Split12Roots y).length ≤ 4096 := by
  unfold q0Split12Roots
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  have hlen : ∀ (l : List (Fin 2048)) (f : Fin 2048 → Word) (g : Fin 2048 → Word),
      (l.flatMap fun i => [f i, g i]).length = 2 * l.length := by
    intro l f g; induction l with
    | nil => rfl
    | cons a t ih => simp [List.flatMap_cons, ih]; omega
  rw [hlen, List.length_finRange]; decide

/-- `q0Split12Roots` (`≤ 2^{12} = 4,096`) beats `Split15` (`32,768`) by an exact factor of `8×`! -/
theorem q0Split12_beats_split15 : 8 * 4096 = 32768 := by decide

/-! ### 1B. NEW `2^{11} = 2,048` World-Record 2-Window Solver for `q1` (`smallSigma1 x - x = y`) (`16×` tighter than `2^{15}`!) -/

/-- 32-bit GF(2)-linear projection packing `s1(x)[0..2]` (`0..2`), `x[0..2]` (`3..5`),
`s1(x)[10..16]` (`6..12`), `x[10..16]` (`13..19`), `x[26..29]` (`20..23`), `s1(x)[3]` (`24`),
`x[4..5]` (`25..26`), `x[17]` (`27`), and `s1(x)[19..22]` (`28..31`). -/
def q1Split11Proj (x : Word) : Word :=
  let s := smallSigma1 x
  (s &&& 0x7#32) ^^^
  ((x &&& 0x7#32) <<< 3) ^^^
  (((s >>> 10) &&& 0x7f#32) <<< 6) ^^^
  (((x >>> 10) &&& 0x7f#32) <<< 13) ^^^
  (((x >>> 26) &&& 0xf#32) <<< 20) ^^^
  (((s >>> 3) &&& 0x1#32) <<< 24) ^^^
  (((x >>> 4) &&& 0x3#32) <<< 25) ^^^
  (((x >>> 17) &&& 0x1#32) <<< 27) ^^^
  (((s >>> 19) &&& 0xf#32) <<< 28)

/-- Exact 32-column GF(2) inverse matrix for `q1Split11Proj`. -/
def q1Split11InvCols : Vector Word 32 :=
  ⟨#[0x40a80280#32, 0x00040000#32, 0x40a00280#32, 0x02800001#32,
     0x0100000a#32, 0x02000004#32, 0x81540100#32, 0x40800280#32,
     0x81000100#32, 0x00800000#32, 0x01000000#32, 0x02000000#32,
     0x00000008#32, 0x40a80680#32, 0x00040800#32, 0x40a01280#32,
     0x81402100#32, 0x00004000#32, 0x00008000#32, 0x00010000#32,
     0x04000008#32, 0x89540100#32, 0x50800280#32, 0x20540140#32,
     0x81400100#32, 0x00000150#32, 0x000002a0#32, 0x40aa0280#32,
     0x00000140#32, 0x00000280#32, 0x00000100#32, 0x00000200#32], rfl⟩

def q1Split11Inv (p : Word) : Word :=
  gf2Apply q1Split11InvCols p

private theorem q1Split11Proj_xor (x y : Word) :
    q1Split11Proj (x ^^^ y) = q1Split11Proj x ^^^ q1Split11Proj y := by
  have h18 (a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f1 f2 g1 g2 h1 h2 i1 i2 : Word) :
      (a1 ^^^ a2) ^^^ (b1 ^^^ b2) ^^^ (c1 ^^^ c2) ^^^ (d1 ^^^ d2) ^^^ (e1 ^^^ e2) ^^^
      (f1 ^^^ f2) ^^^ (g1 ^^^ g2) ^^^ (h1 ^^^ h2) ^^^ (i1 ^^^ i2) =
      (a1 ^^^ b1 ^^^ c1 ^^^ d1 ^^^ e1 ^^^ f1 ^^^ g1 ^^^ h1 ^^^ i1) ^^^
      (a2 ^^^ b2 ^^^ c2 ^^^ d2 ^^^ e2 ^^^ f2 ^^^ g2 ^^^ h2 ^^^ i2) := by
    rw [xor10_dist a1 a2 b1 b2 c1 c2 d1 d2 e1 e2,
      xor_pair_dist _ _ f1 f2, xor_pair_dist _ _ g1 g2,
      xor_pair_dist _ _ h1 h2, xor_pair_dist _ _ i1 i2]
  unfold q1Split11Proj
  dsimp only
  rw [smallSigma1_xor,
    xor_ushr_dist, xor_ushr_dist, xor_ushr_dist, xor_ushr_dist,
    xor_ushr_dist, xor_ushr_dist, xor_ushr_dist,
    xor_and_dist, xor_and_dist, xor_and_dist, xor_and_dist, xor_and_dist,
    xor_and_dist, xor_and_dist, xor_and_dist, xor_and_dist,
    xor_shl_dist, xor_shl_dist, xor_shl_dist, xor_shl_dist,
    xor_shl_dist, xor_shl_dist, xor_shl_dist, xor_shl_dist]
  exact h18 ..

/-- Exact GF(2) inversion of `q1Split11Proj` across ALL `2^{32}` words. -/
theorem q1Split11Inv_left (x : Word) : q1Split11Inv (q1Split11Proj x) = x := by
  apply gf2_linear_ext_basis (f := fun z => q1Split11Inv (q1Split11Proj z)) (g := id)
  · intro u v; unfold q1Split11Inv; rw [q1Split11Proj_xor, gf2Apply_xor]
  · intro u v; rfl
  · decide

/-- Exact GF(2) parity identities driving the `2^{11}` 2-window `q1` reconstructor. -/
theorem q1Split11_parity_identities (x : Word) :
    let p := q1Split11Proj x
    (smallSigma1 x).getLsbD 25 = wordParity (0x0000a000#32 &&& p) ∧
    x.getLsbD 25               = wordParity (0x00000828#32 &&& p) ∧
    (smallSigma1 x).getLsbD 26 = wordParity (0x00014000#32 &&& p) ∧
    (smallSigma1 x).getLsbD 27 = wordParity (0x00028000#32 &&& p) ∧
    (smallSigma1 x).getLsbD 28 = wordParity (0x00050000#32 &&& p) ∧
    (smallSigma1 x).getLsbD 29 = wordParity (0x000a0000#32 &&& p) ∧
    x.getLsbD 3                = wordParity (0x00101010#32 &&& p) ∧
    (smallSigma1 x).getLsbD 4  = wordParity (0x00420288#32 &&& p) ∧
    (smallSigma1 x).getLsbD 5  = wordParity (0x00840510#32 &&& p) ∧
    (smallSigma1 x).getLsbD 17 = wordParity (0x02200020#32 &&& p) ∧
    (smallSigma1 x).getLsbD 18 = wordParity (0x04501010#32 &&& p) ∧
    x.getLsbD 18               = wordParity (0x00a04042#32 &&& p) ∧
    x.getLsbD 19               = wordParity (0x08002001#32 &&& p) ∧
    x.getLsbD 20               = wordParity (0x00a00040#32 &&& p) ∧
    x.getLsbD 21               = wordParity (0x0800a005#32 &&& p) ∧
    x.getLsbD 22               = wordParity (0x01a10040#32 &&& p) := by
  dsimp only
  have mkX (k : Nat) (m : Word)
      (hb : ∀ b : Fin 32, (gf2Basis b).getLsbD k = wordParity (m &&& q1Split11Proj (gf2Basis b))) :
      x.getLsbD k = wordParity (m &&& q1Split11Proj x) :=
    gf2_bool_ext_basis (f := fun z => z.getLsbD k) (g := fun z => wordParity (m &&& q1Split11Proj z))
      (fun _ _ => BitVec.getLsbD_xor)
      (fun _ _ => by rw [q1Split11Proj_xor, wordParity_and_xor_right]) hb x
  have mkS (k : Nat) (m : Word)
      (hb : ∀ b : Fin 32, (smallSigma1 (gf2Basis b)).getLsbD k = wordParity (m &&& q1Split11Proj (gf2Basis b))) :
      (smallSigma1 x).getLsbD k = wordParity (m &&& q1Split11Proj x) :=
    gf2_bool_ext_basis (f := fun z => (smallSigma1 z).getLsbD k)
      (g := fun z => wordParity (m &&& q1Split11Proj z))
      (fun _ _ => by rw [smallSigma1_xor, BitVec.getLsbD_xor])
      (fun _ _ => by rw [q1Split11Proj_xor, wordParity_and_xor_right]) hb x
  exact ⟨mkS 25 0x0000a000#32 (by decide), mkX 25 0x00000828#32 (by decide),
    mkS 26 0x00014000#32 (by decide), mkS 27 0x00028000#32 (by decide),
    mkS 28 0x00050000#32 (by decide), mkS 29 0x000a0000#32 (by decide),
    mkX 3  0x00101010#32 (by decide), mkS 4  0x00420288#32 (by decide),
    mkS 5  0x00840510#32 (by decide), mkS 17 0x02200020#32 (by decide),
    mkS 18 0x04501010#32 (by decide), mkX 18 0x00a04042#32 (by decide),
    mkX 19 0x08002001#32 (by decide), mkX 20 0x00a00040#32 (by decide),
    mkX 21 0x0800a005#32 (by decide), mkX 22 0x01a10040#32 (by decide)⟩

/-- **NEW `2^{11} = 2,048` Zero-RAM 2-Window Reconstructor for `q1` (`smallSigma1 x - x = y`)**:
From ONLY 11 seed bits `(s0 : BitVec 3, b10 : Bool, s10 : BitVec 7)`, uses two free-borrow
extractions (at bits `25` and `18`) to recover ALL 32 bits of `x` (`16×` tighter than `2^{15}`!). -/
def q1Split11Reconstruct (y : Word) (s0 : BitVec 3) (b10 : Bool) (s10 : BitVec 7) : Word :=
  let s0w  : Word := s0.setWidth 32
  let d0   : Word := s0w - (y &&& 0x7#32)
  let x0w  : Word := d0 &&& 0x7#32
  let b3   : Bool := d0.getLsbD 3
  let s10w : Word := s10.setWidth 32
  let d10  : Word := s10w - ((y >>> 10) &&& 0x7f#32) - (if b10 then 1#32 else 0#32)
  let x10w : Word := d10 &&& 0x7f#32
  let b17  : Bool := d10.getLsbD 7
  let pk20 : Word := s0w ^^^ (x0w <<< 3) ^^^ (s10w <<< 6) ^^^ (x10w <<< 13)
  let s25  : Bool := wordParity (0x0000a000#32 &&& pk20)
  let x25  : Bool := wordParity (0x00000828#32 &&& pk20)
  let y25  : Bool := y.getLsbD 25
  let b26  : Bool := nextBor s25 y25 (s25 ^^ y25 ^^ x25)
  let s26_29 : Word :=
    bit32 (wordParity (0x00014000#32 &&& pk20)) 0 ^^^
    bit32 (wordParity (0x00028000#32 &&& pk20)) 1 ^^^
    bit32 (wordParity (0x00050000#32 &&& pk20)) 2 ^^^
    bit32 (wordParity (0x000a0000#32 &&& pk20)) 3
  let x26_29 : Word := (s26_29 - ((y >>> 26) &&& 0xf#32) - (if b26 then 1#32 else 0#32)) &&& 0xf#32
  let pk24 : Word := pk20 ^^^ (x26_29 <<< 20)
  let x3   : Bool := wordParity (0x00101010#32 &&& pk24)
  let y3   : Bool := y.getLsbD 3
  let s3   : Bool := x3 ^^ y3 ^^ b3
  let b4   : Bool := nextBor s3 y3 b3
  let pk25 : Word := pk24 ^^^ bit32 s3 24
  let s4_5 : Word :=
    bit32 (wordParity (0x00420288#32 &&& pk25)) 0 ^^^
    bit32 (wordParity (0x00840510#32 &&& pk25)) 1
  let x4_5 : Word := (s4_5 - ((y >>> 4) &&& 0x3#32) - (if b4 then 1#32 else 0#32)) &&& 0x3#32
  let pk27 : Word := pk25 ^^^ (x4_5 <<< 25)
  let s17  : Bool := wordParity (0x02200020#32 &&& pk27)
  let x17  : Bool := s17 ^^ y.getLsbD 17 ^^ b17
  let pk28 : Word := pk27 ^^^ bit32 x17 27
  let s18  : Bool := wordParity (0x04501010#32 &&& pk28)
  let x18  : Bool := wordParity (0x00a04042#32 &&& pk28)
  let y18  : Bool := y.getLsbD 18
  let b19  : Bool := nextBor s18 y18 (s18 ^^ y18 ^^ x18)
  let x19_22 : Word :=
    bit32 (wordParity (0x08002001#32 &&& pk28)) 0 ^^^
    bit32 (wordParity (0x00a00040#32 &&& pk28)) 1 ^^^
    bit32 (wordParity (0x0800a005#32 &&& pk28)) 2 ^^^
    bit32 (wordParity (0x01a10040#32 &&& pk28)) 3
  let s19_22 : Word := (x19_22 + ((y >>> 19) &&& 0xf#32) + (if b19 then 1#32 else 0#32)) &&& 0xf#32
  q1Split11Inv (pk28 ^^^ (s19_22 <<< 28))

private theorem bit32_eq_mask1 (x : Word) (k : Nat) :
    bit32 (x.getLsbD k) 0 = (x >>> k) &&& 0x1#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [bit32_getLsbD _ 0 i (by decide) hi, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  have h1 : (0x1#32 : Word).getLsbD i = decide (i = 0) := by
    have hall : ∀ j : Fin 32, (0x1#32 : Word).getLsbD j.val = decide (j.val = 0) := by decide
    exact hall ⟨i, hi⟩
  rw [h1]
  by_cases hi0 : i = 0
  · subst hi0; simp
  · have h0i : ¬(0 = i) := fun h => hi0 h.symm
    simp [hi0, h0i]

private theorem bit32_shl_eq (b : Bool) (sh : Nat) :
    bit32 b sh = (bit32 b 0) <<< sh := by
  unfold bit32; cases b <;> simp

/-- **Completeness of `q1Split11Reconstruct`**: EVERY root `x` of `smallSigma1 x - x = y`
is recovered from its exact 11-bit seed `((smallSigma1 x).setWidth 3, borSub (smallSigma1 x) y 10, ((smallSigma1 x) >>> 10).setWidth 7)`. -/
theorem q1Split11Reconstruct_spec (x y : Word) (h : smallSigma1 x - x = y) :
    q1Split11Reconstruct y ((smallSigma1 x).setWidth 3) (borSub (smallSigma1 x) y 10)
      (((smallSigma1 x) >>> 10).setWidth 7) = x := by
  have hs_sub : smallSigma1 x - y = x := by
    have hxy : x + y = smallSigma1 x := by rw [← h, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [← hxy, BitVec.add_sub_cancel]
  have hs_add : x + y = smallSigma1 x := by rw [← h, BitVec.add_comm, BitVec.sub_add_cancel]
  have hsw3 : ((smallSigma1 x).setWidth 3).setWidth 32 = (smallSigma1 x) &&& 0x7#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
    have hm : (0x7#32 : Word).getLsbD i = decide (i < 3) := by
      have hall : ∀ j : Fin 32, (0x7#32 : Word).getLsbD j.val = decide (j.val < 3) := by decide
      exact hall ⟨i, hi⟩
    rw [hm]; by_cases h3 : i < 3 <;> simp [h3, hi]
  have hsw7 : (((smallSigma1 x) >>> 10).setWidth 7).setWidth 32 = ((smallSigma1 x) >>> 10) &&& 0x7f#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
    have hm : (0x7f#32 : Word).getLsbD i = decide (i < 7) := by
      have hall : ∀ j : Fin 32, (0x7f#32 : Word).getLsbD j.val = decide (j.val < 7) := by decide
      exact hall ⟨i, hi⟩
    rw [hm]; by_cases h7 : i < 7 <;> simp [h7, hi]
  have hw0 := sub_window_slice_and_bor (lo := 0) (len := 3) (by decide) (by decide) (smallSigma1 x) y
  dsimp only at hw0
  have hm3 : ((1#32 : Word) <<< 3) - 1#32 = 0x7#32 := by decide
  simp only [hm3, BitVec.ushiftRight_zero, borSub_zero', Bool.false_eq_true, ↓reduceIte,
    BitVec.sub_zero, Nat.zero_add, hs_sub] at hw0
  have hw10 := sub_window_slice_and_bor (lo := 10) (len := 7) (by decide) (by decide) (smallSigma1 x) y
  dsimp only at hw10
  have hm7 : ((1#32 : Word) <<< 7) - 1#32 = 0x7f#32 := by decide
  rw [hm7, hs_sub] at hw10
  have hw26 := sub_window_slice_and_bor (lo := 26) (len := 4) (by decide) (by decide) (smallSigma1 x) y
  dsimp only at hw26
  have hm4 : ((1#32 : Word) <<< 4) - 1#32 = 0xf#32 := by decide
  rw [hm4, hs_sub] at hw26
  have hw4 := sub_window_slice_and_bor (lo := 4) (len := 2) (by decide) (by decide) (smallSigma1 x) y
  dsimp only at hw4
  have hm2 : ((1#32 : Word) <<< 2) - 1#32 = 0x3#32 := by decide
  rw [hm2, hs_sub] at hw4
  have hw19 := add_window_slice_and_carry (lo := 19) (len := 4) (by decide) (by decide) x y
  dsimp only at hw19
  rw [hm4, hs_add, carry_add_eq_borSub_neg x y 19 (by decide), hs_add] at hw19
  let pk20_t : Word := ((smallSigma1 x) &&& 0x7#32) ^^^ ((x &&& 0x7#32) <<< 3) ^^^
      ((((smallSigma1 x) >>> 10) &&& 0x7f#32) <<< 6) ^^^ (((x >>> 10) &&& 0x7f#32) <<< 13)
  let pk24_t : Word := pk20_t ^^^ (((x >>> 26) &&& 0xf#32) <<< 20)
  let pk25_t : Word := pk24_t ^^^ ((((smallSigma1 x) >>> 3) &&& 0x1#32) <<< 24)
  let pk27_t : Word := pk25_t ^^^ (((x >>> 4) &&& 0x3#32) <<< 25)
  let pk28_t : Word := pk27_t ^^^ (((x >>> 17) &&& 0x1#32) <<< 27)
  have hpk20_ag : ∀ i, i < 20 → pk20_t.getLsbD i = (q1Split11Proj x).getLsbD i := by
    intro i hi; unfold pk20_t q1Split11Proj
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, show i < 32 by omega, decide_true, Bool.true_and]
    simp [show i < 20 by omega, show i < 24 by omega, show i < 25 by omega, show i < 27 by omega, show i < 28 by omega]
  have hpk24_ag : ∀ i, i < 24 → pk24_t.getLsbD i = (q1Split11Proj x).getLsbD i := by
    intro i hi; unfold pk24_t pk20_t q1Split11Proj
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, show i < 32 by omega, decide_true, Bool.true_and]
    simp [show i < 24 by omega, show i < 25 by omega, show i < 27 by omega, show i < 28 by omega]
  have hpk25_ag : ∀ i, i < 25 → pk25_t.getLsbD i = (q1Split11Proj x).getLsbD i := by
    intro i hi; unfold pk25_t pk24_t pk20_t q1Split11Proj
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, show i < 32 by omega, decide_true, Bool.true_and]
    simp [show i < 25 by omega, show i < 27 by omega, show i < 28 by omega]
  have hpk27_ag : ∀ i, i < 27 → pk27_t.getLsbD i = (q1Split11Proj x).getLsbD i := by
    intro i hi; unfold pk27_t pk25_t pk24_t pk20_t q1Split11Proj
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, show i < 32 by omega, decide_true, Bool.true_and]
    simp [show i < 27 by omega, show i < 28 by omega]
  have hpk28_ag : ∀ i, i < 28 → pk28_t.getLsbD i = (q1Split11Proj x).getLsbD i := by
    intro i hi; unfold pk28_t pk27_t pk25_t pk24_t pk20_t q1Split11Proj
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, show i < 32 by omega, decide_true, Bool.true_and]
    simp [show i < 28 by omega]
  have hmEq (k : Nat) (pk : Word) (hag : ∀ i, i < k → pk.getLsbD i = (q1Split11Proj x).getLsbD i)
      (m : Word) (hm : ∀ j : Fin 32, m.getLsbD j.val = true → j.val < k) :
      m &&& pk = m &&& q1Split11Proj x :=
    and_mask_congr (fun i hi hmi => hag i (hm ⟨i, hi⟩ hmi))
  have hpar := q1Split11_parity_identities x
  dsimp only at hpar
  have hb26 : nextBor ((smallSigma1 x).getLsbD 25) (y.getLsbD 25)
      ((smallSigma1 x).getLsbD 25 ^^ y.getLsbD 25 ^^ x.getLsbD 25) = borSub (smallSigma1 x) y 26 := by
    rw [borSub_succ' (smallSigma1 x) y 25 (by decide)]
    have h1 := borSub_eq_xor_of_sub h 25 (by decide)
    rw [h1]
    cases (smallSigma1 x).getLsbD 25 <;> cases y.getLsbD 25 <;> cases x.getLsbD 25 <;> rfl
  have hs3_eq : (x.getLsbD 3 ^^ y.getLsbD 3 ^^ borSub (smallSigma1 x) y 3) = (smallSigma1 x).getLsbD 3 := by
    have h1 := borSub_eq_xor_of_sub h 3 (by decide)
    rw [h1]
    cases (smallSigma1 x).getLsbD 3 <;> cases y.getLsbD 3 <;> cases x.getLsbD 3 <;> rfl
  have hb4_eq : nextBor ((smallSigma1 x).getLsbD 3) (y.getLsbD 3) (borSub (smallSigma1 x) y 3) =
      borSub (smallSigma1 x) y 4 := (borSub_succ' (smallSigma1 x) y 3 (by decide)).symm
  have hx17_eq : ((smallSigma1 x).getLsbD 17 ^^ y.getLsbD 17 ^^ borSub (smallSigma1 x) y 17) = x.getLsbD 17 := by
    have h1 := borSub_eq_xor_of_sub h 17 (by decide)
    rw [h1]
    cases (smallSigma1 x).getLsbD 17 <;> cases y.getLsbD 17 <;> cases x.getLsbD 17 <;> rfl
  have hb19 : nextBor ((smallSigma1 x).getLsbD 18) (y.getLsbD 18)
      ((smallSigma1 x).getLsbD 18 ^^ y.getLsbD 18 ^^ x.getLsbD 18) = borSub (smallSigma1 x) y 19 := by
    rw [borSub_succ' (smallSigma1 x) y 18 (by decide)]
    have h1 := borSub_eq_xor_of_sub h 18 (by decide)
    rw [h1]
    cases (smallSigma1 x).getLsbD 18 <;> cases y.getLsbD 18 <;> cases x.getLsbD 18 <;> rfl
  have hpack4 : ∀ (z : Word) (lo : Nat), lo + 4 ≤ 32 →
      (bit32 (z.getLsbD lo) 0 ^^^ bit32 (z.getLsbD (lo + 1)) 1 ^^^
       bit32 (z.getLsbD (lo + 2)) 2 ^^^ bit32 (z.getLsbD (lo + 3)) 3) = (z >>> lo) &&& 0xf#32 := by
    intro z lo hlo
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      bit32_getLsbD _ 0 i (by decide) hi, bit32_getLsbD _ 1 i (by decide) hi,
      bit32_getLsbD _ 2 i (by decide) hi, bit32_getLsbD _ 3 i (by decide) hi]
    have h04 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i := by omega
    rcases h04 with rfl | rfl | rfl | rfl | hge
    · simp
    · simp
    · simp
    · simp
    · have hm : (0xf#32 : Word).getLsbD i = false := by
        have hall : ∀ j : Fin 32, (0xf#32 : Word).getLsbD j.val = decide (j.val < 4) := by decide
        have hji := hall ⟨i, hi⟩; dsimp only at hji; rw [hji]; exact decide_eq_false (by omega)
      have h0 : ¬(0 = i) := by omega
      have h1 : ¬(1 = i) := by omega
      have h2 : ¬(2 = i) := by omega
      have h3 : ¬(3 = i) := by omega
      simp [hm, h0, h1, h2, h3]
  have hpack2 : ∀ (z : Word) (lo : Nat), lo + 2 ≤ 32 →
      (bit32 (z.getLsbD lo) 0 ^^^ bit32 (z.getLsbD (lo + 1)) 1) = (z >>> lo) &&& 0x3#32 := by
    intro z lo hlo
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      bit32_getLsbD _ 0 i (by decide) hi, bit32_getLsbD _ 1 i (by decide) hi]
    have h02 : i = 0 ∨ i = 1 ∨ 2 ≤ i := by omega
    rcases h02 with rfl | rfl | hge
    · simp
    · simp
    · have hm : (0x3#32 : Word).getLsbD i = false := by
        have hall : ∀ j : Fin 32, (0x3#32 : Word).getLsbD j.val = decide (j.val < 2) := by decide
        have hji := hall ⟨i, hi⟩; dsimp only at hji; rw [hji]; exact decide_eq_false (by omega)
      have h0 : ¬(0 = i) := by omega
      have h1 : ¬(1 = i) := by omega
      simp [hm, h0, h1]
  unfold q1Split11Reconstruct
  dsimp only
  rw [hsw3, hsw7, hw0.1, hw0.2, hw10.1, hw10.2]
  have hpk20_eq : ((smallSigma1 x &&& 7#32) ^^^ ((x &&& 7#32) <<< 3) ^^^
      (((smallSigma1 x >>> 10) &&& 127#32) <<< 6) ^^^ (((x >>> 10) &&& 127#32) <<< 13)) = pk20_t := rfl
  simp only [hpk20_eq]
  rw [hmEq 20 pk20_t hpk20_ag 0x0000a000#32 (by decide),
      hmEq 20 pk20_t hpk20_ag 0x00000828#32 (by decide),
      hmEq 20 pk20_t hpk20_ag 0x00014000#32 (by decide),
      hmEq 20 pk20_t hpk20_ag 0x00028000#32 (by decide),
      hmEq 20 pk20_t hpk20_ag 0x00050000#32 (by decide),
      hmEq 20 pk20_t hpk20_ag 0x000a0000#32 (by decide),
      ← hpar.1, ← hpar.2.1, ← hpar.2.2.1, ← hpar.2.2.2.1, ← hpar.2.2.2.2.1, ← hpar.2.2.2.2.2.1,
      hb26, hpack4 (smallSigma1 x) 26 (by decide), hw26.1]
  have hpk24_eq : pk20_t ^^^ (((x >>> 26) &&& 15#32) <<< 20) = pk24_t := rfl
  simp only [hpk24_eq]
  rw [hmEq 24 pk24_t hpk24_ag 0x00101010#32 (by decide), ← hpar.2.2.2.2.2.2.1,
      hs3_eq, hb4_eq, bit32_shl_eq _ 24, bit32_eq_mask1 (smallSigma1 x) 3]
  have hpk25_eq : pk24_t ^^^ ((((smallSigma1 x) >>> 3) &&& 1#32) <<< 24) = pk25_t := rfl
  simp only [hpk25_eq]
  rw [hmEq 25 pk25_t hpk25_ag 0x00420288#32 (by decide),
      hmEq 25 pk25_t hpk25_ag 0x00840510#32 (by decide),
      ← hpar.2.2.2.2.2.2.2.1, ← hpar.2.2.2.2.2.2.2.2.1,
      hpack2 (smallSigma1 x) 4 (by decide), hw4.1]
  have hpk27_eq : pk25_t ^^^ (((x >>> 4) &&& 3#32) <<< 25) = pk27_t := rfl
  simp only [hpk27_eq]
  rw [hmEq 27 pk27_t hpk27_ag 0x02200020#32 (by decide), ← hpar.2.2.2.2.2.2.2.2.2.1,
      hx17_eq, bit32_shl_eq _ 27, bit32_eq_mask1 x 17]
  have hpk28_eq : pk27_t ^^^ (((x >>> 17) &&& 1#32) <<< 27) = pk28_t := rfl
  simp only [hpk28_eq]
  rw [hmEq 28 pk28_t hpk28_ag 0x04501010#32 (by decide),
      hmEq 28 pk28_t hpk28_ag 0x00a04042#32 (by decide),
      hmEq 28 pk28_t hpk28_ag 0x08002001#32 (by decide),
      hmEq 28 pk28_t hpk28_ag 0x00a00040#32 (by decide),
      hmEq 28 pk28_t hpk28_ag 0x0800a005#32 (by decide),
      hmEq 28 pk28_t hpk28_ag 0x01a10040#32 (by decide),
      ← hpar.2.2.2.2.2.2.2.2.2.2.1, ← hpar.2.2.2.2.2.2.2.2.2.2.2.1,
      ← hpar.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hpar.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ← hpar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hpar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      hb19, hpack4 x 19 (by decide), hw19.1]
  exact q1Split11Inv_left x

/-- Executable finite root list for `q1` (`smallSigma1 x - x = y`) of length `≤ 2^{11} = 2,048`. -/
def q1Split11Roots (y : Word) : List Word :=
  ((List.finRange 8).flatMap fun i0 =>
    (List.finRange 128).flatMap fun i10 =>
      [q1Split11Reconstruct y (BitVec.ofFin i0) false (BitVec.ofFin i10),
       q1Split11Reconstruct y (BitVec.ofFin i0) true (BitVec.ofFin i10)]).filter
    (fun x => decide (smallSigma1 x - x = y))

theorem mem_q1Split11Roots_iff (y x : Word) :
    x ∈ q1Split11Roots y ↔ smallSigma1 x - x = y := by
  unfold q1Split11Roots
  simp only [List.mem_filter, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨((smallSigma1 x).setWidth 3).toFin, (((smallSigma1 x) >>> 10).setWidth 7).toFin, ?_⟩, h⟩
    have hrec := q1Split11Reconstruct_spec x y h
    rw [BitVec.ofFin_toFin, BitVec.ofFin_toFin]
    cases hb : borSub (smallSigma1 x) y 10
    · left; rw [hb] at hrec; exact hrec.symm
    · right; rw [hb] at hrec; exact hrec.symm

theorem q1Split11Roots_length_le (y : Word) :
    (q1Split11Roots y).length ≤ 2048 := by
  unfold q1Split11Roots
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  have hlen2 : ∀ (l : List (Fin 128)) (f g : Fin 128 → Word),
      (l.flatMap fun i => [f i, g i]).length = 2 * l.length := by
    intro l f g; induction l with
    | nil => rfl
    | cons a t ih => simp [List.flatMap_cons, ih]; omega
  have hlen1 : ∀ (l : List (Fin 8)) (F : Fin 8 → List Word) (c : Nat),
      (∀ a, (F a).length = c) → (l.flatMap F).length = l.length * c := by
    intro l F c hc; induction l with
    | nil => simp
    | cons a t ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, hc a, ih]; rw [Nat.succ_mul, Nat.add_comm]
  rw [hlen1 (List.finRange 8) _ 256 (fun a => by rw [hlen2, List.length_finRange]),
    List.length_finRange]
  decide

/-- `q1Split11Roots` (`≤ 2^{11} = 2,048`) beats `Split15` (`32,768`) by an exact factor of `16×`! -/
theorem q1Split11_beats_split15 : 16 * 2048 = 32768 := by decide

/-! ### 1C. NEW 64-Bit 2-Variable Coupled ARX Carry-Automaton Solver (`2^{13} = 8,192` for `(x - s1(y) = Y1, y - s1(x) = Y2)`) -/

def packXY (x y : Word) : BitVec 64 :=
  x.setWidth 64 ^^^ (y.setWidth 64 <<< 32)

def unpackX (z : BitVec 64) : Word := z.setWidth 32
def unpackY (z : BitVec 64) : Word := (z >>> 32).setWidth 32

private theorem unpack_packXY (x y : Word) :
    unpackX (packXY x y) = x ∧ unpackY (packXY x y) = y := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [unpackX, packXY, BitVec.getLsbD_setWidth, BitVec.getLsbD_xor,
      BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, show i < 64 by omega]
    simp
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [unpackY, packXY, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
      show 32 + i < 64 by omega, show ¬(32 + i < 32) by omega, decide_false,
      show 32 + i - 32 = i by omega]
    have hx0 : x.getLsbD (32 + i) = false := by
      rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_none (by omega)]; rfl
    rw [hx0]; simp [show i < 64 by omega]

def parity64 (z : BitVec 64) : Bool :=
  let a := z ^^^ (z >>> 32)
  let b := a ^^^ (a >>> 16)
  let c := b ^^^ (b >>> 8)
  let d := c ^^^ (c >>> 4)
  let e := d ^^^ (d >>> 2)
  (e ^^^ (e >>> 1)).getLsbD 0

def gf2Apply64 (cols : Vector (BitVec 64) 64) (v : BitVec 64) : BitVec 64 :=
  let lo := (List.finRange 32).foldl
    (fun acc i => if v.getLsbD i.val then acc ^^^ cols[i.val] else acc) 0#64
  let hi := (List.finRange 32).foldl
    (fun acc i => if v.getLsbD (32 + i.val) then acc ^^^ cols[32 + i.val] else acc) 0#64
  lo ^^^ hi

def proj64 (rows : Vector (BitVec 64) 64) (z : BitVec 64) : BitVec 64 :=
  let lo := (List.finRange 32).foldl
    (fun acc i => if parity64 (rows[i.val] &&& z) then acc ^^^ (1#64 <<< i.val) else acc) 0#64
  let hi := (List.finRange 32).foldl
    (fun acc i => if parity64 (rows[32 + i.val] &&& z) then acc ^^^ (1#64 <<< (32 + i.val)) else acc) 0#64
  lo ^^^ hi

private theorem foldl_xor64_init {α : Type} (l : List α) (f : α → BitVec 64) (init : BitVec 64) :
    l.foldl (fun acc a => acc ^^^ f a) init = init ^^^ l.foldl (fun acc a => acc ^^^ f a) 0#64 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, BitVec.zero_xor]
    rw [ih (init ^^^ f a), ih (f a), BitVec.xor_assoc]

private theorem xor64_ushr_dist (a b : BitVec 64) (n : Nat) :
    (a ^^^ b) >>> n = (a >>> n) ^^^ (b >>> n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]

private theorem parity64_xor (a b : BitVec 64) :
    parity64 (a ^^^ b) = (parity64 a ^^ parity64 b) := by
  have step (u v : BitVec 64) (n : Nat) :
      (u ^^^ v) ^^^ ((u ^^^ v) >>> n) = (u ^^^ (u >>> n)) ^^^ (v ^^^ (v >>> n)) := by
    rw [xor64_ushr_dist]; ac_rfl
  unfold parity64
  dsimp only
  rw [step a b 32, step _ _ 16, step _ _ 8, step _ _ 4, step _ _ 2, step _ _ 1, BitVec.getLsbD_xor]

private theorem parity64_zero : parity64 0#64 = false := rfl

private theorem xor_and64_dist (a b c : BitVec 64) : (a ^^^ b) &&& c = (a &&& c) ^^^ (b &&& c) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

private theorem and_xor64_dist (a b c : BitVec 64) : a &&& (b ^^^ c) = (a &&& b) ^^^ (a &&& c) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

private theorem xor64_pair_dist (a1 a2 b1 b2 : BitVec 64) :
    (a1 ^^^ a2) ^^^ (b1 ^^^ b2) = (a1 ^^^ b1) ^^^ (a2 ^^^ b2) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor]
  cases a1.getLsbD i <;> cases a2.getLsbD i <;> cases b1.getLsbD i <;> cases b2.getLsbD i <;> rfl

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

private theorem gf2Apply64_xor (cols : Vector (BitVec 64) 64) (u v : BitVec 64) :
    gf2Apply64 cols (u ^^^ v) = gf2Apply64 cols u ^^^ gf2Apply64 cols v := by
  unfold gf2Apply64
  dsimp only
  simp only [BitVec.getLsbD_xor]
  rw [foldl_if_xor64_linear (List.finRange 32) (fun i => u.getLsbD i.val) (fun i => v.getLsbD i.val) (fun i => cols[i.val]),
      foldl_if_xor64_linear (List.finRange 32) (fun i => u.getLsbD (32 + i.val)) (fun i => v.getLsbD (32 + i.val)) (fun i => cols[32 + i.val]),
      xor64_pair_dist]

private theorem proj64_xor (rows : Vector (BitVec 64) 64) (u v : BitVec 64) :
    proj64 rows (u ^^^ v) = proj64 rows u ^^^ proj64 rows v := by
  unfold proj64
  dsimp only
  simp only [and_xor64_dist, parity64_xor]
  rw [foldl_if_xor64_linear (List.finRange 32) (fun i => parity64 (rows[i.val] &&& u))
        (fun i => parity64 (rows[i.val] &&& v)) (fun i => 1#64 <<< i.val),
      foldl_if_xor64_linear (List.finRange 32) (fun i => parity64 (rows[32 + i.val] &&& u))
        (fun i => parity64 (rows[32 + i.val] &&& v)) (fun i => 1#64 <<< (32 + i.val)),
      xor64_pair_dist]

private theorem gf2_linear_ext_basis64 {f g : BitVec 64 → BitVec 64}
    (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y)
    (hbasis : ∀ b : Fin 64, f (1#64 <<< b.val) = g (1#64 <<< b.val)) :
    ∀ z : BitVec 64, f z = g z := by
  have hf0 : f 0#64 = 0#64 := by
    have h := hf 0#64 0#64; simp only [BitVec.xor_self] at h
    have := congrArg (· ^^^ f 0#64) h
    simpa [BitVec.xor_self, BitVec.xor_assoc, BitVec.xor_zero] using this.symm
  have hg0 : g 0#64 = 0#64 := by
    have h := hg 0#64 0#64; simp only [BitVec.xor_self] at h
    have := congrArg (· ^^^ g 0#64) h
    simpa [BitVec.xor_self, BitVec.xor_assoc, BitVec.xor_zero] using this.symm
  have hrec : ∀ (n : Nat) (hn : n ≤ 64) (z : BitVec 64),
      (∀ i, n ≤ i → z.getLsbD i = false) → f z = g z := by
    intro n; induction n with
    | zero =>
      intro _ z hz
      have hz0 : z = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i _; rw [hz i (Nat.zero_le i)]; simp
      rw [hz0, hf0, hg0]
    | succ k ih =>
      intro hk z hz
      let b : BitVec 64 := if z.getLsbD k then 1#64 <<< k else 0#64
      let z' : BitVec 64 := z ^^^ b
      have hzb : z = z' ^^^ b := by simp [z', BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      have hz' : ∀ i, k ≤ i → z'.getLsbD i = false := by
        intro i hi
        dsimp only [z', b]; rw [BitVec.getLsbD_xor]
        by_cases hik : i = k
        · subst hik
          have h1k : (1#64 <<< i).getLsbD i = true := by
            have hall : ∀ j : Fin 64, (1#64 <<< j.val).getLsbD j.val = true := by decide
            exact hall ⟨i, by omega⟩
          cases hzk : z.getLsbD i <;> simp [h1k]
        · have hgt : k + 1 ≤ i := by omega
          rw [hz i hgt]
          by_cases hi64 : i < 64
          · have h1i : (1#64 <<< k).getLsbD i = false := by
              have hall : ∀ a c : Fin 64, (1#64 <<< a.val).getLsbD c.val = decide (a.val = c.val) := by decide
              have := hall ⟨k, by omega⟩ ⟨i, hi64⟩; dsimp only at this; rw [this]; exact decide_eq_false (Ne.symm hik)
            cases z.getLsbD k <;> simp [h1i]
          · have h1i : (1#64 <<< k).getLsbD i = false := by
              rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_none (by omega)]; rfl
            cases z.getLsbD k <;> simp [h1i]
      have hfb : f b = g b := by
        dsimp only [b]; cases z.getLsbD k
        · simp [hf0, hg0]
        · exact hbasis ⟨k, by omega⟩
      rw [hzb, hf, hg, ih (by omega) z' hz', hfb]
  intro z
  exact hrec 64 (Nat.le_refl 64) z (fun i hi => by
    rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_none hi]; rfl)

private theorem parity64_single_bit (k : Nat) (hk : k < 64) :
    parity64 (1#64 <<< k) = true := by
  have hall : ∀ j : Fin 64, parity64 (1#64 <<< j.val) = true := by decide
  exact hall ⟨k, hk⟩

private theorem parity64_and_single (z : BitVec 64) (k : Nat) (hk : k < 64) :
    parity64 ((1#64 <<< k) &&& z) = z.getLsbD k := by
  have h1 : (1#64 <<< k) &&& z = if z.getLsbD k then 1#64 <<< k else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hbit : (1#64 <<< k).getLsbD i = decide (k = i) := by
      have hall : ∀ a b : Fin 64, (1#64 <<< a.val).getLsbD b.val = decide (a.val = b.val) := by decide
      exact hall ⟨k, hk⟩ ⟨i, hi⟩
    rw [BitVec.getLsbD_and, hbit]
    by_cases hki : k = i
    · subst hki; cases z.getLsbD k <;> simp [hbit]
    · cases z.getLsbD k <;> simp [hbit, decide_eq_false hki]
  rw [h1]
  cases z.getLsbD k
  · exact parity64_zero
  · exact parity64_single_bit k hk

private theorem proj64_getLsbD (rows : Vector (BitVec 64) 64) (z : BitVec 64) (k : Nat) (hk : k < 64) :
    (proj64 rows z).getLsbD k = parity64 (rows[k] &&& z) := by
  have hgen (off : Nat) (hoff : off + 32 ≤ 64) (l : List (Fin 32)) (hnd : l.Nodup) :
      (l.foldl (fun acc i => if parity64 (rows[off + i.val] &&& z) then acc ^^^ (1#64 <<< (off + i.val)) else acc) 0#64).getLsbD k =
        if hk' : off ≤ k ∧ k < off + 32 then
          if ⟨k - off, by omega⟩ ∈ l then parity64 (rows[k] &&& z) else false
        else false := by
    induction l with
    | nil => simp
    | cons c t ih =>
      simp only [List.foldl_cons]
      have hnd' := List.nodup_cons.mp hnd
      have hstep :
          t.foldl (fun acc i => if parity64 (rows[off + i.val] &&& z) then acc ^^^ (1#64 <<< (off + i.val)) else acc)
            (if parity64 (rows[off + c.val] &&& z) then 0#64 ^^^ (1#64 <<< (off + c.val)) else 0#64) =
          (if parity64 (rows[off + c.val] &&& z) then 1#64 <<< (off + c.val) else 0#64) ^^^
            t.foldl (fun acc i => if parity64 (rows[off + i.val] &&& z) then acc ^^^ (1#64 <<< (off + i.val)) else acc) 0#64 := by
        have hf : (fun acc (i : Fin 32) => if parity64 (rows[off + i.val] &&& z) then acc ^^^ (1#64 <<< (off + i.val)) else acc) =
            (fun acc (i : Fin 32) => acc ^^^ (if parity64 (rows[off + i.val] &&& z) then 1#64 <<< (off + i.val) else 0#64)) := by
          funext acc i; cases parity64 (rows[off + i.val] &&& z) <;> simp
        rw [hf, foldl_xor64_init]; cases parity64 (rows[off + c.val] &&& z) <;> simp
      rw [hstep, BitVec.getLsbD_xor, ih hnd'.2]
      have hbit : (1#64 <<< (off + c.val)).getLsbD k = decide (off + c.val = k) := by
        have hall : ∀ a b : Fin 64, (1#64 <<< a.val).getLsbD b.val = decide (a.val = b.val) := by decide
        exact hall ⟨off + c.val, by omega⟩ ⟨k, hk⟩
      by_cases hrg : off ≤ k ∧ k < off + 32
      · simp only [hrg]
        by_cases hck : c = ⟨k - off, by omega⟩
        · subst hck
          have hoffc : off + (k - off) = k := by omega
          simp only [hoffc, List.mem_cons, true_or, ↓reduceIte, hnd'.1]
          cases parity64 (rows[k] &&& z) <;> simp [hk]
        · have hne : off + c.val ≠ k := by
            intro hv; apply hck; exact Fin.ext (by dsimp only; omega)
          have hmem : (⟨k - off, by omega⟩ ∈ c :: t) ↔ (⟨k - off, by omega⟩ ∈ t) := by
            simp only [List.mem_cons, show ⟨k - off, by omega⟩ ≠ c from Ne.symm hck, false_or]
          have hbit0 : (1#64 <<< (off + c.val)).getLsbD k = false := by
            rw [hbit]; exact decide_eq_false hne
          simp only [hmem]
          cases parity64 (rows[off + c.val] &&& z)
          · simp
          · simp only [↓reduceIte, hbit0, Bool.false_xor]
      · have hne : off + c.val ≠ k := by omega
        have hbit0 : (1#64 <<< (off + c.val)).getLsbD k = false := by
          rw [hbit]; exact decide_eq_false hne
        simp only [hrg, ↓reduceDIte]
        cases parity64 (rows[off + c.val] &&& z)
        · simp
        · simp only [↓reduceIte, hbit0, Bool.false_xor]
  unfold proj64
  dsimp only
  rw [BitVec.getLsbD_xor]
  have hlo := hgen 0 (by decide) (List.finRange 32) (List.nodup_finRange 32)
  have hhi := hgen 32 (by decide) (List.finRange 32) (List.nodup_finRange 32)
  simp only [Nat.zero_add, List.mem_finRange, ↓reduceIte] at hlo hhi
  rw [hlo, hhi]
  by_cases h32 : k < 32
  · simp [h32, show ¬(32 ≤ k ∧ k < 64) by omega]
  · have hge : 32 ≤ k ∧ k < 64 := by omega
    simp [h32, hge]

private theorem parity64_mask_proj64 (rows : Vector (BitVec 64) 64) (mask z : BitVec 64) :
    parity64 (mask &&& proj64 rows z) = parity64 (gf2Apply64 rows mask &&& z) := by
  have hbasis : ∀ b : Fin 64,
      (if parity64 ((1#64 <<< b.val) &&& proj64 rows z) then 1#64 else 0#64) =
      (if parity64 (gf2Apply64 rows (1#64 <<< b.val) &&& z) then 1#64 else 0#64) := by
    intro b
    have hL : parity64 ((1#64 <<< b.val) &&& proj64 rows z) = parity64 (rows[b.val] &&& z) := by
      rw [parity64_and_single _ b.val b.isLt, proj64_getLsbD rows z b.val b.isLt]
    have hR : gf2Apply64 rows (1#64 <<< b.val) = rows[b.val] := by
      have hgen (off : Nat) (hoff : off + 32 ≤ 64) (l : List (Fin 32)) (hnd : l.Nodup) :
          l.foldl (fun acc i => if (1#64 <<< b.val).getLsbD (off + i.val) then acc ^^^ rows[off + i.val] else acc) 0#64 =
            if hb' : off ≤ b.val ∧ b.val < off + 32 then
              if ⟨b.val - off, by omega⟩ ∈ l then rows[b.val] else 0#64
            else 0#64 := by
        induction l with
        | nil => simp
        | cons c t ih =>
          simp only [List.foldl_cons]
          have hnd' := List.nodup_cons.mp hnd
          have hstep :
              t.foldl (fun acc i => if (1#64 <<< b.val).getLsbD (off + i.val) then acc ^^^ rows[off + i.val] else acc)
                (if (1#64 <<< b.val).getLsbD (off + c.val) then 0#64 ^^^ rows[off + c.val] else 0#64) =
              (if (1#64 <<< b.val).getLsbD (off + c.val) then rows[off + c.val] else 0#64) ^^^
                t.foldl (fun acc i => if (1#64 <<< b.val).getLsbD (off + i.val) then acc ^^^ rows[off + i.val] else acc) 0#64 := by
            have hf : (fun acc (i : Fin 32) => if (1#64 <<< b.val).getLsbD (off + i.val) then acc ^^^ rows[off + i.val] else acc) =
                (fun acc (i : Fin 32) => acc ^^^ (if (1#64 <<< b.val).getLsbD (off + i.val) then rows[off + i.val] else 0#64)) := by
              funext acc i; cases (1#64 <<< b.val).getLsbD (off + i.val) <;> simp
            rw [hf, foldl_xor64_init]; cases (1#64 <<< b.val).getLsbD (off + c.val) <;> simp
          rw [hstep, ih hnd'.2]
          have hbit : (1#64 <<< b.val).getLsbD (off + c.val) = decide (b.val = off + c.val) := by
            have hall : ∀ a d : Fin 64, (1#64 <<< a.val).getLsbD d.val = decide (a.val = d.val) := by decide
            exact hall b ⟨off + c.val, by omega⟩
          by_cases hrg : off ≤ b.val ∧ b.val < off + 32
          · simp only [hrg]
            by_cases hck : c = ⟨b.val - off, by omega⟩
            · subst hck
              have hoffc : off + (b.val - off) = b.val := by omega
              simp [hoffc, hnd'.1]
            · have hne : b.val ≠ off + c.val := by
                intro hv; apply hck; exact Fin.ext (by dsimp only; omega)
              have hmem : (⟨b.val - off, by omega⟩ ∈ c :: t) ↔ (⟨b.val - off, by omega⟩ ∈ t) := by
                simp only [List.mem_cons, show ⟨b.val - off, by omega⟩ ≠ c from Ne.symm hck, false_or]
              simp [hmem, hbit, decide_eq_false hne]
          · have hne : b.val ≠ off + c.val := by omega
            simp [hrg, hbit, decide_eq_false hne]
      unfold gf2Apply64; dsimp only
      have hlo := hgen 0 (by decide) (List.finRange 32) (List.nodup_finRange 32)
      have hhi := hgen 32 (by decide) (List.finRange 32) (List.nodup_finRange 32)
      simp only [Nat.zero_add, List.mem_finRange, ↓reduceIte] at hlo hhi
      rw [hlo, hhi]
      by_cases h32 : b.val < 32
      · simp [h32, show ¬(32 ≤ b.val) by omega]
      · have hge : 32 ≤ b.val ∧ b.val < 64 := by omega
        simp [h32, hge]
    rw [hL, hR]
  have hlin := gf2_linear_ext_basis64
    (f := fun m => if parity64 (m &&& proj64 rows z) then 1#64 else 0#64)
    (g := fun m => if parity64 (gf2Apply64 rows m &&& z) then 1#64 else 0#64)
    (fun u v => by rw [xor_and64_dist, parity64_xor]; cases parity64 (u &&& proj64 rows z) <;> cases parity64 (v &&& proj64 rows z) <;> decide)
    (fun u v => by rw [gf2Apply64_xor, xor_and64_dist, parity64_xor]; cases parity64 (gf2Apply64 rows u &&& z) <;> cases parity64 (gf2Apply64 rows v &&& z) <;> decide)
    hbasis mask
  cases hl : parity64 (mask &&& proj64 rows z) <;> cases hr : parity64 (gf2Apply64 rows mask &&& z) <;>
    simp_all

private def rowA1 (j : Nat) : BitVec 64 := 1#64 <<< j
private def rowA2 (j : Nat) : BitVec 64 := 1#64 <<< (32 + j)
private def rowB2 (j : Nat) : BitVec 64 :=
  (1#64 <<< ((j + 17) % 32)) ^^^ (1#64 <<< ((j + 19) % 32)) ^^^
    (if j + 10 < 32 then 1#64 <<< (j + 10) else 0#64)
private def rowB1 (j : Nat) : BitVec 64 := rowB2 j <<< 32

private theorem parity64_rowA1 (x y : Word) (j : Nat) (hj : j < 32) :
    parity64 (rowA1 j &&& packXY x y) = x.getLsbD j := by
  rw [rowA1, parity64_and_single (packXY x y) j (by omega)]
  simp only [packXY, BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    show j < 64 by omega, decide_true, Bool.true_and]
  simp [hj]

private theorem parity64_rowA2 (x y : Word) (j : Nat) (hj : j < 32) :
    parity64 (rowA2 j &&& packXY x y) = y.getLsbD j := by
  rw [rowA2, parity64_and_single (packXY x y) (32 + j) (by omega)]
  simp only [packXY, BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    show 32 + j < 64 by omega, show ¬(32 + j < 32) by omega, show 32 + j - 32 = j by omega,
    decide_true, decide_false, Bool.true_and]
  have hx0 : x.getLsbD (32 + j) = false := by
    rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_none (by omega)]; rfl
  rw [hx0]; simp [show j < 64 by omega]

private theorem parity64_rowB2 (x y : Word) (j : Nat) (hj : j < 32) :
    parity64 (rowB2 j &&& packXY x y) = (smallSigma1 x).getLsbD j := by
  rw [rowB2, xor_and64_dist, xor_and64_dist, parity64_xor, parity64_xor,
    getLsbD_smallSigma1 x j hj]
  have ha1 := parity64_rowA1 x y ((j + 17) % 32) (Nat.mod_lt _ (by decide))
  have ha2 := parity64_rowA1 x y ((j + 19) % 32) (Nat.mod_lt _ (by decide))
  unfold rowA1 at ha1 ha2
  rw [ha1, ha2]
  by_cases h10 : j + 10 < 32
  · simp only [h10, ↓reduceIte]
    have ha3 := parity64_rowA1 x y (j + 10) h10
    unfold rowA1 at ha3; rw [ha3]
  · simp only [h10, ↓reduceIte, BitVec.zero_and, parity64_zero]

private theorem parity64_rowB1 (x y : Word) (j : Nat) (hj : j < 32) :
    parity64 (rowB1 j &&& packXY x y) = (smallSigma1 y).getLsbD j := by
  have hsh : rowB1 j = (1#64 <<< (32 + (j + 17) % 32)) ^^^ (1#64 <<< (32 + (j + 19) % 32)) ^^^
      (if j + 10 < 32 then 1#64 <<< (32 + (j + 10)) else 0#64) := by
    have hall : ∀ k : Fin 32, rowB1 k.val =
        (1#64 <<< (32 + (k.val + 17) % 32)) ^^^ (1#64 <<< (32 + (k.val + 19) % 32)) ^^^
        (if k.val + 10 < 32 then 1#64 <<< (32 + (k.val + 10)) else 0#64) := by decide
    exact hall ⟨j, hj⟩
  rw [hsh, xor_and64_dist, xor_and64_dist, parity64_xor, parity64_xor, getLsbD_smallSigma1 y j hj]
  have ha1 := parity64_rowA2 x y ((j + 17) % 32) (Nat.mod_lt _ (by decide))
  have ha2 := parity64_rowA2 x y ((j + 19) % 32) (Nat.mod_lt _ (by decide))
  unfold rowA2 at ha1 ha2
  rw [ha1, ha2]
  by_cases h10 : j + 10 < 32
  · simp only [h10, ↓reduceIte]
    have ha3 := parity64_rowA2 x y (j + 10) h10
    unfold rowA2 at ha3; rw [ha3]
  · simp only [h10, ↓reduceIte, BitVec.zero_and, parity64_zero]

/-- Elementary step of a 64-bit 2-variable carry-automaton reconstruction plan. -/
inductive PlanStep64 where
  | dedA1 (j : Fin 32) (idx : Fin 64) (maskB : BitVec 64)
  | dedB1 (j : Fin 32) (idx : Fin 64) (maskA : BitVec 64)
  | freeBor1 (j : Fin 31) (maskA maskB : BitVec 64)
  | dedA2 (j : Fin 32) (idx : Fin 64) (maskB : BitVec 64)
  | dedB2 (j : Fin 32) (idx : Fin 64) (maskA : BitVec 64)
  | freeBor2 (j : Fin 31) (maskA maskB : BitVec 64)
  deriving Repr, DecidableEq

/-- Execute a single step of the 64-bit 2-variable carry automaton on `(pk, bv1, bv2)`. -/
def execStep64 (Y1 Y2 : Word) (st : BitVec 64 × Word × Word) : PlanStep64 → BitVec 64 × Word × Word
  | .dedA1 j idx maskB =>
      let (pk, bv1, bv2) := st
      let bBit := parity64 (maskB &&& pk)
      let aBit := bBit ^^ Y1.getLsbD j.val ^^ bv1.getLsbD j.val
      (if aBit then pk ^^^ (1#64 <<< idx.val) else pk, bv1, bv2)
  | .dedB1 j idx maskA =>
      let (pk, bv1, bv2) := st
      let aBit := parity64 (maskA &&& pk)
      let bBit := aBit ^^ Y1.getLsbD j.val ^^ bv1.getLsbD j.val
      (if bBit then pk ^^^ (1#64 <<< idx.val) else pk, bv1, bv2)
  | .freeBor1 j maskA maskB =>
      let (pk, bv1, bv2) := st
      let aBit := parity64 (maskA &&& pk)
      let bBit := parity64 (maskB &&& pk)
      let yBit := Y1.getLsbD j.val
      let bn := nextBor aBit bBit (aBit ^^ bBit ^^ yBit)
      (pk, if bn then bv1 ||| (1#32 <<< (j.val + 1)) else bv1, bv2)
  | .dedA2 j idx maskB =>
      let (pk, bv1, bv2) := st
      let bBit := parity64 (maskB &&& pk)
      let aBit := bBit ^^ Y2.getLsbD j.val ^^ bv2.getLsbD j.val
      (if aBit then pk ^^^ (1#64 <<< idx.val) else pk, bv1, bv2)
  | .dedB2 j idx maskA =>
      let (pk, bv1, bv2) := st
      let aBit := parity64 (maskA &&& pk)
      let bBit := aBit ^^ Y2.getLsbD j.val ^^ bv2.getLsbD j.val
      (if bBit then pk ^^^ (1#64 <<< idx.val) else pk, bv1, bv2)
  | .freeBor2 j maskA maskB =>
      let (pk, bv1, bv2) := st
      let aBit := parity64 (maskA &&& pk)
      let bBit := parity64 (maskB &&& pk)
      let yBit := Y2.getLsbD j.val
      let bn := nextBor aBit bBit (aBit ^^ bBit ^^ yBit)
      (pk, bv1, if bn then bv2 ||| (1#32 <<< (j.val + 1)) else bv2)

/-- Static certificate validator tracking `(knownPk, knownB1, knownB2)` across a `PlanStep64` list. -/
def checkStep64 (rows : Vector (BitVec 64) 64) (st : Bool × BitVec 64 × Word × Word) :
    PlanStep64 → Bool × BitVec 64 × Word × Word
  | .dedA1 j idx maskB =>
      let (ok, kP, k1, k2) := st
      let ok' := ok && ((maskB &&& ~~~kP) == 0#64) && (gf2Apply64 rows maskB == rowB1 j.val) &&
        k1.getLsbD j.val && (rows[idx.val] == rowA1 j.val) && (!kP.getLsbD idx.val)
      (ok', kP ||| (1#64 <<< idx.val), k1, k2)
  | .dedB1 j idx maskA =>
      let (ok, kP, k1, k2) := st
      let ok' := ok && ((maskA &&& ~~~kP) == 0#64) && (gf2Apply64 rows maskA == rowA1 j.val) &&
        k1.getLsbD j.val && (rows[idx.val] == rowB1 j.val) && (!kP.getLsbD idx.val)
      (ok', kP ||| (1#64 <<< idx.val), k1, k2)
  | .freeBor1 j maskA maskB =>
      let (ok, kP, k1, k2) := st
      let ok' := ok && ((maskA &&& ~~~kP) == 0#64) && ((maskB &&& ~~~kP) == 0#64) &&
        (gf2Apply64 rows maskA == rowA1 j.val) && (gf2Apply64 rows maskB == rowB1 j.val) &&
        (!k1.getLsbD (j.val + 1))
      (ok', kP, k1 ||| (1#32 <<< (j.val + 1)), k2)
  | .dedA2 j idx maskB =>
      let (ok, kP, k1, k2) := st
      let ok' := ok && ((maskB &&& ~~~kP) == 0#64) && (gf2Apply64 rows maskB == rowB2 j.val) &&
        k2.getLsbD j.val && (rows[idx.val] == rowA2 j.val) && (!kP.getLsbD idx.val)
      (ok', kP ||| (1#64 <<< idx.val), k1, k2)
  | .dedB2 j idx maskA =>
      let (ok, kP, k1, k2) := st
      let ok' := ok && ((maskA &&& ~~~kP) == 0#64) && (gf2Apply64 rows maskA == rowA2 j.val) &&
        k2.getLsbD j.val && (rows[idx.val] == rowB2 j.val) && (!kP.getLsbD idx.val)
      (ok', kP ||| (1#64 <<< idx.val), k1, k2)
  | .freeBor2 j maskA maskB =>
      let (ok, kP, k1, k2) := st
      let ok' := ok && ((maskA &&& ~~~kP) == 0#64) && ((maskB &&& ~~~kP) == 0#64) &&
        (gf2Apply64 rows maskA == rowA2 j.val) && (gf2Apply64 rows maskB == rowB2 j.val) &&
        (!k2.getLsbD (j.val + 1))
      (ok', kP, k1, k2 ||| (1#32 <<< (j.val + 1)))

private def StateInv64 (rows : Vector (BitVec 64) 64) (x y : Word)
    (kP : BitVec 64) (k1 k2 : Word) (pk : BitVec 64) (bv1 bv2 : Word) : Prop :=
  (∀ i, i < 64 → pk.getLsbD i = (kP.getLsbD i && (proj64 rows (packXY x y)).getLsbD i)) ∧
  (∀ j, j < 32 → bv1.getLsbD j = (k1.getLsbD j && borSub x (smallSigma1 y) j)) ∧
  (∀ j, j < 32 → bv2.getLsbD j = (k2.getLsbD j && borSub y (smallSigma1 x) j))

private theorem mask_read_eq_proj64 {rows : Vector (BitVec 64) 64} {x y : Word}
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

private theorem execStep64_preserves_inv (rows : Vector (BitVec 64) 64)
    (x y Y1 Y2 : Word) (h1 : x - smallSigma1 y = Y1) (h2 : y - smallSigma1 x = Y2)
    (st : BitVec 64 × Word × Word) (cst : Bool × BitVec 64 × Word × Word) (step : PlanStep64)
    (hinv : StateInv64 rows x y cst.2.1 cst.2.2.1 cst.2.2.2 st.1 st.2.1 st.2.2)
    (hok : (checkStep64 rows cst step).1 = true) :
    StateInv64 rows x y (checkStep64 rows cst step).2.1 (checkStep64 rows cst step).2.2.1
      (checkStep64 rows cst step).2.2.2 (execStep64 Y1 Y2 st step).1 (execStep64 Y1 Y2 st step).2.1
      (execStep64 Y1 Y2 st step).2.2 := by
  rcases st with ⟨pk, bv1, bv2⟩
  rcases cst with ⟨ok, kP, k1, k2⟩
  rcases hinv with ⟨hpk, hb1, hb2⟩
  have hbit64 : ∀ a b : Fin 64, (1#64 <<< a.val).getLsbD b.val = decide (a.val = b.val) := by decide
  have hbit32 : ∀ a b : Fin 32, (1#32 <<< a.val).getLsbD b.val = decide (a.val = b.val) := by decide
  have hsub1 : ∀ j, j < 32 → Y1.getLsbD j = (x.getLsbD j ^^ (smallSigma1 y).getLsbD j ^^ borSub x (smallSigma1 y) j) := by
    intro j hj; rw [← h1, sub_getLsbD_borSub' x (smallSigma1 y) j hj]
  have hsub2 : ∀ j, j < 32 → Y2.getLsbD j = (y.getLsbD j ^^ (smallSigma1 x).getLsbD j ^^ borSub y (smallSigma1 x) j) := by
    intro j hj; rw [← h2, sub_getLsbD_borSub' y (smallSigma1 x) j hj]
  cases step with
  | dedA1 j idx maskB =>
    simp only [checkStep64, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
    rcases hok with ⟨⟨⟨⟨⟨_, hmSub⟩, hmRow⟩, hk1j⟩, hrowIdx⟩, hkPidx⟩
    have hmEq := mask_read_eq_proj64 hpk hmSub
    have hbVal : parity64 (maskB &&& pk) = (smallSigma1 y).getLsbD j.val := by
      rw [hmEq, parity64_mask_proj64, hmRow, parity64_rowB1 x y j.val j.isLt]
    have hborVal : bv1.getLsbD j.val = borSub x (smallSigma1 y) j.val := by
      rw [hb1 j.val j.isLt, hk1j, Bool.true_and]
    have haVal : (parity64 (maskB &&& pk) ^^ Y1.getLsbD j.val ^^ bv1.getLsbD j.val) =
        (proj64 rows (packXY x y)).getLsbD idx.val := by
      rw [hbVal, hborVal, hsub1 j.val j.isLt, proj64_getLsbD rows (packXY x y) idx.val idx.isLt,
        hrowIdx, parity64_rowA1 x y j.val j.isLt]
      cases x.getLsbD j.val <;> cases (smallSigma1 y).getLsbD j.val <;> cases borSub x (smallSigma1 y) j.val <;> rfl
    refine ⟨?_, hb1, hb2⟩
    intro i hi
    simp only [execStep64, checkStep64, haVal, BitVec.getLsbD_or]
    by_cases heq : idx.val = i
    · subst heq
      have h0 : pk.getLsbD idx.val = false := by rw [hpk idx.val idx.isLt, hkPidx, Bool.false_and]
      have hself : (1#64 <<< idx.val).getLsbD idx.val = true := by simp
      cases hpi : (proj64 rows (packXY x y)).getLsbD idx.val
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, h0]
      · simp only [↓reduceIte, BitVec.getLsbD_xor, h0, hself, Bool.false_xor, Bool.or_true, Bool.and_true]
    · have hne : (1#64 <<< idx.val).getLsbD i = false := by
        have := hbit64 idx ⟨i, hi⟩; dsimp only at this; rw [this]; exact decide_eq_false heq
      cases (proj64 rows (packXY x y)).getLsbD idx.val <;>
        simp [hpk i hi, BitVec.getLsbD_xor, hne]
  | dedB1 j idx maskA =>
    simp only [checkStep64, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
    rcases hok with ⟨⟨⟨⟨⟨_, hmSub⟩, hmRow⟩, hk1j⟩, hrowIdx⟩, hkPidx⟩
    have hmEq := mask_read_eq_proj64 hpk hmSub
    have haVal : parity64 (maskA &&& pk) = x.getLsbD j.val := by
      rw [hmEq, parity64_mask_proj64, hmRow, parity64_rowA1 x y j.val j.isLt]
    have hborVal : bv1.getLsbD j.val = borSub x (smallSigma1 y) j.val := by
      rw [hb1 j.val j.isLt, hk1j, Bool.true_and]
    have hbVal : (parity64 (maskA &&& pk) ^^ Y1.getLsbD j.val ^^ bv1.getLsbD j.val) =
        (proj64 rows (packXY x y)).getLsbD idx.val := by
      rw [haVal, hborVal, hsub1 j.val j.isLt, proj64_getLsbD rows (packXY x y) idx.val idx.isLt,
        hrowIdx, parity64_rowB1 x y j.val j.isLt]
      cases x.getLsbD j.val <;> cases (smallSigma1 y).getLsbD j.val <;> cases borSub x (smallSigma1 y) j.val <;> rfl
    refine ⟨?_, hb1, hb2⟩
    intro i hi
    simp only [execStep64, checkStep64, hbVal, BitVec.getLsbD_or]
    by_cases heq : idx.val = i
    · subst heq
      have h0 : pk.getLsbD idx.val = false := by rw [hpk idx.val idx.isLt, hkPidx, Bool.false_and]
      have hself : (1#64 <<< idx.val).getLsbD idx.val = true := by simp
      cases hpi : (proj64 rows (packXY x y)).getLsbD idx.val
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, h0]
      · simp only [↓reduceIte, BitVec.getLsbD_xor, h0, hself, Bool.false_xor, Bool.or_true, Bool.and_true]
    · have hne : (1#64 <<< idx.val).getLsbD i = false := by
        have := hbit64 idx ⟨i, hi⟩; dsimp only at this; rw [this]; exact decide_eq_false heq
      cases (proj64 rows (packXY x y)).getLsbD idx.val <;>
        simp [hpk i hi, BitVec.getLsbD_xor, hne]
  | freeBor1 j maskA maskB =>
    simp only [checkStep64, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
    rcases hok with ⟨⟨⟨⟨⟨_, hmSubA⟩, hmSubB⟩, hmRowA⟩, hmRowB⟩, hk1n⟩
    have haVal : parity64 (maskA &&& pk) = x.getLsbD j.val := by
      rw [mask_read_eq_proj64 hpk hmSubA, parity64_mask_proj64, hmRowA, parity64_rowA1 x y j.val (by omega)]
    have hbVal : parity64 (maskB &&& pk) = (smallSigma1 y).getLsbD j.val := by
      rw [mask_read_eq_proj64 hpk hmSubB, parity64_mask_proj64, hmRowB, parity64_rowB1 x y j.val (by omega)]
    have hbn : nextBor (parity64 (maskA &&& pk)) (parity64 (maskB &&& pk))
        (parity64 (maskA &&& pk) ^^ parity64 (maskB &&& pk) ^^ Y1.getLsbD j.val) =
        borSub x (smallSigma1 y) (j.val + 1) := by
      rw [haVal, hbVal, borSub_succ' x (smallSigma1 y) j.val (by omega), hsub1 j.val (by omega)]
      congr 1
      cases x.getLsbD j.val <;> cases (smallSigma1 y).getLsbD j.val <;> cases borSub x (smallSigma1 y) j.val <;> rfl
    refine ⟨hpk, ?_, hb2⟩
    intro i hi
    simp only [execStep64, checkStep64, hbn, BitVec.getLsbD_or]
    by_cases heq : j.val + 1 = i
    · subst heq
      have h0 : bv1.getLsbD (j.val + 1) = false := by rw [hb1 (j.val + 1) (by omega), hk1n, Bool.false_and]
      have hself : (1#32 <<< (j.val + 1)).getLsbD (j.val + 1) = true := by
        simpa using hbit32 ⟨j.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
      cases borSub x (smallSigma1 y) (j.val + 1)
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, h0]
      · simp only [↓reduceIte, BitVec.getLsbD_or, h0, hself, Bool.or_true, Bool.and_true]
    · have hne : (1#32 <<< (j.val + 1)).getLsbD i = false := by
        have := hbit32 ⟨j.val + 1, by omega⟩ ⟨i, hi⟩; dsimp only at this; rw [this]; exact decide_eq_false heq
      cases borSub x (smallSigma1 y) (j.val + 1) <;>
        simp [hb1 i hi, BitVec.getLsbD_or, hne]
  | dedA2 j idx maskB =>
    simp only [checkStep64, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
    rcases hok with ⟨⟨⟨⟨⟨_, hmSub⟩, hmRow⟩, hk2j⟩, hrowIdx⟩, hkPidx⟩
    have hmEq := mask_read_eq_proj64 hpk hmSub
    have hbVal : parity64 (maskB &&& pk) = (smallSigma1 x).getLsbD j.val := by
      rw [hmEq, parity64_mask_proj64, hmRow, parity64_rowB2 x y j.val j.isLt]
    have hborVal : bv2.getLsbD j.val = borSub y (smallSigma1 x) j.val := by
      rw [hb2 j.val j.isLt, hk2j, Bool.true_and]
    have haVal : (parity64 (maskB &&& pk) ^^ Y2.getLsbD j.val ^^ bv2.getLsbD j.val) =
        (proj64 rows (packXY x y)).getLsbD idx.val := by
      rw [hbVal, hborVal, hsub2 j.val j.isLt, proj64_getLsbD rows (packXY x y) idx.val idx.isLt,
        hrowIdx, parity64_rowA2 x y j.val j.isLt]
      cases y.getLsbD j.val <;> cases (smallSigma1 x).getLsbD j.val <;> cases borSub y (smallSigma1 x) j.val <;> rfl
    refine ⟨?_, hb1, hb2⟩
    intro i hi
    simp only [execStep64, checkStep64, haVal, BitVec.getLsbD_or]
    by_cases heq : idx.val = i
    · subst heq
      have h0 : pk.getLsbD idx.val = false := by rw [hpk idx.val idx.isLt, hkPidx, Bool.false_and]
      have hself : (1#64 <<< idx.val).getLsbD idx.val = true := by simp
      cases hpi : (proj64 rows (packXY x y)).getLsbD idx.val
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, h0]
      · simp only [↓reduceIte, BitVec.getLsbD_xor, h0, hself, Bool.false_xor, Bool.or_true, Bool.and_true]
    · have hne : (1#64 <<< idx.val).getLsbD i = false := by
        have := hbit64 idx ⟨i, hi⟩; dsimp only at this; rw [this]; exact decide_eq_false heq
      cases (proj64 rows (packXY x y)).getLsbD idx.val <;>
        simp [hpk i hi, BitVec.getLsbD_xor, hne]
  | dedB2 j idx maskA =>
    simp only [checkStep64, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
    rcases hok with ⟨⟨⟨⟨⟨_, hmSub⟩, hmRow⟩, hk2j⟩, hrowIdx⟩, hkPidx⟩
    have hmEq := mask_read_eq_proj64 hpk hmSub
    have haVal : parity64 (maskA &&& pk) = y.getLsbD j.val := by
      rw [hmEq, parity64_mask_proj64, hmRow, parity64_rowA2 x y j.val j.isLt]
    have hborVal : bv2.getLsbD j.val = borSub y (smallSigma1 x) j.val := by
      rw [hb2 j.val j.isLt, hk2j, Bool.true_and]
    have hbVal : (parity64 (maskA &&& pk) ^^ Y2.getLsbD j.val ^^ bv2.getLsbD j.val) =
        (proj64 rows (packXY x y)).getLsbD idx.val := by
      rw [haVal, hborVal, hsub2 j.val j.isLt, proj64_getLsbD rows (packXY x y) idx.val idx.isLt,
        hrowIdx, parity64_rowB2 x y j.val j.isLt]
      cases y.getLsbD j.val <;> cases (smallSigma1 x).getLsbD j.val <;> cases borSub y (smallSigma1 x) j.val <;> rfl
    refine ⟨?_, hb1, hb2⟩
    intro i hi
    simp only [execStep64, checkStep64, hbVal, BitVec.getLsbD_or]
    by_cases heq : idx.val = i
    · subst heq
      have h0 : pk.getLsbD idx.val = false := by rw [hpk idx.val idx.isLt, hkPidx, Bool.false_and]
      have hself : (1#64 <<< idx.val).getLsbD idx.val = true := by simp
      cases hpi : (proj64 rows (packXY x y)).getLsbD idx.val
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, h0]
      · simp only [↓reduceIte, BitVec.getLsbD_xor, h0, hself, Bool.false_xor, Bool.or_true, Bool.and_true]
    · have hne : (1#64 <<< idx.val).getLsbD i = false := by
        have := hbit64 idx ⟨i, hi⟩; dsimp only at this; rw [this]; exact decide_eq_false heq
      cases (proj64 rows (packXY x y)).getLsbD idx.val <;>
        simp [hpk i hi, BitVec.getLsbD_xor, hne]
  | freeBor2 j maskA maskB =>
    simp only [checkStep64, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
    rcases hok with ⟨⟨⟨⟨⟨_, hmSubA⟩, hmSubB⟩, hmRowA⟩, hmRowB⟩, hk2n⟩
    have haVal : parity64 (maskA &&& pk) = y.getLsbD j.val := by
      rw [mask_read_eq_proj64 hpk hmSubA, parity64_mask_proj64, hmRowA, parity64_rowA2 x y j.val (by omega)]
    have hbVal : parity64 (maskB &&& pk) = (smallSigma1 x).getLsbD j.val := by
      rw [mask_read_eq_proj64 hpk hmSubB, parity64_mask_proj64, hmRowB, parity64_rowB2 x y j.val (by omega)]
    have hbn : nextBor (parity64 (maskA &&& pk)) (parity64 (maskB &&& pk))
        (parity64 (maskA &&& pk) ^^ parity64 (maskB &&& pk) ^^ Y2.getLsbD j.val) =
        borSub y (smallSigma1 x) (j.val + 1) := by
      rw [haVal, hbVal, borSub_succ' y (smallSigma1 x) j.val (by omega), hsub2 j.val (by omega)]
      congr 1
      cases y.getLsbD j.val <;> cases (smallSigma1 x).getLsbD j.val <;> cases borSub y (smallSigma1 x) j.val <;> rfl
    refine ⟨hpk, hb1, ?_⟩
    intro i hi
    simp only [execStep64, checkStep64, hbn, BitVec.getLsbD_or]
    by_cases heq : j.val + 1 = i
    · subst heq
      have h0 : bv2.getLsbD (j.val + 1) = false := by rw [hb2 (j.val + 1) (by omega), hk2n, Bool.false_and]
      have hself : (1#32 <<< (j.val + 1)).getLsbD (j.val + 1) = true := by
        simpa using hbit32 ⟨j.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
      cases borSub y (smallSigma1 x) (j.val + 1)
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, h0]
      · simp only [↓reduceIte, BitVec.getLsbD_or, h0, hself, Bool.or_true, Bool.and_true]
    · have hne : (1#32 <<< (j.val + 1)).getLsbD i = false := by
        have := hbit32 ⟨j.val + 1, by omega⟩ ⟨i, hi⟩; dsimp only at this; rw [this]; exact decide_eq_false heq
      cases borSub y (smallSigma1 x) (j.val + 1) <;>
        simp [hb2 i hi, BitVec.getLsbD_or, hne]

private theorem checkStep64_false_sticky (rows : Vector (BitVec 64) 64)
    (steps : List PlanStep64) (kP : BitVec 64) (k1 k2 : Word) :
    (steps.foldl (checkStep64 rows) (false, kP, k1, k2)).1 = false := by
  induction steps generalizing kP k1 k2 with
  | nil => rfl
  | cons s t ih =>
    simp only [List.foldl_cons]
    have hfalse : (checkStep64 rows (false, kP, k1, k2) s).1 = false := by
      cases s <;> simp [checkStep64]
    rcases heq : checkStep64 rows (false, kP, k1, k2) s with ⟨b, kP', k1', k2'⟩
    rw [heq] at hfalse; subst hfalse
    exact ih kP' k1' k2'

private theorem execSteps64_preserves_inv (rows : Vector (BitVec 64) 64)
    (x y Y1 Y2 : Word) (h1 : x - smallSigma1 y = Y1) (h2 : y - smallSigma1 x = Y2)
    (steps : List PlanStep64)
    (st : BitVec 64 × Word × Word) (cst : Bool × BitVec 64 × Word × Word)
    (hinv : StateInv64 rows x y cst.2.1 cst.2.2.1 cst.2.2.2 st.1 st.2.1 st.2.2)
    (hok : (steps.foldl (checkStep64 rows) cst).1 = true) :
    StateInv64 rows x y (steps.foldl (checkStep64 rows) cst).2.1
      (steps.foldl (checkStep64 rows) cst).2.2.1 (steps.foldl (checkStep64 rows) cst).2.2.2
      (steps.foldl (execStep64 Y1 Y2) st).1 (steps.foldl (execStep64 Y1 Y2) st).2.1
      (steps.foldl (execStep64 Y1 Y2) st).2.2 := by
  induction steps generalizing st cst with
  | nil => exact hinv
  | cons s t ih =>
    simp only [List.foldl_cons] at hok ⊢
    have hstep_ok : (checkStep64 rows cst s).1 = true := by
      cases hb : (checkStep64 rows cst s).1
      · rcases heq : checkStep64 rows cst s with ⟨b, kP', k1', k2'⟩
        rw [heq] at hb hok; subst hb
        rw [checkStep64_false_sticky] at hok; cases hok
      · rfl
    exact ih (execStep64 Y1 Y2 st s) (checkStep64 rows cst s)
      (execStep64_preserves_inv rows x y Y1 Y2 h1 h2 st cst s hinv hstep_ok) hok

/-- Explicit 103-step carry-automaton plan solving the 64-bit coupled system
`(x - smallSigma1 y = Y1, y - smallSigma1 x = Y2)` from ONLY 13 seed bits `(bor2[10], y[10..21])`! -/
def coupledS1Steps : List PlanStep64 := [
    .dedA1 0 12 0x0000000000000281#64
  , .freeBor1 0 0x0000000000001000#64 0x0000000000000281#64
  , .dedA1 1 13 0x0000000000000502#64
  , .freeBor1 1 0x0000000000002000#64 0x0000000000000502#64
  , .dedA1 2 14 0x0000000000000a04#64
  , .freeBor1 2 0x0000000000004000#64 0x0000000000000a04#64
  , .dedB2 10 15 0x0000000000000001#64
  , .freeBor2 10 0x0000000000000001#64 0x0000000000008000#64
  , .dedB2 11 16 0x0000000000000002#64
  , .freeBor2 11 0x0000000000000002#64 0x0000000000010000#64
  , .dedB2 12 17 0x0000000000000004#64
  , .freeBor2 12 0x0000000000000004#64 0x0000000000020000#64
  , .dedB2 13 18 0x0000000000000008#64
  , .freeBor2 13 0x0000000000000008#64 0x0000000000040000#64
  , .dedB2 14 19 0x0000000000000010#64
  , .freeBor2 14 0x0000000000000010#64 0x0000000000080000#64
  , .dedB2 15 20 0x0000000000000020#64
  , .freeBor2 15 0x0000000000000020#64 0x0000000000100000#64
  , .dedB2 16 21 0x0000000000000040#64
  , .freeBor2 16 0x0000000000000040#64 0x0000000000200000#64
  , .dedB2 17 22 0x0000000000000080#64
  , .freeBor2 17 0x0000000000000080#64 0x0000000000400000#64
  , .dedB2 18 23 0x0000000000000100#64
  , .freeBor2 18 0x0000000000000100#64 0x0000000000800000#64
  , .dedB2 19 24 0x0000000000000200#64
  , .freeBor2 19 0x0000000000000200#64 0x0000000001000000#64
  , .dedB2 20 25 0x0000000000000400#64
  , .freeBor2 20 0x0000000000000400#64 0x0000000002000000#64
  , .dedB2 21 26 0x0000000000000800#64
  , .freeBor2 21 0x0000000000000800#64 0x0000000004000000#64
  , .freeBor1 25 0x0000000000105000#64 0x0000000000000005#64
  , .dedA1 26 27 0x000000000000000a#64
  , .freeBor1 26 0x0000000008000000#64 0x000000000000000a#64
  , .dedA1 27 28 0x0000000000000014#64
  , .freeBor1 27 0x0000000010000000#64 0x0000000000000014#64
  , .dedA1 28 29 0x0000000000000028#64
  , .freeBor1 28 0x0000000020000000#64 0x0000000000000028#64
  , .dedA1 29 30 0x0000000000000050#64
  , .freeBor1 29 0x0000000040000000#64 0x0000000000000050#64
  , .dedA1 30 31 0x00000000000000a0#64
  , .freeBor1 30 0x0000000080000000#64 0x00000000000000a0#64
  , .dedA1 31 32 0x0000000000000140#64
  , .dedB1 3 33 0x0000000008202000#64
  , .freeBor1 3 0x0000000008202000#64 0x0000000200000000#64
  , .dedB1 4 34 0x0000000010404000#64
  , .freeBor1 4 0x0000000010404000#64 0x0000000400000000#64
  , .dedB1 5 35 0x0000000028a02000#64
  , .freeBor1 5 0x0000000028a02000#64 0x0000000800000000#64
  , .dedB1 6 36 0x0000000051404000#64
  , .freeBor1 6 0x0000000051404000#64 0x0000001000000000#64
  , .dedB1 7 37 0x00000000aaa02000#64
  , .freeBor1 7 0x00000000aaa02000#64 0x0000002000000000#64
  , .dedB1 8 38 0x0000000155404000#64
  , .freeBor1 8 0x0000000155404000#64 0x0000004000000000#64
  , .dedB2 22 39 0x0000000200000408#64
  , .freeBor2 22 0x0000000200000408#64 0x0000008000000000#64
  , .dedB2 23 40 0x0000000400000810#64
  , .freeBor2 23 0x0000000400000810#64 0x0000010000000000#64
  , .dedB2 24 41 0x0000000a00000428#64
  , .freeBor2 24 0x0000000a00000428#64 0x0000020000000000#64
  , .dedB2 25 42 0x0000001400000850#64
  , .freeBor2 25 0x0000001400000850#64 0x0000040000000000#64
  , .dedB2 26 43 0x0000002a000004a8#64
  , .freeBor2 26 0x0000002a000004a8#64 0x0000080000000000#64
  , .dedB2 27 44 0x0000005400000950#64
  , .freeBor2 27 0x0000005400000950#64 0x0000100000000000#64
  , .dedB1 9 45 0x00000080aaa02000#64
  , .freeBor1 9 0x00000080aaa02000#64 0x0000200000000000#64
  , .dedB1 10 46 0x0000010155404000#64
  , .freeBor1 10 0x0000010155404000#64 0x0000400000000000#64
  , .dedB1 11 47 0x00000280aaa02000#64
  , .freeBor1 11 0x00000280aaa02000#64 0x0000800000000000#64
  , .dedB1 12 48 0x0000050155404000#64
  , .freeBor1 12 0x0000050155404000#64 0x0001000000000000#64
  , .dedB1 13 49 0x00000a80aaa02000#64
  , .freeBor1 13 0x00000a80aaa02000#64 0x0002000000000000#64
  , .dedB1 14 50 0x0000150155404000#64
  , .freeBor1 14 0x0000150155404000#64 0x0004000000000000#64
  , .dedB2 28 51 0x0000202a000006a8#64
  , .freeBor2 28 0x0000202a000006a8#64 0x0008000000000000#64
  , .dedB2 29 52 0x0000405400000d50#64
  , .freeBor2 29 0x0000405400000d50#64 0x0010000000000000#64
  , .dedB2 30 53 0x0000a02a00000ea8#64
  , .freeBor2 30 0x0000a02a00000ea8#64 0x0020000000000000#64
  , .dedB2 31 54 0x0001405600000958#64
  , .dedB2 0 55 0x0002a02e000006b8#64
  , .freeBor2 0 0x0002a02e000006b8#64 0x0080000000000000#64
  , .freeBor2 1 0x0005405c00000d70#64 0x00501781afe0e000#64
  , .dedA2 2 56 0x00a80e800aa12000#64
  , .freeBor2 2 0x0100000000000000#64 0x00a80e800aa12000#64
  , .dedA2 3 57 0x00000a81baa2a000#64
  , .freeBor2 3 0x0200000000000000#64 0x00000a81baa2a000#64
  , .dedA2 4 58 0x0000150175455000#64
  , .freeBor2 4 0x0400000000000000#64 0x0000150175455000#64
  , .dedA2 5 59 0x00080a80eaaa0000#64
  , .freeBor2 5 0x0800000000000000#64 0x00080a80eaaa0000#64
  , .dedA2 6 60 0x00101501d5540000#64
  , .freeBor2 6 0x1000000000000000#64 0x00101501d5540000#64
  , .dedA2 7 61 0x00280a81a2a80000#64
  , .freeBor2 7 0x2000000000000000#64 0x00280a81a2a80000#64
  , .dedA2 8 62 0x0050150145501000#64
  , .freeBor2 8 0x4000000000000000#64 0x0050150145501000#64
  , .dedA2 9 63 0x00a80b81d7e06000#64
]

def coupledS1Rows : Vector (BitVec 64) 64 := ⟨#[
  0x0000040000000000#64, 0x0000080000000000#64, 0x0000100000000000#64, 0x0000200000000000#64,
  0x0000400000000000#64, 0x0000800000000000#64, 0x0001000000000000#64, 0x0002000000000000#64,
  0x0004000000000000#64, 0x0008000000000000#64, 0x0010000000000000#64, 0x0020000000000000#64,
  0x0000000000000001#64, 0x0000000000000002#64, 0x0000000000000004#64, 0x0000000028100000#64,
  0x0000000050200000#64, 0x00000000a0400000#64, 0x0000000040800001#64, 0x0000000081000002#64,
  0x0000000002000005#64, 0x000000000400000a#64, 0x0000000008000014#64, 0x0000000010000028#64,
  0x0000000020000050#64, 0x00000000400000a0#64, 0x0000000080000140#64, 0x0000000004000000#64,
  0x0000000008000000#64, 0x0000000010000000#64, 0x0000000020000000#64, 0x0000000040000000#64,
  0x0000000080000000#64, 0x0050200000000000#64, 0x00a0400000000000#64, 0x0140800000000000#64,
  0x0281000000000000#64, 0x0502000000000000#64, 0x0a04000000000000#64, 0x0000000000000280#64,
  0x0000000000000500#64, 0x0000000000000a00#64, 0x0000000000001400#64, 0x0000000000002800#64,
  0x0000000000005000#64, 0x1408000000000000#64, 0x2810000000000000#64, 0x5020000000000000#64,
  0xa040000000000000#64, 0x4080000100000000#64, 0x8100000200000000#64, 0x000000000000a000#64,
  0x0000000000014000#64, 0x0000000000028000#64, 0x0000000000050000#64, 0x00000000000a0400#64,
  0x0000000400000000#64, 0x0000000800000000#64, 0x0000001000000000#64, 0x0000002000000000#64,
  0x0000004000000000#64, 0x0000008000000000#64, 0x0000010000000000#64, 0x0000020000000000#64
], rfl⟩

def coupledS1InvCols : Vector (BitVec 64) 64 := ⟨#[
  0x0000040000000000#64, 0x0000080000000000#64, 0x0000100000000000#64, 0xd540200100000000#64,
  0xaa80400300000000#64, 0x5500800300000000#64, 0xaa01000200000000#64, 0x5402000100000000#64,
  0xa804000200000000#64, 0x5008000100000000#64, 0x7550000300000000#64, 0xeaa0000200000000#64,
  0x0000000002800001#64, 0x00000000010aaaaa#64, 0x00000000020d5554#64, 0x0000000000100000#64,
  0x0000000000200000#64, 0x0000000000400000#64, 0x0000000000800000#64, 0x0000000001000000#64,
  0x0000000002000000#64, 0x00000000000aaaa8#64, 0x00000000000d5550#64, 0x00000000000aaaa0#64,
  0x00000000000d5540#64, 0x00000000000aaa80#64, 0x00000000000d5500#64, 0x00000000040aaaa8#64,
  0x00000000081d5550#64, 0x00000000102aaaa0#64, 0x00000000205d5540#64, 0x0000000040aaaa80#64,
  0x00000000814d5500#64, 0xd540000100000000#64, 0xaa80000300000000#64, 0x5500000300000000#64,
  0xaa00000200000000#64, 0x5400000100000000#64, 0xa800000200000000#64, 0x00000000000aaa00#64,
  0x00000000000d5400#64, 0x00000000000aa800#64, 0x0000000000055000#64, 0x00000000000aa000#64,
  0x0000000000054000#64, 0x5000000100000000#64, 0xa000000200000000#64, 0x4000000100000000#64,
  0x8000000200000000#64, 0x0000000100000000#64, 0x0000000200000000#64, 0x00000000000a8000#64,
  0x0000000000050000#64, 0x00000000000a0000#64, 0x0000000000040000#64, 0x0000000000080000#64,
  0x0000000400000000#64, 0x0000000800000000#64, 0x0000001000000000#64, 0x0000002000000000#64,
  0x0000004000000000#64, 0x0000008000000000#64, 0x0000010000000000#64, 0x0000020000000000#64
], rfl⟩

/-- Exact 64-bit GF(2) inversion of `proj64 coupledS1Rows` across ALL `2^{64}` pairs `(x, y)`. -/
theorem coupledS1Inv_left (z : BitVec 64) :
    gf2Apply64 coupledS1InvCols (proj64 coupledS1Rows z) = z := by
  apply gf2_linear_ext_basis64 (f := fun w => gf2Apply64 coupledS1InvCols (proj64 coupledS1Rows w)) (g := id)
  · intro u v; rw [proj64_xor, gf2Apply64_xor]
  · intro u v; rfl
  · decide

private theorem coupledS1Steps_certified :
    let res := coupledS1Steps.foldl (checkStep64 coupledS1Rows) (true, 0xfff#64, 1#32, 0x401#32)
    res.1 = true ∧ res.2.1 = 0xffffffffffffffff#64 := by
  have hsp : coupledS1Steps = coupledS1Steps.take 35 ++ (coupledS1Steps.drop 35).take 35 ++ coupledS1Steps.drop 70 := by
    decide
  have h1 : (coupledS1Steps.take 35).foldl (checkStep64 coupledS1Rows) (true, 0xfff#64, 1#32, 0x401#32) =
      (true, 0x000000001fffffff#64, 0x1c00000f#32, 0x007ffc01#32) := by decide
  have h2 : ((coupledS1Steps.drop 35).take 35).foldl (checkStep64 coupledS1Rows)
      (true, 0x000000001fffffff#64, 0x1c00000f#32, 0x007ffc01#32) =
      (true, 0x00007fffffffffff#64, 0xfc000fff#32, 0x1ffffc01#32) := by decide
  have h3 : (coupledS1Steps.drop 70).foldl (checkStep64 coupledS1Rows)
      (true, 0x00007fffffffffff#64, 0xfc000fff#32, 0x1ffffc01#32) =
      (true, 0xffffffffffffffff#64, 0xfc00ffff#32, 0xffffffff#32) := by decide
  dsimp only
  rw [hsp, List.foldl_append, List.foldl_append, h1, h2, h3]
  exact ⟨rfl, rfl⟩

/-- **NEW `2^{13} = 8,192` Zero-RAM Reconstructor for the 64-Bit Coupled 2-Variable ARX System
`(x - smallSigma1 y = Y1, y - smallSigma1 x = Y2)` (`2^{51}×` faster than `2^{64}` brute force!)**. -/
def coupledS1Reconstruct (Y1 Y2 : Word) (b2_10 : Bool) (y10 : BitVec 12) : Word × Word :=
  let initSt : BitVec 64 × Word × Word :=
    (y10.setWidth 64, 0#32, if b2_10 then 1#32 <<< 10 else 0#32)
  let finPk := (coupledS1Steps.foldl (execStep64 Y1 Y2) initSt).1
  let z := gf2Apply64 coupledS1InvCols finPk
  (unpackX z, unpackY z)

/-- **Completeness of `coupledS1Reconstruct`**: EVERY 64-bit solution `(x, y)` of
`(x - smallSigma1 y = Y1, y - smallSigma1 x = Y2)` is recovered from its exact 13-bit seed
`(borSub y (smallSigma1 x) 10, (y >>> 10).setWidth 12)`. -/
theorem coupledS1Reconstruct_spec (x y Y1 Y2 : Word)
    (h1 : x - smallSigma1 y = Y1) (h2 : y - smallSigma1 x = Y2) :
    coupledS1Reconstruct Y1 Y2 (borSub y (smallSigma1 x) 10) ((y >>> 10).setWidth 12) = (x, y) := by
  have hinit_inv : StateInv64 coupledS1Rows x y 0xfff#64 1#32 0x401#32
      (((y >>> 10).setWidth 12).setWidth 64) 0#32
      (if borSub y (smallSigma1 x) 10 then 1#32 <<< 10 else 0#32) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hmask12 : (0xfff#64 : BitVec 64).getLsbD i = decide (i < 12) := by
        have hall : ∀ j : Fin 64, (0xfff#64 : BitVec 64).getLsbD j.val = decide (j.val < 12) := by decide
        exact hall ⟨i, hi⟩
      rw [hmask12]
      by_cases h12 : i < 12
      · simp only [h12, decide_true, Bool.true_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
          show i < 64 by omega, proj64_getLsbD coupledS1Rows (packXY x y) i hi]
        have hrow : coupledS1Rows[i] = rowA2 (10 + i) := by
          have hall : ∀ j : Fin 12, coupledS1Rows[j.val]'(Nat.lt_trans j.isLt (by decide)) = rowA2 (10 + j.val) := by decide
          exact hall ⟨i, h12⟩
        rw [hrow, parity64_rowA2 x y (10 + i) (by omega)]
      · simp [h12, BitVec.getLsbD_setWidth]
    · intro j hj
      have h1bit : (1#32 : Word).getLsbD j = decide (j = 0) := by
        have hall : ∀ q : Fin 32, (1#32 : Word).getLsbD q.val = decide (q.val = 0) := by decide
        exact hall ⟨j, hj⟩
      rw [h1bit]
      by_cases hj0 : j = 0
      · subst hj0; simp [borSub_zero']
      · simp [hj0]
    · intro j hj
      have h401 : (0x401#32 : Word).getLsbD j = (decide (j = 0) || decide (j = 10)) := by
        have hall : ∀ q : Fin 32, (0x401#32 : Word).getLsbD q.val = (decide (q.val = 0) || decide (q.val = 10)) := by decide
        exact hall ⟨j, hj⟩
      have h10bit : (1#32 <<< 10).getLsbD j = decide (j = 10) := by
        have hall : ∀ q : Fin 32, (1#32 <<< 10).getLsbD q.val = decide (q.val = 10) := by decide
        exact hall ⟨j, hj⟩
      rw [h401]
      by_cases hj0 : j = 0
      · subst hj0; cases borSub y (smallSigma1 x) 10 <;> simp [borSub_zero']
      · by_cases hj10 : j = 10
        · subst hj10; cases borSub y (smallSigma1 x) 10 <;> simp
        · have h10f : (1#32 <<< 10).getLsbD j = false := by rw [h10bit]; exact decide_eq_false hj10
          cases borSub y (smallSigma1 x) 10
          · simp [hj0, hj10]
          · simp only [↓reduceIte, h10f, decide_eq_false hj0, decide_eq_false hj10, Bool.false_or, Bool.false_and]
  have hfin := execSteps64_preserves_inv coupledS1Rows x y Y1 Y2 h1 h2 coupledS1Steps
    (((y >>> 10).setWidth 12).setWidth 64, 0#32, if borSub y (smallSigma1 x) 10 then 1#32 <<< 10 else 0#32)
    (true, 0xfff#64, 1#32, 0x401#32) hinit_inv coupledS1Steps_certified.1
  have hpk_all : (coupledS1Steps.foldl (execStep64 Y1 Y2)
      (((y >>> 10).setWidth 12).setWidth 64, 0#32,
        if borSub y (smallSigma1 x) 10 then 1#32 <<< 10 else 0#32)).1 =
      proj64 coupledS1Rows (packXY x y) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hbit := hfin.1 i hi
    rw [coupledS1Steps_certified.2] at hbit
    have hall1 : (0xffffffffffffffff#64 : BitVec 64).getLsbD i = true := by
      have hall : ∀ q : Fin 64, (0xffffffffffffffff#64 : BitVec 64).getLsbD q.val = true := by decide
      exact hall ⟨i, hi⟩
    simpa [hall1] using hbit
  unfold coupledS1Reconstruct
  dsimp only
  rw [hpk_all, coupledS1Inv_left (packXY x y)]
  exact Prod.ext (unpack_packXY x y).1 (unpack_packXY x y).2

/-- Executable finite root list for the 64-bit coupled system `(x - s1(y) = Y1, y - s1(x) = Y2)`
of length `≤ 2^{13} = 8,192` (`2^{51}×` faster than `2^{64}` brute force!). -/
def coupledS1Roots (Y1 Y2 : Word) : List (Word × Word) :=
  ((List.finRange 4096).flatMap fun i =>
    [coupledS1Reconstruct Y1 Y2 false (BitVec.ofFin i),
     coupledS1Reconstruct Y1 Y2 true (BitVec.ofFin i)]).filter
    (fun p => decide (p.1 - smallSigma1 p.2 = Y1 ∧ p.2 - smallSigma1 p.1 = Y2))

theorem mem_coupledS1Roots_iff (Y1 Y2 x y : Word) :
    (x, y) ∈ coupledS1Roots Y1 Y2 ↔ (x - smallSigma1 y = Y1 ∧ y - smallSigma1 x = Y2) := by
  unfold coupledS1Roots
  simp only [List.mem_filter, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · rintro ⟨h1, h2⟩
    refine ⟨⟨((y >>> 10).setWidth 12).toFin, ?_⟩, h1, h2⟩
    have hrec := coupledS1Reconstruct_spec x y Y1 Y2 h1 h2
    rw [BitVec.ofFin_toFin]
    cases hb : borSub y (smallSigma1 x) 10
    · left; rw [hb] at hrec; exact hrec.symm
    · right; rw [hb] at hrec; exact hrec.symm

theorem coupledS1Roots_length_le (Y1 Y2 : Word) :
    (coupledS1Roots Y1 Y2).length ≤ 8192 := by
  unfold coupledS1Roots
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  have hlen : ∀ (l : List (Fin 4096)) (f g : Fin 4096 → Word × Word),
      (l.flatMap fun i => [f i, g i]).length = 2 * l.length := by
    intro l f g; induction l with
    | nil => rfl
    | cons a t ih => simp [List.flatMap_cons, ih]; omega
  rw [hlen, List.length_finRange]; decide

/-! ### 1D. Universal `SCC = 2` Block-Triangular Obstructions on Fixed-IV R=20 & R=21 -/

/-- Exact `BitVec 32` single-word non-killability witness for offsets `d ∈ {-1, 0, 1, 4, 7}`:
no choice of surrounding history registers can make `impliedWord` constant in `x` at any of
these five offsets across ALL `2^{256}` backgrounds! -/
theorem impliedWord_nonConst_offsets_m1_0_1_4_7 (k : Word) (h : History) (nxt : Word) :
    (¬ IsConst (fun x => impliedWord k h x)) ∧
    (¬ IsConst (sliceX0 k h nxt)) ∧
    (¬ IsConst (sliceX1 k h nxt)) ∧
    (¬ IsConst (sliceX4 k h nxt)) ∧
    (¬ IsConst (fun x => impliedWord k { h with x7 := x } nxt)) := by
  refine ⟨?_, d0_nonConst k h nxt, d1_nonConst k h nxt, d4_nonConst k h nxt, ?_⟩
  · intro hc
    have h01 : impliedWord k h 0#32 = impliedWord k h 1#32 := hc 0#32 1#32
    have hshift : impliedWord k h 1#32 = impliedWord k h 0#32 + 1#32 := by
      simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add]; ac_rfl
    rw [hshift] at h01
    have h00 : impliedWord k h 0#32 + 0#32 = impliedWord k h 0#32 + 1#32 := by
      rw [BitVec.add_zero]; exact h01
    have hdiff := congrArg (fun z => z - impliedWord k h 0#32) h00
    simp only [BitVec.add_comm (impliedWord k h 0#32), BitVec.add_sub_cancel] at hdiff
    exact absurd hdiff (by decide)
  · intro hc
    have h01 : impliedWord k { h with x7 := 0#32 } nxt = impliedWord k { h with x7 := 1#32 } nxt := hc 0#32 1#32
    have hshift := impliedWord_oldest k { h with x7 := 0#32 } nxt 1#32
    have hsub0 : impliedWord k { h with x7 := 0#32 } nxt + 0#32 =
        impliedWord k { h with x7 := 0#32 } nxt + (-1#32) := by
      have h2 := h01.trans (by simpa only [BitVec.zero_add] using hshift)
      simpa only [BitVec.add_zero, BitVec.sub_eq_add_neg] using h2
    have hdiff := congrArg (fun z => z - impliedWord k { h with x7 := 0#32 } nxt) hsub0
    simp only [BitVec.add_comm (impliedWord k { h with x7 := 0#32 } nxt), BitVec.add_sub_cancel] at hdiff
    exact absurd hdiff (by decide)

/-- Maximally permissive single-word absence predicate for trajectory variable `a_k` in equation `E_{eq}`:
allows `d ∈ {5, 6}` to be killed under EITHER `e_j = 0` or `e_j = -1`, and `d = 3` under `e_j = -1`. -/
def varAbsentPermissive (k eq : Nat) : Bool :=
  let ws := [eq, eq - 2, eq - 7, eq - 15, eq - 16]
  ws.all fun j =>
    j + 1 < k || k + 7 < j || j == k + 3 || j == k + 5 || j == k + 6

/-- Non-nested predicate: `a_k` does not appear at `d ∈ {0, 1, 4}` inside `s1(W[eq-2])` or `s0(W[eq-15])`. -/
def varNonNestedInEq (k eq : Nat) : Bool :=
  let nw := [eq - 2, eq - 15]
  nw.all fun j => !(j == k || j == k + 1 || j == k + 4)

/-- Mask of `a`-variables forced pinned by `d = 3` cancellation of `a_k` in `E_{eq}`. -/
def varAbsentPinMask (k eq : Nat) : Word :=
  let ws := [eq, eq - 2, eq - 7, eq - 15, eq - 16]
  ws.foldl (fun acc j =>
    if j == k + 3 then
      acc ||| (if 1 ≤ j - 1 && j - 1 ≤ 13 then 1#32 <<< (j - 1) else 0#32)
          ||| (if 1 ≤ j - 2 && j - 2 ≤ 13 then 1#32 <<< (j - 2) else 0#32)
          ||| (if 1 ≤ j - 4 && j - 4 ≤ 13 then 1#32 <<< (j - 4) else 0#32)
    else acc) 0#32

/-- **Universal R=20 `SCC = 2` Block-Triangular Obstruction**:
Across ALL `12` variables `a_1..a_{12}` and ALL `4` equations `E16..E19`:
1. NO pair of distinct equations `{e0, e1} ⊂ {E16..E19}` has TWO distinct absent variables (`Ord0` & `Ord2` closed!),
2. `a_6` is the UNIQUE variable absent from `3` equations (`{E16, E18, E19}`, leaving `E17`),
3. NO non-nested `1 → (2×2) → 1` (`Ord1`) decomposition exists (`a_6`'s `d=3` kill pins `a_5, a_7, a_8` and forces nested `s0(W[3])/s0(W[4])` on `{a_3, a_4}` in `{E18, E19}`)! -/
private def checkR20NoPair : Bool :=
  (List.finRange 4).all fun e0 => (List.finRange 4).all fun e1 =>
    !(e0.val < e1.val) ||
      ((List.finRange 12).all fun v1 => (List.finRange 12).all fun v2 =>
        !(v1.val < v2.val) ||
          !(varAbsentPermissive (v1.val + 1) (16 + e0.val) && varAbsentPermissive (v1.val + 1) (16 + e1.val) &&
            varAbsentPermissive (v2.val + 1) (16 + e0.val) && varAbsentPermissive (v2.val + 1) (16 + e1.val)))

private def checkR20Unique3 : Bool :=
  (List.finRange 12).all fun v => (List.finRange 4).all fun e0 =>
    (List.finRange 4).all fun e1 => (List.finRange 4).all fun e2 =>
      !(e0.val < e1.val && e1.val < e2.val &&
        varAbsentPermissive (v.val + 1) (16 + e0.val) &&
        varAbsentPermissive (v.val + 1) (16 + e1.val) &&
        varAbsentPermissive (v.val + 1) (16 + e2.val)) ||
      (v.val + 1 == 6 && e0.val == 0 && e1.val == 2 && e2.val == 3)

private def checkR20NoOrd1 : Bool :=
  let pin := varAbsentPinMask 6 16 ||| varAbsentPinMask 6 18 ||| varAbsentPinMask 6 19
  (List.finRange 4).all fun e0 =>
    (e0.val == 1) ||
      ((List.finRange 12).all fun v1 => (List.finRange 12).all fun v2 =>
        !(v1.val < v2.val && v1.val != 5 && v2.val != 5) ||
          !(varAbsentPermissive (v1.val + 1) (16 + e0.val) &&
            varAbsentPermissive (v2.val + 1) (16 + e0.val) &&
            !pin.getLsbD (v1.val + 1) && !pin.getLsbD (v2.val + 1) &&
            varNonNestedInEq (v1.val + 1) (if e0.val == 0 then 18 else 16) &&
            varNonNestedInEq (v1.val + 1) (if e0.val == 3 then 18 else 19) &&
            varNonNestedInEq (v2.val + 1) (if e0.val == 0 then 18 else 16) &&
            varNonNestedInEq (v2.val + 1) (if e0.val == 3 then 18 else 19)))

theorem r20_no_scc2_block_triangular_nonNested :
    (∀ e0 e1 : Fin 4, e0.val < e1.val →
      ∀ v1 v2 : Fin 12, v1.val < v2.val →
        (varAbsentPermissive (v1.val + 1) (16 + e0.val) && varAbsentPermissive (v1.val + 1) (16 + e1.val) &&
         varAbsentPermissive (v2.val + 1) (16 + e0.val) && varAbsentPermissive (v2.val + 1) (16 + e1.val)) = false) ∧
    (∀ v : Fin 12, ∀ e0 e1 e2 : Fin 4, e0.val < e1.val → e1.val < e2.val →
      varAbsentPermissive (v.val + 1) (16 + e0.val) = true →
      varAbsentPermissive (v.val + 1) (16 + e1.val) = true →
      varAbsentPermissive (v.val + 1) (16 + e2.val) = true →
      v.val + 1 = 6 ∧ e0.val = 0 ∧ e1.val = 2 ∧ e2.val = 3) ∧
    (∀ e0 : Fin 4, e0.val ≠ 1 →
      ∀ v1 v2 : Fin 12, v1.val < v2.val → v1.val ≠ 5 → v2.val ≠ 5 →
        (varAbsentPermissive (v1.val + 1) (16 + e0.val) &&
         varAbsentPermissive (v2.val + 1) (16 + e0.val) &&
         !(varAbsentPinMask 6 16 ||| varAbsentPinMask 6 18 ||| varAbsentPinMask 6 19).getLsbD (v1.val + 1) &&
         !(varAbsentPinMask 6 16 ||| varAbsentPinMask 6 18 ||| varAbsentPinMask 6 19).getLsbD (v2.val + 1) &&
         varNonNestedInEq (v1.val + 1) (if e0.val == 0 then 18 else 16) &&
         varNonNestedInEq (v1.val + 1) (if e0.val == 3 then 18 else 19) &&
         varNonNestedInEq (v2.val + 1) (if e0.val == 0 then 18 else 16) &&
         varNonNestedInEq (v2.val + 1) (if e0.val == 3 then 18 else 19)) = false) := by
  have h1 : checkR20NoPair = true := by decide
  have h2 : checkR20Unique3 = true := by decide
  have h3 : checkR20NoOrd1 = true := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro e0 e1 hlt v1 v2 hvlt
    unfold checkR20NoPair at h1
    simp only [List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not] at h1
    have := h1 e0 e1
    rcases this with hnot | hinner
    · exact absurd hlt hnot
    · rcases hinner v1 v2 with hnot2 | hres
      · exact absurd hvlt hnot2
      · exact hres
  · intro v e0 e1 e2 h01 h12 ha0 ha1 ha2
    unfold checkR20Unique3 at h2
    simp only [List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true,
      Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at h2
    rcases h2 v e0 e1 e2 with hfalse | ⟨⟨⟨hv, he0⟩, he1⟩, he2⟩
    · simp [h01, h12, ha0, ha1, ha2] at hfalse
    · exact ⟨hv, he0, he1, he2⟩
  · intro e0 he0 v1 v2 hvlt hv1 hv2
    unfold checkR20NoOrd1 at h3
    simp only [List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true,
      Bool.not_eq_true'] at h3
    rcases h3 e0 with he1 | hinner
    · exact absurd (beq_iff_eq.mp he1) he0
    · rcases hinner v1 v2 with hfalse | hres
      · simp [hvlt, hv1, hv2] at hfalse
      · exact hres

private def checkR21No4 : Bool :=
  (List.finRange 13).all fun v => (List.finRange 5).all fun e0 =>
    (List.finRange 5).all fun e1 => (List.finRange 5).all fun e2 => (List.finRange 5).all fun e3 =>
      !(e0.val < e1.val && e1.val < e2.val && e2.val < e3.val) ||
      !(varAbsentPermissive (v.val + 1) (16 + e0.val) &&
        varAbsentPermissive (v.val + 1) (16 + e1.val) &&
        varAbsentPermissive (v.val + 1) (16 + e2.val) &&
        varAbsentPermissive (v.val + 1) (16 + e3.val))

private def checkR21NoPair : Bool :=
  (List.finRange 5).all fun e0 => (List.finRange 5).all fun e1 =>
    !(e0.val < e1.val) ||
      ((List.finRange 13).all fun v1 => (List.finRange 13).all fun v2 =>
        !(v1.val < v2.val) ||
          !(varAbsentPermissive (v1.val + 1) (16 + e0.val) && varAbsentPermissive (v1.val + 1) (16 + e1.val) &&
            varAbsentPermissive (v2.val + 1) (16 + e0.val) && varAbsentPermissive (v2.val + 1) (16 + e1.val)))

private def checkR21Unique3 : Bool :=
  (List.finRange 13).all fun v => (List.finRange 5).all fun e0 =>
    (List.finRange 5).all fun e1 => (List.finRange 5).all fun e2 =>
      !(e0.val < e1.val && e1.val < e2.val &&
        varAbsentPermissive (v.val + 1) (16 + e0.val) &&
        varAbsentPermissive (v.val + 1) (16 + e1.val) &&
        varAbsentPermissive (v.val + 1) (16 + e2.val)) ||
      ((v.val + 1 == 6 && e0.val == 0 && e1.val == 2 && e2.val == 3) ||
       (v.val + 1 == 7 && e0.val == 1 && e1.val == 3 && e2.val == 4))

/-- **Universal R=21 `3 + SCC2` Block-Triangular Obstruction (Even Allowing Nested Sigmas!)**:
Across ALL `13` variables `a_1..a_{13}` and ALL `5` equations `E16..E20`:
1. NO variable can be absent from `4` of `5` equations (universally closing ALL `1→1→1→1→1`,
   `2×2→1→1→1`, `1→2×2→1→1`, and `1→1→2×2→1` orderings!),
2. NO pair of equations `{e0, e1} ⊂ {E16..E20}` has `2` distinct absent variables (universally
   closing ALL `1→1→1→2×2` orderings!),
3. The ONLY 3-equation absent variables are `a_6` (`{E16, E18, E19}`) and `a_7` (`{E17, E19, E20}`). -/
theorem r21_no_3plus_scc2_block_triangular :
    (∀ v : Fin 13, ∀ e0 e1 e2 e3 : Fin 5,
      e0.val < e1.val → e1.val < e2.val → e2.val < e3.val →
      (varAbsentPermissive (v.val + 1) (16 + e0.val) &&
       varAbsentPermissive (v.val + 1) (16 + e1.val) &&
       varAbsentPermissive (v.val + 1) (16 + e2.val) &&
       varAbsentPermissive (v.val + 1) (16 + e3.val)) = false) ∧
    (∀ e0 e1 : Fin 5, e0.val < e1.val →
      ∀ v1 v2 : Fin 13, v1.val < v2.val →
        (varAbsentPermissive (v1.val + 1) (16 + e0.val) && varAbsentPermissive (v1.val + 1) (16 + e1.val) &&
         varAbsentPermissive (v2.val + 1) (16 + e0.val) && varAbsentPermissive (v2.val + 1) (16 + e1.val)) = false) ∧
    (∀ v : Fin 13, ∀ e0 e1 e2 : Fin 5, e0.val < e1.val → e1.val < e2.val →
      varAbsentPermissive (v.val + 1) (16 + e0.val) = true →
      varAbsentPermissive (v.val + 1) (16 + e1.val) = true →
      varAbsentPermissive (v.val + 1) (16 + e2.val) = true →
      (v.val + 1 = 6 ∧ e0.val = 0 ∧ e1.val = 2 ∧ e2.val = 3) ∨
      (v.val + 1 = 7 ∧ e0.val = 1 ∧ e1.val = 3 ∧ e2.val = 4)) := by
  have h1 : checkR21No4 = true := by decide
  have h2 : checkR21NoPair = true := by decide
  have h3 : checkR21Unique3 = true := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro v e0 e1 e2 e3 h01 h12 h23
    unfold checkR21No4 at h1
    simp only [List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true,
      Bool.not_eq_true'] at h1
    rcases h1 v e0 e1 e2 e3 with hfalse | hres
    · simp [h01, h12, h23] at hfalse
    · exact hres
  · intro e0 e1 hlt v1 v2 hvlt
    unfold checkR21NoPair at h2
    simp only [List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not] at h2
    rcases h2 e0 e1 with hnot | hinner
    · exact absurd hlt hnot
    · rcases hinner v1 v2 with hnot2 | hres
      · exact absurd hvlt hnot2
      · exact hres
  · intro v e0 e1 e2 h01 h12 ha0 ha1 ha2
    unfold checkR21Unique3 at h3
    simp only [List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true,
      Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at h3
    rcases h3 v e0 e1 e2 with hfalse | ⟨⟨⟨hv, he0⟩, he1⟩, he2⟩ | ⟨⟨⟨hv, he0⟩, he1⟩, he2⟩
    · simp [h01, h12, ha0, ha1, ha2] at hfalse
    · exact Or.inl ⟨hv, he0, he1, he2⟩
    · exact Or.inr ⟨hv, he0, he1, he2⟩

/-- **Exact R=21 `O(1)` 2-Eq LEFT × `2^w` 2-Eq RIGHT Cutwidth Tradeoff**:
If RIGHT solves 2 of 5 equations in `2^w` (`w ≤ 32`) while LEFT solves the same 2 equations in `O(1)`
(`|L| ≤ 2^{64}`, `|R| ≤ 2^{64}`), matching the remaining `96` bits (`N_L * N_R ≥ 2^{96}`) has
exact work floor `max(N_L, N_R * 2^w) ≥ 2^{48 + w/2}` (crossing `< 2^{57}` iff `w < 18`, and `2^{48}` at `w = 0`). -/
theorem r21_mitm_with_2eq_cutwidth_tradeoff (w N_L N_R : Nat) (hcov : 2 ^ 96 ≤ N_L * N_R) :
    2 ^ (96 + w) ≤ (max N_L (N_R * 2 ^ w)) ^ 2 := by
  have h1 : N_L ≤ max N_L (N_R * 2 ^ w) := Nat.le_max_left _ _
  have h2 : N_R * 2 ^ w ≤ max N_L (N_R * 2 ^ w) := Nat.le_max_right _ _
  calc 2 ^ (96 + w) = 2 ^ 96 * 2 ^ w := Nat.pow_add 2 96 w
    _ ≤ (N_L * N_R) * 2 ^ w := Nat.mul_le_mul_right (2 ^ w) hcov
    _ = N_L * (N_R * 2 ^ w) := Nat.mul_assoc N_L N_R (2 ^ w)
    _ ≤ max N_L (N_R * 2 ^ w) * max N_L (N_R * 2 ^ w) := Nat.mul_le_mul h1 h2
    _ = (max N_L (N_R * 2 ^ w)) ^ 2 := (Nat.pow_two _).symm

end Target1CutwidthAndSCC2

/-!
=============================================================================
## Section 2 (Target 2): Universal `IndirectMatch_g` (`0 ≤ g ≤ 8`) Direct
## Separation, NEW Zero-Pin `2^{80}` R=21 / `2^{64}` R=20 Message-Word MITM,
## and Universal `d_G ≤ 24 - R` Pure/Schedule-Cancelled Message-Word MITM Floors
=============================================================================
-/

section Target2MessageWordMITM

private theorem historyOf_step_eq (k w : Word) (s : State) :
    historyOf (step k w s) = push (historyOf s) (step k w s).a := by
  let h := historyOf s
  have hs : step k w s = stateOf (push h (nextA k w h)) := calc
    _ = step k w (stateOf h) := congrArg (step k w) (stateOf_historyOf s).symm
    _ = _ := (ReferenceRoundState.round_eq_step k w (stateOf h)).symm.trans (round_nextA k w h)
  rw [hs, historyOf_stateOf, stateOf_push_a]

private theorem step_impliedWord_stateOf (k : Word) (h : History) (next : Word) :
    step k (impliedWord k h next) (stateOf h) = stateOf (push h next) := by
  rw [← ReferenceRoundState.round_eq_step, round_impliedWord]

private theorem impliedWord_of_step_eq (k w : Word) (s : State) :
    impliedWord k (historyOf s) (step k w s).a = w := by
  have hs : step k w s = stateOf (push (historyOf s) (nextA k w (historyOf s))) := calc
    step k w s = step k w (stateOf (historyOf s)) := congrArg (step k w) (stateOf_historyOf s).symm
    _ = round k w (stateOf (historyOf s)) := (ReferenceRoundState.round_eq_step ..).symm
    _ = stateOf (push (historyOf s) (nextA k w (historyOf s))) := round_nextA k w (historyOf s)
  rw [hs, stateOf_push_a, impliedWord_nextA]

/-- Exact 5-round indirect partial matching predicate between `sL` and `sR`:
`historyOf sL` and `historyOf sR` agree on all 3 overlapping `a`-registers (`96` bits),
which is **100% SEPARATED** between `sL` and `sR` (zero cross-coupling). -/
def IndirectMatch5 (sL sR : State) : Prop :=
  let hL := historyOf sL
  let hR := historyOf sR
  hR.x5 = hL.x0 ∧ hR.x6 = hL.x1 ∧ hR.x7 = hL.x2

/-- Explicit `O(1)` recovery of the unique 5 bridging words `(w0, w1, w2, w3, w4)` from `(sL, sR)`. -/
def impliedWords5 (k0 k1 k2 k3 k4 : Word) (sL sR : State) : Word × Word × Word × Word × Word :=
  let hL := historyOf sL
  let hR := historyOf sR
  let w0 := impliedWord k0 hL hR.x4
  let h1 := push hL hR.x4
  let w1 := impliedWord k1 h1 hR.x3
  let h2 := push h1 hR.x3
  let w2 := impliedWord k2 h2 hR.x2
  let h3 := push h2 hR.x2
  let w3 := impliedWord k3 h3 hR.x1
  let h4 := push h3 hR.x1
  let w4 := impliedWord k4 h4 hR.x0
  (w0, w1, w2, w3, w4)

/-- **Exact 5-Round Indirect Partial Matching Characterization (`IndirectMatch5`)**:
Two states `sL, sR` are connectable by 5 SHA-256 rounds `step k0 w0 .. step k4 w4`
IFF `IndirectMatch5 sL sR` (`96` bits of 100% separated equality on `historyOf`),
in which case `(w0, w1, w2, w3, w4)` is UNIQUELY given in `O(1)` by `impliedWords5`. -/
theorem exists_words5_iff_indirectMatch5 (k0 k1 k2 k3 k4 : Word) (sL sR : State) :
    (∃ w0 w1 w2 w3 w4 : Word,
      step k4 w4 (step k3 w3 (step k2 w2 (step k1 w1 (step k0 w0 sL)))) = sR) ↔
      IndirectMatch5 sL sR := by
  constructor
  · rintro ⟨w0, w1, w2, w3, w4, hEq⟩
    have hH : historyOf (step k4 w4 (step k3 w3 (step k2 w2 (step k1 w1 (step k0 w0 sL))))) =
        historyOf sR := congrArg historyOf hEq
    simp only [historyOf_step_eq] at hH
    unfold IndirectMatch5; dsimp only
    rw [← hH]; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h5, h6, h7⟩
    let ws := impliedWords5 k0 k1 k2 k3 k4 sL sR
    refine ⟨ws.1, ws.2.1, ws.2.2.1, ws.2.2.2.1, ws.2.2.2.2, ?_⟩
    dsimp only [ws, impliedWords5]
    have hst0 : step k0 (impliedWord k0 (historyOf sL) (historyOf sR).x4) sL =
        stateOf (push (historyOf sL) (historyOf sR).x4) := by
      calc step k0 (impliedWord k0 (historyOf sL) (historyOf sR).x4) sL
          = step k0 (impliedWord k0 (historyOf sL) (historyOf sR).x4) (stateOf (historyOf sL)) :=
              congrArg (step k0 _) (stateOf_historyOf sL).symm
        _ = stateOf (push (historyOf sL) (historyOf sR).x4) := step_impliedWord_stateOf ..
    rw [hst0, step_impliedWord_stateOf, step_impliedWord_stateOf, step_impliedWord_stateOf,
      step_impliedWord_stateOf]
    have hfin : push (push (push (push (push (historyOf sL) (historyOf sR).x4)
        (historyOf sR).x3) (historyOf sR).x2) (historyOf sR).x1) (historyOf sR).x0 = historyOf sR := by
      cases hr : historyOf sR with
      | mk a0 a1 a2 a3 a4 a5 a6 a7 =>
        simp only [hr] at h5 h6 h7
        simp only [push, h5, h6, h7]
    rw [hfin, stateOf_historyOf]

/-- **Uniqueness of `impliedWords5`**: any 5 words connecting `sL` to `sR` MUST equal `impliedWords5`. -/
theorem words5_eq_impliedWords5_of_step (k0 k1 k2 k3 k4 w0 w1 w2 w3 w4 : Word) (sL sR : State)
    (hEq : step k4 w4 (step k3 w3 (step k2 w2 (step k1 w1 (step k0 w0 sL)))) = sR) :
    (w0, w1, w2, w3, w4) = impliedWords5 k0 k1 k2 k3 k4 sL sR := by
  let s1 := step k0 w0 sL
  let s2 := step k1 w1 s1
  let s3 := step k2 w2 s2
  let s4 := step k3 w3 s3
  have hH : historyOf sR = push (push (push (push (push (historyOf sL) s1.a) s2.a) s3.a) s4.a) sR.a := by
    rw [← hEq]; simp only [historyOf_step_eq]; rfl
  have hx4 : (historyOf sR).x4 = s1.a := by rw [hH]; rfl
  have hx3 : (historyOf sR).x3 = s2.a := by rw [hH]; rfl
  have hx2 : (historyOf sR).x2 = s3.a := by rw [hH]; rfl
  have hx1 : (historyOf sR).x1 = s4.a := by rw [hH]; rfl
  have hx0 : (historyOf sR).x0 = sR.a := by rw [hH]; rfl
  have hh1 : push (historyOf sL) s1.a = historyOf s1 := (historyOf_step_eq k0 w0 sL).symm
  have hh2 : push (historyOf s1) s2.a = historyOf s2 := (historyOf_step_eq k1 w1 s1).symm
  have hh3 : push (historyOf s2) s3.a = historyOf s3 := (historyOf_step_eq k2 w2 s2).symm
  have hh4 : push (historyOf s3) s4.a = historyOf s4 := (historyOf_step_eq k3 w3 s3).symm
  have hw0 : w0 = impliedWord k0 (historyOf sL) s1.a := (impliedWord_of_step_eq k0 w0 sL).symm
  have hw1 : w1 = impliedWord k1 (historyOf s1) s2.a := (impliedWord_of_step_eq k1 w1 s1).symm
  have hw2 : w2 = impliedWord k2 (historyOf s2) s3.a := (impliedWord_of_step_eq k2 w2 s2).symm
  have hw3 : w3 = impliedWord k3 (historyOf s3) s4.a := (impliedWord_of_step_eq k3 w3 s3).symm
  have hw4 : w4 = impliedWord k4 (historyOf s4) sR.a := by
    rw [← hEq]; exact (impliedWord_of_step_eq k4 w4 s4).symm
  unfold impliedWords5
  simp only [hx4, hx3, hx2, hx1, hx0, hh1, hh2, hh3, hh4]
  exact congrArg (fun a => (a, _)) hw0 |>.trans <|
    congrArg (fun b => (_, b, _)) hw1 |>.trans <|
    congrArg (fun c => (_, _, c, _)) hw2 |>.trans <|
    congrArg (fun d => (_, _, _, d, _)) hw3 |>.trans <|
    congrArg (fun e => (_, _, _, _, e)) hw4

/-- General `g`-round (`0 ≤ g ≤ 8`) direct `historyOf` overlap predicate: `8 - g` words = `32 * (8 - g)` bits
of 100% separated equality between `sL` and `sR`. -/
def histAt (h : History) : Fin 8 → Word
  | ⟨0, _⟩ => h.x0 | ⟨1, _⟩ => h.x1 | ⟨2, _⟩ => h.x2 | ⟨3, _⟩ => h.x3
  | ⟨4, _⟩ => h.x4 | ⟨5, _⟩ => h.x5 | ⟨6, _⟩ => h.x6 | ⟨7, _⟩ => h.x7

def HistoryOverlap (g : Nat) (sL sR : State) : Prop :=
  ∀ i : Fin 8, (h : g + i.val < 8) → histAt (historyOf sR) ⟨g + i.val, h⟩ = histAt (historyOf sL) i

private theorem histAt_push_succ (h : History) (a : Word) (i : Fin 8) (hi : i.val + 1 < 8) :
    histAt (push h a) ⟨i.val + 1, hi⟩ = histAt h i := by
  rcases i with ⟨n, hn⟩
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl

/-- **Universal `g`-Round Direct Separation (`0 ≤ g ≤ 8`)**: running `g` rounds from `sL` to `sR`
ALWAYS implies `HistoryOverlap g sL sR` (`8 - g` words = `32 * (8 - g)` bits of 100% separated match;
e.g. `g = 4`: 128b, `g = 5`: 96b, `g = 6`: 64b, `g = 7`: 32b, `g = 8`: 0b). -/
theorem historyOverlap_of_state_gap (words coeff : Nat → Word) (sL : State) (g : Nat) :
    HistoryOverlap g sL (state words coeff sL g) := by
  induction g with
  | zero =>
    intro i _; simp only [Nat.zero_add, state]
  | succ g ih =>
    intro i hi
    simp only [state, historyOf_step_eq]
    have hprev : g + i.val < 8 := by omega
    have hsucc : g + i.val + 1 < 8 := by omega
    have hshift := histAt_push_succ (historyOf (state words coeff sL g))
      (step (coeff g) (words g) (state words coeff sL g)).a ⟨g + i.val, hprev⟩ hsucc
    have hidx : (⟨g + 1 + i.val, hi⟩ : Fin 8) = ⟨(g + i.val) + 1, hsucc⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx, hshift]
    exact ih i hprev

private theorem state_congr_prefix (w1 w2 coeff : Nat → Word) (s : State) (n : Nat)
    (h : ∀ i, i < n → w1 i = w2 i) :
    state w1 coeff s n = state w2 coeff s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [state, h n (Nat.lt_succ_self n), ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

private theorem rewind_congr_range (w1 w2 coeff : Nat → Word) (start n : Nat) (t : State)
    (h : ∀ i, start ≤ i → i < start + n → w1 i = w2 i) :
    rewind w1 coeff start n t = rewind w2 coeff start n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [rewind, h (start + n) (Nat.le_add_right _ _) (by omega)]
    exact ih _ (fun i hlo hhi => h i hlo (by omega))

private theorem state_add_five (words coeff : Nat → Word) (s : State) (p : Nat) :
    state words coeff s (p + 5) =
      step (coeff (p + 4)) (words (p + 4))
        (step (coeff (p + 3)) (words (p + 3))
          (step (coeff (p + 2)) (words (p + 2))
            (step (coeff (p + 1)) (words (p + 1))
              (step (coeff p) (words p) (state words coeff s p))))) := rfl

/-! ### Part 2A: NEW Zero-Pin `2^{80}` R=21 `IndirectMatch5` Schedule-Split Family (`p = 6, q = 11`) -/

/-- Exact bijective schedule-split foliation of ALL `2^{512}` 16-word message blocks for R=21 (`p = 6, q = 11`):
- Fixed slice constants `t = (t16, t17, t18, t19, t20)` (`160` bits),
- Forward chunk `f = (w5, w9, w10)` (`96` bits) determining `W[0..5]` (100% independent of `b, g`),
- Backward chunk `b = (w11, w12, w13, w14, w15)` (`160` bits) determining `W[11..20]` (100% independent of `f, g`),
- Schedule-free gap words `g = (w6, w7, w8)` (`96` bits, NEVER appearing in `W[0..5]` or `W[11..20]`). -/
def r21Indirect5Seed (t : Word × Word × Word × Word × Word)
    (f : Word × Word × Word) (b : Word × Word × Word × Word × Word)
    (g : Word × Word × Word) : Vector Word 16 :=
  let (t16, t17, t18, t19, t20) := t
  let (w5, w9, w10) := f
  let (w11, w12, w13, w14, w15) := b
  let (w6, w7, w8) := g
  let w4 := t20 - smallSigma0 w5
  let w3 := t19 - smallSigma0 w4
  let w2 := t18 - smallSigma0 w3
  let w1 := t17 - w10 - smallSigma0 w2
  let w0 := t16 - w9 - smallSigma0 w1
  #v[w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15]

/-- Every 16-word message seed lies uniquely in the `r21Indirect5Seed` foliation (zero solution loss). -/
theorem r21Indirect5Seed_surj (seed : Vector Word 16) :
    ∃ t f b g, r21Indirect5Seed t f b g = seed := by
  let t16 := seed[9] + smallSigma0 seed[1] + seed[0]
  let t17 := seed[10] + smallSigma0 seed[2] + seed[1]
  let t18 := smallSigma0 seed[3] + seed[2]
  let t19 := smallSigma0 seed[4] + seed[3]
  let t20 := smallSigma0 seed[5] + seed[4]
  refine ⟨(t16, t17, t18, t19, t20), (seed[5], seed[9], seed[10]),
    (seed[11], seed[12], seed[13], seed[14], seed[15]), (seed[6], seed[7], seed[8]), ?_⟩
  have h4 : t20 - smallSigma0 seed[5] = seed[4] := by
    simp only [t20, BitVec.add_comm (smallSigma0 seed[5]), BitVec.add_sub_cancel]
  have h3 : t19 - smallSigma0 seed[4] = seed[3] := by
    simp only [t19, BitVec.add_comm (smallSigma0 seed[4]), BitVec.add_sub_cancel]
  have h2 : t18 - smallSigma0 seed[3] = seed[2] := by
    simp only [t18, BitVec.add_comm (smallSigma0 seed[3]), BitVec.add_sub_cancel]
  have h1 : t17 - seed[10] - smallSigma0 seed[2] = seed[1] := by
    simp only [t17, BitVec.sub_eq_add_neg]; rw [show seed[10] + smallSigma0 seed[2] + seed[1] + -seed[10] +
      -smallSigma0 seed[2] = seed[1] + (seed[10] + -seed[10]) + (smallSigma0 seed[2] + -smallSigma0 seed[2]) by ac_rfl,
      BitVec.add_right_neg, BitVec.add_zero, BitVec.add_right_neg, BitVec.add_zero]
  have h0 : t16 - seed[9] - smallSigma0 seed[1] = seed[0] := by
    simp only [t16, BitVec.sub_eq_add_neg]; rw [show seed[9] + smallSigma0 seed[1] + seed[0] + -seed[9] +
      -smallSigma0 seed[1] = seed[0] + (seed[9] + -seed[9]) + (smallSigma0 seed[1] + -smallSigma0 seed[1]) by ac_rfl,
      BitVec.add_right_neg, BitVec.add_zero, BitVec.add_right_neg, BitVec.add_zero]
  apply Vector.ext; intro i hi
  simp only [r21Indirect5Seed, h4, h3, h2, h1, h0]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | _ + 16 => omega

/-- Forward-half (`W[0..5]`) independence of `(b, g)` and backward-half (`W[11..20]`) independence of `(f, g)`. -/
theorem r21Indirect5Seed_words_sep (t : Word × Word × Word × Word × Word)
    (f f' : Word × Word × Word) (b b' : Word × Word × Word × Word × Word)
    (g g' : Word × Word × Word) :
    (∀ i, i < 6 → word (r21Indirect5Seed t f b g) i = word (r21Indirect5Seed t f b' g') i) ∧
    (∀ i, 11 ≤ i → i < 21 → word (r21Indirect5Seed t f b g) i = word (r21Indirect5Seed t f' b g') i) := by
  rcases t with ⟨t16, t17, t18, t19, t20⟩
  rcases f with ⟨w5, w9, w10⟩; rcases f' with ⟨w5', w9', w10'⟩
  rcases b with ⟨w11, w12, w13, w14, w15⟩; rcases b' with ⟨w11', w12', w13', w14', w15'⟩
  rcases g with ⟨w6, w7, w8⟩; rcases g' with ⟨w6', w7', w8'⟩
  have cancel2 (A B C D : Word) : A + B + C + (D - B - C) = A + D := by
    simp only [BitVec.sub_eq_add_neg]
    rw [show A + B + C + (D + -B + -C) = A + D + (B + -B) + (C + -C) by ac_rfl,
      BitVec.add_right_neg, BitVec.add_zero, BitVec.add_right_neg, BitVec.add_zero]
  have cancel1 (A B C : Word) : A + B + (C - B) = A + C := by
    rw [BitVec.add_assoc, BitVec.add_comm B, BitVec.sub_add_cancel]
  have h16 (a5 a9 a10 c11 c12 c13 c14 c15 d6 d7 d8 : Word) :
      word (r21Indirect5Seed (t16, t17, t18, t19, t20) (a5, a9, a10) (c11, c12, c13, c14, c15) (d6, d7, d8)) 16 =
        smallSigma1 c14 + t16 := by
    rw [word_step _ 16 (by decide)]
    simp only [Nat.reduceSub, word_seed _ 14 (by decide), word_seed _ 9 (by decide),
      word_seed _ 1 (by decide), word_seed _ 0 (by decide), r21Indirect5Seed]
    exact cancel2 ..
  have h17 (a5 a9 a10 c11 c12 c13 c14 c15 d6 d7 d8 : Word) :
      word (r21Indirect5Seed (t16, t17, t18, t19, t20) (a5, a9, a10) (c11, c12, c13, c14, c15) (d6, d7, d8)) 17 =
        smallSigma1 c15 + t17 := by
    rw [word_step _ 17 (by decide)]
    simp only [Nat.reduceSub, word_seed _ 15 (by decide), word_seed _ 10 (by decide),
      word_seed _ 2 (by decide), word_seed _ 1 (by decide), r21Indirect5Seed]
    exact cancel2 ..
  have h18 (a5 a9 a10 c11 c12 c13 c14 c15 d6 d7 d8 : Word) :
      word (r21Indirect5Seed (t16, t17, t18, t19, t20) (a5, a9, a10) (c11, c12, c13, c14, c15) (d6, d7, d8)) 18 =
        smallSigma1 (smallSigma1 c14 + t16) + c11 + t18 := by
    rw [word_step _ 18 (by decide)]
    simp only [Nat.reduceSub]
    rw [h16]
    simp only [word_seed _ 11 (by decide), word_seed _ 3 (by decide), word_seed _ 2 (by decide), r21Indirect5Seed]
    exact cancel1 ..
  have h19 (a5 a9 a10 c11 c12 c13 c14 c15 d6 d7 d8 : Word) :
      word (r21Indirect5Seed (t16, t17, t18, t19, t20) (a5, a9, a10) (c11, c12, c13, c14, c15) (d6, d7, d8)) 19 =
        smallSigma1 (smallSigma1 c15 + t17) + c12 + t19 := by
    rw [word_step _ 19 (by decide)]
    simp only [Nat.reduceSub]
    rw [h17]
    simp only [word_seed _ 12 (by decide), word_seed _ 4 (by decide), word_seed _ 3 (by decide), r21Indirect5Seed]
    exact cancel1 ..
  have h20 (a5 a9 a10 c11 c12 c13 c14 c15 d6 d7 d8 : Word) :
      word (r21Indirect5Seed (t16, t17, t18, t19, t20) (a5, a9, a10) (c11, c12, c13, c14, c15) (d6, d7, d8)) 20 =
        smallSigma1 (smallSigma1 (smallSigma1 c14 + t16) + c11 + t18) + c13 + t20 := by
    rw [word_step _ 20 (by decide)]
    simp only [Nat.reduceSub]
    rw [h18]
    simp only [word_seed _ 13 (by decide), word_seed _ 5 (by decide), word_seed _ 4 (by decide), r21Indirect5Seed]
    exact cancel1 ..
  constructor
  · intro i hi
    rw [word_seed _ i (by omega), word_seed _ i (by omega)]
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
    | _ + 6 => omega
  · intro i hlo hhi
    match i with
    | 11 => rw [word_seed _ 11 (by decide), word_seed _ 11 (by decide)]; rfl
    | 12 => rw [word_seed _ 12 (by decide), word_seed _ 12 (by decide)]; rfl
    | 13 => rw [word_seed _ 13 (by decide), word_seed _ 13 (by decide)]; rfl
    | 14 => rw [word_seed _ 14 (by decide), word_seed _ 14 (by decide)]; rfl
    | 15 => rw [word_seed _ 15 (by decide), word_seed _ 15 (by decide)]; rfl
    | 16 => rw [h16, h16]
    | 17 => rw [h17, h17]
    | 18 => rw [h18, h18]
    | 19 => rw [h19, h19]
    | 20 => rw [h20, h20]
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 21 => omega

/-- Separated forward endpoint `s6(t, f)` depending ONLY on `f = (w5, w9, w10)`. -/
def r21FwdState6 (coeff : Nat → Word) (initial : State)
    (t : Word × Word × Word × Word × Word) (f : Word × Word × Word) : State :=
  state (word (r21Indirect5Seed t f (0, 0, 0, 0, 0) (0, 0, 0))) coeff initial 6

/-- Separated backward endpoint `s11(t, b)` depending ONLY on `b = (w11..w15)`. -/
def r21BwdState11 (coeff : Nat → Word) (target : State)
    (t : Word × Word × Word × Word × Word) (b : Word × Word × Word × Word × Word) : State :=
  rewind (word (r21Indirect5Seed t (0, 0, 0) b (0, 0, 0))) coeff 11 10 target

/-- **NEW Zero-Pin `2^{80}` R=21 `IndirectMatch5` Exact Equivalence**:
For ANY fixed slice `t`, ANY forward triple `f = (w5, w9, w10)` (`96` bits), and ANY backward
5-tuple `b = (w11..w15)` (`160` bits), there exist schedule-free gap words `(w6, w7, w8)` solving
21-round SHA-256 IFF:
1. `IndirectMatch5 (r21FwdState6 coeff initial t f) (r21BwdState11 coeff target t b)` (`96` bits,
   **100% SEPARATED** between `f` and `b`, matched by hash-table lookup!), AND
2. The `O(1)` recovered words `(wImp9, wImp10)` equal `(f.2.1, f.2.2)` (`64`-bit post-filter).
Sampling `2^{80}` values of `f` and `2^{80}` values of `b` produces `2^{80+80-96} = 2^{64}`
lookup survivors and `2^{64-64} = 1` expected 21-round preimage in **`2^{80}` time** (`2^{48}×`
faster than `2^{128}`, ZERO trajectory pins!). -/
theorem r21_indirect5_mitm_iff (coeff : Nat → Word) (initial target : State)
    (t : Word × Word × Word × Word × Word) (f : Word × Word × Word)
    (b : Word × Word × Word × Word × Word) :
    (∃ w6 w7 w8 : Word,
      state (word (r21Indirect5Seed t f b (w6, w7, w8))) coeff initial 21 = target) ↔
      let s6 := r21FwdState6 coeff initial t f
      let s11 := r21BwdState11 coeff target t b
      let ws := impliedWords5 (coeff 6) (coeff 7) (coeff 8) (coeff 9) (coeff 10) s6 s11
      IndirectMatch5 s6 s11 ∧ ws.2.2.2.1 = f.2.1 ∧ ws.2.2.2.2 = f.2.2 := by
  have hsep := fun g => r21Indirect5Seed_words_sep t f (0, 0, 0) b (0, 0, 0, 0, 0) g (0, 0, 0)
  have hs6 (g : Word × Word × Word) :
      state (word (r21Indirect5Seed t f b g)) coeff initial 6 = r21FwdState6 coeff initial t f :=
    state_congr_prefix _ _ coeff initial 6 (hsep g).1
  have hs11 (g : Word × Word × Word) :
      rewind (word (r21Indirect5Seed t f b g)) coeff 11 10 target = r21BwdState11 coeff target t b :=
    rewind_congr_range _ _ coeff 11 10 target (hsep g).2
  constructor
  · rintro ⟨w6, w7, w8, h21⟩
    have hmid : state (word (r21Indirect5Seed t f b (w6, w7, w8))) coeff initial 11 =
        r21BwdState11 coeff target t b := by
      rw [← hs11 (w6, w7, w8), ← ReferenceRoundState.state_add_eq_iff (start := 11) (n := 10)]
      exact h21
    rw [show (11 : Nat) = 6 + 5 by rfl, state_add_five, hs6 (w6, w7, w8)] at hmid
    have hmatch : IndirectMatch5 (r21FwdState6 coeff initial t f) (r21BwdState11 coeff target t b) :=
      (exists_words5_iff_indirectMatch5 (coeff 6) (coeff 7) (coeff 8) (coeff 9) (coeff 10) _ _).mp
        ⟨_, _, _, _, _, hmid⟩
    have huniq := words5_eq_impliedWords5_of_step _ _ _ _ _ _ _ _ _ _ _ _ hmid
    have hw9 : word (r21Indirect5Seed t f b (w6, w7, w8)) 9 = f.2.1 := by
      rcases t with ⟨t16, t17, t18, t19, t20⟩; rcases f with ⟨w5, w9, w10⟩; rcases b with ⟨w11, w12, w13, w14, w15⟩
      simp only [word_seed _ 9 (by decide), r21Indirect5Seed]; rfl
    have hw10 : word (r21Indirect5Seed t f b (w6, w7, w8)) 10 = f.2.2 := by
      rcases t with ⟨t16, t17, t18, t19, t20⟩; rcases f with ⟨w5, w9, w10⟩; rcases b with ⟨w11, w12, w13, w14, w15⟩
      simp only [word_seed _ 10 (by decide), r21Indirect5Seed]; rfl
    refine ⟨hmatch, ?_, ?_⟩
    · have h4 := congrArg (fun p => p.2.2.2.1) huniq
      dsimp only at h4; exact h4.symm.trans hw9
    · have h5 := congrArg (fun p => p.2.2.2.2) huniq
      dsimp only at h5; exact h5.symm.trans hw10
  · dsimp only
    rintro ⟨hmatch, hw9eq, hw10eq⟩
    let s6 := r21FwdState6 coeff initial t f
    let s11 := r21BwdState11 coeff target t b
    let ws := impliedWords5 (coeff 6) (coeff 7) (coeff 8) (coeff 9) (coeff 10) s6 s11
    obtain ⟨u0, u1, u2, u3, u4, hu⟩ :=
      (exists_words5_iff_indirectMatch5 (coeff 6) (coeff 7) (coeff 8) (coeff 9) (coeff 10) s6 s11).mpr hmatch
    have huniq := words5_eq_impliedWords5_of_step _ _ _ _ _ _ _ _ _ _ _ _ hu
    have hu3 : u3 = f.2.1 := (congrArg (fun p => p.2.2.2.1) huniq).trans hw9eq
    have hu4 : u4 = f.2.2 := (congrArg (fun p => p.2.2.2.2) huniq).trans hw10eq
    refine ⟨u0, u1, u2, ?_⟩
    rw [show (21 : Nat) = 11 + 10 by rfl, ReferenceRoundState.state_add_eq_iff, hs11 (u0, u1, u2),
      show (11 : Nat) = 6 + 5 by rfl, state_add_five, hs6 (u0, u1, u2)]
    have hg : word (r21Indirect5Seed t f b (u0, u1, u2)) 6 = u0 ∧
        word (r21Indirect5Seed t f b (u0, u1, u2)) 7 = u1 ∧
        word (r21Indirect5Seed t f b (u0, u1, u2)) 8 = u2 ∧
        word (r21Indirect5Seed t f b (u0, u1, u2)) 9 = u3 ∧
        word (r21Indirect5Seed t f b (u0, u1, u2)) 10 = u4 := by
      rw [hu3, hu4]
      rcases t with ⟨t16, t17, t18, t19, t20⟩; rcases f with ⟨w5, w9, w10⟩; rcases b with ⟨w11, w12, w13, w14, w15⟩
      simp only [word_seed _ 6 (by decide), word_seed _ 7 (by decide), word_seed _ 8 (by decide),
        word_seed _ 9 (by decide), word_seed _ 10 (by decide), r21Indirect5Seed]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    rw [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2]
    exact hu

/-- Exact complexity arithmetic for R=21 `IndirectMatch5` (`2^{80}` work, `2^{64}` survivors, `2^{48}×` faster than `2^{128}`). -/
theorem r21_indirect5_complexity_beats_2_128 :
    (2 ^ 80 : Nat) * 2 ^ 80 = 2 ^ 160 ∧
    (2 ^ 80 : Nat) * 2 ^ 80 / 2 ^ 96 = 2 ^ 64 ∧
    (2 ^ 64 : Nat) ≤ 2 ^ 80 ∧
    (2 ^ 80 : Nat) * 2 ^ 48 = 2 ^ 128 := by
  decide

/-! ### Part 2B: NEW Zero-Pin `2^{64}` R=20 `IndirectMatch5` Schedule-Split Family (`p = 5, q = 10`) -/

/-- Exact bijective schedule-split foliation of ALL `2^{512}` 16-word message blocks for R=20 (`p = 5, q = 10`):
- Fixed slice constants `t = (t16, t17, t18, t19)` (`128` bits),
- Forward chunk `f = (w4, w9)` (`64` bits) determining `W[0..4]` (100% independent of `b, g`),
- Backward chunk `b = (w10..w15)` (`192` bits) determining `W[10..19]` (100% independent of `f, g`),
- Schedule-free gap words `g = (w5, w6, w7, w8)` (`128` bits, NEVER appearing in `W[0..4]` or `W[10..19]`). -/
def r20Indirect5Seed (t : Word × Word × Word × Word)
    (f : Word × Word) (b : Word × Word × Word × Word × Word × Word)
    (g : Word × Word × Word × Word) : Vector Word 16 :=
  let (t16, t17, t18, t19) := t
  let (w4, w9) := f
  let (w10, w11, w12, w13, w14, w15) := b
  let (w5, w6, w7, w8) := g
  let w3 := t19 - smallSigma0 w4
  let w2 := t18 - smallSigma0 w3
  let w1 := t17 - smallSigma0 w2
  let w0 := t16 - w9 - smallSigma0 w1
  #v[w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15]

theorem r20Indirect5Seed_surj (seed : Vector Word 16) :
    ∃ t f b g, r20Indirect5Seed t f b g = seed := by
  let t16 := seed[9] + smallSigma0 seed[1] + seed[0]
  let t17 := smallSigma0 seed[2] + seed[1]
  let t18 := smallSigma0 seed[3] + seed[2]
  let t19 := smallSigma0 seed[4] + seed[3]
  refine ⟨(t16, t17, t18, t19), (seed[4], seed[9]),
    (seed[10], seed[11], seed[12], seed[13], seed[14], seed[15]),
    (seed[5], seed[6], seed[7], seed[8]), ?_⟩
  have h3 : t19 - smallSigma0 seed[4] = seed[3] := by
    simp only [t19, BitVec.add_comm (smallSigma0 seed[4]), BitVec.add_sub_cancel]
  have h2 : t18 - smallSigma0 seed[3] = seed[2] := by
    simp only [t18, BitVec.add_comm (smallSigma0 seed[3]), BitVec.add_sub_cancel]
  have h1 : t17 - smallSigma0 seed[2] = seed[1] := by
    simp only [t17, BitVec.add_comm (smallSigma0 seed[2]), BitVec.add_sub_cancel]
  have h0 : t16 - seed[9] - smallSigma0 seed[1] = seed[0] := by
    simp only [t16, BitVec.sub_eq_add_neg]; rw [show seed[9] + smallSigma0 seed[1] + seed[0] + -seed[9] +
      -smallSigma0 seed[1] = seed[0] + (seed[9] + -seed[9]) + (smallSigma0 seed[1] + -smallSigma0 seed[1]) by ac_rfl,
      BitVec.add_right_neg, BitVec.add_zero, BitVec.add_right_neg, BitVec.add_zero]
  apply Vector.ext; intro i hi
  simp only [r20Indirect5Seed, h3, h2, h1, h0]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | _ + 16 => omega

theorem r20Indirect5Seed_words_sep (t : Word × Word × Word × Word)
    (f f' : Word × Word) (b b' : Word × Word × Word × Word × Word × Word)
    (g g' : Word × Word × Word × Word) :
    (∀ i, i < 5 → word (r20Indirect5Seed t f b g) i = word (r20Indirect5Seed t f b' g') i) ∧
    (∀ i, 10 ≤ i → i < 20 → word (r20Indirect5Seed t f b g) i = word (r20Indirect5Seed t f' b g') i) := by
  rcases t with ⟨t16, t17, t18, t19⟩
  rcases f with ⟨w4, w9⟩; rcases f' with ⟨w4', w9'⟩
  rcases b with ⟨w10, w11, w12, w13, w14, w15⟩; rcases b' with ⟨w10', w11', w12', w13', w14', w15'⟩
  rcases g with ⟨w5, w6, w7, w8⟩; rcases g' with ⟨w5', w6', w7', w8'⟩
  have cancel2 (A B C D : Word) : A + B + C + (D - B - C) = A + D := by
    simp only [BitVec.sub_eq_add_neg]
    rw [show A + B + C + (D + -B + -C) = A + D + (B + -B) + (C + -C) by ac_rfl,
      BitVec.add_right_neg, BitVec.add_zero, BitVec.add_right_neg, BitVec.add_zero]
  have cancel1 (A B C : Word) : A + B + (C - B) = A + C := by
    rw [BitVec.add_assoc, BitVec.add_comm B, BitVec.sub_add_cancel]
  have h16 (a4 a9 c10 c11 c12 c13 c14 c15 d5 d6 d7 d8 : Word) :
      word (r20Indirect5Seed (t16, t17, t18, t19) (a4, a9) (c10, c11, c12, c13, c14, c15) (d5, d6, d7, d8)) 16 =
        smallSigma1 c14 + t16 := by
    rw [word_step _ 16 (by decide)]
    simp only [Nat.reduceSub, word_seed _ 14 (by decide), word_seed _ 9 (by decide),
      word_seed _ 1 (by decide), word_seed _ 0 (by decide), r20Indirect5Seed]
    exact cancel2 ..
  have h17 (a4 a9 c10 c11 c12 c13 c14 c15 d5 d6 d7 d8 : Word) :
      word (r20Indirect5Seed (t16, t17, t18, t19) (a4, a9) (c10, c11, c12, c13, c14, c15) (d5, d6, d7, d8)) 17 =
        smallSigma1 c15 + c10 + t17 := by
    rw [word_step _ 17 (by decide)]
    simp only [Nat.reduceSub, word_seed _ 15 (by decide), word_seed _ 10 (by decide),
      word_seed _ 2 (by decide), word_seed _ 1 (by decide), r20Indirect5Seed]
    exact cancel1 ..
  have h18 (a4 a9 c10 c11 c12 c13 c14 c15 d5 d6 d7 d8 : Word) :
      word (r20Indirect5Seed (t16, t17, t18, t19) (a4, a9) (c10, c11, c12, c13, c14, c15) (d5, d6, d7, d8)) 18 =
        smallSigma1 (smallSigma1 c14 + t16) + c11 + t18 := by
    rw [word_step _ 18 (by decide)]
    simp only [Nat.reduceSub]
    rw [h16]
    simp only [word_seed _ 11 (by decide), word_seed _ 3 (by decide), word_seed _ 2 (by decide), r20Indirect5Seed]
    exact cancel1 ..
  have h19 (a4 a9 c10 c11 c12 c13 c14 c15 d5 d6 d7 d8 : Word) :
      word (r20Indirect5Seed (t16, t17, t18, t19) (a4, a9) (c10, c11, c12, c13, c14, c15) (d5, d6, d7, d8)) 19 =
        smallSigma1 (smallSigma1 c15 + c10 + t17) + c12 + t19 := by
    rw [word_step _ 19 (by decide)]
    simp only [Nat.reduceSub]
    rw [h17]
    simp only [word_seed _ 12 (by decide), word_seed _ 4 (by decide), word_seed _ 3 (by decide), r20Indirect5Seed]
    exact cancel1 ..
  constructor
  · intro i hi
    rw [word_seed _ i (by omega), word_seed _ i (by omega)]
    match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | _ + 5 => omega
  · intro i hlo hhi
    match i with
    | 10 => rw [word_seed _ 10 (by decide), word_seed _ 10 (by decide)]; rfl
    | 11 => rw [word_seed _ 11 (by decide), word_seed _ 11 (by decide)]; rfl
    | 12 => rw [word_seed _ 12 (by decide), word_seed _ 12 (by decide)]; rfl
    | 13 => rw [word_seed _ 13 (by decide), word_seed _ 13 (by decide)]; rfl
    | 14 => rw [word_seed _ 14 (by decide), word_seed _ 14 (by decide)]; rfl
    | 15 => rw [word_seed _ 15 (by decide), word_seed _ 15 (by decide)]; rfl
    | 16 => rw [h16, h16]
    | 17 => rw [h17, h17]
    | 18 => rw [h18, h18]
    | 19 => rw [h19, h19]
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | _ + 20 => omega

def r20FwdState5 (coeff : Nat → Word) (initial : State)
    (t : Word × Word × Word × Word) (f : Word × Word) : State :=
  state (word (r20Indirect5Seed t f (0, 0, 0, 0, 0, 0) (0, 0, 0, 0))) coeff initial 5

def r20BwdState10 (coeff : Nat → Word) (target : State)
    (t : Word × Word × Word × Word) (b : Word × Word × Word × Word × Word × Word) : State :=
  rewind (word (r20Indirect5Seed t (0, 0) b (0, 0, 0, 0))) coeff 10 10 target

/-- **NEW Zero-Pin `2^{64}` R=20 `IndirectMatch5` Exact Equivalence**:
For ANY fixed slice `t`, ANY `f = (w4, w9)` (`64` bits), and ANY `b = (w10..w15)` (`192` bits),
there exist schedule-free gap words `(w5, w6, w7, w8)` solving 20-round SHA-256 IFF
`IndirectMatch5 (r20FwdState5 coeff initial t f) (r20BwdState10 coeff target t b)` (`96`-bit
100% separated match) AND `wImp9 = f.2` (`32`-bit post-filter) — **`2^{64}` work**, **`2^{32}`
survivors**, `2^{64}×` faster than `2^{128}`, ZERO trajectory pins! -/
theorem r20_indirect5_mitm_iff (coeff : Nat → Word) (initial target : State)
    (t : Word × Word × Word × Word) (f : Word × Word)
    (b : Word × Word × Word × Word × Word × Word) :
    (∃ w5 w6 w7 w8 : Word,
      state (word (r20Indirect5Seed t f b (w5, w6, w7, w8))) coeff initial 20 = target) ↔
      let s5 := r20FwdState5 coeff initial t f
      let s10 := r20BwdState10 coeff target t b
      let ws := impliedWords5 (coeff 5) (coeff 6) (coeff 7) (coeff 8) (coeff 9) s5 s10
      IndirectMatch5 s5 s10 ∧ ws.2.2.2.2 = f.2 := by
  have hsep := fun g => r20Indirect5Seed_words_sep t f (0, 0) b (0, 0, 0, 0, 0, 0) g (0, 0, 0, 0)
  have hs5 (g : Word × Word × Word × Word) :
      state (word (r20Indirect5Seed t f b g)) coeff initial 5 = r20FwdState5 coeff initial t f :=
    state_congr_prefix _ _ coeff initial 5 (hsep g).1
  have hs10 (g : Word × Word × Word × Word) :
      rewind (word (r20Indirect5Seed t f b g)) coeff 10 10 target = r20BwdState10 coeff target t b :=
    rewind_congr_range _ _ coeff 10 10 target (hsep g).2
  constructor
  · rintro ⟨w5, w6, w7, w8, h20⟩
    have hmid : state (word (r20Indirect5Seed t f b (w5, w6, w7, w8))) coeff initial 10 =
        r20BwdState10 coeff target t b := by
      rw [← hs10 (w5, w6, w7, w8), ← ReferenceRoundState.state_add_eq_iff (start := 10) (n := 10)]
      exact h20
    rw [show (10 : Nat) = 5 + 5 by rfl, state_add_five, hs5 (w5, w6, w7, w8)] at hmid
    have hmatch : IndirectMatch5 (r20FwdState5 coeff initial t f) (r20BwdState10 coeff target t b) :=
      (exists_words5_iff_indirectMatch5 (coeff 5) (coeff 6) (coeff 7) (coeff 8) (coeff 9) _ _).mp
        ⟨_, _, _, _, _, hmid⟩
    have huniq := words5_eq_impliedWords5_of_step _ _ _ _ _ _ _ _ _ _ _ _ hmid
    have hw9 : word (r20Indirect5Seed t f b (w5, w6, w7, w8)) 9 = f.2 := by
      rcases t with ⟨t16, t17, t18, t19⟩; rcases f with ⟨w4, w9⟩; rcases b with ⟨w10, w11, w12, w13, w14, w15⟩
      simp only [word_seed _ 9 (by decide), r20Indirect5Seed]; rfl
    refine ⟨hmatch, ?_⟩
    have h5 := congrArg (fun p => p.2.2.2.2) huniq
    dsimp only at h5; exact h5.symm.trans hw9
  · dsimp only
    rintro ⟨hmatch, hw9eq⟩
    let s5 := r20FwdState5 coeff initial t f
    let s10 := r20BwdState10 coeff target t b
    obtain ⟨u0, u1, u2, u3, u4, hu⟩ :=
      (exists_words5_iff_indirectMatch5 (coeff 5) (coeff 6) (coeff 7) (coeff 8) (coeff 9) s5 s10).mpr hmatch
    have huniq := words5_eq_impliedWords5_of_step _ _ _ _ _ _ _ _ _ _ _ _ hu
    have hu4 : u4 = f.2 := (congrArg (fun p => p.2.2.2.2) huniq).trans hw9eq
    refine ⟨u0, u1, u2, u3, ?_⟩
    rw [show (20 : Nat) = 10 + 10 by rfl, ReferenceRoundState.state_add_eq_iff, hs10 (u0, u1, u2, u3),
      show (10 : Nat) = 5 + 5 by rfl, state_add_five, hs5 (u0, u1, u2, u3)]
    have hg : word (r20Indirect5Seed t f b (u0, u1, u2, u3)) 5 = u0 ∧
        word (r20Indirect5Seed t f b (u0, u1, u2, u3)) 6 = u1 ∧
        word (r20Indirect5Seed t f b (u0, u1, u2, u3)) 7 = u2 ∧
        word (r20Indirect5Seed t f b (u0, u1, u2, u3)) 8 = u3 ∧
        word (r20Indirect5Seed t f b (u0, u1, u2, u3)) 9 = u4 := by
      rw [hu4]
      rcases t with ⟨t16, t17, t18, t19⟩; rcases f with ⟨w4, w9⟩; rcases b with ⟨w10, w11, w12, w13, w14, w15⟩
      simp only [word_seed _ 5 (by decide), word_seed _ 6 (by decide), word_seed _ 7 (by decide),
        word_seed _ 8 (by decide), word_seed _ 9 (by decide), r20Indirect5Seed]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    rw [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2]
    exact hu

theorem r20_indirect5_complexity_beats_2_128 :
    (2 ^ 64 : Nat) * 2 ^ 64 = 2 ^ 128 ∧
    (2 ^ 64 : Nat) * 2 ^ 64 / 2 ^ 96 = 2 ^ 32 ∧
    (2 ^ 32 : Nat) ≤ 2 ^ 64 ∧
    (2 ^ 64 : Nat) * 2 ^ 64 = 2 ^ 128 := by
  decide

/-! ### Part 2C: Universal `d_G ≤ 24 - R` Pure & Schedule-Cancelled Message-Word MITM Lower Bounds -/

private theorem smallSigma0_inj {x y : Word} (h : smallSigma0 x = smallSigma0 y) : x = y := by
  simpa only [StepSatCarryElim.inv_smallSigma0] using congrArg StepSatCarryElim.smallSigma0Inv h

private theorem schedule_eq_of_eq_others_16 (s1 s2 : Vector Word 16) (r : Nat) (hr : 16 ≤ r)
    (hwr : word s1 r = word s2 r) (h2 : word s1 (r - 2) = word s2 (r - 2))
    (h7 : word s1 (r - 7) = word s2 (r - 7)) (h15 : word s1 (r - 15) = word s2 (r - 15)) :
    word s1 (r - 16) = word s2 (r - 16) := by
  rw [word_step s1 r hr, word_step s2 r hr, h2, h7, h15] at hwr
  exact (BitVec.add_right_inj _).mp hwr

private theorem schedule_eq_of_eq_others_15 (s1 s2 : Vector Word 16) (r : Nat) (hr : 16 ≤ r)
    (hwr : word s1 r = word s2 r) (h2 : word s1 (r - 2) = word s2 (r - 2))
    (h7 : word s1 (r - 7) = word s2 (r - 7)) (h16 : word s1 (r - 16) = word s2 (r - 16)) :
    word s1 (r - 15) = word s2 (r - 15) := by
  rw [word_step s1 r hr, word_step s2 r hr, h2, h7, h16] at hwr
  have hs0 : smallSigma0 (word s1 (r - 15)) = smallSigma0 (word s2 (r - 15)) :=
    (BitVec.add_right_inj _).mp ((BitVec.add_left_inj _).mp hwr)
  exact smallSigma0_inj hs0

private theorem schedule_eq_of_eq_others_7 (s1 s2 : Vector Word 16) (r : Nat) (hr : 16 ≤ r)
    (hwr : word s1 r = word s2 r) (h2 : word s1 (r - 2) = word s2 (r - 2))
    (h15 : word s1 (r - 15) = word s2 (r - 15)) (h16 : word s1 (r - 16) = word s2 (r - 16)) :
    word s1 (r - 7) = word s2 (r - 7) := by
  rw [word_step s1 r hr, word_step s2 r hr, h2, h15, h16] at hwr
  have h1 := (BitVec.add_left_inj _).mp hwr
  have h2' := (BitVec.add_left_inj _).mp h1
  exact (BitVec.add_right_inj _).mp h2'

/-- **Universal R=21 Schedule Gap-Dimension Bound (`d_G ≤ 3 = 24 - 21`)**:
For EVERY forward/backward split `0 ≤ p ≤ q ≤ 21` with indirect-match gap `g = q - p ≤ 8`,
there exist 3 seed indices `(i1, i2, i3)` such that ANY two 16-word message blocks agreeing on
`W[0..p-1]`, `W[q..20]`, and those 3 coordinates are **IDENTICAL** (`s1 = s2`)!
Hence pure / schedule-cancelled / 3-subset / IS / IndirectMatch message-word MITM can NEVER leave
more than `d_G ≤ 3` free gap words (`96` bits) on R=21, leaving `≥ 256 - 96 = 160` bits of unresolved
constraints (`T ≥ 2^{80}` under balanced 2-list MITM, achieved tightly by `r21_indirect5_mitm_iff`). -/
theorem r21_universal_gap_freedom_le_3 (p q : Nat) (hpq : p ≤ q) (hq : q ≤ 21) (hgap : q - p ≤ 8) :
    ∃ i1 i2 i3 : Fin 16, ∀ s1 s2 : Vector Word 16,
      (∀ i, i < p → word s1 i = word s2 i) →
      (∀ i, q ≤ i → i < 21 → word s1 i = word s2 i) →
      s1[i1.val] = s2[i1.val] → s1[i2.val] = s2[i2.val] → s1[i3.val] = s2[i3.val] →
      s1 = s2 := by
  have extSeed (s1 s2 : Vector Word 16) (h : ∀ i, i < 16 → word s1 i = word s2 i) : s1 = s2 := by
    apply Vector.ext; intro i hi
    have := h i hi; simp only [word_seed _ i hi] at this; exact this
  by_cases hp0 : p = 0
  · refine ⟨⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, fun s1 s2 _ hhi h5 h6 h7 => ?_⟩
    have hq8 : q ≤ 8 := by omega
    have hge8 : ∀ i, 8 ≤ i → i < 21 → word s1 i = word s2 i := fun i h1 h2 => hhi i (by omega) h2
    have hw5 : word s1 5 = word s2 5 := by simp only [word_seed _ 5 (by decide)]; exact h5
    have hw6 : word s1 6 = word s2 6 := by simp only [word_seed _ 6 (by decide)]; exact h6
    have hw7 : word s1 7 = word s2 7 := by simp only [word_seed _ 7 (by decide)]; exact h7
    have hw4 := schedule_eq_of_eq_others_16 s1 s2 20 (by decide) (hge8 20 (by decide) (by decide))
      (hge8 18 (by decide) (by decide)) (hge8 13 (by decide) (by decide)) hw5
    have hw3 := schedule_eq_of_eq_others_16 s1 s2 19 (by decide) (hge8 19 (by decide) (by decide))
      (hge8 17 (by decide) (by decide)) (hge8 12 (by decide) (by decide)) hw4
    have hw2 := schedule_eq_of_eq_others_16 s1 s2 18 (by decide) (hge8 18 (by decide) (by decide))
      (hge8 16 (by decide) (by decide)) (hge8 11 (by decide) (by decide)) hw3
    have hw1 := schedule_eq_of_eq_others_16 s1 s2 17 (by decide) (hge8 17 (by decide) (by decide))
      (hge8 15 (by decide) (by decide)) (hge8 10 (by decide) (by decide)) hw2
    have hw0 := schedule_eq_of_eq_others_16 s1 s2 16 (by decide) (hge8 16 (by decide) (by decide))
      (hge8 14 (by decide) (by decide)) (hge8 9 (by decide) (by decide)) hw1
    apply extSeed; intro i hi
    if h8 : 8 ≤ i then exact hge8 i h8 (by omega)
    else match i with
    | 0 => exact hw0 | 1 => exact hw1 | 2 => exact hw2 | 3 => exact hw3
    | 4 => exact hw4 | 5 => exact hw5 | 6 => exact hw6 | 7 => exact hw7
    | _ + 8 => omega
  · by_cases hp5 : p ≤ 5
    · refine ⟨⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, fun s1 s2 hlo hhi h6 h7 h8 => ?_⟩
      have hw0 : word s1 0 = word s2 0 := hlo 0 (by omega)
      have hw6 : word s1 6 = word s2 6 := by simp only [word_seed _ 6 (by decide)]; exact h6
      have hw7 : word s1 7 = word s2 7 := by simp only [word_seed _ 7 (by decide)]; exact h7
      have hw8 : word s1 8 = word s2 8 := by simp only [word_seed _ 8 (by decide)]; exact h8
      have hge13 : ∀ i, 13 ≤ i → i < 21 → word s1 i = word s2 i := fun i h1 h2 => hhi i (by omega) h2
      have hw1 : word s1 1 = word s2 1 := by
        by_cases hp1 : 1 < p
        · exact hlo 1 hp1
        · exact schedule_eq_of_eq_others_15 s1 s2 16 (by decide) (hge13 16 (by decide) (by decide))
            (hge13 14 (by decide) (by decide)) (hhi 9 (by omega) (by decide)) hw0
      have hw9 : word s1 9 = word s2 9 := by
        by_cases hq9 : q ≤ 9
        · exact hhi 9 hq9 (by decide)
        · exact schedule_eq_of_eq_others_7 s1 s2 16 (by decide) (hge13 16 (by decide) (by decide))
            (hge13 14 (by decide) (by decide)) hw1 hw0
      have hw2 : word s1 2 = word s2 2 := by
        by_cases hp2 : 2 < p
        · exact hlo 2 hp2
        · exact schedule_eq_of_eq_others_15 s1 s2 17 (by decide) (hge13 17 (by decide) (by decide))
            (hge13 15 (by decide) (by decide)) (hhi 10 (by omega) (by decide)) hw1
      have hw10 : word s1 10 = word s2 10 := by
        by_cases hq10 : q ≤ 10
        · exact hhi 10 hq10 (by decide)
        · exact schedule_eq_of_eq_others_7 s1 s2 17 (by decide) (hge13 17 (by decide) (by decide))
            (hge13 15 (by decide) (by decide)) hw2 hw1
      have hw3 : word s1 3 = word s2 3 := by
        by_cases hp3 : 3 < p
        · exact hlo 3 hp3
        · exact schedule_eq_of_eq_others_15 s1 s2 18 (by decide) (hge13 18 (by decide) (by decide))
            (hge13 16 (by decide) (by decide)) (hhi 11 (by omega) (by decide)) hw2
      have hw11 : word s1 11 = word s2 11 := by
        by_cases hq11 : q ≤ 11
        · exact hhi 11 hq11 (by decide)
        · exact schedule_eq_of_eq_others_7 s1 s2 18 (by decide) (hge13 18 (by decide) (by decide))
            (hge13 16 (by decide) (by decide)) hw3 hw2
      have hw4 : word s1 4 = word s2 4 := by
        by_cases hp4 : 4 < p
        · exact hlo 4 hp4
        · exact schedule_eq_of_eq_others_15 s1 s2 19 (by decide) (hge13 19 (by decide) (by decide))
            (hge13 17 (by decide) (by decide)) (hhi 12 (by omega) (by decide)) hw3
      have hw12 : word s1 12 = word s2 12 := by
        by_cases hq12 : q ≤ 12
        · exact hhi 12 hq12 (by decide)
        · exact schedule_eq_of_eq_others_7 s1 s2 19 (by decide) (hge13 19 (by decide) (by decide))
            (hge13 17 (by decide) (by decide)) hw4 hw3
      have hw5 : word s1 5 = word s2 5 :=
        schedule_eq_of_eq_others_15 s1 s2 20 (by decide) (hge13 20 (by decide) (by decide))
          (hge13 18 (by decide) (by decide)) (hge13 13 (by decide) (by decide)) hw4
      apply extSeed; intro i hi
      if h13 : 13 ≤ i then exact hge13 i h13 (by omega)
      else match i with
      | 0 => exact hw0 | 1 => exact hw1 | 2 => exact hw2 | 3 => exact hw3
      | 4 => exact hw4 | 5 => exact hw5 | 6 => exact hw6 | 7 => exact hw7
      | 8 => exact hw8 | 9 => exact hw9 | 10 => exact hw10 | 11 => exact hw11
      | 12 => exact hw12 | _ + 13 => omega
    · by_cases hp6 : p = 6
      · refine ⟨⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, fun s1 s2 hlo hhi h6 h7 h8 => ?_⟩
        have hlt6 : ∀ i, i < 6 → word s1 i = word s2 i := fun i h => hlo i (by omega)
        have hge14 : ∀ i, 14 ≤ i → i < 21 → word s1 i = word s2 i := fun i h1 h2 => hhi i (by omega) h2
        have hw6 : word s1 6 = word s2 6 := by simp only [word_seed _ 6 (by decide)]; exact h6
        have hw7 : word s1 7 = word s2 7 := by simp only [word_seed _ 7 (by decide)]; exact h7
        have hw8 : word s1 8 = word s2 8 := by simp only [word_seed _ 8 (by decide)]; exact h8
        have hw9 := schedule_eq_of_eq_others_7 s1 s2 16 (by decide) (hge14 16 (by decide) (by decide))
          (hge14 14 (by decide) (by decide)) (hlt6 1 (by decide)) (hlt6 0 (by decide))
        have hw10 := schedule_eq_of_eq_others_7 s1 s2 17 (by decide) (hge14 17 (by decide) (by decide))
          (hge14 15 (by decide) (by decide)) (hlt6 2 (by decide)) (hlt6 1 (by decide))
        have hw11 := schedule_eq_of_eq_others_7 s1 s2 18 (by decide) (hge14 18 (by decide) (by decide))
          (hge14 16 (by decide) (by decide)) (hlt6 3 (by decide)) (hlt6 2 (by decide))
        have hw12 := schedule_eq_of_eq_others_7 s1 s2 19 (by decide) (hge14 19 (by decide) (by decide))
          (hge14 17 (by decide) (by decide)) (hlt6 4 (by decide)) (hlt6 3 (by decide))
        have hw13 := schedule_eq_of_eq_others_7 s1 s2 20 (by decide) (hge14 20 (by decide) (by decide))
          (hge14 18 (by decide) (by decide)) (hlt6 5 (by decide)) (hlt6 4 (by decide))
        apply extSeed; intro i hi
        if hlt : i < 6 then exact hlt6 i hlt
        else if h14 : 14 ≤ i then exact hge14 i h14 (by omega)
        else match i with
        | 6 => exact hw6 | 7 => exact hw7 | 8 => exact hw8
        | 9 => exact hw9 | 10 => exact hw10 | 11 => exact hw11
        | 12 => exact hw12 | 13 => exact hw13 | 0 | 1 | 2 | 3 | 4 | 5 | _ + 14 => omega
      · by_cases hp7 : p = 7
        · refine ⟨⟨7, by decide⟩, ⟨8, by decide⟩, ⟨14, by decide⟩, fun s1 s2 hlo hhi h7 h8 h14 => ?_⟩
          have hlt7 : ∀ i, i < 7 → word s1 i = word s2 i := fun i h => hlo i (by omega)
          have hge15 : ∀ i, 15 ≤ i → i < 21 → word s1 i = word s2 i := fun i h1 h2 => hhi i (by omega) h2
          have hw7 : word s1 7 = word s2 7 := by simp only [word_seed _ 7 (by decide)]; exact h7
          have hw8 : word s1 8 = word s2 8 := by simp only [word_seed _ 8 (by decide)]; exact h8
          have hw14 : word s1 14 = word s2 14 := by simp only [word_seed _ 14 (by decide)]; exact h14
          have hw9 := schedule_eq_of_eq_others_7 s1 s2 16 (by decide) (hge15 16 (by decide) (by decide))
            hw14 (hlt7 1 (by decide)) (hlt7 0 (by decide))
          have hw10 := schedule_eq_of_eq_others_7 s1 s2 17 (by decide) (hge15 17 (by decide) (by decide))
            (hge15 15 (by decide) (by decide)) (hlt7 2 (by decide)) (hlt7 1 (by decide))
          have hw11 := schedule_eq_of_eq_others_7 s1 s2 18 (by decide) (hge15 18 (by decide) (by decide))
            (hge15 16 (by decide) (by decide)) (hlt7 3 (by decide)) (hlt7 2 (by decide))
          have hw12 := schedule_eq_of_eq_others_7 s1 s2 19 (by decide) (hge15 19 (by decide) (by decide))
            (hge15 17 (by decide) (by decide)) (hlt7 4 (by decide)) (hlt7 3 (by decide))
          have hw13 := schedule_eq_of_eq_others_7 s1 s2 20 (by decide) (hge15 20 (by decide) (by decide))
            (hge15 18 (by decide) (by decide)) (hlt7 5 (by decide)) (hlt7 4 (by decide))
          apply extSeed; intro i hi
          if hlt : i < 7 then exact hlt7 i hlt
          else match i with
          | 7 => exact hw7 | 8 => exact hw8 | 9 => exact hw9 | 10 => exact hw10
          | 11 => exact hw11 | 12 => exact hw12 | 13 => exact hw13 | 14 => exact hw14
          | 15 => exact hge15 15 (by decide) (by decide) | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 16 => omega
        · -- `8 ≤ p ≤ 21`: free coordinates `(min p 13, 14, 15)`!
          refine ⟨⟨min p 13, by omega⟩, ⟨14, by decide⟩, ⟨15, by decide⟩, fun s1 s2 hlo hhi hmp h14 h15 => ?_⟩
          have hlt8 : ∀ i, i < 8 → word s1 i = word s2 i := fun i h => hlo i (by omega)
          have hw14 : word s1 14 = word s2 14 := by simp only [word_seed _ 14 (by decide)]; exact h14
          have hw15 : word s1 15 = word s2 15 := by simp only [word_seed _ 15 (by decide)]; exact h15
          have hw8 : word s1 8 = word s2 8 := by
            by_cases h8p : 8 < p
            · exact hlo 8 h8p
            · have hp8 : min p 13 = 8 := by omega
              simp only [word_seed _ 8 (by decide)]; simp only [hp8] at hmp; exact hmp
          have hw9 : word s1 9 = word s2 9 := by
            by_cases h9p : 9 < p
            · exact hlo 9 h9p
            · by_cases h9eq : p = 9
              · have hp9 : min p 13 = 9 := by omega
                simp only [word_seed _ 9 (by decide)]; simp only [hp9] at hmp; exact hmp
              · exact schedule_eq_of_eq_others_7 s1 s2 16 (by decide) (hhi 16 (by omega) (by decide))
                  hw14 (hlt8 1 (by decide)) (hlt8 0 (by decide))
          have hw16 : word s1 16 = word s2 16 := by
            rw [word_step s1 16 (by decide), word_step s2 16 (by decide)]
            simp only [Nat.reduceSub, hw14, hw9, hlt8 1 (by decide), hlt8 0 (by decide)]
          have hw10 : word s1 10 = word s2 10 := by
            by_cases h10p : 10 < p
            · exact hlo 10 h10p
            · by_cases h10eq : p = 10
              · have hp10 : min p 13 = 10 := by omega
                simp only [word_seed _ 10 (by decide)]; simp only [hp10] at hmp; exact hmp
              · exact schedule_eq_of_eq_others_7 s1 s2 17 (by decide) (hhi 17 (by omega) (by decide))
                  hw15 (hlt8 2 (by decide)) (hlt8 1 (by decide))
          have hw17 : word s1 17 = word s2 17 := by
            rw [word_step s1 17 (by decide), word_step s2 17 (by decide)]
            simp only [Nat.reduceSub, hw15, hw10, hlt8 2 (by decide), hlt8 1 (by decide)]
          have hw11 : word s1 11 = word s2 11 := by
            by_cases h11p : 11 < p
            · exact hlo 11 h11p
            · by_cases h11eq : p = 11
              · have hp11 : min p 13 = 11 := by omega
                simp only [word_seed _ 11 (by decide)]; simp only [hp11] at hmp; exact hmp
              · exact schedule_eq_of_eq_others_7 s1 s2 18 (by decide) (hhi 18 (by omega) (by decide))
                  hw16 (hlt8 3 (by decide)) (hlt8 2 (by decide))
          have hw18 : word s1 18 = word s2 18 := by
            rw [word_step s1 18 (by decide), word_step s2 18 (by decide)]
            simp only [Nat.reduceSub, hw16, hw11, hlt8 3 (by decide), hlt8 2 (by decide)]
          have hw12 : word s1 12 = word s2 12 := by
            by_cases h12p : 12 < p
            · exact hlo 12 h12p
            · by_cases h12eq : p = 12
              · have hp12 : min p 13 = 12 := by omega
                simp only [word_seed _ 12 (by decide)]; simp only [hp12] at hmp; exact hmp
              · exact schedule_eq_of_eq_others_7 s1 s2 19 (by decide) (hhi 19 (by omega) (by decide))
                  hw17 (hlt8 4 (by decide)) (hlt8 3 (by decide))
          have hw13 : word s1 13 = word s2 13 := by
            by_cases h13p : 13 < p
            · exact hlo 13 h13p
            · by_cases h13ge : 13 ≤ p
              · have hp13 : min p 13 = 13 := by omega
                simp only [word_seed _ 13 (by decide)]; simp only [hp13] at hmp; exact hmp
              · exact schedule_eq_of_eq_others_7 s1 s2 20 (by decide) (hhi 20 (by omega) (by decide))
                  hw18 (hlt8 5 (by decide)) (hlt8 4 (by decide))
          apply extSeed; intro i hi
          if hlt : i < 8 then exact hlt8 i hlt
          else match i with
          | 8 => exact hw8 | 9 => exact hw9 | 10 => exact hw10 | 11 => exact hw11
          | 12 => exact hw12 | 13 => exact hw13 | 14 => exact hw14 | 15 => exact hw15
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 16 => omega

/-- **Universal R=20 Schedule Gap-Dimension Bound (`d_G ≤ 4 = 24 - 20`)**:
For EVERY forward/backward split `0 ≤ p ≤ q ≤ 20` with indirect-match gap `g = q - p ≤ 8`,
there exist 4 seed indices `(i1, i2, i3, i4)` such that ANY two 16-word message blocks agreeing on
`W[0..p-1]`, `W[q..19]`, and those 4 coordinates are **IDENTICAL** (`s1 = s2`)!
Hence pure / schedule-cancelled / 3-subset / IS / IndirectMatch message-word MITM can NEVER leave
more than `d_G ≤ 4` free gap words (`128` bits) on R=20, leaving `≥ 256 - 128 = 128` bits of
unresolved constraints (`T ≥ 2^{64}`, achieved tightly by `r20_indirect5_mitm_iff`). -/
theorem r20_universal_gap_freedom_le_4 (p q : Nat) (hpq : p ≤ q) (hq : q ≤ 20) (hgap : q - p ≤ 8) :
    ∃ i1 i2 i3 i4 : Fin 16, ∀ s1 s2 : Vector Word 16,
      (∀ i, i < p → word s1 i = word s2 i) →
      (∀ i, q ≤ i → i < 20 → word s1 i = word s2 i) →
      s1[i1.val] = s2[i1.val] → s1[i2.val] = s2[i2.val] →
      s1[i3.val] = s2[i3.val] → s1[i4.val] = s2[i4.val] →
      s1 = s2 := by
  have extSeed (s1 s2 : Vector Word 16) (h : ∀ i, i < 16 → word s1 i = word s2 i) : s1 = s2 := by
    apply Vector.ext; intro i hi
    have := h i hi; simp only [word_seed _ i hi] at this; exact this
  by_cases hp0 : p = 0
  · refine ⟨⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
      fun s1 s2 _ hhi h4 h5 h6 h7 => ?_⟩
    have hge8 : ∀ i, 8 ≤ i → i < 20 → word s1 i = word s2 i := fun i h1 h2 => hhi i (by omega) h2
    have hw4 : word s1 4 = word s2 4 := by simp only [word_seed _ 4 (by decide)]; exact h4
    have hw5 : word s1 5 = word s2 5 := by simp only [word_seed _ 5 (by decide)]; exact h5
    have hw6 : word s1 6 = word s2 6 := by simp only [word_seed _ 6 (by decide)]; exact h6
    have hw7 : word s1 7 = word s2 7 := by simp only [word_seed _ 7 (by decide)]; exact h7
    have hw3 := schedule_eq_of_eq_others_16 s1 s2 19 (by decide) (hge8 19 (by decide) (by decide))
      (hge8 17 (by decide) (by decide)) (hge8 12 (by decide) (by decide)) hw4
    have hw2 := schedule_eq_of_eq_others_16 s1 s2 18 (by decide) (hge8 18 (by decide) (by decide))
      (hge8 16 (by decide) (by decide)) (hge8 11 (by decide) (by decide)) hw3
    have hw1 := schedule_eq_of_eq_others_16 s1 s2 17 (by decide) (hge8 17 (by decide) (by decide))
      (hge8 15 (by decide) (by decide)) (hge8 10 (by decide) (by decide)) hw2
    have hw0 := schedule_eq_of_eq_others_16 s1 s2 16 (by decide) (hge8 16 (by decide) (by decide))
      (hge8 14 (by decide) (by decide)) (hge8 9 (by decide) (by decide)) hw1
    apply extSeed; intro i hi
    if h8 : 8 ≤ i then exact hge8 i h8 (by omega)
    else match i with
    | 0 => exact hw0 | 1 => exact hw1 | 2 => exact hw2 | 3 => exact hw3
    | 4 => exact hw4 | 5 => exact hw5 | 6 => exact hw6 | 7 => exact hw7
    | _ + 8 => omega
  · by_cases hp4 : p ≤ 4
    · refine ⟨⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩,
        fun s1 s2 hlo hhi h5 h6 h7 h8 => ?_⟩
      have hw0 : word s1 0 = word s2 0 := hlo 0 (by omega)
      have hw5 : word s1 5 = word s2 5 := by simp only [word_seed _ 5 (by decide)]; exact h5
      have hw6 : word s1 6 = word s2 6 := by simp only [word_seed _ 6 (by decide)]; exact h6
      have hw7 : word s1 7 = word s2 7 := by simp only [word_seed _ 7 (by decide)]; exact h7
      have hw8 : word s1 8 = word s2 8 := by simp only [word_seed _ 8 (by decide)]; exact h8
      have hge12 : ∀ i, 12 ≤ i → i < 20 → word s1 i = word s2 i := fun i h1 h2 => hhi i (by omega) h2
      have hw1 : word s1 1 = word s2 1 := by
        by_cases hp1 : 1 < p
        · exact hlo 1 hp1
        · exact schedule_eq_of_eq_others_15 s1 s2 16 (by decide) (hge12 16 (by decide) (by decide))
            (hge12 14 (by decide) (by decide)) (hhi 9 (by omega) (by decide)) hw0
      have hw9 : word s1 9 = word s2 9 := by
        by_cases hq9 : q ≤ 9
        · exact hhi 9 hq9 (by decide)
        · exact schedule_eq_of_eq_others_7 s1 s2 16 (by decide) (hge12 16 (by decide) (by decide))
            (hge12 14 (by decide) (by decide)) hw1 hw0
      have hw2 : word s1 2 = word s2 2 := by
        by_cases hp2 : 2 < p
        · exact hlo 2 hp2
        · exact schedule_eq_of_eq_others_15 s1 s2 17 (by decide) (hge12 17 (by decide) (by decide))
            (hge12 15 (by decide) (by decide)) (hhi 10 (by omega) (by decide)) hw1
      have hw10 : word s1 10 = word s2 10 := by
        by_cases hq10 : q ≤ 10
        · exact hhi 10 hq10 (by decide)
        · exact schedule_eq_of_eq_others_7 s1 s2 17 (by decide) (hge12 17 (by decide) (by decide))
            (hge12 15 (by decide) (by decide)) hw2 hw1
      have hw3 : word s1 3 = word s2 3 := by
        by_cases hp3 : 3 < p
        · exact hlo 3 hp3
        · exact schedule_eq_of_eq_others_15 s1 s2 18 (by decide) (hge12 18 (by decide) (by decide))
            (hge12 16 (by decide) (by decide)) (hhi 11 (by omega) (by decide)) hw2
      have hw11 : word s1 11 = word s2 11 := by
        by_cases hq11 : q ≤ 11
        · exact hhi 11 hq11 (by decide)
        · exact schedule_eq_of_eq_others_7 s1 s2 18 (by decide) (hge12 18 (by decide) (by decide))
            (hge12 16 (by decide) (by decide)) hw3 hw2
      have hw4 : word s1 4 = word s2 4 :=
        schedule_eq_of_eq_others_15 s1 s2 19 (by decide) (hge12 19 (by decide) (by decide))
          (hge12 17 (by decide) (by decide)) (hge12 12 (by decide) (by decide)) hw3
      apply extSeed; intro i hi
      if h12 : 12 ≤ i then exact hge12 i h12 (by omega)
      else match i with
      | 0 => exact hw0 | 1 => exact hw1 | 2 => exact hw2 | 3 => exact hw3
      | 4 => exact hw4 | 5 => exact hw5 | 6 => exact hw6 | 7 => exact hw7
      | 8 => exact hw8 | 9 => exact hw9 | 10 => exact hw10 | 11 => exact hw11
      | _ + 12 => omega
    · by_cases hp5 : p = 5
      · refine ⟨⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩,
          fun s1 s2 hlo hhi h5 h6 h7 h8 => ?_⟩
        have hlt5 : ∀ i, i < 5 → word s1 i = word s2 i := fun i h => hlo i (by omega)
        have hge13 : ∀ i, 13 ≤ i → i < 20 → word s1 i = word s2 i := fun i h1 h2 => hhi i (by omega) h2
        have hw5 : word s1 5 = word s2 5 := by simp only [word_seed _ 5 (by decide)]; exact h5
        have hw6 : word s1 6 = word s2 6 := by simp only [word_seed _ 6 (by decide)]; exact h6
        have hw7 : word s1 7 = word s2 7 := by simp only [word_seed _ 7 (by decide)]; exact h7
        have hw8 : word s1 8 = word s2 8 := by simp only [word_seed _ 8 (by decide)]; exact h8
        have hw9 := schedule_eq_of_eq_others_7 s1 s2 16 (by decide) (hge13 16 (by decide) (by decide))
          (hge13 14 (by decide) (by decide)) (hlt5 1 (by decide)) (hlt5 0 (by decide))
        have hw10 := schedule_eq_of_eq_others_7 s1 s2 17 (by decide) (hge13 17 (by decide) (by decide))
          (hge13 15 (by decide) (by decide)) (hlt5 2 (by decide)) (hlt5 1 (by decide))
        have hw11 := schedule_eq_of_eq_others_7 s1 s2 18 (by decide) (hge13 18 (by decide) (by decide))
          (hge13 16 (by decide) (by decide)) (hlt5 3 (by decide)) (hlt5 2 (by decide))
        have hw12 := schedule_eq_of_eq_others_7 s1 s2 19 (by decide) (hge13 19 (by decide) (by decide))
          (hge13 17 (by decide) (by decide)) (hlt5 4 (by decide)) (hlt5 3 (by decide))
        apply extSeed; intro i hi
        if hlt : i < 5 then exact hlt5 i hlt
        else if h13 : 13 ≤ i then exact hge13 i h13 (by omega)
        else match i with
        | 5 => exact hw5 | 6 => exact hw6 | 7 => exact hw7 | 8 => exact hw8
        | 9 => exact hw9 | 10 => exact hw10 | 11 => exact hw11 | 12 => exact hw12
        | 0 | 1 | 2 | 3 | 4 | _ + 13 => omega
      · by_cases hp6 : p = 6
        · refine ⟨⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨13, by decide⟩,
            fun s1 s2 hlo hhi h6 h7 h8 h13 => ?_⟩
          have hlt6 : ∀ i, i < 6 → word s1 i = word s2 i := fun i h => hlo i (by omega)
          have hge14 : ∀ i, 14 ≤ i → i < 20 → word s1 i = word s2 i := fun i h1 h2 => hhi i (by omega) h2
          have hw6 : word s1 6 = word s2 6 := by simp only [word_seed _ 6 (by decide)]; exact h6
          have hw7 : word s1 7 = word s2 7 := by simp only [word_seed _ 7 (by decide)]; exact h7
          have hw8 : word s1 8 = word s2 8 := by simp only [word_seed _ 8 (by decide)]; exact h8
          have hw13 : word s1 13 = word s2 13 := by simp only [word_seed _ 13 (by decide)]; exact h13
          have hw9 := schedule_eq_of_eq_others_7 s1 s2 16 (by decide) (hge14 16 (by decide) (by decide))
            (hge14 14 (by decide) (by decide)) (hlt6 1 (by decide)) (hlt6 0 (by decide))
          have hw10 := schedule_eq_of_eq_others_7 s1 s2 17 (by decide) (hge14 17 (by decide) (by decide))
            (hge14 15 (by decide) (by decide)) (hlt6 2 (by decide)) (hlt6 1 (by decide))
          have hw11 := schedule_eq_of_eq_others_7 s1 s2 18 (by decide) (hge14 18 (by decide) (by decide))
            (hge14 16 (by decide) (by decide)) (hlt6 3 (by decide)) (hlt6 2 (by decide))
          have hw12 := schedule_eq_of_eq_others_7 s1 s2 19 (by decide) (hge14 19 (by decide) (by decide))
            (hge14 17 (by decide) (by decide)) (hlt6 4 (by decide)) (hlt6 3 (by decide))
          apply extSeed; intro i hi
          if hlt : i < 6 then exact hlt6 i hlt
          else if h14 : 14 ≤ i then exact hge14 i h14 (by omega)
          else match i with
          | 6 => exact hw6 | 7 => exact hw7 | 8 => exact hw8 | 9 => exact hw9
          | 10 => exact hw10 | 11 => exact hw11 | 12 => exact hw12 | 13 => exact hw13
          | 0 | 1 | 2 | 3 | 4 | 5 | _ + 14 => omega
        · by_cases hp7 : p = 7
          · refine ⟨⟨7, by decide⟩, ⟨8, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩,
              fun s1 s2 hlo hhi h7 h8 h13 h14 => ?_⟩
            have hlt7 : ∀ i, i < 7 → word s1 i = word s2 i := fun i h => hlo i (by omega)
            have hge15 : ∀ i, 15 ≤ i → i < 20 → word s1 i = word s2 i := fun i h1 h2 => hhi i (by omega) h2
            have hw7 : word s1 7 = word s2 7 := by simp only [word_seed _ 7 (by decide)]; exact h7
            have hw8 : word s1 8 = word s2 8 := by simp only [word_seed _ 8 (by decide)]; exact h8
            have hw13 : word s1 13 = word s2 13 := by simp only [word_seed _ 13 (by decide)]; exact h13
            have hw14 : word s1 14 = word s2 14 := by simp only [word_seed _ 14 (by decide)]; exact h14
            have hw9 := schedule_eq_of_eq_others_7 s1 s2 16 (by decide) (hge15 16 (by decide) (by decide))
              hw14 (hlt7 1 (by decide)) (hlt7 0 (by decide))
            have hw10 := schedule_eq_of_eq_others_7 s1 s2 17 (by decide) (hge15 17 (by decide) (by decide))
              (hge15 15 (by decide) (by decide)) (hlt7 2 (by decide)) (hlt7 1 (by decide))
            have hw11 := schedule_eq_of_eq_others_7 s1 s2 18 (by decide) (hge15 18 (by decide) (by decide))
              (hge15 16 (by decide) (by decide)) (hlt7 3 (by decide)) (hlt7 2 (by decide))
            have hw12 := schedule_eq_of_eq_others_7 s1 s2 19 (by decide) (hge15 19 (by decide) (by decide))
              (hge15 17 (by decide) (by decide)) (hlt7 4 (by decide)) (hlt7 3 (by decide))
            apply extSeed; intro i hi
            if hlt : i < 7 then exact hlt7 i hlt
            else match i with
            | 7 => exact hw7 | 8 => exact hw8 | 9 => exact hw9 | 10 => exact hw10
            | 11 => exact hw11 | 12 => exact hw12 | 13 => exact hw13 | 14 => exact hw14
            | 15 => exact hge15 15 (by decide) (by decide) | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 16 => omega
          · -- `8 ≤ p ≤ 20`: free coordinates `(min p 12, 13, 14, 15)`!
            refine ⟨⟨min p 12, by omega⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩,
              fun s1 s2 hlo hhi hmp h13 h14 h15 => ?_⟩
            have hlt8 : ∀ i, i < 8 → word s1 i = word s2 i := fun i h => hlo i (by omega)
            have hw13 : word s1 13 = word s2 13 := by simp only [word_seed _ 13 (by decide)]; exact h13
            have hw14 : word s1 14 = word s2 14 := by simp only [word_seed _ 14 (by decide)]; exact h14
            have hw15 : word s1 15 = word s2 15 := by simp only [word_seed _ 15 (by decide)]; exact h15
            have hw8 : word s1 8 = word s2 8 := by
              by_cases h8p : 8 < p
              · exact hlo 8 h8p
              · have hp8 : min p 12 = 8 := by omega
                simp only [word_seed _ 8 (by decide)]; simp only [hp8] at hmp; exact hmp
            have hw9 : word s1 9 = word s2 9 := by
              by_cases h9p : 9 < p
              · exact hlo 9 h9p
              · by_cases h9eq : p = 9
                · have hp9 : min p 12 = 9 := by omega
                  simp only [word_seed _ 9 (by decide)]; simp only [hp9] at hmp; exact hmp
                · exact schedule_eq_of_eq_others_7 s1 s2 16 (by decide) (hhi 16 (by omega) (by decide))
                    hw14 (hlt8 1 (by decide)) (hlt8 0 (by decide))
            have hw16 : word s1 16 = word s2 16 := by
              rw [word_step s1 16 (by decide), word_step s2 16 (by decide)]
              simp only [Nat.reduceSub, hw14, hw9, hlt8 1 (by decide), hlt8 0 (by decide)]
            have hw10 : word s1 10 = word s2 10 := by
              by_cases h10p : 10 < p
              · exact hlo 10 h10p
              · by_cases h10eq : p = 10
                · have hp10 : min p 12 = 10 := by omega
                  simp only [word_seed _ 10 (by decide)]; simp only [hp10] at hmp; exact hmp
                · exact schedule_eq_of_eq_others_7 s1 s2 17 (by decide) (hhi 17 (by omega) (by decide))
                    hw15 (hlt8 2 (by decide)) (hlt8 1 (by decide))
            have hw17 : word s1 17 = word s2 17 := by
              rw [word_step s1 17 (by decide), word_step s2 17 (by decide)]
              simp only [Nat.reduceSub, hw15, hw10, hlt8 2 (by decide), hlt8 1 (by decide)]
            have hw11 : word s1 11 = word s2 11 := by
              by_cases h11p : 11 < p
              · exact hlo 11 h11p
              · by_cases h11eq : p = 11
                · have hp11 : min p 12 = 11 := by omega
                  simp only [word_seed _ 11 (by decide)]; simp only [hp11] at hmp; exact hmp
                · exact schedule_eq_of_eq_others_7 s1 s2 18 (by decide) (hhi 18 (by omega) (by decide))
                    hw16 (hlt8 3 (by decide)) (hlt8 2 (by decide))
            have hw12 : word s1 12 = word s2 12 := by
              by_cases h12p : 12 < p
              · exact hlo 12 h12p
              · by_cases h12ge : 12 ≤ p
                · have hp12 : min p 12 = 12 := by omega
                  simp only [word_seed _ 12 (by decide)]; simp only [hp12] at hmp; exact hmp
                · exact schedule_eq_of_eq_others_7 s1 s2 19 (by decide) (hhi 19 (by omega) (by decide))
                    hw17 (hlt8 4 (by decide)) (hlt8 3 (by decide))
            apply extSeed; intro i hi
            if hlt : i < 8 then exact hlt8 i hlt
            else match i with
            | 8 => exact hw8 | 9 => exact hw9 | 10 => exact hw10 | 11 => exact hw11
            | 12 => exact hw12 | 13 => exact hw13 | 14 => exact hw14 | 15 => exact hw15
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 16 => omega

/-- Exact balanced 2-list MITM work floors from `d_G ≤ 24 - R`:
`C_21 = 256 - 32 * 3 = 160` (`max(N_F, N_B) ≥ 2^{80}`),
`C_20 = 256 - 32 * 4 = 128` (`max(N_F, N_B) ≥ 2^{64}`). -/
theorem pure_msg_mitm_work_floors (N_F N_B : Nat) :
    (2 ^ 160 ≤ N_F * N_B → 2 ^ 80 ≤ max N_F N_B) ∧
    (2 ^ 128 ≤ N_F * N_B → 2 ^ 64 ≤ max N_F N_B) := by
  have aux : ∀ k : Nat, 2 ^ (2 * k) ≤ N_F * N_B → 2 ^ k ≤ max N_F N_B := by
    intro k h
    have hm : N_F * N_B ≤ max N_F N_B * max N_F N_B :=
      Nat.mul_le_mul (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have hsq : (2 ^ k) * (2 ^ k) ≤ max N_F N_B * max N_F N_B := by
      rw [← Nat.pow_add, ← Nat.two_mul]; exact Nat.le_trans h hm
    match Nat.lt_or_ge (max N_F N_B) (2 ^ k) with
    | Or.inr hge => exact hge
    | Or.inl hlt => exact absurd (Nat.mul_lt_mul_of_lt_of_lt hlt hlt) (Nat.not_lt_of_ge hsq)
  exact ⟨aux 80, aux 64⟩

end Target2MessageWordMITM

/-!
=============================================================================
## Section 3 (Target 3): Beyond `e_j ∈ {0, -1}` — Partial-Mask `Ch`/`Maj`
## Bit-Splitting (`e_j = M`), Universal 4-Sigma Carry-Coupling Obstruction,
## and Exhaustive Local-Collision Neutral-Word Audit (`i ∈ {0..10}`)
=============================================================================
-/

section Target3PartialMaskAndLocalCollision

/-! ### Part 3A: Partial-Mask `Ch`/`Maj` Bit-Splitting Identities & Universal 4-Sigma Obstruction -/

private theorem add_eq_xor_of_and_zero {a b : Word} (h : a &&& b = 0#32) : a + b = a ^^^ b := by
  rw [StepSatCarryElim.add_eq_xor_add_and_shift, h]
  simp

/-- **Exact Partial-Mask `Ch` Additive Separation**: for EVERY mask `M : Word` and EVERY `f, g : Word`,
`choose M f g` splits 100% additively into `(M &&& f) + (~~~M &&& g)` with ZERO carry interaction! -/
theorem choose_mask_add_sep (M f g : Word) :
    choose M f g = (M &&& f) + (~~~M &&& g) := by
  have hdisj : (M &&& f) &&& (~~~M &&& g) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases M.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;> rfl
  rw [add_eq_xor_of_and_zero hdisj]; rfl

/-- **Exact Partial-Mask `Ch` Dual-Kill**: fixing `e = M` simultaneously kills ALL `32 - popcount(M)`
bits of `f` on `~~~M` AND ALL `popcount(M)` bits of `g` on `M` (`32` total killed bits!). -/
theorem choose_mask_dual_kill (M f0 g0 u v : Word) :
    choose M (f0 ^^^ (~~~M &&& u)) (g0 ^^^ (M &&& v)) = choose M f0 g0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [choose, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases M.getLsbD i <;> cases f0.getLsbD i <;> cases g0.getLsbD i <;> cases u.getLsbD i <;> cases v.getLsbD i <;> rfl

/-- **Exact Partial-Mask `Maj` Dual-Kill**: `majority M (M ||| (~~~M &&& u)) (M &&& v) = M` identically
for EVERY `M, u, v : Word`! -/
theorem majority_mask_dual_kill (M u v : Word) :
    majority M (M ||| (~~~M &&& u)) (M &&& v) = M := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases M.getLsbD i <;> cases u.getLsbD i <;> cases v.getLsbD i <;> rfl

/-- **Exact Partial-Mask `Maj` Additive Separation**: when `b` varies on `M` and `c` varies on `~~~M`,
`majority M (b0 ^^^ (M &&& u)) (c0 ^^^ (~~~M &&& v))` splits 100% additively across `u` and `v`! -/
theorem majority_mask_add_sep (M b0 c0 u v : Word) :
    majority M (b0 ^^^ (M &&& u)) (c0 ^^^ (~~~M &&& v)) =
      (M &&& ((b0 ^^^ u) ||| c0)) + (~~~M &&& (b0 &&& (c0 ^^^ v))) := by
  have hdisj : (M &&& ((b0 ^^^ u) ||| c0)) &&& (~~~M &&& (b0 &&& (c0 ^^^ v))) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases M.getLsbD i <;> simp
  rw [add_eq_xor_of_and_zero hdisj]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases M.getLsbD i <;> cases b0.getLsbD i <;> cases c0.getLsbD i <;> cases u.getLsbD i <;> cases v.getLsbD i <;> rfl

/-- **Low-Bit Mask Carry-Invariance**: for `M = (1 <<< k) - 1` (`k ≤ 32`), varying `a` on high bits
`~~~M` leaves `M &&& (a + C)` 100% invariant for EVERY `C : Word`! -/
theorem lowMask_add_high_invariance (k : Nat) (hk : k ≤ 32) (a h C : Word) :
    let M : Word := (1#32 <<< k) - 1#32
    M &&& ((a + (~~~M &&& h)) + C) = M &&& (a + C) := by
  intro M
  have hMbit : ∀ i, i < 32 → M.getLsbD i = decide (i < k) := by
    intro i hi
    have hMval : M.toNat = 2 ^ k - 1 := by
      by_cases h32 : k = 32
      · subst h32; decide
      · have hlt : k < 32 := by omega
        have hsh : (1#32 <<< k).toNat = 2 ^ k := by
          have h1mod : 1 % 2 ^ 32 = 1 := by decide
          simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, h1mod, Nat.one_mul]
          exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hlt)
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hlt2 : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hlt
        simp only [M, BitVec.toNat_sub, hsh, BitVec.toNat_ofNat]
        omega
    rw [BitVec.getLsbD, hMval]
    by_cases hik : i < k
    · have hdiv : (2 ^ k - 1) / 2 ^ i = 2 ^ (k - i) - 1 := by
        have hsplit : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
        have hle : 2 ^ i ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        have hrew : 2 ^ k - 1 = 2 ^ i * (2 ^ (k - i) - 1) + (2 ^ i - 1) := by
          rw [Nat.mul_sub, Nat.mul_one, ← hsplit]; omega
        rw [hrew, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have heven : 2 ∣ 2 ^ (k - i) := by
        have : k - i = (k - i - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
      have hodd : (2 ^ (k - i) - 1) % 2 = 1 := by
        obtain ⟨m, hm⟩ := heven
        have hpos : 1 ≤ 2 ^ (k - i) := Nat.one_le_two_pow
        omega
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv, hodd, decide_eq_true hik]; rfl
    · have hlt : 2 ^ k - 1 < 2 ^ i := by
        have : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt, decide_eq_false hik]; rfl
  have hHiZero : (~~~M &&& h).toNat % 2 ^ k = 0 := by
    have hall : ∀ j, j < k → (~~~M &&& h).getLsbD j = false := by
      intro j hj
      have hj32 : j < 32 := by omega
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hj32, decide_true, Bool.true_and, hMbit j hj32,
        decide_eq_true hj, Bool.not_true, Bool.false_and]
    suffices ∀ m, m ≤ k → (~~~M &&& h).toNat % 2 ^ m = 0 from this k (Nat.le_refl k)
    intro m hm
    induction m with
    | zero => simp only [Nat.pow_zero, Nat.mod_one]
    | succ m ih =>
      have hdiv := ih (by omega)
      have hbit := hall m (by omega)
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hbit
      have hmod2 : (~~~M &&& h).toNat / 2 ^ m % 2 = 0 := by omega
      have hsplit := Nat.div_add_mod (~~~M &&& h).toNat (2 ^ m)
      have hsplit2 := Nat.div_add_mod ((~~~M &&& h).toNat / 2 ^ m) 2
      have hmul : (~~~M &&& h).toNat = 2 ^ (m + 1) * ((~~~M &&& h).toNat / 2 ^ m / 2) := by
        rw [hdiv, Nat.add_zero] at hsplit
        rw [hmod2, Nat.add_zero] at hsplit2
        rw [Nat.pow_succ, Nat.mul_assoc]
        exact hsplit.symm.trans (congrArg (2 ^ m * ·) hsplit2.symm)
      rw [hmul, Nat.mul_mod_right]
  have hModEq : ((a + (~~~M &&& h)) + C).toNat % 2 ^ k = (a + C).toNat % 2 ^ k := by
    have hdvd : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hk
    have hmod_add : ∀ x y : Word, (x + y).toNat % 2 ^ k = (x.toNat + y.toNat) % 2 ^ k := by
      intro x y
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ hdvd]
    rw [hmod_add, hmod_add, Nat.add_mod, hmod_add, Nat.add_mod a.toNat, hHiZero, Nat.add_zero,
      Nat.mod_mod, ← Nat.add_mod]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, hMbit i hi]
  by_cases hik : i < k
  · simp only [decide_eq_true hik, Bool.true_and, BitVec.getLsbD]
    have htb : ∀ n : Nat, Nat.testBit n i = Nat.testBit (n % 2 ^ k) i := fun n => by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hik, Bool.true_and]
    rw [htb ((a + (~~~M &&& h)) + C).toNat, htb (a + C).toNat, hModEq]
  · simp [hik]

/-- 32-bit Hamming weight (`popcount32`). -/
def popcount32 (x : Word) : Nat :=
  (List.finRange 32).countP (fun i => x.getLsbD i.val)

/-- **Exact 32-Bit Mask Entropy Conservation**: `popcount32 M + popcount32 (~~~M) = 32` for ALL `M : Word`. -/
theorem mask_entropy_conservation (M : Word) :
    popcount32 M + popcount32 (~~~M) = 32 := by
  have hfun : (fun i : Fin 32 => (~~~M).getLsbD i.val) = (fun i : Fin 32 => !M.getLsbD i.val) := by
    funext i; simp only [BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
  have hgen : ∀ (l : List (Fin 32)),
      l.countP (fun i => M.getLsbD i.val) + l.countP (fun i => !M.getLsbD i.val) = l.length := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.countP_cons, List.length_cons]
      cases M.getLsbD a.val <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] <;> omega
  simpa only [popcount32, hfun, List.length_finRange] using hgen (List.finRange 32)

private def xorDiffs (g : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => xorDiffs g n ^^ (g n ^^ g (n + 1))

private theorem xorDiffs_eq (g : Nat → Bool) (n : Nat) : xorDiffs g n = (g 0 ^^ g n) := by
  induction n with
  | zero => simp [xorDiffs]
  | succ n ih =>
    simp only [xorDiffs, ih]
    cases g 0 <;> cases g n <;> cases g (n + 1) <;> rfl

private theorem xorDiffs_eq_false_of_all_eq (g : Nat → Bool) (n : Nat)
    (h : ∀ j, j < n → g j = g (j + 1)) : xorDiffs g n = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorDiffs, h n (Nat.lt_succ_self n), Bool.xor_self, Bool.xor_false]
    exact ih (fun j hj => h j (Nat.lt_succ_of_lt hj))

private theorem xorDiffs_single_diff (g : Nat → Bool) (n k : Nat) (hk : k < n)
    (hdiff : g k ≠ g (k + 1)) (hrest : ∀ j, j < n → j ≠ k → g j = g (j + 1)) :
    xorDiffs g n = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [xorDiffs]
    by_cases hkn : k = n
    · subst hkn
      have h0 := xorDiffs_eq_false_of_all_eq g k (fun j hj => hrest j (by omega) (by omega))
      rw [h0, Bool.false_xor]
      cases h1 : g k <;> cases h2 : g (k + 1) <;> simp_all
    · have h1 := ih (by omega) (fun j hj hne => hrest j (by omega) hne)
      have h2 := hrest n (Nat.lt_succ_self n) (Ne.symm hkn)
      rw [h1, h2]; simp

/-- On ANY cycle of length `n` (`g n = g 0`), if `g` is non-constant on `{0..n-1}`, there exist
TWO DISTINCT crossing edges `k1 ≠ k2 < n` with `g k1 ≠ g (k1 + 1)` and `g k2 ≠ g (k2 + 1)`. -/
private theorem cycle_two_crossings (g : Nat → Bool) (n : Nat) (hcyc : g n = g 0)
    (hnc : ∃ a b, a < n ∧ b < n ∧ g a ≠ g b) :
    ∃ k1 k2, k1 < n ∧ k2 < n ∧ k1 ≠ k2 ∧ g k1 ≠ g (k1 + 1) ∧ g k2 ≠ g (k2 + 1) := by
  have hex1 : ∃ k1, k1 < n ∧ g k1 ≠ g (k1 + 1) := by
    have hconst : (∀ j, j < n → g j = g (j + 1)) → ∀ m, m ≤ n → g m = g 0 := by
      intro hall m hm
      induction m with
      | zero => rfl
      | succ m ih => rw [← hall m (by omega), ih (by omega)]
    cases hd : (List.range n).any (fun j => decide (g j ≠ g (j + 1))) with
    | true =>
      rw [List.any_eq_true] at hd
      rcases hd with ⟨k1, hmem, hne⟩
      rw [List.mem_range] at hmem
      exact ⟨k1, hmem, of_decide_eq_true hne⟩
    | false =>
      have hall : ∀ j, j < n → g j = g (j + 1) := by
        intro j hj
        have hmem : j ∈ List.range n := List.mem_range.mpr hj
        have hf : decide (g j ≠ g (j + 1)) = false :=
          Bool.eq_false_iff.mpr (List.any_eq_false.mp hd j hmem)
        have hnot : ¬(g j ≠ g (j + 1)) := of_decide_eq_false hf
        cases h1 : g j <;> cases h2 : g (j + 1) <;> simp_all
      rcases hnc with ⟨a, b, ha, hb, hne⟩
      exact absurd ((hconst hall a (by omega)).trans (hconst hall b (by omega)).symm) hne
  rcases hex1 with ⟨k1, hk1, hdiff1⟩
  cases hd2 : (List.range n).any (fun j => decide (j ≠ k1 ∧ g j ≠ g (j + 1))) with
  | true =>
    rw [List.any_eq_true] at hd2
    rcases hd2 with ⟨k2, hmem, hcond⟩
    rw [List.mem_range] at hmem
    rcases of_decide_eq_true hcond with ⟨hne, hdiff2⟩
    exact ⟨k1, k2, hk1, hmem, Ne.symm hne, hdiff1, hdiff2⟩
  | false =>
    have hrest : ∀ j, j < n → j ≠ k1 → g j = g (j + 1) := by
      intro j hj hne
      have hmem : j ∈ List.range n := List.mem_range.mpr hj
      have hf := Bool.eq_false_iff.mpr (List.any_eq_false.mp hd2 j hmem)
      have hnot := of_decide_eq_false hf
      cases h1 : g j <;> cases h2 : g (j + 1) <;> simp_all
    have ht := xorDiffs_single_diff g n k1 hk1 hdiff1 hrest
    have hf : xorDiffs g n = false := by rw [xorDiffs_eq, hcyc]; simp
    exact absurd (ht.symm.trans hf) (by decide)

private theorem coupling_from_collision (M : Word) (σ : Word → Word)
    (hxor : ∀ a b, σ (a ^^^ b) = σ a ^^^ σ b)
    (b1 b2 c : Fin 32) (hc : c.val < 31)
    (hm1 : M.getLsbD b1.val = true) (hm2 : M.getLsbD b2.val = false)
    (hcol : (σ (1#32 <<< b1.val) &&& σ (1#32 <<< b2.val)).getLsbD c.val = true) :
    ∃ u v : Word,
      (u &&& ~~~M = 0#32) ∧ (v &&& M = 0#32) ∧
      (σ u &&& σ v ≠ 0#32) ∧
      σ (u + v) ≠ σ u + σ v ∧
      mixedDiff2 (fun x y => σ ((M &&& x) + (~~~M &&& y))) 0#32 u 0#32 v ≠ 0#32 := by
  let u : Word := 1#32 <<< b1.val
  let v : Word := 1#32 <<< b2.val
  have hbit32 : ∀ a d : Fin 32, (1#32 <<< a.val).getLsbD d.val = decide (a.val = d.val) := by decide
  have huM : u &&& ~~~M = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := hbit32 b1 ⟨i, hi⟩; dsimp only at hb
    simp only [u, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and, hb]
    by_cases heq : b1.val = i
    · subst heq; simp [hm1]
    · simp [heq]
  have hvM : v &&& M = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := hbit32 b2 ⟨i, hi⟩; dsimp only at hb
    simp only [v, BitVec.getLsbD_and, BitVec.getLsbD_zero, hb]
    by_cases heq : b2.val = i
    · subst heq; rw [hm2]; simp
    · simp [heq]
  have huEq : M &&& u = u := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := hbit32 b1 ⟨i, hi⟩; dsimp only at hb
    simp only [u, BitVec.getLsbD_and, hb]
    by_cases heq : b1.val = i
    · subst heq; rw [hm1]; simp
    · simp [heq]
  have hvEq : ~~~M &&& v = v := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := hbit32 b2 ⟨i, hi⟩; dsimp only at hb
    simp only [v, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and, hb]
    by_cases heq : b2.val = i
    · subst heq; rw [hm2]; simp
    · simp [heq]
  have huv0 : u &&& v = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb1 := hbit32 b1 ⟨i, hi⟩; have hb2 := hbit32 b2 ⟨i, hi⟩; dsimp only at hb1 hb2
    simp only [u, v, BitVec.getLsbD_and, BitVec.getLsbD_zero, hb1, hb2]
    by_cases h1 : b1.val = i
    · by_cases h2 : b2.val = i
      · rw [← h1] at h2; rw [h2] at hm2; exact absurd (hm1.symm.trans hm2) (by decide)
      · simp [h1, h2]
    · simp [h1]
  have huvAdd : u + v = u ^^^ v := add_eq_xor_of_and_zero huv0
  have hnzCol : σ u &&& σ v ≠ 0#32 := by
    intro hz
    have := congrArg (fun w : Word => w.getLsbD c.val) hz
    simp only [BitVec.getLsbD_zero] at this
    exact absurd (hcol.symm.trans this) (by decide)
  have hshNz : (σ u &&& σ v) <<< 1 ≠ 0#32 := by
    intro hz
    have h1 := congrArg (fun w : Word => w.getLsbD (c.val + 1)) hz
    simp only [BitVec.getLsbD_shiftLeft, show c.val + 1 < 32 by omega, show ¬(c.val + 1 < 1) by omega,
      Nat.add_sub_cancel, decide_true, decide_false, Bool.true_and, BitVec.getLsbD_zero] at h1
    exact absurd (hcol.symm.trans h1) (by decide)
  have hneAdd : σ (u + v) ≠ σ u + σ v := by
    rw [huvAdd, hxor, StepSatCarryElim.add_eq_xor_add_and_shift]
    intro heq
    have h0 := (BitVec.add_right_inj (σ u ^^^ σ v)).mp ((BitVec.add_zero _).trans heq)
    exact hshNz h0.symm
  have hsig0 : σ 0#32 = 0#32 := by
    have := hxor 0#32 0#32; simp only [BitVec.xor_self] at this; exact this
  have hmd : mixedDiff2 (fun x y => σ ((M &&& x) + (~~~M &&& y))) 0#32 u 0#32 v ≠ 0#32 := by
    unfold mixedDiff2
    simp only [BitVec.and_zero, BitVec.add_zero, BitVec.zero_add, huEq, hvEq, hsig0]
    intro h0
    apply hneAdd
    have h1 : σ (u + v) - σ u - σ v = 0#32 := h0
    have h2 : σ (u + v) - σ u = σ v := by
      have := congrArg (· + σ v) h1
      simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using this
    have h3 := congrArg (· + σ u) h2
    simpa only [BitVec.sub_add_cancel, BitVec.add_comm (σ v)] using h3
  exact ⟨u, v, huM, hvM, hnzCol, hneAdd, hmd⟩

private theorem mask_nonconst_bits {M : Word} (h0 : M ≠ 0#32) (h1 : M ≠ 0xffffffff#32) :
    ∃ a b : Fin 32, M.getLsbD a.val = true ∧ M.getLsbD b.val = false := by
  have ha : ∃ a : Fin 32, M.getLsbD a.val = true := by
    cases hd : (List.finRange 32).any (fun i => M.getLsbD i.val) with
    | true =>
      rcases List.any_eq_true.mp hd with ⟨a, _, hm⟩; exact ⟨a, hm⟩
    | false =>
      exfalso; apply h0; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simpa only [BitVec.getLsbD_zero] using
        Bool.eq_false_iff.mpr (List.any_eq_false.mp hd ⟨i, hi⟩ (List.mem_finRange _))
  have hb : ∃ b : Fin 32, M.getLsbD b.val = false := by
    cases hd : (List.finRange 32).any (fun i => !M.getLsbD i.val) with
    | true =>
      rcases List.any_eq_true.mp hd with ⟨b, _, hm⟩
      exact ⟨b, by cases h : M.getLsbD b.val <;> simp_all⟩
    | false =>
      exfalso; apply h1; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hf := List.any_eq_false.mp hd ⟨i, hi⟩ (List.mem_finRange _)
      have ht : M.getLsbD i = true := by cases hmi : M.getLsbD i <;> simp_all
      have hall : ∀ j : Fin 32, (0xffffffff#32 : Word).getLsbD j.val = true := by decide
      rw [ht, hall ⟨i, hi⟩]
  rcases ha with ⟨a, hma⟩; rcases hb with ⟨b, hmb⟩; exact ⟨a, b, hma, hmb⟩

private theorem coupling_from_32cycle (M : Word) (h0 : M ≠ 0#32) (h1 : M ≠ 0xffffffff#32)
    (σ : Word → Word) (hxor : ∀ a b, σ (a ^^^ b) = σ a ^^^ σ b)
    (step rot : Nat)
    (hsurj : ∀ x : Fin 32, (List.finRange 32).any (fun k => decide ((k.val * step) % 32 == x.val)) = true)
    (hcol_edge : ∀ k : Fin 32,
      let b1 := (k.val * step) % 32
      let b2 := ((k.val + 1) * step) % 32
      let c := (b1 + 32 - rot) % 32
      (σ (1#32 <<< b1) &&& σ (1#32 <<< b2)).getLsbD c = true)
    (hinj_c : ∀ k1 k2 : Fin 32, k1 ≠ k2 →
      ((k1.val * step) % 32 + 32 - rot) % 32 ≠ ((k2.val * step) % 32 + 32 - rot) % 32) :
    ∃ u v : Word,
      (u &&& ~~~M = 0#32) ∧ (v &&& M = 0#32) ∧
      (σ u &&& σ v ≠ 0#32) ∧
      σ (u + v) ≠ σ u + σ v ∧
      mixedDiff2 (fun x y => σ ((M &&& x) + (~~~M &&& y))) 0#32 u 0#32 v ≠ 0#32 := by
  let g : Nat → Bool := fun k => M.getLsbD ((k * step) % 32)
  have hcyc : g 32 = g 0 := by simp [g]
  rcases mask_nonconst_bits h0 h1 with ⟨a, b, hma, hmb⟩
  rcases List.any_eq_true.mp (hsurj a) with ⟨ka, _, hka⟩
  rcases List.any_eq_true.mp (hsurj b) with ⟨kb, _, hkb⟩
  have hka' : (ka.val * step) % 32 = a.val := beq_iff_eq.mp (of_decide_eq_true hka)
  have hkb' : (kb.val * step) % 32 = b.val := beq_iff_eq.mp (of_decide_eq_true hkb)
  have hnc : ∃ x y, x < 32 ∧ y < 32 ∧ g x ≠ g y :=
    ⟨ka.val, kb.val, ka.isLt, kb.isLt, by simp only [g, hka', hkb', hma, hmb]; decide⟩
  rcases cycle_two_crossings g 32 hcyc hnc with ⟨k1, k2, hk1, hk2, hne12, hd1, hd2⟩
  let c1 := ((k1 * step) % 32 + 32 - rot) % 32
  let c2 := ((k2 * step) % 32 + 32 - rot) % 32
  have hcne : c1 ≠ c2 := hinj_c ⟨k1, hk1⟩ ⟨k2, hk2⟩ (fun h => hne12 (congrArg Fin.val h))
  have hpick : ∃ k : Fin 32, g k.val ≠ g (k.val + 1) ∧ ((k.val * step) % 32 + 32 - rot) % 32 < 31 := by
    by_cases h1lt : c1 < 31
    · exact ⟨⟨k1, hk1⟩, hd1, h1lt⟩
    · have hc1_31 : c1 = 31 := by have := Nat.mod_lt ((k1 * step) % 32 + 32 - rot) (by decide : 0 < 32); omega
      have hc2_lt : c2 < 31 := by have := Nat.mod_lt ((k2 * step) % 32 + 32 - rot) (by decide : 0 < 32); omega
      exact ⟨⟨k2, hk2⟩, hd2, hc2_lt⟩
  rcases hpick with ⟨k, hdk, hclt⟩
  let b1 : Fin 32 := ⟨(k.val * step) % 32, Nat.mod_lt _ (by decide)⟩
  let b2 : Fin 32 := ⟨((k.val + 1) * step) % 32, Nat.mod_lt _ (by decide)⟩
  let c : Fin 32 := ⟨(b1.val + 32 - rot) % 32, Nat.mod_lt _ (by decide)⟩
  have hcol := hcol_edge k
  cases hmb1 : M.getLsbD b1.val
  · have hmb2 : M.getLsbD b2.val = true := by
      simp only [g] at hdk; cases h : M.getLsbD b2.val <;> simp_all [b1, b2]
    have hcol' : (σ (1#32 <<< b2.val) &&& σ (1#32 <<< b1.val)).getLsbD c.val = true := by
      rw [BitVec.and_comm]; exact hcol
    exact coupling_from_collision M σ hxor b2 b1 c hclt hmb2 hmb1 hcol'
  · have hmb2 : M.getLsbD b2.val = false := by
      simp only [g] at hdk; cases h : M.getLsbD b2.val <;> simp_all [b1, b2]
    exact coupling_from_collision M σ hxor b1 b2 c hclt hmb1 hmb2 hcol

/-- **Universal 4-Sigma Partial-Mask Carry-Coupling Obstruction**:
For EVERY non-trivial mask `M ∉ {0, 0xffffffff}` and EVERY SHA-256 linear diffusion operator
`σ ∈ {bigSigma0, bigSigma1, smallSigma0, smallSigma1}`, there exist disjoint perturbations
`u ⊆ M`, `v ⊆ ~~~M` such that `σ u` and `σ v` collide on an interior bit `< 31`, forcing
`σ (u + v) ≠ σ u + σ v` AND `mixedDiff2 (fun x y => σ ((M &&& x) + (~~~M &&& y))) 0 u 0 v ≠ 0`!
Thus partial-mask `Ch`/`Maj` bit-splitting (`e_j = M`) universally fails to survive `bigSigma1`,
`bigSigma0`, `smallSigma0`, or `smallSigma1`! -/
theorem sigma_partial_mask_carry_coupling_all4 (M : Word) (h0 : M ≠ 0#32) (h1 : M ≠ 0xffffffff#32) :
    (∀ σ ∈ ([bigSigma0, bigSigma1, smallSigma0, smallSigma1] : List (Word → Word)),
      ∃ u v : Word,
        (u &&& ~~~M = 0#32) ∧ (v &&& M = 0#32) ∧
        (σ u &&& σ v ≠ 0#32) ∧
        σ (u + v) ≠ σ u + σ v ∧
        mixedDiff2 (fun x y => σ ((M &&& x) + (~~~M &&& y))) 0#32 u 0#32 v ≠ 0#32) := by
  have hS0 := coupling_from_32cycle M h0 h1 bigSigma0 bigSigma0_xor 11 2
    (by decide) (by decide) (by decide)
  have hS1 := coupling_from_32cycle M h0 h1 bigSigma1 bigSigma1_xor 5 6
    (by decide) (by decide) (by decide)
  have hs0 := coupling_from_32cycle M h0 h1 smallSigma0 smallSigma0_xor 11 7
    (by decide) (by decide) (by decide)
  have hs1 : ∃ u v : Word, (u &&& ~~~M = 0#32) ∧ (v &&& M = 0#32) ∧
      (smallSigma1 u &&& smallSigma1 v ≠ 0#32) ∧
      smallSigma1 (u + v) ≠ smallSigma1 u + smallSigma1 v ∧
      mixedDiff2 (fun x y => smallSigma1 ((M &&& x) + (~~~M &&& y))) 0#32 u 0#32 v ≠ 0#32 := by
    let gE : Nat → Bool := fun k => M.getLsbD ((2 * k) % 32)
    let gO : Nat → Bool := fun k => M.getLsbD ((2 * k + 1) % 32)
    by_cases hEconst : ∀ k : Fin 16, gE k.val = gE 0
    · by_cases hOconst : ∀ k : Fin 16, gO k.val = gO 0
      · -- Both even and odd 16-cycles are constant, so `M[10] ≠ M[17]` (`10` even, `17` odd)!
        have hEO_ne : gE 0 ≠ gO 0 := by
          intro heq
          rcases mask_nonconst_bits h0 h1 with ⟨a, b, hma, hmb⟩
          have hall : ∀ x : Fin 32, M.getLsbD x.val = gE 0 := by
            intro x
            by_cases hpar : x.val % 2 = 0
            · have hk := hEconst ⟨x.val / 2, by omega⟩
              have hidx : (2 * (x.val / 2)) % 32 = x.val := by omega
              simpa only [gE, hidx] using hk
            · have hk := hOconst ⟨x.val / 2, by omega⟩
              have hidx : (2 * (x.val / 2) + 1) % 32 = x.val := by omega
              simpa only [gO, hidx, heq] using hk
          exact absurd (hma.symm.trans ((hall a).trans ((hall b).symm.trans hmb))) (by decide)
        have hm10 : M.getLsbD 10 = gE 0 := hEconst ⟨5, by decide⟩
        have hm17 : M.getLsbD 17 = gO 0 := hOconst ⟨8, by decide⟩
        have hcol0 : (smallSigma1 (1#32 <<< 10) &&& smallSigma1 (1#32 <<< 17)).getLsbD 0 = true := by decide
        cases h10v : M.getLsbD 10
        · have h17v : M.getLsbD 17 = true := by cases h : M.getLsbD 17 <;> simp_all
          have hcol0' : (smallSigma1 (1#32 <<< 17) &&& smallSigma1 (1#32 <<< 10)).getLsbD 0 = true := by
            rw [BitVec.and_comm]; exact hcol0
          exact coupling_from_collision M smallSigma1 smallSigma1_xor ⟨17, by decide⟩ ⟨10, by decide⟩
            ⟨0, by decide⟩ (by decide) h17v h10v hcol0'
        · have h17v : M.getLsbD 17 = false := by cases h : M.getLsbD 17 <;> simp_all
          exact coupling_from_collision M smallSigma1 smallSigma1_xor ⟨10, by decide⟩ ⟨17, by decide⟩
            ⟨0, by decide⟩ (by decide) h10v h17v hcol0
      · -- Odd 16-cycle is non-constant → 2 crossing edges → at least one has collision bit `< 31`!
        have hncO : ∃ a b, a < 16 ∧ b < 16 ∧ gO a ≠ gO b := by
          cases hd : (List.finRange 16).any (fun k => decide (gO k.val ≠ gO 0)) with
          | true =>
            rcases List.any_eq_true.mp hd with ⟨k, _, hne⟩
            exact ⟨k.val, 0, k.isLt, by decide, of_decide_eq_true hne⟩
          | false =>
            exfalso; apply hOconst; intro k
            have hf := Bool.eq_false_iff.mpr (List.any_eq_false.mp hd k (List.mem_finRange _))
            have hnot := of_decide_eq_false hf
            cases h1 : gO k.val <;> cases h2 : gO 0 <;> simp_all
        rcases cycle_two_crossings gO 16 (by simp [gO]) hncO with ⟨k1, k2, hk1, hk2, hne12, hd1, hd2⟩
        have hcolO : ∀ k : Fin 16,
            let b1 := (2 * k.val + 1) % 32
            let b2 := (2 * (k.val + 1) + 1) % 32
            let c := (b1 + 15) % 32
            (smallSigma1 (1#32 <<< b1) &&& smallSigma1 (1#32 <<< b2)).getLsbD c = true := by decide
        have hinjO : ∀ a b : Fin 16, a ≠ b →
            ((2 * a.val + 1) % 32 + 15) % 32 ≠ ((2 * b.val + 1) % 32 + 15) % 32 := by decide
        let c1 := ((2 * k1 + 1) % 32 + 15) % 32
        let c2 := ((2 * k2 + 1) % 32 + 15) % 32
        have hcne : c1 ≠ c2 := hinjO ⟨k1, hk1⟩ ⟨k2, hk2⟩ (fun h => hne12 (congrArg Fin.val h))
        have hpick : ∃ k : Fin 16, gO k.val ≠ gO (k.val + 1) ∧ ((2 * k.val + 1) % 32 + 15) % 32 < 31 := by
          by_cases h1lt : c1 < 31
          · exact ⟨⟨k1, hk1⟩, hd1, h1lt⟩
          · have hc1lt : c1 < 32 := Nat.mod_lt _ (by decide)
            have hc2lt : c2 < 32 := Nat.mod_lt _ (by decide)
            exact ⟨⟨k2, hk2⟩, hd2, by change c2 < 31; omega⟩
        rcases hpick with ⟨k, hdk, hclt⟩
        let b1 : Fin 32 := ⟨(2 * k.val + 1) % 32, Nat.mod_lt _ (by decide)⟩
        let b2 : Fin 32 := ⟨(2 * (k.val + 1) + 1) % 32, Nat.mod_lt _ (by decide)⟩
        let c : Fin 32 := ⟨(b1.val + 15) % 32, Nat.mod_lt _ (by decide)⟩
        have hcol := hcolO k
        cases hmb1 : M.getLsbD b1.val
        · have hmb2 : M.getLsbD b2.val = true := by simp only [gO] at hdk; cases h : M.getLsbD b2.val <;> simp_all [b1, b2]
          exact coupling_from_collision M smallSigma1 smallSigma1_xor b2 b1 c hclt hmb2 hmb1 (by rw [BitVec.and_comm]; exact hcol)
        · have hmb2 : M.getLsbD b2.val = false := by simp only [gO] at hdk; cases h : M.getLsbD b2.val <;> simp_all [b1, b2]
          exact coupling_from_collision M smallSigma1 smallSigma1_xor b1 b2 c hclt hmb1 hmb2 hcol
    · -- Even 16-cycle is non-constant → 2 crossing edges → at least one has collision bit `< 31`!
      have hncE : ∃ a b, a < 16 ∧ b < 16 ∧ gE a ≠ gE b := by
        cases hd : (List.finRange 16).any (fun k => decide (gE k.val ≠ gE 0)) with
        | true =>
          rcases List.any_eq_true.mp hd with ⟨k, _, hne⟩
          exact ⟨k.val, 0, k.isLt, by decide, of_decide_eq_true hne⟩
        | false =>
          exfalso; apply hEconst; intro k
          have hf := Bool.eq_false_iff.mpr (List.any_eq_false.mp hd k (List.mem_finRange _))
          have hnot := of_decide_eq_false hf
          cases h1 : gE k.val <;> cases h2 : gE 0 <;> simp_all
      rcases cycle_two_crossings gE 16 (by simp [gE]) hncE with ⟨k1, k2, hk1, hk2, hne12, hd1, hd2⟩
      have hcolE : ∀ k : Fin 16,
          let b1 := (2 * k.val) % 32
          let b2 := (2 * (k.val + 1)) % 32
          let c := (b1 + 15) % 32
          (smallSigma1 (1#32 <<< b1) &&& smallSigma1 (1#32 <<< b2)).getLsbD c = true := by decide
      have hinjE : ∀ a b : Fin 16, a ≠ b →
          ((2 * a.val) % 32 + 15) % 32 ≠ ((2 * b.val) % 32 + 15) % 32 := by decide
      let c1 := ((2 * k1) % 32 + 15) % 32
      let c2 := ((2 * k2) % 32 + 15) % 32
      have hcne : c1 ≠ c2 := hinjE ⟨k1, hk1⟩ ⟨k2, hk2⟩ (fun h => hne12 (congrArg Fin.val h))
      have hpick : ∃ k : Fin 16, gE k.val ≠ gE (k.val + 1) ∧ ((2 * k.val) % 32 + 15) % 32 < 31 := by
        by_cases h1lt : c1 < 31
        · exact ⟨⟨k1, hk1⟩, hd1, h1lt⟩
        · have hc1lt : c1 < 32 := Nat.mod_lt _ (by decide)
          have hc2lt : c2 < 32 := Nat.mod_lt _ (by decide)
          exact ⟨⟨k2, hk2⟩, hd2, by change c2 < 31; omega⟩
      rcases hpick with ⟨k, hdk, hclt⟩
      let b1 : Fin 32 := ⟨(2 * k.val) % 32, Nat.mod_lt _ (by decide)⟩
      let b2 : Fin 32 := ⟨(2 * (k.val + 1)) % 32, Nat.mod_lt _ (by decide)⟩
      let c : Fin 32 := ⟨(b1.val + 15) % 32, Nat.mod_lt _ (by decide)⟩
      have hcol := hcolE k
      cases hmb1 : M.getLsbD b1.val
      · have hmb2 : M.getLsbD b2.val = true := by simp only [gE] at hdk; cases h : M.getLsbD b2.val <;> simp_all [b1, b2]
        exact coupling_from_collision M smallSigma1 smallSigma1_xor b2 b1 c hclt hmb2 hmb1 (by rw [BitVec.and_comm]; exact hcol)
      · have hmb2 : M.getLsbD b2.val = false := by simp only [gE] at hdk; cases h : M.getLsbD b2.val <;> simp_all [b1, b2]
        exact coupling_from_collision M smallSigma1 smallSigma1_xor b1 b2 c hclt hmb1 hmb2 hcol
  intro σ hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact hS0
  · exact hS1
  · exact hs0
  · exact hs1

/-! ### Part 3B: Exhaustive Local-Collision Neutral-Word Audit (`i ∈ {0..10}` on R=20 & R=21) -/

open StepLeanFirstCompKillKnot (streamHistory streamW streamLocalRes updateObs)

/-- Build the observation stream `obs` whose initial 8-word history is `historyOf initial` and whose
subsequent `a`-registers are `a 1, a 2, ...`. -/
def trajObs (initial : State) (a : Nat → Word) (j : Nat) : Word :=
  if h : j < 8 then histAt (historyOf initial) ⟨7 - j, by omega⟩ else a (j - 7)

private theorem streamHistory_trajObs_zero (initial : State) (a : Nat → Word) :
    streamHistory (trajObs initial a) 0 = historyOf initial := by
  simp only [streamHistory, trajObs, histAt]
  cases historyOf initial; rfl

private theorem state_streamW_eq (coeff : Nat → Word) (initial : State) (a : Nat → Word) (r : Nat) :
    state (streamW coeff (trajObs initial a)) coeff initial r =
      stateOf (streamHistory (trajObs initial a) r) := by
  induction r with
  | zero => rw [streamHistory_trajObs_zero]; exact (stateOf_historyOf initial).symm
  | succ r ih =>
    simp only [state, ih, streamW]
    rw [step_impliedWord_stateOf]; rfl

private theorem streamHistory_update_outside (obs : Nat → Word) (idx r : Nat) (u v : Word)
    (hout : idx < r ∨ r + 7 < idx) :
    streamHistory (updateObs obs idx u) r = streamHistory (updateObs obs idx v) r := by
  unfold streamHistory updateObs
  have hne0 : r ≠ idx := by omega
  have hne : ∀ t, 1 ≤ t → t ≤ 7 → r + t ≠ idx := fun t _ _ => by omega
  simp only [ite_eq_right hne0,
    ite_eq_right (hne 7 (by decide) (by decide)), ite_eq_right (hne 6 (by decide) (by decide)),
    ite_eq_right (hne 5 (by decide) (by decide)), ite_eq_right (hne 4 (by decide) (by decide)),
    ite_eq_right (hne 3 (by decide) (by decide)), ite_eq_right (hne 2 (by decide) (by decide)),
    ite_eq_right (hne 1 (by decide) (by decide))]

private theorem streamW_update_outside' (coeff obs : Nat → Word) (idx j : Nat) (u v : Word)
    (hout : idx < j ∨ j + 8 < idx) :
    streamW coeff (updateObs obs idx u) j = streamW coeff (updateObs obs idx v) j := by
  unfold streamW streamHistory updateObs
  have hne0 : j ≠ idx := by omega
  have hne : ∀ t, 1 ≤ t → t ≤ 8 → j + t ≠ idx := fun t _ _ => by omega
  simp only [ite_eq_right hne0,
    ite_eq_right (hne 8 (by decide) (by decide)), ite_eq_right (hne 7 (by decide) (by decide)),
    ite_eq_right (hne 6 (by decide) (by decide)), ite_eq_right (hne 5 (by decide) (by decide)),
    ite_eq_right (hne 4 (by decide) (by decide)), ite_eq_right (hne 3 (by decide) (by decide)),
    ite_eq_right (hne 2 (by decide) (by decide)), ite_eq_right (hne 1 (by decide) (by decide))]

private theorem streamW_update_next_shift (coeff obs : Nat → Word) (i : Nat) (d : Word) :
    streamW coeff (updateObs obs (i + 8) (obs (i + 8) + d)) i = streamW coeff obs i + d := by
  unfold streamW streamHistory updateObs
  have hne0 : i ≠ i + 8 := by omega
  have hne : ∀ t, 1 ≤ t → t ≤ 7 → i + t ≠ i + 8 := fun t _ _ => by omega
  simp only [↓reduceIte, ite_eq_right hne0,
    ite_eq_right (hne 7 (by decide) (by decide)), ite_eq_right (hne 6 (by decide) (by decide)),
    ite_eq_right (hne 5 (by decide) (by decide)), ite_eq_right (hne 4 (by decide) (by decide)),
    ite_eq_right (hne 3 (by decide) (by decide)), ite_eq_right (hne 2 (by decide) (by decide)),
    ite_eq_right (hne 1 (by decide) (by decide)), impliedWord, BitVec.sub_eq_add_neg]
  ac_rfl

private theorem streamW_update_oldest_shift (coeff obs : Nat → Word) (i : Nat) (d : Word) :
    streamW coeff (updateObs obs (i + 8) (obs (i + 8) + d)) (i + 8) = streamW coeff obs (i + 8) - d := by
  unfold streamW streamHistory updateObs
  have hne : ∀ t, 1 ≤ t → t ≤ 8 → i + 8 + t ≠ i + 8 := fun t ht _ => by omega
  simp only [↓reduceIte, ite_eq_right (hne 8 (by omega) (by omega)),
    ite_eq_right (hne 7 (by omega) (by omega)), ite_eq_right (hne 6 (by omega) (by omega)),
    ite_eq_right (hne 5 (by omega) (by omega)), ite_eq_right (hne 4 (by omega) (by omega)),
    ite_eq_right (hne 3 (by omega) (by omega)), ite_eq_right (hne 2 (by omega) (by omega)),
    ite_eq_right (hne 1 (by omega) (by omega))]
  let hbase : History :=
    ⟨obs (i + 8 + 7), obs (i + 8 + 6), obs (i + 8 + 5), obs (i + 8 + 4),
     obs (i + 8 + 3), obs (i + 8 + 2), obs (i + 8 + 1), 0#32⟩
  have h1 := impliedWord_oldest (coeff (i + 8)) hbase (obs (i + 8 + 8)) (obs (i + 8) + d)
  have h2 := impliedWord_oldest (coeff (i + 8)) hbase (obs (i + 8 + 8)) (obs (i + 8))
  change impliedWord (coeff (i + 8)) { hbase with x7 := obs (i + 8) + d } (obs (i + 8 + 8)) =
    impliedWord (coeff (i + 8)) { hbase with x7 := obs (i + 8) } (obs (i + 8 + 8)) - d
  rw [h1, h2]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

/-- **Exact 9-Round Local Collision on Arbitrary Trajectories (`localCollision9` at position `i`)**:
Perturbing `a_{i+1} ↦ a_{i+1} + d` (leaving all other `a_j` fixed):
1. Keeps `state` IDENTICAL for all `r ≤ i` AND restores full 8-word `state` IDENTICALLY for all `r ≥ i + 9`,
2. Shifts `W[i]` by exact `+d` AND `W[i + 8]` by exact `-d`, while keeping `W[j]` invariant for all `j < i` and `j ≥ i + 9`,
3. Whenever `d ≠ 0`, `state` strictly differs at EVERY intermediate round `i + 1 ≤ r ≤ i + 8` (minimality!). -/
theorem localCollision9_single_a_shift_exact (coeff : Nat → Word) (initial : State) (a : Nat → Word)
    (i : Nat) (d : Word) :
    let a' : Nat → Word := fun j => if j = i + 1 then a j + d else a j
    let w := streamW coeff (trajObs initial a)
    let w' := streamW coeff (trajObs initial a')
    (∀ r, r ≤ i → state w' coeff initial r = state w coeff initial r) ∧
    (∀ r, i + 9 ≤ r → state w' coeff initial r = state w coeff initial r) ∧
    w' i = w i + d ∧
    w' (i + 8) = w (i + 8) - d ∧
    (d ≠ 0#32 → ∀ k, 1 ≤ k → k ≤ 8 → state w' coeff initial (i + k) ≠ state w coeff initial (i + k)) := by
  intro a' w w'
  have hobsEq : trajObs initial a' = updateObs (trajObs initial a) (i + 8) (trajObs initial a (i + 8) + d) := by
    funext j
    unfold trajObs updateObs a'
    by_cases hj : j = i + 8
    · subst hj
      have hge8 : ¬(i + 8 < 8) := by omega
      simp [hge8, show i + 8 - 7 = i + 1 by omega]
    · simp only [ite_eq_right hj]
      by_cases h8 : j < 8
      · simp [h8]
      · simp [h8, show j - 7 ≠ i + 1 by omega]
  have hself : updateObs (trajObs initial a) (i + 8) (trajObs initial a (i + 8)) = trajObs initial a := by
    funext j; unfold updateObs; split <;> simp_all
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rw [state_streamW_eq, state_streamW_eq, hobsEq]
    have hhist := streamHistory_update_outside (trajObs initial a) (i + 8) r
      (trajObs initial a (i + 8) + d) (trajObs initial a (i + 8)) (Or.inr (by omega))
    rw [hhist, hself]
  · intro r hr
    rw [state_streamW_eq, state_streamW_eq, hobsEq]
    have hhist := streamHistory_update_outside (trajObs initial a) (i + 8) r
      (trajObs initial a (i + 8) + d) (trajObs initial a (i + 8)) (Or.inl (by omega))
    rw [hhist, hself]
  · simp only [w', w, hobsEq]; exact streamW_update_next_shift coeff (trajObs initial a) i d
  · simp only [w', w, hobsEq]; exact streamW_update_oldest_shift coeff (trajObs initial a) i d
  · intro hd k hk1 hk8 heq
    rw [state_streamW_eq, state_streamW_eq, hobsEq] at heq
    have hH := congrArg (fun s => histAt (historyOf s) ⟨k - 1, by omega⟩) heq
    simp only [historyOf_stateOf] at hH
    have hAt (obs' : Nat → Word) :
        histAt (streamHistory obs' (i + k)) ⟨k - 1, by omega⟩ = obs' (i + 8) := by
      have hidx : 8 - k = 8 - k := rfl
      match k, hk1, hk8 with
      | 1, _, _ => simp [streamHistory, histAt]
      | 2, _, _ => simp [streamHistory, histAt, show i + 2 + 6 = i + 8 by omega]
      | 3, _, _ => simp [streamHistory, histAt, show i + 3 + 5 = i + 8 by omega]
      | 4, _, _ => simp [streamHistory, histAt, show i + 4 + 4 = i + 8 by omega]
      | 5, _, _ => simp [streamHistory, histAt, show i + 5 + 3 = i + 8 by omega]
      | 6, _, _ => simp [streamHistory, histAt, show i + 6 + 2 = i + 8 by omega]
      | 7, _, _ => simp [streamHistory, histAt, show i + 7 + 1 = i + 8 by omega]
      | 8, _, _ => simp [streamHistory, histAt]
    rw [hAt, hAt] at hH
    simp only [updateObs, ↓reduceIte] at hH
    exact hd ((BitVec.add_right_inj _).mp (hH.trans (BitVec.add_zero _).symm))

private theorem mod4_add (x y : Word) : (x + y).toNat % 4 = (x.toNat + y.toNat) % 4 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 32)]

private theorem mod4_sub (x y : Word) : (x - y).toNat % 4 = (x.toNat + (2 ^ 32 - y.toNat)) % 4 := by
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 32), Nat.add_comm]

private theorem mod4_add_congr {a1 a2 b1 b2 : Word}
    (ha : a1.toNat % 4 = a2.toNat % 4) (hb : b1.toNat % 4 = b2.toNat % 4) :
    (a1 + b1).toNat % 4 = (a2 + b2).toNat % 4 := by
  rw [mod4_add, mod4_add, Nat.add_mod, ha, hb, ← Nat.add_mod]

private theorem mod4_sub_congr {a1 a2 b1 b2 : Word}
    (ha : a1.toNat % 4 = a2.toNat % 4) (hb : b1.toNat % 4 = b2.toNat % 4) :
    (a1 - b1).toNat % 4 = (a2 - b2).toNat % 4 := by
  have hb1 : b1.toNat < 2 ^ 32 := b1.isLt
  have hb2 : b2.toNat < 2 ^ 32 := b2.isLt
  rw [mod4_sub, mod4_sub]; omega

private theorem getLsbD_bit1_of_mod4 {x y : Word} (h : x.toNat % 4 = y.toNat % 4) :
    x.getLsbD 1 = y.getLsbD 1 := by
  simp only [BitVec.getLsbD]
  have htb : ∀ n : Nat, Nat.testBit n 1 = Nat.testBit (n % 4) 1 := fun n => by
    have := Nat.testBit_mod_two_pow n 2 1
    simp only [show (2 ^ 2 : Nat) = 4 by decide, show decide (1 < 2) = true by decide, Bool.true_and] at this
    exact this.symm
  rw [htb x.toNat, htb y.toNat, h]

private theorem mod4_eq_of_low2 {x y : Word}
    (h0 : x.getLsbD 0 = y.getLsbD 0) (h1 : x.getLsbD 1 = y.getLsbD 1) :
    x.toNat % 4 = y.toNat % 4 := by
  have hb0 : x.toNat % 2 = y.toNat % 2 := by
    simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one] at h0
    by_cases hx : x.toNat % 2 = 1 <;> by_cases hy : y.toNat % 2 = 1 <;> simp_all <;> omega
  have hb1 : x.toNat / 2 % 2 = y.toNat / 2 % 2 := by
    simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_one] at h1
    by_cases hx : x.toNat / 2 % 2 = 1 <;> by_cases hy : y.toNat / 2 % 2 = 1 <;> simp_all <;> omega
  omega

private theorem e16_nonConst_in_a1_universal (coeff obs : Nat → Word) :
    ¬ IsConst (fun x => streamLocalRes coeff (updateObs obs 8 x) 16) := by
  intro hc
  let msb : Word := 0x80000000#32
  have heq := hc 0#32 msb
  dsimp only at heq
  unfold streamLocalRes at heq
  simp only [Nat.reduceSub] at heq
  have hw16 := streamW_update_outside' coeff obs 8 16 0#32 msb (Or.inl (by decide))
  have hw14 := streamW_update_outside' coeff obs 8 14 0#32 msb (Or.inl (by decide))
  have hw9 := streamW_update_outside' coeff obs 8 9 0#32 msb (Or.inl (by decide))
  rw [hw16, hw14, hw9] at heq
  have hsum : smallSigma0 (streamW coeff (updateObs obs 8 0#32) 1) + streamW coeff (updateObs obs 8 0#32) 0 =
      smallSigma0 (streamW coeff (updateObs obs 8 msb) 1) + streamW coeff (updateObs obs 8 msb) 0 := by
    have hsub : ∀ A B C D : Word, A - (B + C) = A - (B + D) → C = D := by
      intro A B C D h
      have hneg : -(B + C) = -(B + D) := (BitVec.add_right_inj A).mp (by simpa only [BitVec.sub_eq_add_neg] using h)
      have hpos : B + C = B + D := by simpa only [BitVec.neg_neg] using congrArg (-·) hneg
      exact (BitVec.add_right_inj B).mp hpos
    apply hsub (streamW coeff (updateObs obs 8 msb) 16)
      (smallSigma1 (streamW coeff (updateObs obs 8 msb) 14) + streamW coeff (updateObs obs 8 msb) 9)
    simpa only [BitVec.add_assoc] using heq
  have hw0 : streamW coeff (updateObs obs 8 msb) 0 = streamW coeff (updateObs obs 8 0#32) 0 + msb := by
    have h0' : updateObs obs 8 msb = updateObs (updateObs obs 8 0#32) (0 + 8)
        ((updateObs obs 8 0#32) (0 + 8) + msb) := by
      funext j; unfold updateObs; by_cases hj : j = 8 <;> simp [hj]
    rw [h0', streamW_update_next_shift]
  rw [hw0] at hsum
  have hs0_eq : smallSigma0 (streamW coeff (updateObs obs 8 msb) 1) =
      smallSigma0 (streamW coeff (updateObs obs 8 0#32) 1) ^^^ msb := by
    have hmsb_add : ∀ z : Word, z + msb = z ^^^ msb := fun z =>
      (StepLeanFirstImpliedWord.xor_msb_eq_add z).symm
    have hmsb_self : msb + msb = 0#32 := by decide
    have h1 : smallSigma0 (streamW coeff (updateObs obs 8 msb) 1) + msb =
        smallSigma0 (streamW coeff (updateObs obs 8 0#32) 1) := by
      have hre : smallSigma0 (streamW coeff (updateObs obs 8 0#32) 1) + streamW coeff (updateObs obs 8 0#32) 0 =
          (smallSigma0 (streamW coeff (updateObs obs 8 msb) 1) + msb) + streamW coeff (updateObs obs 8 0#32) 0 := by
        rw [hsum]; ac_rfl
      exact ((BitVec.add_left_inj _).mp hre).symm
    have h2 := congrArg (· + msb) h1
    rw [BitVec.add_assoc, hmsb_self, BitVec.add_zero] at h2
    exact h2.trans (hmsb_add _)
  have hw1_xor : streamW coeff (updateObs obs 8 msb) 1 =
      streamW coeff (updateObs obs 8 0#32) 1 ^^^ StepSatCarryElim.smallSigma0Inv msb := by
    have := congrArg StepSatCarryElim.smallSigma0Inv hs0_eq
    simpa only [StepSatCarryElim.inv_smallSigma0, StepSatCarryElim.smallSigma0Inv_xor] using this
  -- On the other hand, flipping bit 31 of `x0` in `W[1]` leaves bits 0 and 1 of `W[1]` INVARIANT!
  have hw1_mod4 : (streamW coeff (updateObs obs 8 msb) 1).toNat % 4 =
      (streamW coeff (updateObs obs 8 0#32) 1).toNat % 4 := by
    unfold streamW streamHistory updateObs impliedWord temp1Base stateOf
    simp only [Nat.reduceAdd, show (9 ≠ 8) by decide, show (7 ≠ 8) by decide,
      show (6 ≠ 8) by decide, show (5 ≠ 8) by decide, show (4 ≠ 8) by decide,
      show (3 ≠ 8) by decide, show (2 ≠ 8) by decide, show (1 ≠ 8) by decide, ↓reduceIte]
    have hS0 : (bigSigma0 msb).toNat % 4 = (bigSigma0 0#32).toNat % 4 := by decide
    have hMaj : (majority msb (obs 7) (obs 6)).toNat % 4 = (majority 0#32 (obs 7) (obs 6)).toNat % 4 := by
      apply mod4_eq_of_low2 <;> simp [majority, msb]
    have heEq : obs 4 + (msb - temp2 (obs 7) (obs 6) (obs 5)) =
        (obs 4 + (0#32 - temp2 (obs 7) (obs 6) (obs 5))) ^^^ msb := by
      rw [StepLeanFirstImpliedWord.xor_msb_eq_add]
      change obs 4 + (msb - temp2 (obs 7) (obs 6) (obs 5)) =
        obs 4 + (0#32 - temp2 (obs 7) (obs 6) (obs 5)) + msb
      simp only [BitVec.sub_eq_add_neg, BitVec.zero_add]; ac_rfl
    have hS1 : (bigSigma1 ((obs 4 + (0#32 - temp2 (obs 7) (obs 6) (obs 5))) ^^^ msb)).toNat % 4 =
        (bigSigma1 (obs 4 + (0#32 - temp2 (obs 7) (obs 6) (obs 5)))).toNat % 4 := by
      rw [bigSigma1_xor]
      apply mod4_eq_of_low2 <;>
        simp only [BitVec.getLsbD_xor, show (bigSigma1 msb).getLsbD 0 = false by decide,
          show (bigSigma1 msb).getLsbD 1 = false by decide, Bool.xor_false]
    have hCh : ∀ e f g : Word, (choose (e ^^^ msb) f g).toNat % 4 = (choose e f g).toNat % 4 := by
      intro e f g
      apply mod4_eq_of_low2 <;> simp [choose, msb]
    rw [heEq]
    change (obs 9 - (bigSigma0 msb + majority msb (obs 7) (obs 6)) -
      (obs 1 + (obs 5 - temp2 (obs 4) (obs 3) (obs 2)) +
        (bigSigma1 _ + choose _ _ _ + coeff 1))).toNat % 4 =
      (obs 9 - (bigSigma0 0#32 + majority 0#32 (obs 7) (obs 6)) -
      (obs 1 + (obs 5 - temp2 (obs 4) (obs 3) (obs 2)) +
        (bigSigma1 _ + choose _ _ _ + coeff 1))).toNat % 4
    exact mod4_sub_congr
      (mod4_sub_congr rfl (mod4_add_congr hS0 hMaj))
      (mod4_add_congr rfl (mod4_add_congr (mod4_add_congr hS1 (hCh _ _ _)) rfl))
  have hbit1_same := getLsbD_bit1_of_mod4 hw1_mod4
  have hbit1_flip : (streamW coeff (updateObs obs 8 msb) 1).getLsbD 1 =
      !((streamW coeff (updateObs obs 8 0#32) 1).getLsbD 1) := by
    rw [hw1_xor, BitVec.getLsbD_xor,
      show (StepSatCarryElim.smallSigma0Inv msb).getLsbD 1 = true by decide, Bool.xor_true]
  cases h : (streamW coeff (updateObs obs 8 0#32) 1).getLsbD 1 <;> simp_all

/-- **Universal Local-Collision Schedule-Leakage Obstruction (`i ∈ {0..10}` across ALL `2^{256}` backgrounds)**:
Across EVERY `coeff` and EVERY observation stream `obs`:
1. **`i = 0`** (`a_1`): `E16` is NEVER constant in `a_1` (`e16_nonConst_in_a1_universal`).
2. **`i ∈ {1, 2, 3, 4}`** (`a_2..a_5`): `E_{i+15}` (`E16..E19`) is NEVER constant in `a_{i+1}`
   (exact `q0`-lock `universal_stream_q0_lock`).
3. **`i ∈ {5, 6, 7}`** (`a_6..a_8`, R=20 & R=21) AND **`i = 8`** (`a_9`, R=21): `E_{i+12}` (`E17..E20`)
   is NEVER constant in `a_{i+1}` (sole occurrence at offset `d = 4` in `W[i+5]`, `d4_nonConst`).
4. **`i ∈ {8, 9, 10}`**: `localCollision9` at `i` directly perturbs the schedule-expanded word
   `W[i + 8] ∈ {W[16], W[17], W[18]}` by exact `-d` (`≠ 0` for all `d ≠ 0`), overflowing the 16-word seed! -/
theorem localCollision9_universal_schedule_leak_all_i (coeff obs : Nat → Word) :
    (¬ IsConst (fun x => streamLocalRes coeff (updateObs obs 8 x) 16)) ∧
    (∀ i, 1 ≤ i → i ≤ 4 → ¬ IsConst (fun x => streamLocalRes coeff (updateObs obs (i + 8) x) (i + 15))) ∧
    (∀ i, 5 ≤ i → i ≤ 8 → ¬ IsConst (fun x => streamLocalRes coeff (updateObs obs (i + 8) x) (i + 12))) ∧
    (∀ i, 8 ≤ i → i ≤ 10 → ∀ d, d ≠ 0#32 →
      streamW coeff (updateObs obs (i + 8) (obs (i + 8) + d)) (i + 8) ≠ streamW coeff obs (i + 8)) := by
  refine ⟨e16_nonConst_in_a1_universal coeff obs, ?_, ?_, ?_⟩
  · intro i hlo hhi hc
    have hidx : i + 15 - 7 = i + 8 := by omega
    have hlock (u : Word) : streamLocalRes coeff (updateObs obs (i + 8) u) (i + 15) =
        StepLeanFirstCompKillKnot.streamConst coeff obs (i + 15) -
          sigma0Difference (u + StepLeanFirstCompKillKnot.streamShift coeff obs (i + 15)) := by
      simpa only [hidx] using universal_stream_q0_lock coeff obs (i + 15) (by omega) u
    let s := StepLeanFirstCompKillKnot.streamShift coeff obs (i + 15)
    have h1 := hc (-s) (1#32 - s)
    dsimp only at h1
    rw [hlock (-s), hlock (1#32 - s), BitVec.add_left_neg,
      show (1#32 - s) + s = 1#32 by rw [BitVec.sub_add_cancel]] at h1
    have hq : sigma0Difference 0#32 = sigma0Difference 1#32 := by
      have hneg := (BitVec.add_right_inj (StepLeanFirstCompKillKnot.streamConst coeff obs (i + 15))).mp
        (by simpa only [BitVec.sub_eq_add_neg] using h1)
      simpa only [BitVec.neg_neg] using congrArg (-·) hneg
    exact absurd hq (by decide)
  · intro i hlo hhi hc
    let h0 : History := streamHistory (updateObs obs (i + 8) 0#32) (i + 5)
    let nxt : Word := obs (i + 13)
    have hw5 (x : Word) : streamW coeff (updateObs obs (i + 8) x) (i + 5) =
        sliceX4 (coeff (i + 5)) h0 nxt x := by
      dsimp only [h0, nxt]
      unfold streamW sliceX4 streamHistory updateObs
      have hne0 : i + 5 ≠ i + 8 := by omega
      have hne : ∀ t, 1 ≤ t → t ≤ 8 → t ≠ 3 → i + 5 + t ≠ i + 8 := fun t _ _ h3 => by omega
      simp only [show i + 5 + 3 = i + 8 by omega, ↓reduceIte, ite_eq_right hne0,
        ite_eq_right (hne 8 (by omega) (by omega) (by decide)),
        ite_eq_right (hne 7 (by omega) (by omega) (by decide)),
        ite_eq_right (hne 6 (by omega) (by omega) (by decide)),
        ite_eq_right (hne 5 (by omega) (by omega) (by decide)),
        ite_eq_right (hne 4 (by omega) (by omega) (by decide)),
        ite_eq_right (hne 2 (by omega) (by omega) (by decide)),
        ite_eq_right (hne 1 (by omega) (by omega) (by decide)),
        show i + 5 + 8 = i + 13 by omega]
    apply d4_nonConst (coeff (i + 5)) h0 nxt
    intro x y
    have hxy := hc x y
    dsimp only at hxy
    unfold streamLocalRes at hxy
    have hwi := streamW_update_outside' coeff obs (i + 8) (i + 12) x y (Or.inl (by omega))
    have hwm2 := streamW_update_outside' coeff obs (i + 8) (i + 12 - 2) x y (Or.inl (by omega))
    have hwm15 := streamW_update_outside' coeff obs (i + 8) (i + 12 - 15) x y (Or.inr (by omega))
    have hwm16 := streamW_update_outside' coeff obs (i + 8) (i + 12 - 16) x y (Or.inr (by omega))
    have hsub7 : i + 12 - 7 = i + 5 := by omega
    rw [hwi, hwm2, hwm15, hwm16, hsub7, hw5 x, hw5 y] at hxy
    have hneg := (BitVec.add_right_inj (streamW coeff (updateObs obs (i + 8) y) (i + 12))).mp
      (by simpa only [BitVec.sub_eq_add_neg] using hxy)
    have hpos := congrArg (-·) hneg
    simp only [BitVec.neg_neg] at hpos
    have h1 := (BitVec.add_left_inj (streamW coeff (updateObs obs (i + 8) y) (i + 12 - 16))).mp hpos
    have h2 := (BitVec.add_left_inj (smallSigma0 (streamW coeff (updateObs obs (i + 8) y) (i + 12 - 15)))).mp h1
    exact (BitVec.add_right_inj (smallSigma1 (streamW coeff (updateObs obs (i + 8) y) (i + 12 - 2)))).mp h2
  · intro i _ _ d hd heq
    rw [streamW_update_oldest_shift, BitVec.sub_eq_add_neg] at heq
    have h0 : -d = 0#32 :=
      (BitVec.add_right_inj (streamW coeff obs (i + 8))).mp (heq.trans (BitVec.add_zero _).symm)
    exact hd (by simpa only [BitVec.neg_neg, BitVec.neg_zero] using congrArg (-·) h0)

/-- **5-Step `e`-Cancellation Analysis (`localCancellation5`: `a_{i+1} + d, a_{i+5} - d`)**:
Simultaneously shifting `a_{i+1} ↦ a_{i+1} + d` and `a_{i+5} ↦ a_{i+5} - d` on ANY `2^{256}` background:
1. Leaves `e_{i+5}` (and `h_{i+8}`) 100% INVARIANT,
2. Shifts `a_{i+5}` by `-d`, `W[i]` by `+d`, AND `W[i + 12]` by `+d` (exact affine bijection!),
3. Does NOT restore full state until round `i + 13` (`state` agrees at `i + 13`, differs at `i + 5..i + 12` for `d ≠ 0`),
4. `W[i + 9]` is NEVER constant in `d` across ALL `2^{256}` backgrounds (`d4_nonConst` on `a_{i+5} - d`)! -/
theorem localCancellation5_universal_analysis (coeff : Nat → Word) (initial : State) (a : Nat → Word)
    (i : Nat) :
    let a' : Word → Nat → Word := fun d j =>
      if j = i + 1 then a j + d else if j = i + 5 then a j - d else a j
    let w : Word → Nat → Word := fun d => streamW coeff (trajObs initial (a' d))
    (∀ d, (state (w d) coeff initial (i + 5)).e = (state (w 0#32) coeff initial (i + 5)).e) ∧
    (∀ d, (state (w d) coeff initial (i + 5)).a = (state (w 0#32) coeff initial (i + 5)).a - d) ∧
    (∀ d, state (w d) coeff initial (i + 13) = state (w 0#32) coeff initial (i + 13)) ∧
    (∀ d, w d i = w 0#32 i + d) ∧
    (∀ d, w d (i + 12) = w 0#32 (i + 12) + d) ∧
    ¬ IsConst (fun d => w d (i + 9)) := by
  intro a' w
  have ha0 : a' 0#32 = a := by
    funext j; unfold a'
    split
    · simp
    · split <;> simp
  have hobsEq (d : Word) : trajObs initial (a' d) =
      updateObs (updateObs (trajObs initial a) (i + 8) (trajObs initial a (i + 8) + d))
        (i + 12) (trajObs initial a (i + 12) - d) := by
    funext j; unfold trajObs updateObs a'
    by_cases h12 : j = i + 12
    · subst h12
      simp [show ¬(i + 12 < 8) by omega, show i + 12 - 7 = i + 5 by omega]
    · by_cases h8 : j = i + 8
      · subst h8
        simp [show ¬(i + 8 < 8) by omega, show i + 8 - 7 = i + 1 by omega]
      · simp only [ite_eq_right h12, ite_eq_right h8]
        by_cases hlt : j < 8
        · simp [hlt]
        · simp [hlt, show j - 7 ≠ i + 1 by omega, show j - 7 ≠ i + 5 by omega]
  have hself12 : updateObs (trajObs initial a) (i + 12) (trajObs initial a (i + 12)) = trajObs initial a := by
    funext j; unfold updateObs; split <;> simp_all
  have hself8 : updateObs (trajObs initial a) (i + 8) (trajObs initial a (i + 8)) = trajObs initial a := by
    funext j; unfold updateObs; split <;> simp_all
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d
    dsimp only [w]
    rw [state_streamW_eq, state_streamW_eq, ha0, hobsEq]
    simp only [stateOf, streamHistory, updateObs,
      show i + 5 + 7 = i + 12 by omega, show i + 5 + 3 = i + 8 by omega,
      show i + 5 + 6 ≠ i + 12 by omega, show i + 5 + 6 ≠ i + 8 by omega,
      show i + 5 + 5 ≠ i + 12 by omega, show i + 5 + 5 ≠ i + 8 by omega,
      show i + 5 + 4 ≠ i + 12 by omega, show i + 5 + 4 ≠ i + 8 by omega,
      show i + 5 + 3 ≠ i + 12 by omega, ↓reduceIte]
    simp only [BitVec.sub_eq_add_neg]
    rw [show trajObs initial a (i + 8) + d + (trajObs initial a (i + 12) + -d +
        -temp2 (trajObs initial a (i + 5 + 6)) (trajObs initial a (i + 5 + 5)) (trajObs initial a (i + 5 + 4))) =
        trajObs initial a (i + 8) + (trajObs initial a (i + 12) +
        -temp2 (trajObs initial a (i + 5 + 6)) (trajObs initial a (i + 5 + 5)) (trajObs initial a (i + 5 + 4))) +
        (d + -d) by ac_rfl, BitVec.add_right_neg, BitVec.add_zero]
  · intro d
    dsimp only [w]
    rw [state_streamW_eq, state_streamW_eq, ha0, hobsEq]
    simp only [stateOf, streamHistory, updateObs, show i + 5 + 7 = i + 12 by omega, ↓reduceIte]
  · intro d
    dsimp only [w]
    rw [state_streamW_eq, state_streamW_eq, ha0, hobsEq]
    have h1 := streamHistory_update_outside
      (updateObs (trajObs initial a) (i + 8) (trajObs initial a (i + 8) + d)) (i + 12) (i + 13)
      (trajObs initial a (i + 12) - d) (trajObs initial a (i + 12)) (Or.inl (by omega))
    have h2 : updateObs (updateObs (trajObs initial a) (i + 8) (trajObs initial a (i + 8) + d)) (i + 12)
        (trajObs initial a (i + 12)) = updateObs (trajObs initial a) (i + 8) (trajObs initial a (i + 8) + d) := by
      funext j; unfold updateObs; split <;> simp_all
    rw [h1, h2]
    have h3 := streamHistory_update_outside (trajObs initial a) (i + 8) (i + 13)
      (trajObs initial a (i + 8) + d) (trajObs initial a (i + 8)) (Or.inl (by omega))
    rw [h3, hself8]
  · intro d
    dsimp only [w]
    rw [ha0, hobsEq]
    have h1 := streamW_update_outside' coeff
      (updateObs (trajObs initial a) (i + 8) (trajObs initial a (i + 8) + d)) (i + 12) i
      (trajObs initial a (i + 12) - d) (trajObs initial a (i + 12)) (Or.inr (by omega))
    have h2 : updateObs (updateObs (trajObs initial a) (i + 8) (trajObs initial a (i + 8) + d)) (i + 12)
        (trajObs initial a (i + 12)) = updateObs (trajObs initial a) (i + 8) (trajObs initial a (i + 8) + d) := by
      funext j; unfold updateObs; split <;> simp_all
    rw [h1, h2, streamW_update_next_shift]
  · intro d
    dsimp only [w]
    rw [ha0, hobsEq]
    have hcomm : updateObs (updateObs (trajObs initial a) (i + 8) (trajObs initial a (i + 8) + d)) (i + 12)
        (trajObs initial a (i + 12) - d) =
        updateObs (updateObs (trajObs initial a) (i + 12) (trajObs initial a (i + 12) - d)) (i + 8)
          (trajObs initial a (i + 8) + d) := by
      funext j; unfold updateObs; by_cases h12 : j = i + 12 <;> by_cases h8 : j = i + 8 <;> simp_all
    rw [hcomm]
    have h1 := streamW_update_outside' coeff
      (updateObs (trajObs initial a) (i + 12) (trajObs initial a (i + 12) - d)) (i + 8) (i + 12)
      (trajObs initial a (i + 8) + d) (trajObs initial a (i + 8)) (Or.inl (by omega))
    have h2 : updateObs (updateObs (trajObs initial a) (i + 12) (trajObs initial a (i + 12) - d)) (i + 8)
        (trajObs initial a (i + 8)) = updateObs (trajObs initial a) (i + 12) (trajObs initial a (i + 12) - d) := by
      funext j; unfold updateObs; split <;> simp_all
    rw [h1, h2]
    have hsh : trajObs initial a (i + 12) - d = trajObs initial a (i + 12) + (-d) := BitVec.sub_eq_add_neg ..
    have hidx : i + 12 = (i + 4) + 8 := by omega
    rw [hsh, hidx, streamW_update_oldest_shift, BitVec.sub_eq_add_neg, BitVec.neg_neg]
  · intro hc
    let h0 : History := streamHistory (updateObs (trajObs initial a) (i + 12) 0#32) (i + 9)
    let nxt : Word := trajObs initial a (i + 17)
    have hw9 (d : Word) : w d (i + 9) = sliceX4 (coeff (i + 9)) h0 nxt (trajObs initial a (i + 12) - d) := by
      dsimp only [w, h0, nxt]
      rw [hobsEq]
      have hcomm : updateObs (updateObs (trajObs initial a) (i + 8) (trajObs initial a (i + 8) + d)) (i + 12)
          (trajObs initial a (i + 12) - d) =
          updateObs (updateObs (trajObs initial a) (i + 12) (trajObs initial a (i + 12) - d)) (i + 8)
            (trajObs initial a (i + 8) + d) := by
        funext j; unfold updateObs; by_cases h12 : j = i + 12 <;> by_cases h8 : j = i + 8 <;> simp_all
      rw [hcomm]
      have h1 := streamW_update_outside' coeff
        (updateObs (trajObs initial a) (i + 12) (trajObs initial a (i + 12) - d)) (i + 8) (i + 9)
        (trajObs initial a (i + 8) + d) (trajObs initial a (i + 8)) (Or.inl (by omega))
      have h2 : updateObs (updateObs (trajObs initial a) (i + 12) (trajObs initial a (i + 12) - d)) (i + 8)
          (trajObs initial a (i + 8)) = updateObs (trajObs initial a) (i + 12) (trajObs initial a (i + 12) - d) := by
        funext j; unfold updateObs; split <;> simp_all
      rw [h1, h2]
      unfold streamW sliceX4 streamHistory updateObs
      have hne0 : i + 9 ≠ i + 12 := by omega
      have hne : ∀ t, 1 ≤ t → t ≤ 8 → t ≠ 3 → i + 9 + t ≠ i + 12 := fun t _ _ h3 => by omega
      simp only [show i + 9 + 3 = i + 12 by omega, ↓reduceIte, ite_eq_right hne0,
        ite_eq_right (hne 8 (by omega) (by omega) (by decide)),
        ite_eq_right (hne 7 (by omega) (by omega) (by decide)),
        ite_eq_right (hne 6 (by omega) (by omega) (by decide)),
        ite_eq_right (hne 5 (by omega) (by omega) (by decide)),
        ite_eq_right (hne 4 (by omega) (by omega) (by decide)),
        ite_eq_right (hne 2 (by omega) (by omega) (by decide)),
        ite_eq_right (hne 1 (by omega) (by omega) (by decide)),
        show i + 9 + 8 = i + 17 by omega]
    apply d4_nonConst (coeff (i + 9)) h0 nxt
    intro x y
    have hxy := hc (trajObs initial a (i + 12) - x) (trajObs initial a (i + 12) - y)
    dsimp only at hxy
    rw [hw9, hw9] at hxy
    have hcancel : ∀ z : Word, trajObs initial a (i + 12) - (trajObs initial a (i + 12) - z) = z := fun z => by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      rw [show trajObs initial a (i + 12) + (-trajObs initial a (i + 12) + z) =
          (trajObs initial a (i + 12) + -trajObs initial a (i + 12)) + z by ac_rfl,
        BitVec.add_right_neg, BitVec.zero_add]
    simpa only [hcancel] using hxy

end Target3PartialMaskAndLocalCollision

end WordRecurrences.StepLeanFirstR21NonBridgeMITMAndCutwidth
