import Trajectory
import ReferenceRoundState

namespace WordRecurrences.StepSatCarryElim

def csaSum (x y z : Word) : Word := x ^^^ y ^^^ z

def csaCarry (x y z : Word) : Word := majority x y z <<< 1

private theorem nat_csa3 (x y z : Nat) :
    x + y + z = (x ^^^ y ^^^ z) + 2 * ((x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)) := by
  suffices h : ∀ n a b c : Nat, a + b + c = n →
      a + b + c = (a ^^^ b ^^^ c) + 2 * ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)) from
    h _ x y z rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b c h
    by_cases hn : n = 0
    · simp [show a = 0 by omega, show b = 0 by omega, show c = 0 by omega]
    · have hhigh := ih (a / 2 + b / 2 + c / 2) (by omega) (a / 2) (b / 2) (c / 2) rfl
      have hxor (x y : Nat) : (x ^^^ y) % 2 = x % 2 ^^^ y % 2 :=
        Nat.xor_mod_two_pow (n := 1)
      have hand (x y : Nat) : (x &&& y) % 2 = x % 2 &&& y % 2 :=
        Nat.and_mod_two_pow (n := 1)
      have hsum := Nat.mod_add_div (a ^^^ b ^^^ c) 2
      have hcarry := Nat.mod_add_div ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)) 2
      simp only [hxor, hand, Nat.xor_div_two, Nat.and_div_two] at hsum hcarry
      have hlow : a % 2 + b % 2 + c % 2 =
          (a % 2 ^^^ b % 2 ^^^ c % 2) +
            2 * ((a % 2 &&& b % 2) ^^^ (a % 2 &&& c % 2) ^^^ (b % 2 &&& c % 2)) := by
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
          rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;> rw [ha, hb, hc] <;> decide
      omega

theorem csa3_eq (x y z : Word) : x + y + z = csaSum x y z + csaCarry x y z := by
  apply BitVec.eq_of_toNat_eq
  simp only [csaSum, csaCarry, majority, BitVec.toNat_add, BitVec.toNat_xor, BitVec.toNat_and,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.add_mod_mod, Nat.mod_add_mod]
  rw [nat_csa3 x.toNat y.toNat z.toNat, Nat.mul_comm 2]

theorem add_eq_xor_add_and_shift (x y : Word) : x + y = (x ^^^ y) + ((x &&& y) <<< 1) := by
  simpa only [csaSum, csaCarry, majority, BitVec.add_zero, BitVec.xor_zero, BitVec.and_zero] using
    csa3_eq x y 0#32

def csa4Sum (a b c d : Word) : Word := csaSum (csaSum a b c) (csaCarry a b c) d

def csa4Carry (a b c d : Word) : Word := csaCarry (csaSum a b c) (csaCarry a b c) d

theorem csa4_eq (a b c d : Word) : a + b + c + d = csa4Sum a b c d + csa4Carry a b c d := by
  rw [csa3_eq a b c]
  exact csa3_eq ..

def csa5Sum (a b c d e : Word) : Word := csaSum (csa4Sum a b c d) (csa4Carry a b c d) e

def csa5Carry (a b c d e : Word) : Word := csaCarry (csa4Sum a b c d) (csa4Carry a b c d) e

theorem csa5_eq (a b c d e : Word) : a + b + c + d + e = csa5Sum a b c d e + csa5Carry a b c d e := by
  rw [csa4_eq a b c d]
  exact csa3_eq ..

def gf2Basis (b : Fin 32) : Word := 1#32 <<< b.val

private def xorColumns (col : Fin 32 → Word) (x : Word) : List (Fin 32) → Word
  | [] => 0#32
  | b :: bs => (if x.getLsbD b.val then col b else 0#32) ^^^ xorColumns col x bs

private theorem select_xor (a b : Bool) (x : Word) :
    (if a ^^ b then x else 0#32) = (if a then x else 0#32) ^^^ (if b then x else 0#32) := by
  cases a <;> cases b <;> simp

/-- Apply the matrix whose column at index b is the image of bit b. -/
def gf2Apply (cols : Vector Word 32) (x : Word) : Word :=
  xorColumns (fun b => cols[b.val]) x (List.finRange 32)

theorem gf2Apply_xor (cols : Vector Word 32) (x y : Word) :
    gf2Apply cols (x ^^^ y) = gf2Apply cols x ^^^ gf2Apply cols y := by
  unfold gf2Apply
  induction List.finRange 32 with
  | nil => simp only [xorColumns, BitVec.xor_self]
  | cons b bs ih =>
    simp only [xorColumns, BitVec.getLsbD_xor, select_xor, ih]
    ac_rfl

private theorem getLsbD_gf2Basis (b : Fin 32) (i : Fin 32) :
    (gf2Basis b).getLsbD i.val = decide (i = b) := by
  simp only [gf2Basis, BitVec.getLsbD_shiftLeft, i.isLt, decide_true, Bool.true_and,
    BitVec.getLsbD_one, show 0 < 32 by decide, Fin.ext_iff]
  by_cases h : i.val < b.val
  · simp [h, show i.val ≠ b.val by omega]
  · simp [h, show i.val - b.val = 0 ↔ i.val = b.val by omega]

private theorem getLsbD_basis_columns (indices : List (Fin 32)) (hn : indices.Nodup)
    (x : Word) (i : Fin 32) :
    (xorColumns gf2Basis x indices).getLsbD i.val =
      if i ∈ indices then x.getLsbD i.val else false := by
  induction indices with
  | nil => simp [xorColumns]
  | cons b bs ih =>
    have hb : ((if x.getLsbD b.val then gf2Basis b else 0#32) : Word).getLsbD i.val =
        (x.getLsbD b.val && decide (i = b)) := by
      cases x.getLsbD b.val <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, BitVec.getLsbD_zero,
          getLsbD_gf2Basis, Bool.false_and, Bool.true_and]
    obtain ⟨hbmem, hbs⟩ := List.nodup_cons.mp hn
    simp only [xorColumns, BitVec.getLsbD_xor, hb, ih hbs, List.mem_cons]
    by_cases h : i = b
    · subst b
      simp only [decide_true, Bool.and_true, hbmem, ite_false, Bool.xor_false, true_or, ite_true]
    · simp only [h, decide_false, Bool.and_false, Bool.false_xor, false_or]

private theorem xor_basis_columns (x : Word) : xorColumns gf2Basis x (List.finRange 32) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simpa only [List.mem_finRange, ite_true] using
    getLsbD_basis_columns (List.finRange 32) (List.nodup_finRange 32) x ⟨i, hi⟩

/-- XOR-linear maps agree everywhere if they agree on the 32 one-bit words. -/
theorem gf2_linear_ext_basis {f g : Word → Word}
    (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y)
    (hb : ∀ b : Fin 32, f (gf2Basis b) = g (gf2Basis b)) (x : Word) : f x = g x := by
  have hf0 : f 0#32 = 0#32 := by simpa only [BitVec.xor_self] using hf 0#32 0#32
  have hg0 : g 0#32 = 0#32 := by simpa only [BitVec.xor_self] using hg 0#32 0#32
  rw [← xor_basis_columns x]
  induction List.finRange 32 with
  | nil => exact hf0.trans hg0.symm
  | cons b bs ih =>
    by_cases hx : x.getLsbD b.val = true
    · simp only [xorColumns, ite_eq_left hx, hf, hg, hb, ih]
    · simp only [xorColumns, ite_eq_right hx, hf, hg, hf0, hg0, ih]

private theorem rotateRight_xor (x y : Word) (r : Nat) :
    (x ^^^ y).rotateRight r = x.rotateRight r ^^^ y.rotateRight r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  split <;> rfl

theorem bigSigma0_xor (x y : Word) : bigSigma0 (x ^^^ y) = bigSigma0 x ^^^ bigSigma0 y := by
  simp only [bigSigma0, rotateRight_xor]
  ac_rfl

theorem bigSigma1_xor (x y : Word) : bigSigma1 (x ^^^ y) = bigSigma1 x ^^^ bigSigma1 y := by
  simp only [bigSigma1, rotateRight_xor]
  ac_rfl

theorem smallSigma0_xor (x y : Word) : smallSigma0 (x ^^^ y) = smallSigma0 x ^^^ smallSigma0 y := by
  simp only [smallSigma0, rotateRight_xor, BitVec.ushiftRight_xor_distrib]
  ac_rfl

theorem smallSigma1_xor (x y : Word) : smallSigma1 (x ^^^ y) = smallSigma1 x ^^^ smallSigma1 y := by
  simp only [smallSigma1, rotateRight_xor, BitVec.ushiftRight_xor_distrib]
  ac_rfl

private def xorRotations (x : Word) : List Nat → Word
  | [] => 0#32
  | r :: rs => x.rotateRight r ^^^ xorRotations x rs

private theorem xorRotations_xor (x y : Word) (rs : List Nat) :
    xorRotations (x ^^^ y) rs = xorRotations x rs ^^^ xorRotations y rs := by
  induction rs with
  | nil => simp only [xorRotations, BitVec.xor_self]
  | cons r rs ih =>
    simp only [xorRotations, rotateRight_xor, ih]
    ac_rfl

-- Gaussian elimination over GF(2) gives these two circulant inverses.
def bigSigma0Inv (x : Word) : Word :=
  xorRotations x [0, 1, 2, 5, 7, 8, 9, 10, 12, 16, 17, 19, 22, 23, 25, 29, 30]

def bigSigma1Inv (x : Word) : Word :=
  xorRotations x [2, 3, 5, 7, 9, 11, 12, 13, 18, 21, 22, 23, 24, 26, 27, 29, 30]

-- Columns of the inverse matrices, ordered from least to most significant input bit.
def smallSigma0Inv (x : Word) : Word :=
  gf2Apply #v[
    0x185744e9, 0x30ae89d2, 0x615d13a4, 0xdaed63a1,
    0x9cd03a8e, 0x08fdcc39, 0x11fb9872, 0x23f730e4,
    0x5fb92521, 0xbf724a42, 0x57ee6948, 0xafdcd290,
    0x76b358ec, 0xf531f531, 0xc36917ae, 0xb78f9679,
    0x4615d13e, 0x947ce695, 0x19a4740f, 0x2b1facf7,
    0x4e681d07, 0x84877ee7, 0x385344eb, 0x70a689d6,
    0xf91a5745, 0xc36917af, 0xb78f967b, 0x4615d13a,
    0x8c2ba274, 0x290afdcd, 0x4a42bf73, 0x94857ee6] x

def smallSigma1Inv (x : Word) : Word :=
  gf2Apply #v[
    0x2ccfffed, 0x75500037, 0xeaa0006e, 0x589d5570,
    0xb13aaae0, 0xc367ff81, 0x27dd5543, 0x4fbaaa86,
    0xb3baaae1, 0xc667ff83, 0x2ddd5547, 0x5bbaaa8e,
    0x9bbaaaf1, 0x9667ffa3, 0x8ddd5507, 0x9667ffa2,
    0x8ddd5505, 0x9667ffa6, 0x8ddd550d, 0x9667ffb6,
    0x8ddd552d, 0x9667fff6, 0x8ddd55ad, 0x9667fef6,
    0x8ddd57ad, 0xbaa8051b, 0xf88d5f9a, 0x50081575,
    0xa0102aea, 0xe132ff95, 0x6377556b, 0xc6eeaad6] x

theorem bigSigma0Inv_xor (x y : Word) :
    bigSigma0Inv (x ^^^ y) = bigSigma0Inv x ^^^ bigSigma0Inv y :=
  xorRotations_xor x y _

theorem bigSigma1Inv_xor (x y : Word) :
    bigSigma1Inv (x ^^^ y) = bigSigma1Inv x ^^^ bigSigma1Inv y :=
  xorRotations_xor x y _

theorem smallSigma0Inv_xor (x y : Word) :
    smallSigma0Inv (x ^^^ y) = smallSigma0Inv x ^^^ smallSigma0Inv y :=
  gf2Apply_xor _ x y

theorem smallSigma1Inv_xor (x y : Word) :
    smallSigma1Inv (x ^^^ y) = smallSigma1Inv x ^^^ smallSigma1Inv y :=
  gf2Apply_xor _ x y

private theorem inverse_of_basis {f g : Word → Word}
    (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y)
    (hb : ∀ b : Fin 32, f (g (gf2Basis b)) = gf2Basis b) (x : Word) : f (g x) = x :=
  gf2_linear_ext_basis (f := fun x => f (g x)) (g := id)
    (fun x y => by rw [hg, hf]) (fun _ _ => rfl) hb x

theorem bigSigma0_inv (x : Word) : bigSigma0 (bigSigma0Inv x) = x :=
  inverse_of_basis bigSigma0_xor bigSigma0Inv_xor (by decide) x

theorem inv_bigSigma0 (x : Word) : bigSigma0Inv (bigSigma0 x) = x :=
  inverse_of_basis bigSigma0Inv_xor bigSigma0_xor (by decide) x

theorem bigSigma1_inv (x : Word) : bigSigma1 (bigSigma1Inv x) = x :=
  inverse_of_basis bigSigma1_xor bigSigma1Inv_xor (by decide) x

theorem inv_bigSigma1 (x : Word) : bigSigma1Inv (bigSigma1 x) = x :=
  inverse_of_basis bigSigma1Inv_xor bigSigma1_xor (by decide) x

theorem smallSigma0_inv (x : Word) : smallSigma0 (smallSigma0Inv x) = x :=
  inverse_of_basis smallSigma0_xor smallSigma0Inv_xor (by decide) x

theorem inv_smallSigma0 (x : Word) : smallSigma0Inv (smallSigma0 x) = x :=
  inverse_of_basis smallSigma0Inv_xor smallSigma0_xor (by decide) x

theorem smallSigma1_inv (x : Word) : smallSigma1 (smallSigma1Inv x) = x :=
  inverse_of_basis smallSigma1_xor smallSigma1Inv_xor (by decide) x

theorem inv_smallSigma1 (x : Word) : smallSigma1Inv (smallSigma1 x) = x :=
  inverse_of_basis smallSigma1Inv_xor smallSigma1_xor (by decide) x

theorem schedule_csa_eq (seed : Vector Word 16) (i : Nat) :
    let w := ReferenceSchedule.word seed
    let a := smallSigma1 (w (i + 14))
    let b := w (i + 9)
    let c := smallSigma0 (w (i + 1))
    let d := w i
    w (i + 16) = csa4Sum a b c d + csa4Carry a b c d := by
  change ReferenceSchedule.word seed (i + 16) = _
  rw [ReferenceSchedule.word_step seed (i + 16) (by omega),
    show i + 16 - 2 = i + 14 by omega, show i + 16 - 7 = i + 9 by omega,
    show i + 16 - 15 = i + 1 by omega, Nat.add_sub_cancel]
  exact csa4_eq ..

theorem step_t1_csa_eq (k w : Word) (s : State) :
    s.h + bigSigma1 s.e + choose s.e s.f s.g + k + w =
      csa5Sum s.h (bigSigma1 s.e) (choose s.e s.f s.g) k w +
        csa5Carry s.h (bigSigma1 s.e) (choose s.e s.f s.g) k w :=
  csa5_eq ..

private theorem historyOf_step (k w : Word) (s : State) :
    historyOf (ReferenceRoundState.step k w s) =
      push (historyOf s) (ReferenceRoundState.step k w s).a := by
  let h := historyOf s
  have hs : ReferenceRoundState.step k w s = stateOf (push h (nextA k w h)) := calc
    _ = ReferenceRoundState.step k w (stateOf h) :=
      congrArg (ReferenceRoundState.step k w) (stateOf_historyOf s).symm
    _ = _ := (ReferenceRoundState.round_eq_step k w (stateOf h)).symm.trans (round_nextA k w h)
  rw [hs, historyOf_stateOf, stateOf_push_a]

/-- At step four the two a,b,c,d checkpoints give the eight consecutive a-values needed
    to reconstruct the other four registers. -/
theorem arail_eliminates_efgh (words coeff : Nat → Word) (s0 : State) :
    let s4 := ReferenceRoundState.state words coeff s0 4
    (s4.e, s4.f, s4.g, s4.h) =
      (s0.a + (s4.a - temp2 s4.b s4.c s4.d),
       s0.b + (s4.b - temp2 s4.c s4.d s0.a),
       s0.c + (s4.c - temp2 s4.d s0.a s0.b),
       s0.d + (s4.d - temp2 s0.a s0.b s0.c)) := by
  let s := ReferenceRoundState.state words coeff s0
  have hs (i : Nat) : historyOf (s (i + 1)) = push (historyOf (s i)) (s (i + 1)).a :=
    historyOf_step (coeff i) (words i) (s i)
  have hc : historyOf (s 4) = ⟨(s 4).a, (s 4).b, (s 4).c, (s 4).d, s0.a, s0.b, s0.c, s0.d⟩ := by
    rw [hs 3, hs 2, hs 1, hs 0]
    rfl
  have ht := stateOf_historyOf (s 4)
  rw [hc] at ht
  exact congrArg (fun t : State => (t.e, t.f, t.g, t.h)) ht.symm

end WordRecurrences.StepSatCarryElim
