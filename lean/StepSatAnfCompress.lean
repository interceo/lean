import Trajectory
import ReferenceRoundState
import StepArxCarryCollapse

namespace WordRecurrences.StepSatAnfCompress

open ReferenceRoundState (step)

theorem choose_one_and (e f g : Word) : choose e f g = (e &&& (f ^^^ g)) ^^^ g := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [choose, BitVec.getLsbD_not, hi, decide_true, Bool.true_and, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases e.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;> rfl
  done

theorem majority_one_and (a b c : Word) : majority a b c = ((a ^^^ b) &&& (a ^^^ c)) ^^^ a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [majority, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl
  done

theorem majority_one_and_sym (a b c : Word) : majority a b c = ((a ^^^ c) &&& (b ^^^ c)) ^^^ c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [majority, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl
  done

/-- Three-input Boolean expressions with constants and XOR as their only gates. -/
inductive XorOnly3 where
  | constant : Bool → XorOnly3
  | x | y | z
  | xor : XorOnly3 → XorOnly3 → XorOnly3

def XorOnly3.eval (a b c : Bool) : XorOnly3 → Bool
  | .constant k => k
  | .x => a
  | .y => b
  | .z => c
  | .xor l r => l.eval a b c ^^ r.eval a b c

private def faceParity (f : Bool → Bool → Bool) : Bool :=
  (f false false ^^ f false true) ^^ (f true false ^^ f true true)

private theorem faceParity_xor (f g : Bool → Bool → Bool) :
    faceParity (fun a b => f a b ^^ g a b) = (faceParity f ^^ faceParity g) := by
  unfold faceParity
  simp only [Bool.xor_comm, Bool.xor_left_comm]
  done

private theorem xorOnly3_even (p : XorOnly3) (c : Bool) :
    faceParity (fun a b => p.eval a b c) = false := by
  induction p with
  | constant k => simp [faceParity, XorOnly3.eval]
  | x => rfl
  | y => rfl
  | z => simp [faceParity, XorOnly3.eval]
  | xor l r hl hr => simp only [XorOnly3.eval, faceParity_xor, hl, hr, Bool.xor_false]
  done

theorem choose_not_xor_only (p : XorOnly3) :
    ¬ ∀ a b c, p.eval a b c = ((a && (b ^^ c)) ^^ c) := by
  intro h
  have hp := xorOnly3_even p false
  simp only [faceParity, h] at hp
  contradiction
  done

theorem majority_not_xor_only (p : XorOnly3) :
    ¬ ∀ a b c, p.eval a b c = Bool.atLeastTwo a b c := by
  intro h
  have hp := xorOnly3_even p false
  simp only [faceParity, h] at hp
  contradiction
  done

/-- An operation result together with its scalar AND count in the given circuit. -/
structure Counted (α : Type) where
  value : α
  andCount : Nat

private def andBits {n : Nat} (x y : BitVec n) : Counted (BitVec n) := ⟨x &&& y, n⟩

private def andBit (x y : Bool) : Counted Bool := ⟨x && y, 1⟩

def carryCell (a b c : Bool) : Bool := ((a ^^ c) && (b ^^ c)) ^^ c

private theorem carryCell_eq_majority (a b c : Bool) : carryCell a b c = Bool.atLeastTwo a b c := by
  cases a <;> cases b <;> cases c <;> rfl

def carryRec (x y : Word) : Nat → Bool
  | 0 => false
  | i + 1 => carryCell (x.getLsbD i) (y.getLsbD i) (carryRec x y i)

private def carryTrace (x y : Word) : Nat → Nat → Bool → Counted (List Bool)
  | 0, _, c => ⟨[c], 0⟩
  | n + 1, i, c =>
    let g := andBit (x.getLsbD i ^^ c) (y.getLsbD i ^^ c)
    let rest := carryTrace x y n (i + 1) (g.value ^^ c)
    ⟨c :: rest.value, g.andCount + rest.andCount⟩

private theorem carryTrace_length (x y : Word) (n i : Nat) (c : Bool) :
    (carryTrace x y n i c).value.length = n + 1 := by
  induction n generalizing i c with
  | zero => rfl
  | succ n ih => simp [carryTrace, ih]
  done

private theorem carryTrace_count (x y : Word) (n i : Nat) (c : Bool) :
    (carryTrace x y n i c).andCount = n := by
  induction n generalizing i c with
  | zero => rfl
  | succ n ih => simp [carryTrace, andBit, ih, Nat.add_comm]
  done

private theorem carryTrace_at (x y : Word) (n i j : Nat) (hj : j ≤ n) :
    (carryTrace x y n i (carryRec x y i)).value.getD j false = carryRec x y (i + j) := by
  induction n generalizing i j with
  | zero =>
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    simp [carryTrace]
  | succ n ih =>
    cases j with
    | zero => simp [carryTrace]
    | succ j =>
      rw [carryTrace, List.getD_cons_succ]
      change (carryTrace x y n (i + 1) (carryRec x y (i + 1))).value.getD j false = _
      rw [ih (i + 1) j (Nat.le_of_succ_le_succ hj)]
      congr 1
      omega
  done

/-- Carry into bit 0 is fixed. The following 31 entries each use one AND. -/
def carryWord (x y : Word) : Word :=
  (BitVec.ofBoolListLE (carryTrace x y 31 0 false).value).cast (carryTrace_length x y 31 0 false)

theorem carryWord_bit (x y : Word) (i : Nat) (hi : i < 32) :
    (carryWord x y).getLsbD i = carryRec x y i := by
  simp only [carryWord, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simpa only [carryRec, Nat.zero_add] using carryTrace_at x y 31 0 i (Nat.le_of_lt_succ hi)
  done

private theorem carryRec_eq_carry (x y : Word) (i : Nat) :
    carryRec x y i = BitVec.carry i x y false := by
  induction i with
  | zero => simp [carryRec]
  | succ i ih => simp only [carryRec, ih, carryCell_eq_majority, BitVec.carry_succ]
  done

theorem add_eq_xor_carryWord (x y : Word) : x + y = x ^^^ y ^^^ carryWord x y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_add hi, BitVec.getLsbD_xor, carryWord_bit x y i hi,
    carryRec_eq_carry, Bool.xor_assoc]
  done

def carryNext (x y c : Word) : Word := (((x ^^^ c) &&& (y ^^^ c)) ^^^ c) <<< 1

private theorem carryNext_zero (x y c : Word) : (carryNext x y c).getLsbD 0 = false := by
  simp [carryNext]
  done

private theorem carryNext_succ (x y c : Word) (i : Nat) (hi : i < 31) :
    (carryNext x y c).getLsbD (i + 1) = carryCell (x.getLsbD i) (y.getLsbD i) (c.getLsbD i) := by
  have h : i + 1 < 32 := Nat.succ_lt_succ hi
  simp [carryNext, carryCell, h, -BitVec.getLsbD_eq_getElem]
  done

theorem carry_fixed_iff_bitwise (x y c : Word) :
    c = carryNext x y c ↔ c.getLsbD 0 = false ∧
      ∀ i, i < 31 → c.getLsbD (i + 1) = carryCell (x.getLsbD i) (y.getLsbD i) (c.getLsbD i) := by
  constructor
  · intro h
    constructor
    · exact (congrArg (fun w : Word => w.getLsbD 0) h).trans (carryNext_zero x y c)
    · intro i hi
      exact (congrArg (fun w : Word => w.getLsbD (i + 1)) h).trans (carryNext_succ x y c i hi)
  · rintro ⟨h0, hs⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases i with
    | zero => exact h0.trans (carryNext_zero x y c).symm
    | succ i =>
      have h : i < 31 := Nat.lt_of_succ_lt_succ hi
      exact (hs i h).trans (carryNext_succ x y c i h).symm
  done

theorem carryWord_fixed (x y : Word) : carryWord x y = carryNext x y (carryWord x y) := by
  apply (carry_fixed_iff_bitwise x y _).2
  constructor
  · exact carryWord_bit x y 0 (by decide)
  · intro i hi
    rw [carryWord_bit x y (i + 1) (Nat.succ_lt_succ hi),
      carryWord_bit x y i (Nat.lt_trans hi (by decide))]
    rfl
  done

theorem add_one_and_per_bit_unique (x y c : Word) (h : c = carryNext x y c) : c = carryWord x y := by
  obtain ⟨h0, hs⟩ := (carry_fixed_iff_bitwise x y c).1 h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [carryWord_bit x y i hi]
  induction i with
  | zero => exact h0
  | succ i ih =>
    rw [hs i (Nat.lt_of_succ_lt_succ hi), ih (Nat.lt_of_succ_lt hi)]
    rfl
  done

theorem carryWord_unique (x y c : Word) : c = carryNext x y c ↔ c = carryWord x y := by
  exact ⟨add_one_and_per_bit_unique x y c, fun h => h.symm ▸ carryWord_fixed x y⟩

def AddXorCnf (x y z : Word) : Prop :=
  ∃ c : Word, c.getLsbD 0 = false ∧ z = x ^^^ y ^^^ c ∧ c = carryNext x y c

theorem add_iff_exists_carry (x y z : Word) : x + y = z ↔ AddXorCnf x y z := by
  constructor
  · intro h
    exact ⟨carryWord x y, carryWord_bit x y 0 (by decide),
      h.symm.trans (add_eq_xor_carryWord x y), carryWord_fixed x y⟩
  · rintro ⟨c, _, hz, hc⟩
    rw [add_one_and_per_bit_unique x y c hc] at hz
    exact (add_eq_xor_carryWord x y).trans hz.symm
  done

/-- The three clauses for a single AND gate. -/
def AndCnf (a b out : Bool) : Prop :=
  (!out || a) = true ∧ (!out || b) = true ∧ (!a || !b || out) = true

theorem and_cnf_iff (a b out : Bool) : AndCnf a b out ↔ out = (a && b) := by
  unfold AndCnf
  cases a <;> cases b <;> cases out <;> decide
  done

def AddXorCnfBits (x y z : Word) : Prop :=
  ∃ c : Word, c.getLsbD 0 = false ∧
    (∀ i, i < 32 → z.getLsbD i = ((x.getLsbD i ^^ y.getLsbD i) ^^ c.getLsbD i)) ∧
    (∀ i, i < 31 → ∃ t : Bool,
      AndCnf (x.getLsbD i ^^ c.getLsbD i) (y.getLsbD i ^^ c.getLsbD i) t ∧
      c.getLsbD (i + 1) = (t ^^ c.getLsbD i))

theorem add_xor_cnf_iff (x y z : Word) : x + y = z ↔ AddXorCnfBits x y z := by
  rw [add_iff_exists_carry]
  constructor
  · rintro ⟨c, h0, rfl, hc⟩
    refine ⟨c, h0, ?_, ?_⟩
    · intro i _
      simp only [BitVec.getLsbD_xor]
    · intro i hi
      refine ⟨_, (and_cnf_iff _ _ _).2 rfl, ?_⟩
      exact (carry_fixed_iff_bitwise x y c).1 hc |>.2 i hi
  · rintro ⟨c, h0, hz, hs⟩
    refine ⟨c, h0, BitVec.eq_of_getLsbD_eq ?_, (carry_fixed_iff_bitwise x y c).2 ⟨h0, ?_⟩⟩
    · intro i hi
      simpa only [BitVec.getLsbD_xor] using hz i hi
    · intro i hi
      obtain ⟨t, ht, hbit⟩ := hs i hi
      rw [(and_cnf_iff _ _ _).1 ht] at hbit
      exact hbit
  done

theorem csa3_one_and (x y z : Word) :
    x + y + z = (x ^^^ y ^^^ z) + ((((x ^^^ z) &&& (y ^^^ z)) ^^^ z) <<< 1) := by
  let c1 := x &&& y
  let c2 := (x ^^^ y) &&& z
  have hd : c1 &&& c2 = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [c1, c2, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl
  have hc : c1 ^^^ c2 = ((x ^^^ z) &&& (y ^^^ z)) ^^^ z := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [c1, c2, BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl
  calc
    x + y + z = (x ^^^ y) + (c1 <<< 1) + z :=
      congrArg (· + z) (StepArxCarryCollapse.add_eq_xor_add_two_and x y)
    _ = ((x ^^^ y) + z) + (c1 <<< 1) := by ac_rfl
    _ = (x ^^^ y ^^^ z) + (c2 <<< 1) + (c1 <<< 1) :=
      congrArg (· + (c1 <<< 1)) (StepArxCarryCollapse.add_eq_xor_add_two_and (x ^^^ y) z)
    _ = (x ^^^ y ^^^ z) + ((c1 <<< 1) + (c2 <<< 1)) := by ac_rfl
    _ = _ := by
      rw [← BitVec.shiftLeft_add_distrib, StepArxCarryCollapse.add_eq_xor_of_disjoint c1 c2 hd, hc]
  done

private def csaCell (x y z : Word) : Counted (Word × Word) :=
  let p := andBits ((x ^^^ z).setWidth 31) ((y ^^^ z).setWidth 31)
  ⟨(x ^^^ y ^^^ z, (p.value ^^^ z.setWidth 31) ++ 0#1), p.andCount⟩

private theorem append_zero_eq_shift (x : Word) : x.setWidth 31 ++ 0#1 = x <<< 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft]
  cases i with
  | zero => simp
  | succ i =>
    have h : i < 31 := Nat.lt_of_succ_lt_succ hi
    simp [hi, h]
  done

private theorem csaCell_sum (x y z : Word) :
    (csaCell x y z).value.1 + (csaCell x y z).value.2 = x + y + z := by
  simpa only [csaCell, andBits, ← BitVec.setWidth_and, ← BitVec.setWidth_xor,
    append_zero_eq_shift] using (csa3_one_and x y z).symm
  done

private def compress4 (x y z w : Word) : Counted (Word × Word) :=
  let p := csaCell x y z
  let q := csaCell p.value.1 p.value.2 w
  ⟨q.value, p.andCount + q.andCount⟩

private theorem compress4_sum (x y z w : Word) :
    (compress4 x y z w).value.1 + (compress4 x y z w).value.2 = x + y + z + w := by
  simp only [compress4, csaCell_sum]
  done

private def chooseGate (e f g : Word) : Counted Word :=
  let p := andBits e (f ^^^ g)
  ⟨p.value ^^^ g, p.andCount⟩

private def majorityGate (a b c : Word) : Counted Word :=
  let p := andBits (a ^^^ c) (b ^^^ c)
  ⟨p.value ^^^ c, p.andCount⟩

/-- A 32-bit modular adder with 31 live carry gates. -/
def addCircuit (x y : Word) : Counted Word :=
  ⟨x ^^^ y ^^^ carryWord x y, (carryTrace x y 31 0 false).andCount⟩

theorem addCircuit_value (x y : Word) : (addCircuit x y).value = x + y :=
  (add_eq_xor_carryWord x y).symm

theorem addCircuit_and_count (x y : Word) : (addCircuit x y).andCount = 31 :=
  carryTrace_count x y 31 0 false

private def roundCsa (k w : Word) (s : State) : Counted (Word × Word) :=
  let ch := chooseGate s.e s.f s.g
  let p := compress4 s.h (bigSigma1 s.e) ch.value k
  let q := csaCell p.value.1 p.value.2 w
  ⟨q.value, ch.andCount + p.andCount + q.andCount⟩

private theorem roundCsa_sum (k w : Word) (s : State) :
    (roundCsa k w s).value.1 + (roundCsa k w s).value.2 =
      s.h + bigSigma1 s.e + choose s.e s.f s.g + k + w := by
  simp only [roundCsa, csaCell_sum, compress4_sum, chooseGate, andBits, ← choose_one_and]
  done

private theorem majorityGate_value (a b c : Word) : (majorityGate a b c).value = majority a b c :=
  (majority_one_and_sym a b c).symm

def stepCircuit (k w : Word) (s : State) : Counted State :=
  let p := roundCsa k w s
  let maj := majorityGate s.a s.b s.c
  let t1 := addCircuit p.value.1 p.value.2
  let t2 := addCircuit (bigSigma0 s.a) maj.value
  let a := addCircuit t1.value t2.value
  let e := addCircuit s.d t1.value
  ⟨⟨a.value, s.a, s.b, s.c, e.value, s.e, s.f, s.g⟩,
    p.andCount + maj.andCount + t1.andCount + t2.andCount + a.andCount + e.andCount⟩

def stepCompressed (k w : Word) (s : State) : State :=
  (stepCircuit k w s).value

theorem stepCompressed_eq_step (k w : Word) (s : State) :
    stepCompressed k w s = step k w s := by
  simp only [stepCompressed, stepCircuit, addCircuit_value, roundCsa_sum, majorityGate_value, step]
  done

theorem stepCompressed_and_count (k w : Word) (s : State) :
    (stepCircuit k w s).andCount = 281 := by
  simp only [stepCircuit, addCircuit_and_count]
  rfl
  done

def scheduleCircuit (w2 w7 w15 w16 : Word) : Counted Word :=
  let p := compress4 (smallSigma1 w2) w7 (smallSigma0 w15) w16
  let sum := addCircuit p.value.1 p.value.2
  ⟨sum.value, p.andCount + sum.andCount⟩

def scheduleStepCompressed (w2 w7 w15 w16 : Word) : Word :=
  (scheduleCircuit w2 w7 w15 w16).value

theorem scheduleStepCompressed_eq (w2 w7 w15 w16 : Word) :
    scheduleStepCompressed w2 w7 w15 w16 = scheduleWord w2 w7 w15 w16 := by
  simp only [scheduleStepCompressed, scheduleCircuit, addCircuit_value, compress4_sum, scheduleWord]
  exact BitVec.add_comm _ _
  done

theorem scheduleStepCompressed_and_count (w2 w7 w15 w16 : Word) :
    (scheduleCircuit w2 w7 w15 w16).andCount = 93 := by
  simp only [scheduleCircuit, addCircuit_and_count]
  rfl
  done

/-- The AND clauses are imposed separately at each active bit. -/
def WordAndCnf {n : Nat} (a b out : BitVec n) : Prop :=
  ∀ i, i < n → AndCnf (a.getLsbD i) (b.getLsbD i) (out.getLsbD i)

theorem word_and_cnf_iff {n : Nat} (a b out : BitVec n) :
    WordAndCnf a b out ↔ out = a &&& b := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and]
    exact (and_cnf_iff _ _ _).1 (h i hi)
  · rintro rfl i _
    exact (and_cnf_iff _ _ _).2 BitVec.getLsbD_and
  done

def CsaXorCnf (x y z : Word) (out : Word × Word) : Prop :=
  ∃ t : BitVec 31,
    WordAndCnf ((x ^^^ z).setWidth 31) ((y ^^^ z).setWidth 31) t ∧
    out = (x ^^^ y ^^^ z, (t ^^^ z.setWidth 31) ++ 0#1)

private theorem csa_cnf_iff (x y z : Word) (out : Word × Word) :
    CsaXorCnf x y z out ↔ out = (csaCell x y z).value := by
  simp [CsaXorCnf, word_and_cnf_iff, csaCell, andBits]
  done

/-- All nonlinear gates are constrained by AND clauses, with the other equations using XOR and wiring. -/
def StepXorCnf (k w : Word) (s out : State) : Prop :=
  ∃ (ch maj : Word) (p q r : Word × Word) (t1 t2 : Word),
    WordAndCnf s.e (s.f ^^^ s.g) ch ∧
    WordAndCnf (s.a ^^^ s.c) (s.b ^^^ s.c) maj ∧
    CsaXorCnf s.h (bigSigma1 s.e) (ch ^^^ s.g) p ∧
    CsaXorCnf p.1 p.2 k q ∧ CsaXorCnf q.1 q.2 w r ∧
    AddXorCnfBits r.1 r.2 t1 ∧ AddXorCnfBits (bigSigma0 s.a) (maj ^^^ s.c) t2 ∧
    AddXorCnfBits t1 t2 out.a ∧ AddXorCnfBits s.d t1 out.e ∧
    out = ⟨out.a, s.a, s.b, s.c, out.e, s.e, s.f, s.g⟩

theorem step_iff_xor_cnf (k w : Word) (s out : State) :
    step k w s = out ↔ StepXorCnf k w s out := by
  simp only [StepXorCnf, word_and_cnf_iff, csa_cnf_iff, ← add_xor_cnf_iff]
  constructor
  · rintro rfl
    refine ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl⟩
    · simp only [csaCell_sum, step, ← choose_one_and s.e s.f s.g, ← majority_one_and_sym s.a s.b s.c]
    · simp only [csaCell_sum, step, ← choose_one_and s.e s.f s.g]
  · rintro ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ha, he, hout⟩
    simp only [csaCell_sum, ← choose_one_and s.e s.f s.g, ← majority_one_and_sym s.a s.b s.c] at ha
    simp only [csaCell_sum, ← choose_one_and s.e s.f s.g] at he
    rw [hout, ← ha, ← he]
    rfl
  done

theorem word_eq_scheduleStepCompressed (seed : Vector Word 16) (i : Nat) (hi : 16 ≤ i) :
    ReferenceSchedule.word seed i =
      scheduleStepCompressed (ReferenceSchedule.word seed (i - 2))
        (ReferenceSchedule.word seed (i - 7)) (ReferenceSchedule.word seed (i - 15))
        (ReferenceSchedule.word seed (i - 16)) := by
  rw [scheduleStepCompressed_eq, ReferenceSchedule.word_step seed i hi, scheduleWord]
  ac_rfl
  done

end WordRecurrences.StepSatAnfCompress
