import Trajectory

namespace WordRecurrences.Q0Carry

structure CarrySystem (x y z : Word) (c : Nat → Bool) : Prop where
  zero : c 0 = false
  next : ∀ i, i < 32 →
    c (i + 1) = if y.getLsbD i = c i then y.getLsbD i else x.getLsbD i
  bits : ∀ i, i < 32 → (z ^^^ x).getLsbD i = (y.getLsbD i ^^ c i)

private theorem majority_eq (a b c : Bool) :
    Bool.atLeastTwo a b c = if b = c then b else a := by
  cases a <;> cases b <;> cases c <;> rfl

theorem carrySystem_iff_add (x y z : Word) :
    (∃ c : Nat → Bool, CarrySystem x y z c) ↔ z = x + y := by
  constructor
  · rintro ⟨c, h⟩
    have hc : ∀ i, i ≤ 32 → c i = BitVec.carry i x y false := by
      intro i
      induction i with
      | zero => simp [h.zero]
      | succ i ih =>
        intro hi
        rw [h.next i (by omega), BitVec.carry_succ, majority_eq, ih (by omega)]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hb := h.bits i hi
    rw [BitVec.getLsbD_xor, hc i (by omega)] at hb
    simpa [BitVec.getLsbD_add hi, Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm] using
      congrArg (fun b => x.getLsbD i ^^ b) hb
  · intro hz
    refine ⟨fun i => BitVec.carry i x y false, ?_, ?_, ?_⟩
    · simp
    · simp [BitVec.carry_succ, majority_eq]
    · intro i hi
      simp [hz, BitVec.getLsbD_add hi, Bool.xor_comm, Bool.xor_left_comm]

theorem sigma0_eq_add_iff (x y : Word) :
    smallSigma0 x = x + y ↔ ∃ c : Nat → Bool, CarrySystem x y (smallSigma0 x) c :=
  (carrySystem_iff_add x y (smallSigma0 x)).symm

theorem q0_eq_iff (x y : Word) :
    smallSigma0 x - x = y ↔ ∃ c : Nat → Bool, CarrySystem x y (smallSigma0 x) c := by
  rw [BitVec.sub_eq_iff_eq_add, BitVec.add_comm y x, sigma0_eq_add_iff]

/-- The inferred incoming carries satisfy all transitions exactly when x is a root. -/
theorem q0_bitparallel_iff (x y : Word) :
    let c := smallSigma0 x ^^^ x ^^^ y
    sigma0Difference x = y ↔ c = ((choose y (x ||| c) (x &&& c)) <<< 1) := by
  simp only [sigma0Difference, smallSigma0, choose]
  bv_decide

#print axioms q0_bitparallel_iff
#print axioms carrySystem_iff_add
#print axioms sigma0_eq_add_iff
#print axioms q0_eq_iff

end WordRecurrences.Q0Carry
