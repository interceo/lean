import Q0Fiber

namespace WordRecurrences.Schedule21

/-- The extra low-half bit is determined by the residual of the low 17 equations. -/
def lowParity15 (lo y : Word) : Word :=
  let sum := lo + y
  ((sum ^^^ (sum >>> 4) ^^^ (sum >>> 15) ^^^
    (lo >>> 1) ^^^ (lo >>> 3) ^^^ (lo >>> 11)) &&& 1) <<< 15

theorem lowParity15_complete (x y : Word) (h : sigma0Difference x = y) :
    let lo := x &&& 0x7fff
    lo ||| lowParity15 lo y = x &&& 0xffff := by
  simp only [lowParity15, sigma0Difference, smallSigma0] at *
  bv_decide

/-- Enumerate 15 low bits and reconstruct the sixteenth from the residual. -/
def q0SolutionsParity (y : Word) : List Word :=
  (List.range 32768).filterMap fun n =>
    let lo := BitVec.ofNat 32 n
    let lo16 := lo ||| lowParity15 lo y
    let x := reconstructQ0 lo16 y
    if sigma0Difference x = y then some x else none

theorem mem_q0SolutionsParity (x y : Word) :
    x ∈ q0SolutionsParity y ↔ sigma0Difference x = y := by
  simp only [q0SolutionsParity, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨n, _, hn⟩
    split at hn <;> simp_all
  · intro h
    let n := (x.setWidth 15).toNat
    refine ⟨n, (x.setWidth 15).isLt, ?_⟩
    have hcast : BitVec.ofNat 32 n = (x.setWidth 15).setWidth 32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth_of_le (by decide : 15 ≤ 32)]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (x.setWidth 15).isLt (by decide))
    have hlo : (x.setWidth 15).setWidth 32 = x &&& 0x7fff := by bv_decide
    rw [hcast, hlo]
    have heq := lowParity15_complete x y h
    dsimp only at heq
    have hrecon : reconstructQ0 ((x &&& 0x7fff) ||| lowParity15 (x &&& 0x7fff) y) y = x := by
      rw [heq, ← h]
      have hmask : (x &&& 0xffff) &&& 0xffff = x &&& 0xffff := by bv_decide
      simpa only [reconstructQ0, hmask] using reconstructQ0_covers x
    rw [hrecon]
    simp [h]

/-- The reduced enumeration and the original inverse have the same elements. -/
theorem mem_q0SolutionsParity_iff_original (x y : Word) :
    x ∈ q0SolutionsParity y ↔ x ∈ q0Solutions y := by
  rw [mem_q0SolutionsParity, mem_q0Solutions]

theorem q0SolutionsParity_length_le (y : Word) : (q0SolutionsParity y).length ≤ 32768 := by
  simpa only [q0SolutionsParity, List.length_range] using
    List.length_filterMap_le
      (fun n => let lo := BitVec.ofNat 32 n
        let lo16 := lo ||| lowParity15 lo y
        let x := reconstructQ0 lo16 y
        if sigma0Difference x = y then some x else none) (List.range 32768)

#print axioms lowParity15_complete
#print axioms mem_q0SolutionsParity
#print axioms mem_q0SolutionsParity_iff_original
#print axioms q0SolutionsParity_length_le
end WordRecurrences.Schedule21
