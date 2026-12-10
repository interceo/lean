import Q0Parity

namespace WordRecurrences.Schedule21

/-- Skip reconstructed words unless the low half satisfies the parity constraint. -/
def q0SolutionsOrdered (y : Word) : List Word :=
  (List.range 65536).filterMap fun n =>
    let lo := BitVec.ofNat 32 n
    let low15 := lo &&& 0x7fff
    if lo = low15 ||| lowParity15 low15 y then
      let x := reconstructQ0 lo y
      if sigma0Difference x = y then some x else none
    else none

/-- Exactly one of the two bit-15 extensions satisfies the parity test. -/
theorem parity_low_choice (base y : Word) (hbase : base &&& 0x7fff = base) :
    let chosen := base ||| lowParity15 base y
    (base = chosen) ↔ ¬ ((base ||| 0x8000) = chosen) := by
  simp only [lowParity15] at *
  bv_decide

private theorem filterMap_congr_on {α β : Type} (l : List α) (f g : α → Option β)
    (h : ∀ a ∈ l, f a = g a) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a tail ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.filterMap_cons, h.1, ih h.2]

private theorem reconstruct_low16 (lo y : Word) :
    reconstructQ0 lo y &&& 0xffff = lo &&& 0xffff := by
  simp only [reconstructQ0, q0High]
  bv_decide

private theorem parity_needed (lo y : Word) (hlo : lo &&& 0xffff = lo)
    (h : sigma0Difference (reconstructQ0 lo y) = y) :
    lo = (lo &&& 0x7fff) ||| lowParity15 (lo &&& 0x7fff) y := by
  let x := reconstructQ0 lo y
  have h16 : x &&& 0xffff = lo := (reconstruct_low16 lo y).trans hlo
  have h15 : x &&& 0x7fff = lo &&& 0x7fff := by
    have hb : (x &&& 0xffff) &&& 0x7fff = x &&& 0x7fff := by bv_decide
    rw [← hb, h16]
  have hp := lowParity15_complete x y h
  dsimp only at hp
  rw [h15, h16] at hp
  exact hp.symm

theorem q0SolutionsOrdered_eq (y : Word) : q0SolutionsOrdered y = q0Solutions y := by
  unfold q0SolutionsOrdered q0Solutions
  apply filterMap_congr_on
  intro n hn
  have hn : n < 65536 := List.mem_range.mp hn
  let lo := BitVec.ofNat 32 n
  have hcast : lo = (BitVec.ofNat 16 n).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth_of_le (by decide : 16 ≤ 32), BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega), Nat.mod_eq_of_lt hn]
  have hlo : lo &&& 0xffff = lo := by
    rw [hcast]
    bv_decide
  change (if lo = (lo &&& 0x7fff) ||| lowParity15 (lo &&& 0x7fff) y then
      (if sigma0Difference (reconstructQ0 lo y) = y then some (reconstructQ0 lo y) else none)
    else none) =
      (if sigma0Difference (reconstructQ0 lo y) = y then some (reconstructQ0 lo y) else none)
  by_cases h : sigma0Difference (reconstructQ0 lo y) = y
  · have hp := parity_needed lo y hlo h
    rw [ite_eq_left hp]
  · simp only [h, ↓reduceIte, ite_self]

def q0SolutionsLowByteOrdered (y : Word) (low : BitVec 8) : List Word :=
  (List.range 256).filterMap fun n =>
    let lo := ((BitVec.ofNat 32 n) <<< 8) ||| low.setWidth 32
    let base := lo &&& 0x7fff
    if lo = base ||| lowParity15 base y then
      let x := reconstructQ0 lo y
      if sigma0Difference x = y ∧ x.setWidth 8 = low then some x else none
    else none

@[csimp] theorem q0SolutionsLowByte_eq_ordered :
    q0SolutionsLowByte = q0SolutionsLowByteOrdered := by
  funext y low
  unfold q0SolutionsLowByte q0SolutionsLowByteOrdered
  apply filterMap_congr_on
  intro n hn
  have hn := List.mem_range.mp hn
  have hcast : BitVec.ofNat 32 n = (BitVec.ofNat 8 n).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 32), BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.mod_eq_of_lt hn]
  let lo := ((BitVec.ofNat 32 n) <<< 8) ||| low.setWidth 32
  have hlo : lo &&& 0xffff = lo := by
    dsimp [lo]
    rw [hcast]
    bv_decide
  by_cases h : sigma0Difference (reconstructQ0 lo y) = y
  · simp [lo] at *
    exact fun hbad => False.elim (hbad (parity_needed _ y hlo h))
  · simp [lo] at *
    simp [h]

#print axioms parity_low_choice
#print axioms q0SolutionsOrdered_eq
end WordRecurrences.Schedule21
