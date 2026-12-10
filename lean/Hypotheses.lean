import Schedule21

namespace WordRecurrences.Schedule21

private theorem lowByte_sub_iff (d a6 : Word) (low : BitVec 8) :
    (d - a6).setWidth 8 = low ↔ a6.setWidth 8 = d.setWidth 8 - low := by
  have h : (d - a6).setWidth 8 = d.setWidth 8 - a6.setWidth 8 := by
    rw [BitVec.eq_sub_iff_add_eq, ← BitVec.setWidth_add _ _ (by decide : 8 ≤ 32),
      BitVec.sub_add_cancel]
  rw [h, BitVec.sub_eq_iff_eq_add, BitVec.eq_sub_iff_add_eq, BitVec.add_comm (a6.setWidth 8),
    eq_comm (a := d.setWidth 8)]

/-- Round 20 with a specified low byte, under `W5 = a6 + b` and `W13 = d - a6`. -/
theorem round20_and_lowByte_iff (a6 b d w4 w18 w20 : Word) (low : BitVec 8) :
    (scheduleWord w18 (d - a6) (a6 + b) w4 = w20 ∧ (d - a6).setWidth 8 = low) ↔
      (sigma0Difference (a6 + b) = w20 - (w4 + smallSigma1 w18 + (d + b)) ∧
        a6.setWidth 8 = d.setWidth 8 - low) := by
  rw [schedule16_isolate, lowByte_sub_iff]

#print axioms round20_and_lowByte_iff

end WordRecurrences.Schedule21


namespace WordRecurrences.Schedule21

/-- At index 21, the schedule equation is exactly a fiber condition for sigma0Difference. -/
theorem schedule21_iff_q0Solutions (w5 w6 w14 w19 w21 : Word) :
    (scheduleWord w19 w14 w6 w5 = w21) ↔
      w6 ∈ q0Solutions (w21 - (w5 + smallSigma1 w19 + (w14 + w6))) := by
  have h := schedule16_isolate 0#32 w6 w14 w5 w19 w21
  rw [BitVec.sub_zero, BitVec.zero_add] at h
  exact h.trans (mem_q0Solutions w6 _).symm

/-- The same characterization with a prescribed low byte of W6. -/
theorem schedule21_and_lowByte_iff (w5 w6 w14 w19 w21 : Word) (low : BitVec 8) :
    (scheduleWord w19 w14 w6 w5 = w21 ∧ w6.setWidth 8 = low) ↔
      (w6 ∈ q0Solutions (w21 - (w5 + smallSigma1 w19 + (w14 + w6))) ∧
        w6.setWidth 8 = low) := by
  constructor
  · rintro ⟨hs, hl⟩
    exact ⟨(schedule21_iff_q0Solutions w5 w6 w14 w19 w21).mp hs, hl⟩
  · rintro ⟨hs, hl⟩
    exact ⟨(schedule21_iff_q0Solutions w5 w6 w14 w19 w21).mpr hs, hl⟩

#print axioms schedule21_iff_q0Solutions
#print axioms schedule21_and_lowByte_iff

/-- Enumerate exactly those solutions whose low byte is prescribed. -/
def q0SolutionsLowByte (y : Word) (low : BitVec 8) : List Word :=
  (List.range 256).filterMap fun n =>
    let lo := ((BitVec.ofNat 32 n) <<< 8) ||| low.setWidth 32
    let x := reconstructQ0 lo y
    if sigma0Difference x = y ∧ x.setWidth 8 = low then some x else none

theorem mem_q0SolutionsLowByte (x y : Word) (low : BitVec 8) :
    x ∈ q0SolutionsLowByte y low ↔ sigma0Difference x = y ∧ x.setWidth 8 = low := by
  simp only [q0SolutionsLowByte, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨n, _, hn⟩
    split at hn <;> simp_all
  · rintro ⟨rfl, hlow⟩
    refine ⟨((x >>> 8).setWidth 8).toNat, ((x >>> 8).setWidth 8).isLt, ?_⟩
    have hcast : BitVec.ofNat 32 ((x >>> 8).setWidth 8).toNat =
        ((x >>> 8).setWidth 8).setWidth 32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 32)]
      exact Nat.mod_eq_of_lt (Nat.lt_trans ((x >>> 8).setWidth 8).isLt (by decide))
    rw [hcast]
    have hlo : ((((x >>> 8).setWidth 8).setWidth 32 <<< 8) ||| low.setWidth 32) &&& 0xffff =
        x &&& 0xffff := by
      rw [← hlow]
      bv_decide
    have hrecon :
        reconstructQ0 ((((x >>> 8).setWidth 8).setWidth 32 <<< 8) ||| low.setWidth 32)
          (sigma0Difference x) = x := by
      simpa only [reconstructQ0, hlo] using reconstructQ0_covers x
    rw [hrecon]
    simp [hlow]

theorem q0SolutionsLowByte_length_le (y : Word) (low : BitVec 8) :
    (q0SolutionsLowByte y low).length ≤ 256 := by
  simpa only [q0SolutionsLowByte, List.length_range] using
    List.length_filterMap_le
      (fun n => let lo := ((BitVec.ofNat 32 n) <<< 8) ||| low.setWidth 32
        let x := reconstructQ0 lo y
        if sigma0Difference x = y ∧ x.setWidth 8 = low then some x else none)
      (List.range 256)

/-- Round 20 can be solved from 256 low-half candidates when b and d are fixed. -/
theorem round20_and_lowByte_iff_enumerated (a6 b d w4 w18 w20 : Word) (low : BitVec 8) :
    (scheduleWord w18 (d - a6) (a6 + b) w4 = w20 ∧ (d - a6).setWidth 8 = low) ↔
      (a6 + b) ∈ q0SolutionsLowByte
        (w20 - (w4 + smallSigma1 w18 + (d + b))) ((d.setWidth 8 - low) + b.setWidth 8) := by
  rw [mem_q0SolutionsLowByte, round20_and_lowByte_iff]
  rw [BitVec.setWidth_add _ _ (by decide : 8 ≤ 32), BitVec.add_left_inj]

#print axioms mem_q0SolutionsLowByte
#print axioms round20_and_lowByte_iff_enumerated

end WordRecurrences.Schedule21
