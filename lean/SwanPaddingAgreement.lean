import SwanBlockModel

namespace WordRecurrences.SwanBlockModel

/-- Read a byte from the 16-word block in big-endian order. -/
def blockByte (block : Vector Word 16) (i : Fin 64) : BitVec 8 :=
  let wordIndex := i.val / 4
  let bitOffset := 8 * (3 - i.val % 4)
  (block[wordIndex]'(Nat.div_lt_of_lt_mul i.isLt)).extractLsb' bitOffset 8

private theorem unpackFour (a b c d : BitVec 8) :
    (a ++ b ++ c ++ d).extractLsb' 24 8 = a ∧
    (a ++ b ++ c ++ d).extractLsb' 16 8 = b ∧
    (a ++ b ++ c ++ d).extractLsb' 8 8 = c ∧
    (a ++ b ++ c ++ d).extractLsb' 0 8 = d := by
  refine ⟨?_, ?_, ?_, BitVec.extractLsb'_append_eq_right (a := a ++ b ++ c) (b := d)⟩
  · rw [BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 24),
      BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 16)]
    exact BitVec.extractLsb'_append_eq_left (a := a) (b := b)
  · rw [BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 16),
      BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 8)]
    exact BitVec.extractLsb'_append_eq_right (a := a) (b := b)
  · rw [BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 8)]
    exact BitVec.extractLsb'_append_eq_right (a := a ++ b) (b := c)

/-- Extract a byte from a word formed by grouping four big-endian block bytes. -/
theorem unpackAt (bytes : Vector (BitVec 8) 64) (w : Fin 16) (r : Fin 4) :
    (bytes[4 * w.val] ++ bytes[4 * w.val + 1] ++ bytes[4 * w.val + 2] ++ bytes[4 * w.val + 3]).extractLsb'
        (8 * (3 - r.val)) 8 = bytes[4 * w.val + r.val] := by
  have parts := unpackFour bytes[4 * w.val] bytes[4 * w.val + 1]
    bytes[4 * w.val + 2] bytes[4 * w.val + 3]
  have cases : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 := by
    have := r.isLt
    omega
  rcases cases with h | h | h | h
  · simpa only [h, Nat.add_zero] using parts.1
  · simpa only [h] using parts.2.1
  · simpa only [h] using parts.2.2.1
  · simpa only [h] using parts.2.2.2

private theorem paddingByte_eq_nist :
    ∀ j : Fin 9, (#v[0x80, 0, 0, 0, 0, 0, 0, 0x01, 0xb8] : Vector (BitVec 8) 9)[j.val] =
      if j.val = 0 then 0x80
      else (BitVec.ofNat 64 (55 * 8)).extractLsb' (8 * (8 - j.val)) 8 := by
  decide

/-- FIPS 180-4 §5.1.1 at 440 bits: the message, 0x80, then the 64-bit length in big-endian order. -/
theorem pad55_byte_eq_nist (message : Vector (BitVec 8) 55) (i : Fin 64) :
    blockByte (pad55 message) i =
      if h : i.val < 55 then message[i.val]
      else if i.val = 55 then 0x80
      else (BitVec.ofNat 64 (55 * 8)).extractLsb' (8 * (63 - i.val)) 8 := by
  simp only [blockByte, pad55, Vector.getElem_ofFn]
  rw [unpackAt _ ⟨i.val / 4, Nat.div_lt_of_lt_mul i.isLt⟩ ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩]
  simp only [Nat.div_add_mod]
  by_cases payload : i.val < 55
  · simp only [dite_eq_left payload, Vector.getElem_append_left payload]
  · rw [dite_eq_right payload, Vector.getElem_append_right i.isLt (Nat.le_of_not_gt payload)]
    have tailIndex : i.val - 55 < 9 := by have := i.isLt; omega
    have marker : i.val - 55 = 0 ↔ i.val = 55 := by omega
    have lengthOffset : 8 - (i.val - 55) = 63 - i.val := by omega
    simpa only [marker, lengthOffset] using paddingByte_eq_nist ⟨i.val - 55, tailIndex⟩

end WordRecurrences.SwanBlockModel
