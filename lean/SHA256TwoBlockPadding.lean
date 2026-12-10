import SwanPaddingAgreement

namespace WordRecurrences.SHA256TwoBlockPadding

open SwanBlockModel (blockByte unpackAt)

private def packBlock (bytes : Vector (BitVec 8) 64) : Vector Word 16 :=
  Vector.ofFn fun i =>
    bytes[4 * i.val] ++ bytes[4 * i.val + 1] ++ bytes[4 * i.val + 2] ++ bytes[4 * i.val + 3]

private theorem blockByte_packBlock (bytes : Vector (BitVec 8) 64) (i : Fin 64) :
    blockByte (packBlock bytes) i = bytes[i.val] := by
  simp only [blockByte, packBlock, Vector.getElem_ofFn]
  rw [unpackAt _ ⟨i.val / 4, Nat.div_lt_of_lt_mul i.isLt⟩ ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩]
  simp only [Nat.div_add_mod]

/-- Form the two padded 512-bit blocks for a message of 56 through 63 bytes. -/
def pad {n : Nat} (message : Vector (BitVec 8) n) (length : 56 ≤ n ∧ n ≤ 63) :
    Vector Word 16 × Vector Word 16 :=
  let first : Vector (BitVec 8) 64 :=
    ((message.push 0x80) ++ Vector.replicate (63 - n) (0 : BitVec 8)).cast (by omega)
  let bitLength : BitVec 64 := BitVec.ofNat 64 (8 * n)
  let lengthBytes : Vector (BitVec 8) 8 := Vector.ofFn fun j =>
    bitLength.extractLsb' (8 * (7 - j.val)) 8
  ⟨packBlock first, packBlock (Vector.replicate 56 (0 : BitVec 8) ++ lengthBytes)⟩

/-- FIPS 180-4 two-block padding, read at the same local byte index in each block. -/
theorem pad_byte_eq_nist {n : Nat} (message : Vector (BitVec 8) n)
    (length : 56 ≤ n ∧ n ≤ 63) (i : Fin 64) :
    blockByte (pad message length).1 i =
      (if h : i.val < n then message[i.val] else if i.val = n then 0x80 else 0) ∧
    blockByte (pad message length).2 i =
      (if i.val < 56 then 0 else (BitVec.ofNat 64 (8 * n)).extractLsb' (8 * (63 - i.val)) 8) := by
  simp only [pad, blockByte_packBlock, Vector.getElem_cast]
  constructor
  · by_cases hi : i.val < n
    · simp [hi, Vector.getElem_append_left (show i.val < n + 1 by omega)]
    · by_cases marker : i.val = n
      · simp [marker, Vector.getElem_append_left (Nat.lt_succ_self n)]
      · simp [hi, marker, Vector.getElem_append_right _ (show n + 1 ≤ i.val by omega)]
  · by_cases hi : i.val < 56
    · simp [hi, Vector.getElem_append_left hi]
    · rw [ite_eq_right hi, Vector.getElem_append_right _ (Nat.le_of_not_gt hi)]
      simp only [Vector.getElem_ofFn, show 7 - (i.val - 56) = 63 - i.val by omega]

end WordRecurrences.SHA256TwoBlockPadding
