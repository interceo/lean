import SwanBlockModel

namespace WordRecurrences.SHA256StateSerialization

/-- The chaining words H₀ through H₇ in FIPS 180-4 §6.2.2 order. -/
def words (s : State) : Vector Word 8 :=
  #v[s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h]

/-- Concatenate the chaining words, starting with the most significant word. -/
def serialize (s : State) : BitVec 256 :=
  s.a ++ s.b ++ s.c ++ s.d ++ s.e ++ s.f ++ s.g ++ s.h

/-- Read the 32 bytes of the packed state from most to least significant. -/
def bytes (s : State) : Vector (BitVec 8) 32 :=
  Vector.ofFn fun i => (serialize s).extractLsb' (8 * (31 - i.val)) 8

private theorem serialize_eq_flatten_words (s : State) :
    serialize s = (BitVec.flattenList (words s).toList).cast (by simp) := by
  simp [serialize, words, BitVec.flattenList]
  repeat rw [BitVec.append_assoc]
  exact (BitVec.cast_eq _ _).symm

/-- Byte `i` comes from word `i / 4`, in big-endian order within that word. -/
theorem bytes_get (s : State) (i : Fin 32) :
    (bytes s)[i.val] =
      ((words s)[i.val / 4]'(by omega)).extractLsb' (8 * (3 - i.val % 4)) 8 := by
  simp only [bytes, Vector.getElem_ofFn, serialize_eq_flatten_words, BitVec.extractLsb'_cast]
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  simp only [BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and,
    BitVec.getLsbD_flattenList, Vector.length_toList, Vector.getElem?_toList]
  have hi := i.isLt
  have inRange : 8 * (31 - i.val) + bit < 32 * 8 := by omega
  have wordIndex : 8 - 1 - (8 * (31 - i.val) + bit) / 32 = i.val / 4 := by omega
  have bitIndex : (8 * (31 - i.val) + bit) % 32 = 8 * (3 - i.val % 4) + bit := by omega
  simp only [inRange, decide_true, Bool.true_and, wordIndex, bitIndex,
    Vector.getElem?_eq_getElem (by omega : i.val / 4 < 8), Option.getD_some]

/-- Concatenating the 32 bytes reconstructs the packed state. -/
theorem serialize_eq_flatten_bytes (s : State) :
    serialize s = (BitVec.flattenList (bytes s).toList).cast (by simp) := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [BitVec.getMsbD_cast, BitVec.getMsbD_flattenList]
  simp only [Vector.getElem?_toList,
    Vector.getElem?_eq_getElem (by omega : i / 8 < 32), Option.getD_some,
    bytes, Vector.getElem_ofFn, BitVec.getMsbD_extractLsb']
  have offset : 8 * (31 - i / 8) + 8 - i % 8 = 256 - i := by omega
  simp only [offset, Nat.mod_lt i (by decide : 0 < 8), Nat.sub_le,
    Nat.sub_sub_self (Nat.le_of_lt hi), decide_true, Bool.true_and]

/-- Wordwise feed-forward followed by standard serialization is Swan's feed-forward. -/
theorem serialize_translateState (s iv : State) :
    serialize (translateState s iv) = SwanBlockModel.feedForward iv s := rfl

end WordRecurrences.SHA256StateSerialization
