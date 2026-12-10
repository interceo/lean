import ReferenceRoundState

namespace WordRecurrences.SwanBlockModel

/-- The standard SHA-256 initial state. -/
def initial : State := ⟨
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

private def coefficients : List Word := [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
  0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
  0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
  0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
  0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
  0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
  0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
  0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
  0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The round constant at a zero-based SHA-256 round index below 64. -/
def roundConstant (i : Nat) : Word :=
  coefficients.getD i 0

/-- Append the SHA-256 padding for 440 bits and parse the block as big-endian words. -/
def pad55 (message : Vector (BitVec 8) 55) : Vector Word 16 :=
  let suffix : Vector (BitVec 8) 9 := #v[0x80, 0, 0, 0, 0, 0, 0, 0x01, 0xb8]
  let bytes := message ++ suffix
  Vector.ofFn fun i =>
    bytes[4 * i.val] ++ bytes[4 * i.val + 1] ++ bytes[4 * i.val + 2] ++ bytes[4 * i.val + 3]

/-- Add the starting state word by word and serialize in SHA-256 byte order. -/
def feedForward (initial s : State) : BitVec 256 :=
  (s.a + initial.a) ++ (s.b + initial.b) ++ (s.c + initial.c) ++ (s.d + initial.d) ++
  (s.e + initial.e) ++ (s.f + initial.f) ++ (s.g + initial.g) ++ (s.h + initial.h)

/-- Run 16 + extra rounds and serialize the feed-forward result in SHA-256 byte order. -/
def digest (extra : Fin 49) (message : Vector (BitVec 8) 55) : BitVec 256 :=
  feedForward initial (Schedule.scheduledState extra.val (pad55 message) roundConstant initial)

/-- The 55-byte digest is the feed-forward of the indexed SHA-256 state after r rounds. -/
theorem digest_eq_referenceState (message : Vector (BitVec 8) 55) (r : Nat)
    (first : 16 ≤ r) (last : r ≤ 64) :
    digest ⟨r - 16, by omega⟩ message =
      feedForward initial
        (ReferenceRoundState.state (ReferenceSchedule.word (pad55 message)) roundConstant initial r) :=
  congrArg (feedForward initial)
    (ReferenceRoundState.scheduledState_eq_state r (pad55 message) roundConstant initial first)

/-- Reverse all 32 bytes of a standard-order digest for the Swan display. -/
def powOrder (d : BitVec 256) : BitVec 256 :=
  (List.range 32).foldl (fun acc i => (acc <<< 8) ||| (d.extractLsb' (8 * i) 8).setWidth 256) 0

def powDigest (extra : Fin 49) (message : Vector (BitVec 8) 55) : BitVec 256 :=
  powOrder (digest extra message)

private theorem powOrder_loop_getLsbD (d : BitVec 256) (n : Nat) (hn : n ≤ 32) :
    ∀ i < 256,
      ((List.range n).foldl (fun (acc : BitVec 256) j => (acc <<< 8) ||| (d.extractLsb' (8 * j) 8).setWidth 256) (0 : BitVec 256)).getLsbD i =
        if i < 8 * n then d.getLsbD (8 * (n - 1 - i / 8) + i % 8) else false := by
  induction n with
  | zero =>
    intro i _
    simp
  | succ n ih =>
    intro i hi
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    by_cases hlt : i < 8
    · have hnot : ¬ (8 ≤ i) := by omega
      have hlt' : i < 8 * (n + 1) := by omega
      have hdiv : i / 8 = 0 := Nat.div_eq_of_lt hlt
      have hmod : i % 8 = i := Nat.mod_eq_of_lt hlt
      simp [hnot, hlt, hlt', hdiv, hmod]
    · have hge : 8 ≤ i := Nat.le_of_not_gt hlt
      have hih := ih (by omega) (i - 8) (by omega)
      simp only [hge, decide_true, Bool.true_and, hlt, decide_false, Bool.false_and, Bool.or_false, hih]
      by_cases hlt' : i < 8 * (n + 1)
      · have hsub : i - 8 < 8 * n := by omega
        have hidx : 8 * (n - 1 - (i - 8) / 8) + (i - 8) % 8 =
            8 * (n + 1 - 1 - i / 8) + i % 8 := by omega
        simp [hlt', hsub, hidx]
      · have hsub : ¬ (i - 8 < 8 * n) := by omega
        simp [hlt', hsub]

/-- Bit-level specification of byte reversal in `powOrder`. -/
theorem powOrder_getLsbD (d : BitVec 256) (i : Nat) (hi : i < 256) :
    (powOrder d).getLsbD i = d.getLsbD (8 * (31 - i / 8) + i % 8) := by
  have h := powOrder_loop_getLsbD d 32 (Nat.le_refl 32) i hi
  simpa [powOrder, hi] using h

/-- For any byte-aligned prefix of `8 * m` bits (`m ≤ 32`), leading zeros in `powOrder d`
    are equivalent to trailing zeros in standard digest `d`. -/
theorem powOrder_prefix_bytes_zero_iff (d : BitVec 256) (m : Nat) (hm : m ≤ 32) :
    (powOrder d).extractLsb' (256 - 8 * m) (8 * m) = 0 ↔ d.extractLsb' 0 (8 * m) = 0 := by
  constructor <;> intro h <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · have hlt : i < 8 * m := hi
    let j := 8 * (m - 1 - i / 8) + i % 8
    have hj : j < 8 * m := by omega
    have hbit := congrArg (fun x : BitVec (8 * m) => x.getLsbD j) h
    simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and] at hbit
    rw [powOrder_getLsbD d (256 - 8 * m + j) (by omega)] at hbit
    have hidx : 8 * (31 - (256 - 8 * m + j) / 8) + (256 - 8 * m + j) % 8 = i := by omega
    rw [hidx] at hbit
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
    simpa using hbit
  · have hlt : i < 8 * m := hi
    have hidx : 8 * (31 - (256 - 8 * m + i) / 8) + (256 - 8 * m + i) % 8 < 8 * m := by omega
    have hbit := congrArg (fun x : BitVec (8 * m) =>
      x.getLsbD (8 * (31 - (256 - 8 * m + i) / 8) + (256 - 8 * m + i) % 8)) h
    simp only [BitVec.getLsbD_extractLsb', hidx, decide_true, Bool.true_and, Nat.zero_add] at hbit
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [powOrder_getLsbD d (256 - 8 * m + i) (by omega)]
    simpa using hbit

private theorem powOrder_prefix80 (d : BitVec 256) :
    (powOrder d).extractLsb' 176 80 = 0 ↔ d.extractLsb' 0 80 = 0 :=
  powOrder_prefix_bytes_zero_iff d 10 (by decide)

private theorem feedForward_getLsbD_low96 (iv s : State) (i : Nat) (hi : i < 96) :
    (feedForward iv s).getLsbD i =
      if i < 32 then (s.h + iv.h).getLsbD i
      else if i < 64 then (s.g + iv.g).getLsbD (i - 32)
      else (s.f + iv.f).getLsbD (i - 64) := by
  unfold feedForward
  by_cases h1 : i < 32
  · simp only [BitVec.getLsbD_append, h1, ↓reduceIte]
  · by_cases h2 : i < 64
    · have hsub : i - 32 < 32 := by omega
      simp only [BitVec.getLsbD_append, h1, h2, hsub, ↓reduceIte]
    · have hsub1 : ¬ (i - 32 < 32) := by omega
      have hsub2 : i - 64 < 32 := by omega
      simp only [BitVec.getLsbD_append, h1, h2, hsub1, hsub2, ↓reduceIte,
        show i - 32 - 32 = i - 64 by omega]

private theorem powOrder_feedForward_prefix80 (iv s : State) :
    (powOrder (feedForward iv s)).extractLsb' 176 80 = 0 ↔
      s.h + iv.h = 0 ∧ s.g + iv.g = 0 ∧ (s.f + iv.f).setWidth 16 = 0 := by
  rw [powOrder_prefix80]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hb := congrArg (fun x : BitVec 80 => x.getLsbD i) h
      have h80 : i < 80 := by omega
      simp only [BitVec.getLsbD_extractLsb', h80, decide_true, Bool.true_and, Nat.zero_add] at hb
      rw [feedForward_getLsbD_low96 iv s i (by omega)] at hb
      simpa [hi] using hb
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hb := congrArg (fun x : BitVec 80 => x.getLsbD (i + 32)) h
      have h80 : i + 32 < 80 := by omega
      simp only [BitVec.getLsbD_extractLsb', h80, decide_true, Bool.true_and, Nat.zero_add] at hb
      rw [feedForward_getLsbD_low96 iv s (i + 32) (by omega)] at hb
      have hn1 : ¬ (i + 32 < 32) := by omega
      have h2 : i + 32 < 64 := by omega
      simpa [hn1, h2] using hb
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hb := congrArg (fun x : BitVec 80 => x.getLsbD (i + 64)) h
      have h80 : i + 64 < 80 := by omega
      simp only [BitVec.getLsbD_extractLsb', h80, decide_true, Bool.true_and, Nat.zero_add] at hb
      rw [feedForward_getLsbD_low96 iv s (i + 64) (by omega)] at hb
      have hn1 : ¬ (i + 64 < 32) := by omega
      have hn2 : ¬ (i + 64 < 64) := by omega
      simpa [BitVec.getLsbD_setWidth, hi, hn1, hn2] using hb
  · rintro ⟨hh, hg, hf⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
    rw [feedForward_getLsbD_low96 iv s i (by omega)]
    by_cases h1 : i < 32
    · simp [h1, hh]
    · by_cases h2 : i < 64
      · simp [h1, h2, hg]
      · have h16 : i - 64 < 16 := by omega
        have hfb := congrArg (fun x : BitVec 16 => x.getLsbD (i - 64)) hf
        simp only [BitVec.getLsbD_setWidth, h16, decide_true, Bool.true_and] at hfb
        simpa [h1, h2] using hfb

/-- In the digest of round R = extra + 16, the leading 80 displayed
bits come from the e register at rounds R - 3, R - 2 and R - 1. -/
theorem powDigest_prefix80_iff (extra : Fin 49) (message : Vector (BitVec 8) 55) :
    let s := ReferenceRoundState.state (ReferenceSchedule.word (pad55 message)) roundConstant initial
    (powDigest extra message).extractLsb' 176 80 = 0 ↔
      (s (extra.val + 13)).e + initial.h = 0 ∧
      (s (extra.val + 14)).e + initial.g = 0 ∧
      ((s (extra.val + 15)).e + initial.f).setWidth 16 = 0 := by
  simp only [powDigest, digest, ReferenceRoundState.scheduledState_eq_state_add,
    powOrder_feedForward_prefix80]
  rfl

end WordRecurrences.SwanBlockModel
