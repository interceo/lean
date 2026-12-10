import SwanPaddingAgreement
import SHA256StateSerialization

namespace WordRecurrences.Preimage17

private theorem majority_repeat (x y : Word) : majority x x y = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases hx : x.getLsbD i <;> simp [majority, hx]

private theorem impliedWord_affine9 (k a9 a8 a7 a6 a2 a3 next : Word) :
    let a5 := temp2 a8 a7 a6 - a9
    impliedWord k ⟨a9, a8, a7, a6, a5, a5, a3, a2⟩ next =
      impliedWord k ⟨a9, a8, a7, a6, a5, a5, 0#32, a2⟩ next - a3 := by
  have he : temp2 a8 a7 a6 - a9 + (a9 - temp2 a8 a7 a6) = 0#32 := by
    rw [BitVec.sub_eq_add_neg a9, ← BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.add_right_neg]
  simp only [impliedWord, temp1Base, stateOf, he, choose, BitVec.zero_and, BitVec.not_zero,
    BitVec.allOnes_and, BitVec.zero_xor]
  simp only [temp2, majority_repeat, BitVec.zero_add, BitVec.sub_sub]
  ac_rfl

private theorem impliedWord_fill_oldest (k a b c d e f g next w : Word) :
    impliedWord k ⟨a, b, c, d, e, f, g,
      impliedWord k ⟨a, b, c, d, e, f, g, 0#32⟩ next - w⟩ next = w := by
  let base : History := ⟨a, b, c, d, e, f, g, 0#32⟩
  rw [show (⟨a, b, c, d, e, f, g, impliedWord k base next - w⟩ : History) =
    { base with x7 := impliedWord k base next - w } by rfl]
  rw [impliedWord_oldest, BitVec.sub_eq_iff_eq_add, BitVec.add_comm w, BitVec.sub_add_cancel]

private def earlySteps (k : Nat → Word) (a3 a5 a6 a7 a8 a9 : Word) : List (Word × Word) :=
  [(k 0, 0), (k 1, 0), (k 2, a3), (k 3, a5), (k 4, a5),
    (k 5, a6), (k 6, a7), (k 7, a8), (k 8, a9)]

private def lastCoefficients (k : Nat → Word) : History :=
  ⟨k 16, k 15, k 14, k 13, k 12, k 11, k 10, k 9⟩

private def words (k : Nat → Word) (initial t : History)
    (a3 a5 a6 a7 a8 a9 : Word) : List Word :=
  (impliedInputs initial (earlySteps k a3 a5 a6 a7 a8 a9 ++ suffix (lastCoefficients k) t)).map Prod.snd

private def seed (ws : List Word) : Vector Word 16 :=
  Vector.ofFn fun i => ws.getD i.val 0

private theorem rolling_one (b : Vector Word 16) :
    Schedule.rolling 1 b = b.toList ++
      [scheduleWord (b.toList.getD 14 0) (b.toList.getD 9 0) (b.toList.getD 1 0)
        (b.toList.getD 0 0)] := rfl

private theorem seed_toList (ws : List Word) (h : 16 ≤ ws.length) :
    (seed ws).toList = ws.take 16 := by
  apply List.ext_getElem (by simp [Nat.min_eq_left h])
  intro i hi _
  have j : i < ws.length := Nat.lt_of_lt_of_le (by simpa using hi) h
  simp [seed, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j]

private theorem run_seed (k : Nat → Word) (initial t : History) (a3 a5 a6 a7 a8 a9 : Word)
    (h : let ws := words k initial t a3 a5 a6 a7 a8 a9
         scheduleWord (ws.getD 14 0) (ws.getD 9 0) (ws.getD 1 0) (ws.getD 0 0) =
           ws.getD 16 0) :
    Schedule.scheduledState 1 (seed (words k initial t a3 a5 a6 a7 a8 a9)) k
      (stateOf initial) = stateOf t := by
  let ws := words k initial t a3 a5 a6 a7 a8 a9
  have hs : ws.length = 17 := rfl
  have hRolling : Schedule.rolling 1 (seed ws) = ws := by
    rw [rolling_one, seed_toList ws (by omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, show 14 < 16 by decide,
      show 9 < 16 by decide, show 1 < 16 by decide, show 0 < 16 by decide, ite_true]
    rw [show scheduleWord (ws[14]?.getD 0) (ws[9]?.getD 0) (ws[1]?.getD 0) (ws[0]?.getD 0) =
      ws[16]?.getD 0 from h]
    simpa only [List.take_succ_eq_append_getElem (by omega : 16 < ws.length),
      List.getElem?_eq_getElem (by omega : 16 < ws.length), Option.getD_some] using
      (List.take_of_length_le (l := ws) (i := 17) (by omega))
  rw [Schedule.scheduledState, hRolling]
  refine Eq.trans ?_ (run_to_target (stateOf initial) (stateOf t)
    (earlySteps k a3 a5 a6 a7 a8 a9) (lastCoefficients k))
  simp only [historyOf_stateOf, ws, words, earlySteps, lastCoefficients, suffix,
    List.cons_append, List.nil_append, impliedInputs, List.map_cons, List.map_nil,
    List.mapIdx_cons, List.mapIdx_nil, List.foldl_cons, List.foldl_nil, run, Nat.reduceAdd]

/-- Solve the three padding words backwards, then solve the recurrence for the third observation. -/
def block17 (k : Nat → Word) (initial t : History) (a9 : Word) (hi : BitVec 24)
    (low : BitVec 8) (w14 w15 : Word) : Vector Word 16 :=
  let a8 := impliedWord (k 15) ⟨t.x2, t.x3, t.x4, t.x5, t.x6, t.x7, a9, 0⟩ t.x1 - w15
  let a7 := impliedWord (k 14) ⟨t.x3, t.x4, t.x5, t.x6, t.x7, a9, a8, 0⟩ t.x2 - w14
  let a6 := impliedWord (k 13) ⟨t.x4, t.x5, t.x6, t.x7, a9, a8, a7, 0⟩ t.x3 - (hi ++ low)
  let a5 := temp2 a8 a7 a6 - a9
  let w0 := impliedWord (k 0) initial 0
  let w1 := impliedWord (k 1) (push initial 0) 0
  let w9 := impliedWord (k 9) ⟨a9, a8, a7, a6, a5, a5, 0, 0⟩ t.x7
  let w16 := impliedWord (k 16) ⟨t.x1, t.x2, t.x3, t.x4, t.x5, t.x6, t.x7, a9⟩ t.x0
  let a3 := scheduleWord w14 w9 w1 w0 - w16
  seed (words k initial t a3 a5 a6 a7 a8 a9)

theorem block17_correct (k : Nat → Word) (initial t : History) (a9 : Word) (hi : BitVec 24)
    (low : BitVec 8) (w14 w15 : Word) :
    let b := block17 k initial t a9 hi low w14 w15
    (b[13] = hi ++ low ∧ b[14] = w14 ∧ b[15] = w15) ∧
      Schedule.scheduledState 1 b k (stateOf initial) = stateOf t := by
  unfold block17
  extract_lets a8 a7 a6 a5 w0 w1 w9 w16 a3 b
  refine ⟨?_, run_seed k initial t a3 a5 a6 a7 a8 a9 ?_⟩
  case refine_2 =>
    simp only [words, earlySteps, lastCoefficients, suffix, List.cons_append, List.nil_append,
      impliedInputs, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero, push]
    rw [show impliedWord (k 14) ⟨t.x3, t.x4, t.x5, t.x6, t.x7, a9, a8, a7⟩ t.x2 = w14 from
      impliedWord_fill_oldest (k 14) t.x3 t.x4 t.x5 t.x6 t.x7 a9 a8 t.x2 w14,
      show impliedWord (k 9) ⟨a9, a8, a7, a6, a5, a5, a3, 0⟩ t.x7 = w9 - a3 from
        impliedWord_affine9 (k 9) a9 a8 a7 a6 0 a3 t.x7]
    change scheduleWord w14 (w9 - a3) w1 w0 = w16
    have hsub : scheduleWord w14 (w9 - a3) w1 w0 = scheduleWord w14 w9 w1 w0 - a3 := by
      simp only [scheduleWord, BitVec.sub_eq_add_neg]
      ac_rfl
    rw [hsub, show a3 = scheduleWord w14 w9 w1 w0 - w16 from rfl, BitVec.sub_eq_iff_eq_add,
      BitVec.add_comm w16, BitVec.sub_add_cancel]
  case refine_1 =>
    simp only [b, seed, Vector.getElem_ofFn, words, earlySteps, lastCoefficients, suffix,
      List.cons_append, List.nil_append, impliedInputs, List.map_cons, List.map_nil,
      List.getD_cons_succ, List.getD_cons_zero, push]
    exact ⟨impliedWord_fill_oldest (k 13) t.x4 t.x5 t.x6 t.x7 a9 a8 a7 t.x3 (hi ++ low),
      impliedWord_fill_oldest (k 14) t.x3 t.x4 t.x5 t.x6 t.x7 a9 a8 t.x2 w14,
      impliedWord_fill_oldest (k 15) t.x2 t.x3 t.x4 t.x5 t.x6 t.x7 a9 t.x1 w15⟩

theorem exists_padded_preimage17 (k : Nat → Word) (start target offset : State)
    (low : BitVec 8) (w14 w15 : Word) :
    ∃ b : Vector Word 16, (b[13].setWidth 8 = low ∧ b[14] = w14 ∧ b[15] = w15) ∧
      translateState (Schedule.scheduledState 1 b k start) offset = target := by
  let t := historyOf (untranslateState target offset)
  refine ⟨block17 k (historyOf start) t 0 0 low w14 w15, ?_⟩
  have h := block17_correct k (historyOf start) t 0 0 low w14 w15
  refine ⟨⟨?_, h.1.2.1, h.1.2.2⟩, ?_⟩
  · rw [h.1.1, BitVec.setWidth_append]
    simp
  · have hr := h.2
    rw [stateOf_historyOf, stateOf_historyOf] at hr
    rw [hr, translateState_remove]

/-- Unpack a 256-bit big-endian digest into eight 32-bit state words. -/
def stateOfDigest (d : BitVec 256) : State :=
  ⟨d.extractLsb' 224 32, d.extractLsb' 192 32, d.extractLsb' 160 32, d.extractLsb' 128 32,
   d.extractLsb' 96 32, d.extractLsb' 64 32, d.extractLsb' 32 32, d.extractLsb' 0 32⟩

theorem serialize_stateOfDigest (d : BitVec 256) :
    SHA256StateSerialization.serialize (stateOfDigest d) = d := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold SHA256StateSerialization.serialize stateOfDigest
  repeat rw [BitVec.getLsbD_append]
  by_cases h0 : i < 32
  · simp [h0, hi]
  · by_cases h1 : i < 64
    · simp [h0, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]
    · by_cases h2 : i < 96
      · simp [h0, show ¬ i - 32 < 32 by omega, show i - 32 - 32 < 32 by omega,
          show 64 + (i - 32 - 32) = i by omega]
      · by_cases h3 : i < 128
        · simp [h0, show ¬ i - 32 < 32 by omega, show ¬ i - 32 - 32 < 32 by omega,
            show i - 32 - 32 - 32 < 32 by omega, show 96 + (i - 32 - 32 - 32) = i by omega]
        · by_cases h4 : i < 160
          · simp [h0, show ¬ i - 32 < 32 by omega, show ¬ i - 32 - 32 < 32 by omega,
              show ¬ i - 32 - 32 - 32 < 32 by omega, show i - 32 - 32 - 32 - 32 < 32 by omega,
              show 128 + (i - 32 - 32 - 32 - 32) = i by omega]
          · by_cases h5 : i < 192
            · simp [h0, show ¬ i - 32 < 32 by omega, show ¬ i - 32 - 32 < 32 by omega,
                show ¬ i - 32 - 32 - 32 < 32 by omega, show ¬ i - 32 - 32 - 32 - 32 < 32 by omega,
                show i - 32 - 32 - 32 - 32 - 32 < 32 by omega,
                show 160 + (i - 32 - 32 - 32 - 32 - 32) = i by omega]
            · by_cases h6 : i < 224
              · simp [h0, show ¬ i - 32 < 32 by omega, show ¬ i - 32 - 32 < 32 by omega,
                  show ¬ i - 32 - 32 - 32 < 32 by omega, show ¬ i - 32 - 32 - 32 - 32 < 32 by omega,
                  show ¬ i - 32 - 32 - 32 - 32 - 32 < 32 by omega,
                  show i - 32 - 32 - 32 - 32 - 32 - 32 < 32 by omega,
                  show 192 + (i - 32 - 32 - 32 - 32 - 32 - 32) = i by omega]
              · simp [h0, show ¬ i - 32 < 32 by omega, show ¬ i - 32 - 32 < 32 by omega,
                  show ¬ i - 32 - 32 - 32 < 32 by omega, show ¬ i - 32 - 32 - 32 - 32 < 32 by omega,
                  show ¬ i - 32 - 32 - 32 - 32 - 32 < 32 by omega,
                  show ¬ i - 32 - 32 - 32 - 32 - 32 - 32 < 32 by omega,
                  show i - 32 - 32 - 32 - 32 - 32 - 32 - 32 < 32 by omega,
                  show 224 + (i - 32 - 32 - 32 - 32 - 32 - 32 - 32) = i by omega]

/-- Extract the 55 message bytes from a big-endian 16-word block. -/
def unpad55 (b : Vector Word 16) : Vector (BitVec 8) 55 :=
  Vector.ofFn fun i => SwanBlockModel.blockByte b ⟨i.val, by omega⟩

private theorem word_eq_of_bytes (x y : Word)
    (h0 : x.extractLsb' 24 8 = y.extractLsb' 24 8)
    (h1 : x.extractLsb' 16 8 = y.extractLsb' 16 8)
    (h2 : x.extractLsb' 8 8 = y.extractLsb' 8 8)
    (h3 : x.extractLsb' 0 8 = y.extractLsb' 0 8) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases c0 : i < 8
  · have hb := congrArg (fun v : BitVec 8 => v.getLsbD i) h3
    simpa [BitVec.getLsbD_extractLsb', c0] using hb
  · by_cases c1 : i < 16
    · have hb := congrArg (fun v : BitVec 8 => v.getLsbD (i - 8)) h2
      simpa [BitVec.getLsbD_extractLsb', show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega] using hb
    · by_cases c2 : i < 24
      · have hb := congrArg (fun v : BitVec 8 => v.getLsbD (i - 16)) h1
        simpa [BitVec.getLsbD_extractLsb', show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega] using hb
      · have hb := congrArg (fun v : BitVec 8 => v.getLsbD (i - 24)) h0
        simpa [BitVec.getLsbD_extractLsb', show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega] using hb

theorem pad55_unpad55 (b : Vector Word 16)
    (h13 : b[13].setWidth 8 = 0x80) (h14 : b[14] = 0) (h15 : b[15] = 440) :
    SwanBlockModel.pad55 (unpad55 b) = b := by
  have hbyte (j : Fin 64) : SwanBlockModel.blockByte (SwanBlockModel.pad55 (unpad55 b)) j =
      SwanBlockModel.blockByte b j := by
    rw [SwanBlockModel.pad55_byte_eq_nist]
    by_cases hp : j.val < 55
    · simp only [dite_eq_left hp, unpad55, Vector.getElem_ofFn]
    · rw [dite_eq_right hp]
      by_cases hm : j.val = 55
      · simp only [hm, ite_true, SwanBlockModel.blockByte, Nat.reduceDiv, Nat.reduceMod,
          Nat.sub_self, Nat.mul_zero]
        rw [← h13]
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp [hi]
      · simp only [ite_eq_right hm, SwanBlockModel.blockByte]
        have hj : j.val = 56 ∨ j.val = 57 ∨ j.val = 58 ∨ j.val = 59 ∨
            j.val = 60 ∨ j.val = 61 ∨ j.val = 62 ∨ j.val = 63 := by
          have := j.isLt; omega
        rcases hj with h | h | h | h | h | h | h | h
        all_goals simp only [h, h14, h15]
        all_goals decide
  apply Vector.ext
  intro i hi
  apply word_eq_of_bytes
  · simpa [SwanBlockModel.blockByte, show (4 * i) / 4 = i by omega, show (4 * i) % 4 = 0 by omega] using
      hbyte ⟨4 * i, by omega⟩
  · simpa [SwanBlockModel.blockByte, show (4 * i + 1) / 4 = i by omega, show (4 * i + 1) % 4 = 1 by omega] using
      hbyte ⟨4 * i + 1, by omega⟩
  · simpa [SwanBlockModel.blockByte, show (4 * i + 2) / 4 = i by omega, show (4 * i + 2) % 4 = 2 by omega] using
      hbyte ⟨4 * i + 2, by omega⟩
  · simpa [SwanBlockModel.blockByte, show (4 * i + 3) / 4 = i by omega, show (4 * i + 3) % 4 = 3 by omega] using
      hbyte ⟨4 * i + 3, by omega⟩

/-- Every 256-bit target digest is attained by a 55-byte message after 17 rounds. -/
theorem exists_message55_digest17 (target : BitVec 256) :
    ∃ m : Vector (BitVec 8) 55, SwanBlockModel.digest 1 m = target := by
  obtain ⟨b, ⟨h13, h14, h15⟩, hhit⟩ :=
    exists_padded_preimage17 SwanBlockModel.roundConstant SwanBlockModel.initial
      (stateOfDigest target) SwanBlockModel.initial 0x80 0 440
  refine ⟨unpad55 b, ?_⟩
  rw [SwanBlockModel.digest, pad55_unpad55 b h13 h14 h15,
    ← SHA256StateSerialization.serialize_translateState]
  change SHA256StateSerialization.serialize
    (translateState (Schedule.scheduledState 1 b SwanBlockModel.roundConstant SwanBlockModel.initial)
      SwanBlockModel.initial) = target
  rw [hhit, serialize_stateOfDigest]

end WordRecurrences.Preimage17
