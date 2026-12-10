import SwanBlockModel
import ReferenceRoundState
import Schedule

namespace WordRecurrences.Prefix64General

open SwanBlockModel (feedForward initial pad55 powDigest powOrder roundConstant)

local notation "wordsFor" => (fun m => ReferenceSchedule.word (pad55 m))
local notation "stateFor" => (fun m => ReferenceRoundState.state (wordsFor m) roundConstant initial)

/-- The first `bits` bits of the digest in Swan's PoW display order are zero. -/
def HasZeroPrefix (bits : Nat) (extra : Fin 49) (m : Vector (BitVec 8) 55) : Prop :=
  (powDigest extra m).extractLsb' (256 - bits) bits = 0

/-- Count leading zeros in a digest already in PoW display order. -/
def zeroPrefix (d : BitVec 256) : Nat :=
  if d.toNat = 0 then 256 else 255 - d.toNat.log2

private theorem powDigest_eq_feedForward (extra : Fin 49) (m : Vector (BitVec 8) 55) :
    powDigest extra m = powOrder (feedForward initial (stateFor m (extra.val + 16))) :=
  congrArg powOrder (congrArg (feedForward initial)
    (ReferenceRoundState.scheduledState_eq_state_add extra.val (pad55 m) roundConstant initial))

private theorem extractTop_toNat (d : BitVec 256) (bits : Nat) (hbits : bits ≤ 256) :
    (d.extractLsb' (256 - bits) bits).toNat = d.toNat / 2 ^ (256 - bits) := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
  simpa only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show 256 - (256 - bits) = bits by omega] using
    BitVec.toNat_ushiftRight_lt d (256 - bits) (by omega)

theorem hasZeroPrefix_iff_lt (bits : Nat) (hbits : bits ≤ 256)
    (extra : Fin 49) (m : Vector (BitVec 8) 55) :
    HasZeroPrefix bits extra m ↔ (powDigest extra m).toNat < 2 ^ (256 - bits) := by
  simpa only [HasZeroPrefix, BitVec.toNat_eq, extractTop_toNat _ _ hbits,
    show (0 : BitVec bits).toNat = 0 from BitVec.toNat_zero] using
    (Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide : 0 < 2)) :
      (powDigest extra m).toNat / 2 ^ (256 - bits) = 0 ↔
        (powDigest extra m).toNat < 2 ^ (256 - bits))

private theorem lt_iff_zeroPrefix (d : BitVec 256) (bits : Nat) (hbits : bits ≤ 256) :
    d.toNat < 2 ^ (256 - bits) ↔ bits ≤ zeroPrefix d := by
  by_cases hz : d.toNat = 0
  · simp [zeroPrefix, hz, hbits, Nat.pow_pos]
  · rw [← Nat.log2_lt hz, zeroPrefix, ite_eq_right hz]
    have hlog := (Nat.log2_lt hz).mpr d.isLt
    omega

theorem hasZeroPrefix_iff_zeroPrefix (bits : Nat) (hbits : bits ≤ 256)
    (extra : Fin 49) (m : Vector (BitVec 8) 55) :
    HasZeroPrefix bits extra m ↔ bits ≤ zeroPrefix (powDigest extra m) :=
  (hasZeroPrefix_iff_lt bits hbits extra m).trans (lt_iff_zeroPrefix _ bits hbits)

theorem hasZeroPrefix_mono {b₁ b₂ : Nat} {extra : Fin 49} {m : Vector (BitVec 8) 55} :
    b₁ ≤ b₂ → b₂ ≤ 256 → HasZeroPrefix b₂ extra m → HasZeroPrefix b₁ extra m :=
  fun h₁₂ h₂ h => (hasZeroPrefix_iff_zeroPrefix b₁ (Nat.le_trans h₁₂ h₂) extra m).mpr
    (Nat.le_trans h₁₂ ((hasZeroPrefix_iff_zeroPrefix b₂ h₂ extra m).mp h))

private theorem prefix_bytes_iff (extra : Fin 49) (m : Vector (BitVec 8) 55)
    (bytes : Nat) (hbytes : bytes ≤ 32) :
    HasZeroPrefix (8 * bytes) extra m ↔
      (feedForward initial (stateFor m (extra.val + 16))).extractLsb' 0 (8 * bytes) = 0 := by
  simpa only [HasZeroPrefix, powDigest_eq_feedForward] using
    SwanBlockModel.powOrder_prefix_bytes_zero_iff
      (feedForward initial (stateFor m (extra.val + 16))) bytes hbytes

private theorem append_eq_zero_iff (x : BitVec u) (y : BitVec v) :
    x ++ y = 0 ↔ x = 0 ∧ y = 0 := by
  simp [BitVec.toNat_eq]

private theorem extractLow_append_word (x : BitVec v) (y : Word) (k : Nat) :
    (x ++ y).extractLsb' 0 (k + 32) = x.extractLsb' 0 k ++ y := by
  rw [← BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (x := x ++ y)
    (start₂ := 32) (start₁ := 0) (len₂ := k) (len₁ := 32) (by decide)]
  rw [BitVec.extractLsb'_append_eq_of_le (by decide : 32 ≤ 32), BitVec.extractLsb'_append_eq_right]

theorem powDigest_prefix32_iff (extra : Fin 49) (m : Vector (BitVec 8) 55) :
    let s := stateFor m
    HasZeroPrefix 32 extra m ↔ (s (extra.val + 13)).e + initial.h = 0 := by
  rw [prefix_bytes_iff extra m 4 (by decide), feedForward, BitVec.extractLsb'_append_eq_right]
  rfl

theorem powDigest_prefix64_iff (extra : Fin 49) (m : Vector (BitVec 8) 55) :
    let s := stateFor m
    HasZeroPrefix 64 extra m ↔
      (s (extra.val + 13)).e + initial.h = 0 ∧
      (s (extra.val + 14)).e + initial.g = 0 := by
  rw [prefix_bytes_iff extra m 8 (by decide)]
  change (feedForward initial (stateFor m (extra.val + 16))).extractLsb' 0 64 = 0 ↔
    (stateFor m (extra.val + 16)).h + initial.h = 0 ∧
    (stateFor m (extra.val + 16)).g + initial.g = 0
  rw [feedForward, extractLow_append_word _ _ 32,
    BitVec.extractLsb'_append_eq_right]
  rw [append_eq_zero_iff, and_comm]

theorem powDigest_prefix80_iff (extra : Fin 49) (m : Vector (BitVec 8) 55) :
    let s := stateFor m
    HasZeroPrefix 80 extra m ↔
      (s (extra.val + 13)).e + initial.h = 0 ∧
      (s (extra.val + 14)).e + initial.g = 0 ∧
      ((s (extra.val + 15)).e + initial.f).setWidth 16 = 0 :=
  SwanBlockModel.powDigest_prefix80_iff extra m

/-- The first 96 bits are fixed after round `extra + 15`, before the last schedule word is used. -/
theorem powDigest_prefix96_iff (extra : Fin 49) (m : Vector (BitVec 8) 55) :
    let s := stateFor m
    HasZeroPrefix 96 extra m ↔
      (s (extra.val + 13)).e + initial.h = 0 ∧
      (s (extra.val + 14)).e + initial.g = 0 ∧
      (s (extra.val + 15)).e + initial.f = 0 := by
  rw [prefix_bytes_iff extra m 12 (by decide)]
  change (feedForward initial (stateFor m (extra.val + 16))).extractLsb' 0 96 = 0 ↔
    (stateFor m (extra.val + 16)).h + initial.h = 0 ∧
    (stateFor m (extra.val + 16)).g + initial.g = 0 ∧
    (stateFor m (extra.val + 16)).f + initial.f = 0
  rw [feedForward, extractLow_append_word _ _ 64, extractLow_append_word _ _ 32,
    BitVec.extractLsb'_append_eq_right]
  rw [append_eq_zero_iff, append_eq_zero_iff]
  simp only [and_comm, and_assoc]

theorem powDigest_prefix128_iff (extra : Fin 49) (m : Vector (BitVec 8) 55) :
    let s := stateFor m
    HasZeroPrefix 128 extra m ↔
      (s (extra.val + 13)).e + initial.h = 0 ∧
      (s (extra.val + 14)).e + initial.g = 0 ∧
      (s (extra.val + 15)).e + initial.f = 0 ∧
      (s (extra.val + 16)).e + initial.e = 0 := by
  rw [prefix_bytes_iff extra m 16 (by decide)]
  change (feedForward initial (stateFor m (extra.val + 16))).extractLsb' 0 128 = 0 ↔
    (stateFor m (extra.val + 16)).h + initial.h = 0 ∧
    (stateFor m (extra.val + 16)).g + initial.g = 0 ∧
    (stateFor m (extra.val + 16)).f + initial.f = 0 ∧
    (stateFor m (extra.val + 16)).e + initial.e = 0
  rw [feedForward, extractLow_append_word _ _ 96, extractLow_append_word _ _ 64, extractLow_append_word _ _ 32,
    BitVec.extractLsb'_append_eq_right]
  rw [append_eq_zero_iff, append_eq_zero_iff, append_eq_zero_iff]
  simp only [and_comm, and_assoc]

theorem round64_prefix32_iff (m : Vector (BitVec 8) 55) :
    let s := stateFor m
    HasZeroPrefix 32 48 m ↔
      (s 61).e + initial.h = 0 :=
  powDigest_prefix32_iff 48 m

theorem round64_prefix64_iff (m : Vector (BitVec 8) 55) :
    let s := stateFor m
    HasZeroPrefix 64 48 m ↔
      (s 61).e + initial.h = 0 ∧ (s 62).e + initial.g = 0 :=
  powDigest_prefix64_iff 48 m

theorem round64_prefix80_iff (m : Vector (BitVec 8) 55) :
    let s := stateFor m
    HasZeroPrefix 80 48 m ↔
      (s 61).e + initial.h = 0 ∧ (s 62).e + initial.g = 0 ∧
      ((s 63).e + initial.f).setWidth 16 = 0 :=
  powDigest_prefix80_iff 48 m

theorem round64_prefix96_iff (m : Vector (BitVec 8) 55) :
    let s := stateFor m
    HasZeroPrefix 96 48 m ↔
      (s 61).e + initial.h = 0 ∧ (s 62).e + initial.g = 0 ∧ (s 63).e + initial.f = 0 :=
  powDigest_prefix96_iff 48 m

theorem round64_prefix128_iff (m : Vector (BitVec 8) 55) :
    let s := stateFor m
    HasZeroPrefix 128 48 m ↔
      (s 61).e + initial.h = 0 ∧ (s 62).e + initial.g = 0 ∧
      (s 63).e + initial.f = 0 ∧ (s 64).e + initial.e = 0 :=
  powDigest_prefix128_iff 48 m

private theorem add_eq_zero_iff_eq_neg (x y : BitVec w) : x + y = 0 ↔ x = -y := by
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.sub_eq_add_neg, BitVec.zero_add] using
    (BitVec.eq_sub_iff_add_eq (x := x) (y := y) (z := 0#w)).symm

private theorem rewind_checkpoint_iff (m : Vector (BitVec 8) 55) (n r : Nat)
    (hn : n ≤ r) (target : State) :
    stateFor m n = ReferenceRoundState.rewind (wordsFor m) roundConstant n (r - n) target ↔
      stateFor m r = target := by
  simpa only [Nat.add_sub_of_le hn] using
    (ReferenceRoundState.state_add_eq_iff (wordsFor m) roundConstant initial target n (r - n)).symm

/-- Rewind from the checkpoint immediately before the final round. -/
theorem prefix32_iff_rewind_checkpoint (extra : Fin 49)
    (m : Vector (BitVec 8) 55) (n : Nat) (hn : n ≤ extra.val + 15) :
    let s := stateFor m
    HasZeroPrefix 32 extra m ↔
      ∃ a b c d e f h : Word, s n = ReferenceRoundState.rewind (wordsFor m)
        roundConstant n (extra.val + 15 - n) ⟨a, b, c, d, e, f, -initial.h, h⟩ := by
  simp only [powDigest_prefix32_iff, rewind_checkpoint_iff m n _ hn, add_eq_zero_iff_eq_neg]
  change (stateFor m (extra.val + 15)).g = -initial.h ↔
      ∃ a b c d e f h : Word, stateFor m (extra.val + 15) = ⟨a, b, c, d, e, f, -initial.h, h⟩
  generalize stateFor m (extra.val + 15) = t
  cases t
  simp [and_comm]

theorem prefix64_iff_rewind_checkpoint (extra : Fin 49)
    (m : Vector (BitVec 8) 55) (n : Nat) (hn : n ≤ extra.val + 15) :
    let s := stateFor m
    HasZeroPrefix 64 extra m ↔
      ∃ a b c d e h : Word, s n = ReferenceRoundState.rewind (wordsFor m)
        roundConstant n (extra.val + 15 - n) ⟨a, b, c, d, e, -initial.g, -initial.h, h⟩ := by
  simp only [powDigest_prefix64_iff, rewind_checkpoint_iff m n _ hn, add_eq_zero_iff_eq_neg]
  change (stateFor m (extra.val + 15)).g = -initial.h ∧
    (stateFor m (extra.val + 15)).f = -initial.g ↔
      ∃ a b c d e h : Word, stateFor m (extra.val + 15) = ⟨a, b, c, d, e, -initial.g, -initial.h, h⟩
  generalize stateFor m (extra.val + 15) = t
  cases t
  simp [and_comm, and_left_comm]

theorem prefix80_iff_rewind_checkpoint (extra : Fin 49)
    (m : Vector (BitVec 8) 55) (n : Nat) (hn : n ≤ extra.val + 15) :
    let s := stateFor m
    HasZeroPrefix 80 extra m ↔
      ∃ a b c d e h : Word, e.setWidth 16 = -(initial.f.setWidth 16) ∧
      s n = ReferenceRoundState.rewind (wordsFor m)
        roundConstant n (extra.val + 15 - n) ⟨a, b, c, d, e, -initial.g, -initial.h, h⟩ := by
  simp only [powDigest_prefix80_iff, rewind_checkpoint_iff m n _ hn,
    BitVec.setWidth_add _ _ (by decide : 16 ≤ 32), add_eq_zero_iff_eq_neg]
  change (stateFor m (extra.val + 15)).g = -initial.h ∧
    (stateFor m (extra.val + 15)).f = -initial.g ∧
    (stateFor m (extra.val + 15)).e.setWidth 16 = -(initial.f.setWidth 16) ↔
      ∃ a b c d e h : Word, e.setWidth 16 = -(initial.f.setWidth 16) ∧
        stateFor m (extra.val + 15) = ⟨a, b, c, d, e, -initial.g, -initial.h, h⟩
  generalize stateFor m (extra.val + 15) = t
  cases t
  simp [and_comm, and_left_comm, and_assoc]

theorem prefix96_iff_rewind_checkpoint (extra : Fin 49)
    (m : Vector (BitVec 8) 55) (n : Nat) (hn : n ≤ extra.val + 15) :
    let s := stateFor m
    HasZeroPrefix 96 extra m ↔
      ∃ a b c d h : Word, s n = ReferenceRoundState.rewind (wordsFor m)
        roundConstant n (extra.val + 15 - n) ⟨a, b, c, d, -initial.f, -initial.g, -initial.h, h⟩ := by
  simp only [powDigest_prefix96_iff, rewind_checkpoint_iff m n _ hn, add_eq_zero_iff_eq_neg]
  change ((stateFor m (extra.val + 15)).g = -initial.h ∧
    (stateFor m (extra.val + 15)).f = -initial.g ∧
    (stateFor m (extra.val + 15)).e = -initial.f) ↔
      ∃ a b c d h : Word,
        stateFor m (extra.val + 15) = ⟨a, b, c, d, -initial.f, -initial.g, -initial.h, h⟩
  generalize stateFor m (extra.val + 15) = t
  cases t
  simp [and_comm, and_left_comm, and_assoc]

theorem round64_prefix32_iff_rewind_checkpoint
    (m : Vector (BitVec 8) 55) (n : Nat) (hn : n ≤ 63) :
    let s := stateFor m
    HasZeroPrefix 32 48 m ↔
      ∃ a b c d e f h : Word, s n = ReferenceRoundState.rewind (wordsFor m)
        roundConstant n (63 - n) ⟨a, b, c, d, e, f, -initial.h, h⟩ :=
  prefix32_iff_rewind_checkpoint 48 m n hn

theorem round64_prefix64_iff_rewind_checkpoint
    (m : Vector (BitVec 8) 55) (n : Nat) (hn : n ≤ 63) :
    let s := stateFor m
    HasZeroPrefix 64 48 m ↔
      ∃ a b c d e h : Word, s n = ReferenceRoundState.rewind (wordsFor m)
        roundConstant n (63 - n) ⟨a, b, c, d, e, -initial.g, -initial.h, h⟩ :=
  prefix64_iff_rewind_checkpoint 48 m n hn

theorem round64_prefix80_iff_rewind_checkpoint
    (m : Vector (BitVec 8) 55) (n : Nat) (hn : n ≤ 63) :
    let s := stateFor m
    HasZeroPrefix 80 48 m ↔
      ∃ a b c d e h : Word, e.setWidth 16 = -(initial.f.setWidth 16) ∧
      s n = ReferenceRoundState.rewind (wordsFor m)
        roundConstant n (63 - n) ⟨a, b, c, d, e, -initial.g, -initial.h, h⟩ :=
  prefix80_iff_rewind_checkpoint 48 m n hn

theorem round64_prefix96_iff_rewind_checkpoint
    (m : Vector (BitVec 8) 55) (n : Nat) (hn : n ≤ 63) :
    let s := stateFor m
    HasZeroPrefix 96 48 m ↔
      ∃ a b c d h : Word, s n = ReferenceRoundState.rewind (wordsFor m)
        roundConstant n (63 - n) ⟨a, b, c, d, -initial.f, -initial.g, -initial.h, h⟩ :=
  prefix96_iff_rewind_checkpoint 48 m n hn

private theorem e_succ_add (m : Vector (BitVec 8) 55) (i : Nat) (iv : Word) :
    let s := stateFor m
    (s (i + 1)).e + iv = wordsFor m i + ((s i).d + temp1Base (roundConstant i) (s i) + iv) := by
  change (ReferenceRoundState.step (roundConstant i) (wordsFor m i) (stateFor m i)).e + iv = _
  rw [← ReferenceRoundState.round_eq_step, round]
  ac_rfl

/-- The state before each update determines the corresponding schedule word modulo 2^32. -/
theorem powDigest_prefix96_word_equations (extra : Fin 49) (m : Vector (BitVec 8) 55) :
    let s := stateFor m
    let W := wordsFor m
    let base := fun i => (s i).d + temp1Base (roundConstant i) (s i)
    HasZeroPrefix 96 extra m ↔
      W (extra.val + 12) = 0 - (base (extra.val + 12) + initial.h) ∧
      W (extra.val + 13) = 0 - (base (extra.val + 13) + initial.g) ∧
      W (extra.val + 14) = 0 - (base (extra.val + 14) + initial.f) := by
  simp only [powDigest_prefix96_iff]
  rw [e_succ_add m (extra.val + 12) initial.h, e_succ_add m (extra.val + 13) initial.g,
    e_succ_add m (extra.val + 14) initial.f]
  simp only [BitVec.eq_sub_iff_add_eq]

theorem powDigest_prefix80_word_equations (extra : Fin 49) (m : Vector (BitVec 8) 55) :
    let s := stateFor m
    let W := wordsFor m
    let base := fun i => (s i).d + temp1Base (roundConstant i) (s i)
    HasZeroPrefix 80 extra m ↔
      W (extra.val + 12) = 0 - (base (extra.val + 12) + initial.h) ∧
      W (extra.val + 13) = 0 - (base (extra.val + 13) + initial.g) ∧
      (W (extra.val + 14)).setWidth 16 =
        0 - (base (extra.val + 14) + initial.f).setWidth 16 := by
  simp only [powDigest_prefix80_iff]
  rw [e_succ_add m (extra.val + 12) initial.h, e_succ_add m (extra.val + 13) initial.g,
    e_succ_add m (extra.val + 14) initial.f]
  simp only [BitVec.setWidth_add _ _ (by decide : 16 ≤ 32), BitVec.eq_sub_iff_add_eq]

theorem powDigest_prefix32_early_reject (extra : Fin 49) (m : Vector (BitVec 8) 55) :
    (stateFor m (extra.val + 13)).e + initial.h ≠ 0 → ¬ HasZeroPrefix 32 extra m :=
  fun h hp => h ((powDigest_prefix32_iff extra m).mp hp)

theorem prefix96_of_prev_state (extra : Fin 48) (m : Vector (BitVec 8) 55) :
    let t := stateFor m (extra.val + 16)
    t.g = -initial.h ∧ t.f = -initial.g ∧ t.e = -initial.f →
      HasZeroPrefix 96 ⟨extra.val + 1, by omega⟩ m := by
  simp only [powDigest_prefix96_iff, add_eq_zero_iff_eq_neg]
  exact fun h => h

theorem prefix80_of_prev_state (extra : Fin 48) (m : Vector (BitVec 8) 55) :
    let t := stateFor m (extra.val + 16)
    t.g = -initial.h ∧ t.f = -initial.g ∧ t.e = -initial.f →
      HasZeroPrefix 80 ⟨extra.val + 1, by omega⟩ m :=
  fun h => hasZeroPrefix_mono (by decide : 80 ≤ 96) (by decide) (prefix96_of_prev_state extra m h)

theorem prefix64_of_prev2_state (extra : Fin 47) (m : Vector (BitVec 8) 55) :
    let t := stateFor m (extra.val + 16)
    t.f = -initial.h ∧ t.e = -initial.g →
      HasZeroPrefix 64 ⟨extra.val + 2, by omega⟩ m := by
  simp only [powDigest_prefix64_iff, add_eq_zero_iff_eq_neg]
  exact fun h => h

theorem prefix32_of_prev3_state (extra : Fin 46) (m : Vector (BitVec 8) 55) :
    (stateFor m (extra.val + 16)).e = -initial.h →
      HasZeroPrefix 32 ⟨extra.val + 3, by omega⟩ m := by
  simp only [powDigest_prefix32_iff, add_eq_zero_iff_eq_neg]
  exact fun h => h

/-- Full-state reachability gives a separate prefix witness at each of the next three rounds. -/
theorem propagate_full_state_solver (r : Nat) (first : 16 ≤ r) (last : r ≤ 61)
    (reachable : ∀ target : State, ∃ m : Vector (BitVec 8) 55, stateFor m r = target) :
    (∃ m, HasZeroPrefix 96 ⟨r - 16 + 1, by omega⟩ m) ∧
    (∃ m, HasZeroPrefix 64 ⟨r - 16 + 2, by omega⟩ m) ∧
    (∃ m, HasZeroPrefix 32 ⟨r - 16 + 3, by omega⟩ m) := by
  obtain ⟨m96, h96⟩ := reachable ⟨0, 0, 0, 0, -initial.f, -initial.g, -initial.h, 0⟩
  obtain ⟨m64, h64⟩ := reachable ⟨0, 0, 0, 0, -initial.g, -initial.h, 0, 0⟩
  obtain ⟨m32, h32⟩ := reachable ⟨0, 0, 0, 0, -initial.h, 0, 0, 0⟩
  refine ⟨⟨m96, prefix96_of_prev_state ⟨r - 16, by omega⟩ m96 ?_⟩,
    ⟨m64, prefix64_of_prev2_state ⟨r - 16, by omega⟩ m64 ?_⟩,
    ⟨m32, prefix32_of_prev3_state ⟨r - 16, by omega⟩ m32 ?_⟩⟩
  all_goals simp [Nat.sub_add_cancel first, h96, h64, h32]

private theorem powOrder_topByte (d : BitVec 256) :
    (powOrder d).extractLsb' 248 8 = d.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add,
    SwanBlockModel.powOrder_getLsbD d (248 + i) (by omega)]
  rw [show 8 * (31 - (248 + i) / 8) + (248 + i) % 8 = i by omega]

private theorem topByte (extra : Fin 49) (m : Vector (BitVec 8) 55) :
    (powDigest extra m).extractLsb' 248 8 =
      ((stateFor m (extra.val + 16)).h + initial.h).setWidth 8 := by
  rw [powDigest_eq_feedForward, powOrder_topByte, feedForward,
    BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 8 ≤ 32),
    BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 32)]

private theorem prefix40_low_g (extra : Fin 49) (m : Vector (BitVec 8) 55) :
    HasZeroPrefix 40 extra m → ((stateFor m (extra.val + 16)).g + initial.g).setWidth 8 = 0 := by
  intro h
  have hg := congrArg (fun x : BitVec 40 => x.extractLsb' 32 8)
    ((prefix_bytes_iff extra m 5 (by decide)).mp h)
  simpa only [BitVec.extractLsb'_extractLsb'_of_le (by decide : 32 + 8 ≤ 40), Nat.zero_add,
    feedForward, BitVec.extractLsb'_append_eq_of_le (by decide : 32 ≤ 32), Nat.sub_self,
    BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 8 ≤ 32),
    ← BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 32),
    show (0 : BitVec 40).extractLsb' 32 8 = 0 by decide] using hg

private theorem zeroPrefix_eq_of_bounds (d : BitVec 256) (bits : Nat) (hbits : bits < 256)
    (lower : 2 ^ (255 - bits) ≤ d.toNat) (upper : d.toNat < 2 ^ (256 - bits)) :
    zeroPrefix d = bits := by
  have hz : d.toNat ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) lower)
  have hlo := (Nat.le_log2 hz).mpr lower
  have hhi := (Nat.log2_lt hz).mpr upper
  rw [zeroPrefix, ite_eq_right hz]
  omega

private theorem zeroPrefix_of_6e (d : BitVec 256) (h : d.extractLsb' 248 8 = 0x6e) :
    zeroPrefix d = 1 := by
  have hb : d.toNat / 2 ^ 248 = 110 :=
    (extractTop_toNat d 8 (by decide)).symm.trans (congrArg BitVec.toNat h)
  exact zeroPrefix_eq_of_bounds d 1 (by decide) (by omega) (by omega)

private theorem zeroPrefix_of_8d (d : BitVec 256) (h : d.extractLsb' 248 8 = 0x8d) :
    zeroPrefix d = 0 := by
  have hb : d.toNat / 2 ^ 248 = 141 :=
    (extractTop_toNat d 8 (by decide)).symm.trans (congrArg BitVec.toNat h)
  exact zeroPrefix_eq_of_bounds d 0 (by decide) (by omega) d.isLt

private theorem lowByte_add_eq_of_zero (x y z : Word) (h : (x + y).setWidth 8 = 0) :
    (x + z).setWidth 8 = (0 - y.setWidth 8) + z.setWidth 8 := by
  simp only [BitVec.setWidth_add _ _ (by decide : 8 ≤ 32)] at h ⊢
  rw [BitVec.eq_sub_iff_add_eq.mpr h]

theorem prefix40_next_round_exact_one (extra : Fin 48) (m : Vector (BitVec 8) 55) :
    HasZeroPrefix 40 ⟨extra.val, by omega⟩ m →
      (powDigest ⟨extra.val + 1, by omega⟩ m).extractLsb' 248 8 = 0x6e ∧
      zeroPrefix (powDigest ⟨extra.val + 1, by omega⟩ m) = 1 := by
  intro h
  suffices hb : (powDigest ⟨extra.val + 1, by omega⟩ m).extractLsb' 248 8 = 0x6e by
    exact ⟨hb, zeroPrefix_of_6e _ hb⟩
  rw [topByte]
  change ((stateFor m (extra.val + 16)).g + initial.h).setWidth 8 = 0x6e
  rw [lowByte_add_eq_of_zero _ _ _ (prefix40_low_g ⟨extra.val, by omega⟩ m h)]
  decide

theorem prefix80_next_two_fail (extra : Fin 47) (m : Vector (BitVec 8) 55) :
    HasZeroPrefix 80 ⟨extra.val, by omega⟩ m →
      ¬ HasZeroPrefix 80 ⟨extra.val + 1, by omega⟩ m ∧
      (powDigest ⟨extra.val + 2, by omega⟩ m).extractLsb' 248 8 = 0x8d ∧
      zeroPrefix (powDigest ⟨extra.val + 2, by omega⟩ m) = 0 ∧
      ¬ HasZeroPrefix 80 ⟨extra.val + 2, by omega⟩ m := by
  intro h
  have hf : ((stateFor m (extra.val + 16)).f + initial.f).setWidth 16 = 0 :=
    ((powDigest_prefix80_iff ⟨extra.val, by omega⟩ m).mp h).2.2
  have hf8 : ((stateFor m (extra.val + 16)).f + initial.f).setWidth 8 = 0 := by
    simpa only [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 16),
      show (0 : BitVec 16).setWidth 8 = 0 by decide] using congrArg (BitVec.setWidth 8) hf
  suffices hb : (powDigest ⟨extra.val + 2, by omega⟩ m).extractLsb' 248 8 = 0x8d by
    have hnext := prefix40_next_round_exact_one ⟨extra.val, by omega⟩ m
      (hasZeroPrefix_mono (by decide : 40 ≤ 80) (by decide) h)
    have hz := zeroPrefix_of_8d _ hb
    simp [hasZeroPrefix_iff_zeroPrefix 80 (by decide), hnext.2, hb, hz]
  rw [topByte]
  change ((stateFor m (extra.val + 16)).f + initial.h).setWidth 8 = 0x8d
  rw [lowByte_add_eq_of_zero _ _ _ hf8]
  decide

end WordRecurrences.Prefix64General
