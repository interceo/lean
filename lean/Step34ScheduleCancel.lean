import Step64MeetSplit
import ReferenceSchedule

namespace WordRecurrences.Step34ScheduleCancel

open ReferenceSchedule (word word_seed word_step)
open Step64MeetSplit (seedOfMid word_seedOfMid_at_mid)

def relWord (m : Nat) (win : Vector Word 16) (idx : Nat) : Word :=
  word (seedOfMid m win) idx

private def with147 (win : Vector Word 16) (u : Word) : Vector Word 16 :=
  (win.set 14 u).set 7 (win[7] + u)

def winPair09_147 (base : Vector Word 16) (v u : Word) : Vector Word 16 :=
  with147 ((base.set 0 v).set 9 (base[9] - v)) u

def winPair1910_147 (base : Vector Word 16) (v u : Word) : Vector Word 16 :=
  with147 (((base.set 1 v).set 9 (base[9] - smallSigma0 v)).set 10 (base[10] - v)) u

def winPair21011_147 (base : Vector Word 16) (v u : Word) : Vector Word 16 :=
  with147 (((base.set 2 v).set 10 (base[10] - smallSigma0 v)).set 11 (base[11] - v)) u

private theorem relWord_at_mid (m : Nat) (win : Vector Word 16) (k : Nat) (hk : k < 16) :
    relWord m win (m + k) = win[k] :=
  word_seedOfMid_at_mid m win ⟨k, hk⟩

private theorem relWord_forward (m : Nat) (win : Vector Word 16) (k : Nat) :
    relWord m win (m + k) = word win k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k < 16
    · rw [relWord_at_mid m win k hk, word_seed win k hk]
    · unfold relWord at *
      rw [word_step _ (m + k) (by omega), word_step win k (by omega)]
      simp (disch := omega) only [show m + k - 2 = m + (k - 2) by omega,
        show m + k - 7 = m + (k - 7) by omega,
        show m + k - 15 = m + (k - 15) by omega,
        show m + k - 16 = m + (k - 16) by omega, ih]

private theorem cancel_adjacent (a b x : Word) : a + (b - x) + x = a + b := by
  rw [BitVec.add_assoc, BitVec.sub_add_cancel]

private theorem cancel_middle (a b c x : Word) : a + (b - x) + c + x = a + b + c := by
  calc
    _ = a + (b - x) + x + c := by ac_rfl
    _ = _ := by rw [cancel_adjacent]

theorem famA_fwd_indep_v (base : Vector Word 16) (m k : Nat) (v v' u : Word)
    (hlo : 10 ≤ k) (hhi : k ≤ 23) :
    relWord m (winPair09_147 base v u) (m + k) =
      relWord m (winPair09_147 base v' u) (m + k) := by
  simp only [relWord_forward]
  by_cases hk : k < 16
  · simp (disch := omega) only [word_seed, winPair09_147, with147, Vector.getElem_set, ite_eq_right]
  · have h : k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 :=
      by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [word_step, word_seed, Nat.reduceSub, winPair09_147, with147,
        Vector.getElem_set_self, Vector.getElem_set_ne, cancel_middle]

theorem famB_fwd_indep_v (base : Vector Word 16) (m k : Nat) (v v' u : Word)
    (hlo : 11 ≤ k) (hhi : k ≤ 23) :
    relWord m (winPair1910_147 base v u) (m + k) =
      relWord m (winPair1910_147 base v' u) (m + k) := by
  simp only [relWord_forward]
  by_cases hk : k < 16
  · simp (disch := omega) only [word_seed, winPair1910_147, with147, Vector.getElem_set, ite_eq_right]
  · have h : k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 :=
      by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [word_step, word_seed, Nat.reduceSub, winPair1910_147, with147,
        Vector.getElem_set_self, Vector.getElem_set_ne, cancel_adjacent, cancel_middle]

theorem famC_fwd_indep_v (base : Vector Word 16) (m k : Nat) (v v' u : Word)
    (hlo : 12 ≤ k) (hhi : k ≤ 24) :
    relWord m (winPair21011_147 base v u) (m + k) =
      relWord m (winPair21011_147 base v' u) (m + k) := by
  simp only [relWord_forward]
  by_cases hk : k < 16
  · simp (disch := omega) only [word_seed, winPair21011_147, with147, Vector.getElem_set, ite_eq_right]
  · have h : k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 :=
      by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [word_step, word_seed, Nat.reduceSub, winPair21011_147, with147,
        Vector.getElem_set_self, Vector.getElem_set_ne, cancel_adjacent, cancel_middle]

private theorem relWord_back_step (m : Nat) (win : Vector Word 16) (d : Nat)
    (hd : 1 ≤ d) (h7 : d ≤ 7) (hm : d ≤ m) :
    relWord m win (m - d) =
      win[16 - d] - (smallSigma1 win[14 - d] + win[9 - d] +
        smallSigma0 (relWord m win (m - (d - 1)))) := by
  have h : relWord m win (m - d + 16) =
      smallSigma1 (relWord m win (m - d + 16 - 2)) + relWord m win (m - d + 16 - 7) +
        smallSigma0 (relWord m win (m - d + 16 - 15)) + relWord m win (m - d) :=
    word_step _ _ (by omega)
  apply BitVec.eq_sub_iff_add_eq.mpr
  rw [BitVec.add_comm]
  rw [show m - d + 16 - 2 = m + (14 - d) by omega,
    show m - d + 16 - 7 = m + (9 - d) by omega,
    show m - d + 16 - 15 = m - (d - 1) by omega,
    show m - d + 16 = m + (16 - d) by omega] at h
  simpa (disch := omega) only [relWord_at_mid] using h.symm

private theorem relWord_at_mid_zero (m : Nat) (win : Vector Word 16) :
    relWord m win m = win[0] :=
  relWord_at_mid m win 0 (by decide)

private theorem cancel_backward (a b c x : Word) :
    x - (a + (b + x) + c) = 0#32 - (a + b + c) := by
  calc
    _ = x - (x + (a + b + c)) := by congr 1 <;> ac_rfl
    _ = _ := by rw [← BitVec.sub_sub, BitVec.sub_self]

private theorem with147_bwd_indep_u (win : Vector Word 16) (m i : Nat) (u u' : Word)
    (hm : 6 ≤ m) (hlo : m - 6 ≤ i) (hhi : i ≤ m + 6) :
    relWord m (with147 win u) i = relWord m (with147 win u') i := by
  by_cases hi : m ≤ i
  · rw [show i = m + (i - m) by omega]
    simp (disch := omega) only [relWord_at_mid, with147, Vector.getElem_set_ne]
  · obtain ⟨d, hd, h6, rfl⟩ : ∃ d : Nat, 1 ≤ d ∧ d ≤ 6 ∧ i = m - d :=
      ⟨m - i, by omega, by omega, by omega⟩
    have h : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := omega) only [relWord_back_step, Nat.reduceSub, Nat.sub_zero,
        relWord_at_mid_zero, with147, Vector.getElem_set_self, Vector.getElem_set_ne, cancel_backward]

theorem famA_bwd_indep_u (base : Vector Word 16) (m i : Nat) (v u u' : Word)
    (hm : 6 ≤ m) (hlo : m - 6 ≤ i) (hhi : i ≤ m + 5) :
    relWord m (winPair09_147 base v u) i = relWord m (winPair09_147 base v u') i :=
  with147_bwd_indep_u _ m i u u' hm hlo (by omega)

theorem famB_bwd_indep_u (base : Vector Word 16) (m i : Nat) (v u u' : Word)
    (hm : 6 ≤ m) (hlo : m - 6 ≤ i) (hhi : i ≤ m + 6) :
    relWord m (winPair1910_147 base v u) i = relWord m (winPair1910_147 base v u') i :=
  with147_bwd_indep_u _ m i u u' hm hlo hhi

theorem famC_bwd_indep_u (base : Vector Word 16) (m i : Nat) (v u u' : Word)
    (hm : 6 ≤ m) (hlo : m - 6 ≤ i) (hhi : i ≤ m + 3) :
    relWord m (winPair21011_147 base v u) i = relWord m (winPair21011_147 base v u') i :=
  with147_bwd_indep_u _ m i u u' hm hlo (by omega)

theorem famA_word24_separable (base : Vector Word 16) (m : Nat) (v u : Word) :
    relWord m (winPair09_147 base v u) (m + 24) =
      (smallSigma1 (word (winPair09_147 base 0 u) 22) +
        word (winPair09_147 base 0 u) 17 + base[8]) + smallSigma0 (base[9] - v) := by
  have h22 := famA_fwd_indep_v base m 22 v 0 u (by decide) (by decide)
  have h17 := famA_fwd_indep_v base m 17 v 0 u (by decide) (by decide)
  simp only [relWord_forward] at h22 h17 ⊢
  rw [word_step _ 24 (by decide), h22, h17, word_seed _ 9 (by decide), word_seed _ 8 (by decide)]
  simp (disch := decide) only [winPair09_147, with147,
    Vector.getElem_set_self, Vector.getElem_set_ne]
  ac_rfl

theorem famB_word24_separable (base : Vector Word 16) (m : Nat) (v u : Word) :
    relWord m (winPair1910_147 base v u) (m + 24) =
      (smallSigma1 (word (winPair1910_147 base 0 u) 22) +
        word (winPair1910_147 base 0 u) 17 + base[8]) +
      smallSigma0 (base[9] - smallSigma0 v) := by
  have h22 := famB_fwd_indep_v base m 22 v 0 u (by decide) (by decide)
  have h17 := famB_fwd_indep_v base m 17 v 0 u (by decide) (by decide)
  simp only [relWord_forward] at h22 h17 ⊢
  rw [word_step _ 24 (by decide), h22, h17, word_seed _ 9 (by decide), word_seed _ 8 (by decide)]
  simp (disch := decide) only [winPair1910_147, with147,
    Vector.getElem_set_self, Vector.getElem_set_ne]
  ac_rfl

theorem famC_word25_separable (base : Vector Word 16) (m : Nat) (v u : Word) :
    relWord m (winPair21011_147 base v u) (m + 25) =
      (smallSigma1 (word (winPair21011_147 base 0 u) 23) +
        word (winPair21011_147 base 0 u) 18 + base[9]) +
      smallSigma0 (base[10] - smallSigma0 v) := by
  have h23 := famC_fwd_indep_v base m 23 v 0 u (by decide) (by decide)
  have h18 := famC_fwd_indep_v base m 18 v 0 u (by decide) (by decide)
  simp only [relWord_forward] at h23 h18 ⊢
  rw [word_step _ 25 (by decide), h23, h18, word_seed _ 10 (by decide), word_seed _ 9 (by decide)]
  simp (disch := decide) only [winPair21011_147, with147,
    Vector.getElem_set_self, Vector.getElem_set_ne]
  ac_rfl

private theorem with147_word_m_sub_7_separable (win : Vector Word 16) (m : Nat) (u : Word)
    (hm : 7 ≤ m) :
    relWord m (with147 win u) (m - 7) =
      (win[9] - (win[2] + smallSigma0 (relWord m (with147 win 0) (m - 6)))) -
      smallSigma1 (win[7] + u) := by
  rw [relWord_back_step m _ 7 (by decide) (by decide) hm,
    with147_bwd_indep_u win m (m - 6) u 0 (by omega) (by omega) (by omega), BitVec.sub_sub]
  simp (disch := decide) only [Nat.reduceSub, with147, Vector.getElem_set_self, Vector.getElem_set_ne]
  congr 1 <;> ac_rfl

theorem famA_word_m_sub_7_separable (base : Vector Word 16) (m : Nat) (v u : Word)
    (hm : 7 ≤ m) :
    relWord m (winPair09_147 base v u) (m - 7) =
      ((base[9] - v) - (base[2] + smallSigma0 (relWord m (winPair09_147 base v 0) (m - 6)))) -
      smallSigma1 (base[7] + u) := by
  unfold winPair09_147
  rw [with147_word_m_sub_7_separable _ m u hm]
  simp (disch := decide) only [Vector.getElem_set_self, Vector.getElem_set_ne]

theorem famB_word_m_sub_7_separable (base : Vector Word 16) (m : Nat) (v u : Word)
    (hm : 7 ≤ m) :
    relWord m (winPair1910_147 base v u) (m - 7) =
      ((base[9] - smallSigma0 v) -
        (base[2] + smallSigma0 (relWord m (winPair1910_147 base v 0) (m - 6)))) -
      smallSigma1 (base[7] + u) := by
  unfold winPair1910_147
  rw [with147_word_m_sub_7_separable _ m u hm]
  simp (disch := decide) only [Vector.getElem_set_self, Vector.getElem_set_ne]

theorem famC_word_m_sub_7_separable (base : Vector Word 16) (m : Nat) (v u : Word)
    (hm : 7 ≤ m) :
    relWord m (winPair21011_147 base v u) (m - 7) =
      (base[9] - (v + smallSigma0 (relWord m (winPair21011_147 base v 0) (m - 6)))) -
      smallSigma1 (base[7] + u) := by
  unfold winPair21011_147
  rw [with147_word_m_sub_7_separable _ m u hm]
  simp (disch := decide) only [Vector.getElem_set_self, Vector.getElem_set_ne]

end WordRecurrences.Step34ScheduleCancel
