import Step34ScheduleCancel
import Step64MeetSplit

namespace WordRecurrences.Step38MultiCancel

open Step34ScheduleCancel (relWord)
open Step64MeetSplit (seedOfMid midOfSeed midOfSeed_seedOfMid seedOfMid_midOfSeed word_seedOfMid_at_mid)

def winPair64x64 (base : Vector Word 16) (v1 v2 u1 u2 : Word) : Vector Word 16 :=
  #v[v1, v2, base[2], base[3], base[4], base[5], base[6], base[7] + u1, base[8] + u2,
    base[9] - v1 - smallSigma0 v2, base[10] - v2, base[11], base[12], base[13], u1, u2]

def winPair96x96 (base : Vector Word 16) (v1 v2 v3 u1 u2 u3 : Word) : Vector Word 16 :=
  #v[v1, v2, v3, base[3], base[4], base[5], base[6] + u3, base[7] + u1,
    base[8] + u2 - smallSigma1 u3, base[9] - v1 - smallSigma0 v2,
    base[10] - v2 - smallSigma0 v3, base[11] - v3, base[12], u3, u1, u2]

/-- Cancel three forward and at least seven backward words using disjoint slots. -/
def winPair64x64Chain (base : Vector Word 16) (v1 v2 u1 u2 : Word) : Vector Word 16 :=
  let w2 := base[2] - smallSigma0 v1
  let w1 := base[1] - smallSigma0 w2
  let w0 := base[0] - smallSigma0 w1
  let w9 := base[9] + smallSigma1 u1
  let w10 := base[10] + smallSigma1 u2
  let w11 := base[11] + smallSigma1 w9
  let w12 := base[12] + smallSigma1 w10
  let w13 := base[13] + smallSigma1 w11
  #v[w0, w1, w2, v1, v2, base[5], base[6], u1, u2, w9, w10, w11, w12, w13,
    base[14] + smallSigma1 w12 + u1, base[15] + smallSigma1 w13 + u2]

def winPair32x32 (base : Vector Word 16) (v u : Word) : Vector Word 16 :=
  winPair64x64Chain base v base[4] u base[8]

private theorem at_mid (m : Nat) (win : Vector Word 16) (k : Nat) (hk : k < 16) :
    relWord m win (m + k) = win[k] :=
  word_seedOfMid_at_mid m win ⟨k, hk⟩

private theorem at_mid_zero (m : Nat) (win : Vector Word 16) : relWord m win m = win[0] :=
  at_mid m win 0 (by decide)

private theorem forward_step (m : Nat) (win : Vector Word 16) (k : Nat) (hk : 16 ≤ k) :
    relWord m win (m + k) =
      smallSigma1 (relWord m win (m + (k - 2))) + relWord m win (m + (k - 7)) +
      smallSigma0 (relWord m win (m + (k - 15))) + relWord m win (m + (k - 16)) := by
  unfold relWord
  rw [ReferenceSchedule.word_step _ (m + k) (by omega),
    show m + k - 2 = m + (k - 2) by omega, show m + k - 7 = m + (k - 7) by omega,
    show m + k - 15 = m + (k - 15) by omega, show m + k - 16 = m + (k - 16) by omega]

private theorem backward_step (m : Nat) (win : Vector Word 16) (d : Nat)
    (hd : 1 ≤ d) (h9 : d ≤ 9) (hm : d ≤ m) :
    relWord m win (m - d) =
      win[16 - d] - (smallSigma1 win[14 - d] + win[9 - d] +
        smallSigma0 (relWord m win (m - (d - 1)))) := by
  have h : relWord m win (m - d + 16) =
      smallSigma1 (relWord m win (m - d + 16 - 2)) + relWord m win (m - d + 16 - 7) +
        smallSigma0 (relWord m win (m - d + 16 - 15)) + relWord m win (m - d) :=
    ReferenceSchedule.word_step _ _ (by omega)
  apply BitVec.eq_sub_iff_add_eq.mpr
  rw [BitVec.add_comm]
  rw [show m - d + 16 - 2 = m + (14 - d) by omega,
    show m - d + 16 - 7 = m + (9 - d) by omega,
    show m - d + 16 - 15 = m - (d - 1) by omega,
    show m - d + 16 = m + (16 - d) by omega] at h
  simpa (disch := omega) only [at_mid] using h.symm

private theorem cancel_adjacent (a b x : Word) : a + (b - x) + x = a + b := by
  rw [BitVec.add_assoc, BitVec.sub_add_cancel]

private theorem cancel_middle (a b c x : Word) : a + (b - x) + c + x = a + b + c := by
  calc
    _ = a + (b - x) + x + c := by ac_rfl
    _ = _ := by rw [cancel_adjacent]

private theorem cancel_tail (a b x : Word) : a + x + (b - x) = a + b := by
  rw [BitVec.add_assoc, BitVec.add_comm x, BitVec.sub_add_cancel]

private theorem cancel_backward (a b c x : Word) :
    x - (a + (b + x) + c) = 0#32 - (a + b + c) := by
  calc
    _ = x - (x + (a + b + c)) := by congr 1 <;> ac_rfl
    _ = _ := by rw [← BitVec.sub_sub, BitVec.sub_self]

private theorem cancel_backward_sigma (a b c x : Word) :
    x - (a + (b + x - a) + c) = 0#32 - (b + c) := by
  rw [BitVec.add_comm a, BitVec.sub_add_cancel]
  calc
    _ = x - (x + (b + c)) := by congr 1 <;> ac_rfl
    _ = _ := by rw [← BitVec.sub_sub, BitVec.sub_self]

private theorem cancel_backward_pair (a x y z : Word) :
    a + x + y - (x + y + z) = a - z := by
  rw [← BitVec.sub_sub, BitVec.add_assoc a, BitVec.add_sub_cancel]

private theorem cancel_backward_one (a x b c : Word) :
    a + x - (x + b + c) = a - (b + c) := by
  rw [BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_sub_cancel]

theorem pair64_fwd_indep_v (base : Vector Word 16) (m k : Nat) (v1 v2 v1' v2' u1 u2 : Word)
    (hlo : 11 ≤ k) (hhi : k ≤ 23) :
    relWord m (winPair64x64 base v1 v2 u1 u2) (m + k) =
      relWord m (winPair64x64 base v1' v2' u1 u2) (m + k) := by
  have h : k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨
      k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := decide) [forward_step, at_mid, at_mid_zero, winPair64x64, cancel_adjacent, cancel_middle]

theorem pair96_fwd_indep_v (base : Vector Word 16) (m k : Nat)
    (v1 v2 v3 v1' v2' v3' u1 u2 u3 : Word) (hlo : 12 ≤ k) (hhi : k ≤ 23) :
    relWord m (winPair96x96 base v1 v2 v3 u1 u2 u3) (m + k) =
      relWord m (winPair96x96 base v1' v2' v3' u1 u2 u3) (m + k) := by
  have h : k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨
      k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := decide) [forward_step, at_mid, at_mid_zero, winPair96x96, cancel_adjacent, cancel_middle]

private theorem offset_back_or_mid (m i n k : Nat)
    (hlo : m - n ≤ i) (hhi : i ≤ m + k) :
    (∃ d, 1 ≤ d ∧ d ≤ n ∧ d ≤ m ∧ i = m - d) ∨ (∃ j, j ≤ k ∧ i = m + j) := by
  by_cases hi : i < m
  · exact Or.inl ⟨m - i, by omega, by omega, by omega, by omega⟩
  · exact Or.inr ⟨i - m, by omega, by omega⟩

theorem pair64_bwd_indep_u (base : Vector Word 16) (m i : Nat) (v1 v2 u1 u2 u1' u2' : Word)
    (hm : 5 ≤ m) (hlo : m - 5 ≤ i) (hhi : i ≤ m + 6) :
    relWord m (winPair64x64 base v1 v2 u1 u2) i =
      relWord m (winPair64x64 base v1 v2 u1' u2') i := by
  rcases offset_back_or_mid m i 5 6 hlo hhi with ⟨d, hd, h5, _, rfl⟩ | ⟨j, hj, rfl⟩
  · have h : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := omega) [backward_step, at_mid_zero, winPair64x64, cancel_backward]
  · have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) [at_mid, at_mid_zero, winPair64x64]

theorem pair96_bwd_indep_u (base : Vector Word 16) (m i : Nat)
    (v1 v2 v3 u1 u2 u3 u1' u2' u3' : Word) (hm : 5 ≤ m)
    (hlo : m - 5 ≤ i) (hhi : i ≤ m + 5) :
    relWord m (winPair96x96 base v1 v2 v3 u1 u2 u3) i =
      relWord m (winPair96x96 base v1 v2 v3 u1' u2' u3') i := by
  rcases offset_back_or_mid m i 5 5 hlo hhi with ⟨d, hd, h5, _, rfl⟩ | ⟨j, hj, rfl⟩
  · have h : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := omega) [backward_step, at_mid_zero, winPair96x96, cancel_backward, cancel_backward_sigma]
  · have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) [at_mid, at_mid_zero, winPair96x96]

theorem pair64_word24_separable (base : Vector Word 16) (m : Nat) (v1 v2 u1 u2 : Word) :
    relWord m (winPair64x64 base v1 v2 u1 u2) (m + 24) =
      (smallSigma1 (relWord m (winPair64x64 base 0 0 u1 u2) (m + 22)) +
        relWord m (winPair64x64 base 0 0 u1 u2) (m + 17) + (base[8] + u2)) +
      smallSigma0 (base[9] - v1 - smallSigma0 v2) := by
  rw [forward_step m _ 24 (by decide),
    pair64_fwd_indep_v base m 22 v1 v2 0 0 u1 u2 (by decide) (by decide),
    pair64_fwd_indep_v base m 17 v1 v2 0 0 u1 u2 (by decide) (by decide),
    at_mid m _ 9 (by decide), at_mid m _ 8 (by decide)]
  simp [winPair64x64]
  ac_rfl

theorem pair64_word_m_sub_6_separable (base : Vector Word 16) (m : Nat) (v1 v2 u1 u2 : Word)
    (hm : 6 ≤ m) :
    relWord m (winPair64x64 base v1 v2 u1 u2) (m - 6) =
      ((base[10] - v2) - (base[3] +
        smallSigma0 (relWord m (winPair64x64 base v1 v2 0 0) (m - 5)))) -
      smallSigma1 (base[8] + u2) := by
  rw [backward_step m _ 6 (by decide) (by decide) hm,
    pair64_bwd_indep_u base m (m - 5) v1 v2 u1 u2 0 0 (by omega) (by omega) (by omega),
    BitVec.sub_sub]
  simp [winPair64x64]
  ac_rfl

theorem pair96_word24_separable (base : Vector Word 16) (m : Nat) (v1 v2 v3 u1 u2 u3 : Word) :
    relWord m (winPair96x96 base v1 v2 v3 u1 u2 u3) (m + 24) =
      (smallSigma1 (relWord m (winPair96x96 base 0 0 0 u1 u2 u3) (m + 22)) +
        relWord m (winPair96x96 base 0 0 0 u1 u2 u3) (m + 17) + (base[8] + u2 - smallSigma1 u3)) +
      smallSigma0 (base[9] - v1 - smallSigma0 v2) := by
  rw [forward_step m _ 24 (by decide),
    pair96_fwd_indep_v base m 22 v1 v2 v3 0 0 0 u1 u2 u3 (by decide) (by decide),
    pair96_fwd_indep_v base m 17 v1 v2 v3 0 0 0 u1 u2 u3 (by decide) (by decide),
    at_mid m _ 9 (by decide), at_mid m _ 8 (by decide)]
  simp [winPair96x96]
  ac_rfl

theorem pair96_word_m_sub_6_separable (base : Vector Word 16) (m : Nat) (v1 v2 v3 u1 u2 u3 : Word)
    (hm : 6 ≤ m) :
    relWord m (winPair96x96 base v1 v2 v3 u1 u2 u3) (m - 6) =
      ((base[10] - v2 - smallSigma0 v3) - (base[3] +
        smallSigma0 (relWord m (winPair96x96 base v1 v2 v3 0 0 0) (m - 5)))) -
      smallSigma1 (base[8] + u2 - smallSigma1 u3) := by
  rw [backward_step m _ 6 (by decide) (by decide) hm,
    pair96_bwd_indep_u base m (m - 5) v1 v2 v3 u1 u2 u3 0 0 0 (by omega) (by omega) (by omega),
    BitVec.sub_sub]
  simp [winPair96x96]
  ac_rfl

theorem winPair64x64_injective (base : Vector Word 16) (m : Nat) :
    Function.Injective (fun p : Word × Word × Word × Word =>
      seedOfMid m (winPair64x64 base p.1 p.2.1 p.2.2.1 p.2.2.2)) := by
  rintro ⟨v1, v2, u1, u2⟩ ⟨v1', v2', u1', u2'⟩ h
  have hw : winPair64x64 base v1 v2 u1 u2 = winPair64x64 base v1' v2' u1' u2' := by
    simpa only [midOfSeed_seedOfMid] using congrArg (midOfSeed m) h
  exact Prod.ext (congrArg (fun w : Vector Word 16 => w[0]) hw)
    (Prod.ext (congrArg (fun w : Vector Word 16 => w[1]) hw)
      (Prod.ext (congrArg (fun w : Vector Word 16 => w[14]) hw)
        (congrArg (fun w : Vector Word 16 => w[15]) hw)))

theorem winPair96x96_injective (base : Vector Word 16) (m : Nat) :
    Function.Injective (fun p : Word × Word × Word × Word × Word × Word =>
      seedOfMid m (winPair96x96 base p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)) := by
  rintro ⟨v1, v2, v3, u1, u2, u3⟩ ⟨v1', v2', v3', u1', u2', u3'⟩ h
  have hw : winPair96x96 base v1 v2 v3 u1 u2 u3 = winPair96x96 base v1' v2' v3' u1' u2' u3' := by
    simpa only [midOfSeed_seedOfMid] using congrArg (midOfSeed m) h
  exact Prod.ext (congrArg (fun w : Vector Word 16 => w[0]) hw)
    (Prod.ext (congrArg (fun w : Vector Word 16 => w[1]) hw)
      (Prod.ext (congrArg (fun w : Vector Word 16 => w[2]) hw)
        (Prod.ext (congrArg (fun w : Vector Word 16 => w[14]) hw)
          (Prod.ext (congrArg (fun w : Vector Word 16 => w[15]) hw)
            (congrArg (fun w : Vector Word 16 => w[13]) hw)))))

private theorem chain_fwd (base : Vector Word 16) (m k : Nat) (v1 v2 v1' v2' u1 u2 : Word)
    (hlo : 4 ≤ k) (hhi : k ≤ 18) (h4 : k = 4 → v2 = v2') :
    relWord m (winPair64x64Chain base v1 v2 u1 u2) (m + k) =
      relWord m (winPair64x64Chain base v1' v2' u1 u2) (m + k) := by
  have h : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨
      k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h4 rfl]
    simp [at_mid m _ 4 (by decide), winPair64x64Chain]
  all_goals simp (disch := decide) [forward_step, at_mid, at_mid_zero, winPair64x64Chain, cancel_tail]

private theorem chain_bwd (base : Vector Word 16) (m i : Nat) (v1 v2 u1 u2 u1' u2' : Word)
    (hlo : m - 8 ≤ i) (hhi : i ≤ m + 6) (h8 : m - i = 8 → u2 = u2') :
    relWord m (winPair64x64Chain base v1 v2 u1 u2) i =
      relWord m (winPair64x64Chain base v1 v2 u1' u2') i := by
  rcases offset_back_or_mid m i 8 6 hlo hhi with ⟨d, hd, h8', hm, rfl⟩ | ⟨j, hj, rfl⟩
  · have h : d = 8 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h8 (by omega)]
      simp (disch := omega) [backward_step, at_mid_zero, winPair64x64Chain,
        cancel_backward_pair, cancel_backward_one]
    all_goals simp (disch := omega) [backward_step, at_mid_zero, winPair64x64Chain,
      cancel_backward_pair, cancel_backward_one]
  · have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) [at_mid, at_mid_zero, winPair64x64Chain]

theorem pair32_fwd_indep_v (base : Vector Word 16) (m k : Nat) (v v' u : Word)
    (hlo : 4 ≤ k) (hhi : k ≤ 18) :
    relWord m (winPair32x32 base v u) (m + k) = relWord m (winPair32x32 base v' u) (m + k) :=
  chain_fwd base m k v base[4] v' base[4] u base[8] hlo hhi (fun _ => rfl)

theorem pair32_bwd_indep_u (base : Vector Word 16) (m i : Nat) (v u u' : Word)
    (hlo : m - 8 ≤ i) (hhi : i ≤ m + 6) :
    relWord m (winPair32x32 base v u) i = relWord m (winPair32x32 base v u') i :=
  chain_bwd base m i v base[4] u base[8] u' base[8] hlo hhi (fun _ => rfl)

theorem pair64Chain_fwd_indep_v (base : Vector Word 16) (m k : Nat) (v1 v2 v1' v2' u1 u2 : Word)
    (hlo : 5 ≤ k) (hhi : k ≤ 18) :
    relWord m (winPair64x64Chain base v1 v2 u1 u2) (m + k) =
      relWord m (winPair64x64Chain base v1' v2' u1 u2) (m + k) :=
  chain_fwd base m k v1 v2 v1' v2' u1 u2 (by omega) hhi (by omega)

theorem pair64Chain_bwd_indep_u (base : Vector Word 16) (m i : Nat) (v1 v2 u1 u2 u1' u2' : Word)
    (hm : 7 ≤ m) (hlo : m - 7 ≤ i) (hhi : i ≤ m + 6) :
    relWord m (winPair64x64Chain base v1 v2 u1 u2) i =
      relWord m (winPair64x64Chain base v1 v2 u1' u2') i :=
  chain_bwd base m i v1 v2 u1 u2 u1' u2' (by omega) hhi (by omega)

theorem pair64Chain_word19_separable (base : Vector Word 16) (m : Nat) (v1 v2 u1 u2 : Word) :
    relWord m (winPair64x64Chain base v1 v2 u1 u2) (m + 19) =
      (smallSigma1 (relWord m (winPair64x64Chain base 0 0 u1 u2) (m + 17)) +
        (winPair64x64Chain base 0 0 u1 u2)[12]) + (smallSigma0 v2 + v1) := by
  rw [forward_step m _ 19 (by decide),
    pair64Chain_fwd_indep_v base m 17 v1 v2 0 0 u1 u2 (by decide) (by decide),
    at_mid m _ 12 (by decide), at_mid m _ 4 (by decide), at_mid m _ 3 (by decide)]
  simp [winPair64x64Chain, BitVec.add_assoc]

theorem pair32_word19_separable (base : Vector Word 16) (m : Nat) (v u : Word) :
    relWord m (winPair32x32 base v u) (m + 19) =
      (smallSigma1 (relWord m (winPair32x32 base 0 u) (m + 17)) +
        (winPair32x32 base 0 u)[12] + smallSigma0 base[4]) + v := by
  unfold winPair32x32
  rw [pair64Chain_word19_separable,
    pair64Chain_fwd_indep_v base m 17 0 0 0 base[4] u base[8] (by decide) (by decide)]
  simp [winPair64x64Chain, BitVec.add_assoc]

theorem pair64Chain_word_m_sub_8_separable (base : Vector Word 16) (m : Nat) (v1 v2 u1 u2 : Word)
    (hm : 8 ≤ m) :
    relWord m (winPair64x64Chain base v1 v2 u1 u2) (m - 8) =
      u2 - (smallSigma1 base[6] + (winPair64x64Chain base v1 v2 0 0)[1] +
        smallSigma0 (relWord m (winPair64x64Chain base v1 v2 0 0) (m - 7))) := by
  rw [backward_step m _ 8 (by decide) (by decide) hm,
    pair64Chain_bwd_indep_u base m (m - 7) v1 v2 u1 u2 0 0 (by omega) (by omega) (by omega)]
  rfl

theorem pair32_word_m_sub_9_separable (base : Vector Word 16) (m : Nat) (v u : Word)
    (hm : 9 ≤ m) :
    relWord m (winPair32x32 base v u) (m - 9) =
      u - (smallSigma1 base[5] + (winPair32x32 base v 0)[0] +
        smallSigma0 (relWord m (winPair32x32 base v 0) (m - 8))) := by
  rw [backward_step m _ 9 (by decide) (by decide) hm,
    pair32_bwd_indep_u base m (m - 8) v u 0 (by omega) (by omega)]
  rfl

theorem eq_of_agree_on_sixteen (m start : Nat) (left right : Vector Word 16)
    (h : ∀ k, k < 16 → relWord m left (start + k) = relWord m right (start + k)) :
    left = right := by
  have hmid : midOfSeed start (seedOfMid m left) = midOfSeed start (seedOfMid m right) := by
    apply Vector.ext
    intro i hi
    simpa only [Step64MeetSplit.midOfSeed_getElem, relWord] using h i hi
  have hseed := congrArg (seedOfMid start) hmid
  simp only [seedOfMid_midOfSeed] at hseed
  simpa only [midOfSeed_seedOfMid] using congrArg (midOfSeed m) hseed

theorem invariant_run_le_fifteen (m start len : Nat) (left right : Vector Word 16)
    (hne : left ≠ right)
    (h : ∀ k, k < len → relWord m left (start + k) = relWord m right (start + k)) : len ≤ 15 := by
  by_cases h16 : 16 ≤ len
  · exact (hne (eq_of_agree_on_sixteen m start left right (fun k hk => h k (by omega)))).elim
  · omega

theorem word16_eq_iff_slot0_eq (m : Nat) (left right : Vector Word 16)
    (h14 : smallSigma1 left[14] = smallSigma1 right[14]) (h9 : left[9] = right[9])
    (h1 : smallSigma0 left[1] = smallSigma0 right[1]) :
    relWord m left (m + 16) = relWord m right (m + 16) ↔ left[0] = right[0] := by
  simp (disch := decide) [forward_step m _ 16 (by decide), at_mid, at_mid_zero,
    h14, h9, h1, BitVec.add_right_inj]

theorem word_m_sub_1_eq_iff_slot15_eq (m : Nat) (left right : Vector Word 16) (hm : 1 ≤ m)
    (h13 : smallSigma1 left[13] = smallSigma1 right[13]) (h8 : left[8] = right[8])
    (h0 : smallSigma0 left[0] = smallSigma0 right[0]) :
    relWord m left (m - 1) = relWord m right (m - 1) ↔ left[15] = right[15] := by
  simp [backward_step m _ 1 (by decide) (by decide) hm, at_mid_zero, h13, h8, h0]

private theorem fin_le_of_injective {n k : Nat} (f : Fin n → Fin k) (hf : Function.Injective f) :
    n ≤ k := by
  let l := List.ofFn fun i : Fin n => (f i).val
  have hn : l.Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj h
    simp only [l, List.getElem_ofFn] at h
    exact congrArg Fin.val (hf (Fin.ext h))
  have hsub : l ⊆ List.range k := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact List.mem_range.mpr (f i).isLt
  simpa [l] using hn.length_le_of_subset hsub

private theorem no_injection_word_pair_to_word (f : Word × Word → Word)
    (hf : Function.Injective f) : False := by
  let pair (i : Fin (2 ^ 32 + 1)) : Word × Word :=
    (BitVec.ofNat 32 i.val, BitVec.ofNat 32 (i.val / 2 ^ 32))
  have hp : Function.Injective pair := by
    intro i j h
    have hlow := congrArg (fun p : Word × Word => p.1.toNat) h
    have hhigh := congrArg (fun p : Word × Word => p.2.toNat) h
    have hi : i.val / 2 ^ 32 < 2 ^ 32 := by have := i.isLt; omega
    have hj : j.val / 2 ^ 32 < 2 ^ 32 := by have := j.isLt; omega
    simp only [pair, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hlow hhigh
    apply Fin.ext
    calc
      i.val = i.val % 2 ^ 32 + (2 ^ 32) * (i.val / 2 ^ 32) := (Nat.mod_add_div _ _).symm
      _ = j.val := by rw [hlow, hhigh, Nat.mod_add_div]
  have h := fin_le_of_injective (fun i : Fin (2 ^ 32 + 1) => (f (pair i)).toFin)
    (fun _ _ he => hp (hf (BitVec.eq_of_toNat_eq (congrArg Fin.val he))))
  exact Nat.not_succ_le_self _ h

theorem invariant_run_le_fourteen (family : Word × Word → Vector Word 16)
    (hf : Function.Injective family) (m start len : Nat)
    (h : ∀ p q k, k < len → relWord m (family p) (start + k) = relWord m (family q) (start + k)) :
    len ≤ 14 := by
  by_cases h15 : 15 ≤ len
  · exfalso
    apply no_injection_word_pair_to_word (fun p => relWord m (family p) (start + 15))
    intro p q hpq
    apply hf (eq_of_agree_on_sixteen m start (family p) (family q) ?_)
    intro k hk
    by_cases hlast : k = 15
    · simpa only [hlast] using hpq
    · exact h p q k (by omega)
  · omega

theorem winPair64x64Chain_injective (base : Vector Word 16) (m : Nat) :
    Function.Injective (fun p : Word × Word × Word × Word =>
      seedOfMid m (winPair64x64Chain base p.1 p.2.1 p.2.2.1 p.2.2.2)) := by
  rintro ⟨v1, v2, u1, u2⟩ ⟨v1', v2', u1', u2'⟩ h
  have hw : winPair64x64Chain base v1 v2 u1 u2 = winPair64x64Chain base v1' v2' u1' u2' := by
    simpa only [midOfSeed_seedOfMid] using congrArg (midOfSeed m) h
  exact Prod.ext (congrArg (fun w : Vector Word 16 => w[3]) hw)
    (Prod.ext (congrArg (fun w : Vector Word 16 => w[4]) hw)
      (Prod.ext (congrArg (fun w : Vector Word 16 => w[7]) hw)
        (congrArg (fun w : Vector Word 16 => w[8]) hw)))

theorem winPair32x32_injective (base : Vector Word 16) (m : Nat) :
    Function.Injective (fun p : Word × Word => seedOfMid m (winPair32x32 base p.1 p.2)) := by
  rintro ⟨v, u⟩ ⟨v', u'⟩ h
  have hw : winPair32x32 base v u = winPair32x32 base v' u' := by
    simpa only [midOfSeed_seedOfMid] using congrArg (midOfSeed m) h
  exact Prod.ext (congrArg (fun w : Vector Word 16 => w[3]) hw)
    (congrArg (fun w : Vector Word 16 => w[7]) hw)

end WordRecurrences.Step38MultiCancel
