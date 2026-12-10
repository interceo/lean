import Trajectory
import ReferenceRoundState
import StepIndexLinearize

namespace WordRecurrences.StepInitialStructure

open ReferenceRoundState (step state round_eq_step)

private def wordAt {n : Nat} (words : Vector Word n) (i : Nat) : Word :=
  words.toList.getD i 0

/-- Run the indexed recurrence for the length of the supplied word block. -/
def runWords {n : Nat} (k : Nat → Word) (s : State) (words : Vector Word n) : State :=
  state (wordAt words) k s n

/-- The input word that makes the next a register equal to the prescribed value. -/
def wordForA (k : Word) (s : State) (next : Word) : Word :=
  next - temp2 s.a s.b s.c - temp1Base k s

private def pushA (s : State) (next : Word) : State :=
  ⟨next, s.a, s.b, s.c, s.d + (next - temp2 s.a s.b s.c), s.e, s.f, s.g⟩

private def plannedState (s : State) (a : Nat → Word) : Nat → State
  | 0 => s
  | i + 1 => pushA (plannedState s a i) (a i)

/-- Force a finite sequence of a-register observations. -/
def plannedWords {n : Nat} (k : Nat → Word) (s : State)
    (a : Vector Word n) : Vector Word n :=
  Vector.ofFn fun i => wordForA (k i.val) (plannedState s (wordAt a) i.val) (wordAt a i.val)

theorem wordForA_eq_impliedWord (k : Word) (s : State) (next : Word) :
    wordForA k s next = impliedWord k (historyOf s) next := by
  simp only [wordForA, impliedWord, stateOf_historyOf]
  rfl

private theorem step_wordForA (k : Word) (s : State) (next : Word) :
    step k (wordForA k s next) s = pushA s next := by
  rw [← round_eq_step]
  simp only [wordForA, round, pushA, BitVec.sub_add_cancel]

private theorem wordForA_unique (k w : Word) (s : State) (next : Word)
    (h : (step k w s).a = next) : wordForA k s next = w := by
  rw [← round_eq_step] at h
  simp only [round] at h
  rw [← h, wordForA]
  simp only [BitVec.add_sub_cancel]

private theorem wordAt_getElem {n : Nat} (words : Vector Word n) (i : Nat) (hi : i < n) :
    wordAt words i = words[i] := by
  simp only [wordAt, List.getD_eq_getElem?_getD, Vector.getElem?_toList,
    Vector.getElem?_eq_getElem hi, Option.getD_some]

private theorem plannedWords_at {n : Nat} (k : Nat → Word) (s : State) (a : Vector Word n)
    (i : Nat) (hi : i < n) :
    wordAt (plannedWords k s a) i =
      wordForA (k i) (plannedState s (wordAt a) i) (wordAt a i) := by
  rw [wordAt_getElem _ i hi, plannedWords, Vector.getElem_ofFn]

private theorem state_plannedWords {n : Nat} (k : Nat → Word) (s : State) (a : Vector Word n)
    (i : Nat) (hi : i ≤ n) :
    state (wordAt (plannedWords k s a)) k s i = plannedState s (wordAt a) i := by
  refine (ReferenceRoundState.eq_state_of_initial_and_step (wordAt (plannedWords k s a)) k s
    (plannedState s (wordAt a)) n rfl ?_ i hi).symm
  intro j hj
  rw [plannedWords_at k s a j hj, step_wordForA]
  rfl

private theorem plannedWords_unique {n : Nat} (k : Nat → Word) (s : State)
    (a ws : Vector Word n)
    (h : ∀ i, i < n → (state (wordAt ws) k s (i + 1)).a = wordAt a i) :
    ws = plannedWords k s a := by
  have he (i : Nat) (hi : i ≤ n) :
      state (wordAt ws) k s i = plannedState s (wordAt a) i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hw := wordForA_unique (k i) (wordAt ws i) (state (wordAt ws) k s i)
        (wordAt a i) (h i (by omega))
      change step (k i) (wordAt ws i) (state (wordAt ws) k s i) = _
      rw [← hw, step_wordForA, ih (by omega)]
      rfl
  apply Vector.ext
  intro i hi
  rw [← wordAt_getElem ws i hi, ← wordAt_getElem (plannedWords k s a) i hi, plannedWords_at _ _ _ i hi]
  have hw := wordForA_unique (k i) (wordAt ws i) (state (wordAt ws) k s i) (wordAt a i) (h i hi)
  rw [he i (Nat.le_of_lt hi)] at hw
  exact hw.symm

private def plannedHistory (h : History) (a : Nat → Word) : Nat → History
  | 0 => h
  | i + 1 => push (plannedHistory h a i) (a i)

private theorem plannedState_eq_history (s : State) (a : Nat → Word) (n : Nat) :
    plannedState s a n = stateOf (plannedHistory (historyOf s) a n) := by
  induction n with
  | zero => exact (stateOf_historyOf s).symm
  | succ n ih =>
    rw [plannedState, plannedHistory, ih]
    rfl

private theorem wordForA_shift_h (k next d : Word) (s : State) :
    wordForA k { s with h := s.h + d } next = wordForA k s next - d := by
  simp only [wordForA, temp1Base, BitVec.sub_sub]
  congr 1
  ac_rfl

private theorem wordForA_shift_next (k next d : Word) (s : State) :
    wordForA k s (next + d) = wordForA k s next + d := by
  simp only [wordForA, BitVec.sub_eq_add_neg]
  ac_rfl

private theorem runWords_planned {n : Nat} (k : Nat → Word) (s : State) (a : Vector Word n) :
    runWords k s (plannedWords k s a) = plannedState s (wordAt a) n :=
  state_plannedWords k s a n (Nat.le_refl n)

private theorem choose_zero (f g : Word) : choose 0 f g = g := by
  change choose 0#32 f g = g
  simp only [choose, BitVec.zero_and, BitVec.not_zero, BitVec.allOnes_and, BitVec.zero_xor]

private theorem choose_ones (f g : Word) : choose 0xffffffff f g = f := by
  change choose (BitVec.allOnes 32) f g = f
  simp only [choose, BitVec.allOnes_and, BitVec.not_allOnes, BitVec.zero_and, BitVec.xor_zero]

/-- Force the four successive values of the a register. -/
def initialStruct4Words (k0 k1 k2 k3 : Word) (s0 : State) (a1 a2 a3 a4 : Word) : Vector Word 4 :=
  plannedWords (wordAt #v[k0, k1, k2, k3]) s0 #v[a1, a2, a3, a4]

def initialStruct4 (k0 k1 k2 k3 : Word) (s0 : State) (a1 a2 a3 a4 : Word) : State :=
  runWords (wordAt #v[k0, k1, k2, k3]) s0 (initialStruct4Words k0 k1 k2 k3 s0 a1 a2 a3 a4)

theorem initialStruct4Words_forces (k0 k1 k2 k3 : Word) (s0 : State) (a1 a2 a3 a4 : Word)
    (i : Fin 4) :
    let w := initialStruct4Words k0 k1 k2 k3 s0 a1 a2 a3 a4
    (state (fun j => w.toList.getD j 0) (fun j => [k0, k1, k2, k3].getD j 0) s0 (i.val + 1)).a =
      (#v[a1, a2, a3, a4] : Vector Word 4)[i.val] := by
  let a := #v[a1, a2, a3, a4]
  have h := state_plannedWords (wordAt #v[k0, k1, k2, k3]) s0 a (i.val + 1) i.isLt
  exact (congrArg State.a h).trans (wordAt_getElem a i.val i.isLt)

theorem initialStruct4Words_unique (k0 k1 k2 k3 : Word) (s0 : State) (a1 a2 a3 a4 : Word)
    (w : Vector Word 4)
    (h : ∀ i : Fin 4,
      (state (fun j => w.toList.getD j 0) (fun j => [k0, k1, k2, k3].getD j 0) s0 (i.val + 1)).a =
        (#v[a1, a2, a3, a4] : Vector Word 4)[i.val]) :
    w = initialStruct4Words k0 k1 k2 k3 s0 a1 a2 a3 a4 := by
  apply plannedWords_unique
  intro i hi
  rw [wordAt_getElem _ i hi]
  exact h ⟨i, hi⟩

theorem initialStruct4_state_formula (k0 k1 k2 k3 : Word) (s0 : State) (a1 a2 a3 a4 : Word) :
    initialStruct4 k0 k1 k2 k3 s0 a1 a2 a3 a4 =
      ⟨a4, a3, a2, a1,
        s0.a + (a4 - temp2 a3 a2 a1), s0.b + (a3 - temp2 a2 a1 s0.a),
        s0.c + (a2 - temp2 a1 s0.a s0.b), s0.d + (a1 - temp2 s0.a s0.b s0.c)⟩ := by
  unfold initialStruct4 initialStruct4Words
  rw [runWords_planned]
  rfl

theorem initialStruct4_state_indep_efgh (k0 k1 k2 k3 : Word) (s0 s0p : State) (a1 a2 a3 a4 : Word)
    (ha : s0.a = s0p.a) (hb : s0.b = s0p.b) (hc : s0.c = s0p.c) (hd : s0.d = s0p.d) :
    initialStruct4 k0 k1 k2 k3 s0 a1 a2 a3 a4 =
      initialStruct4 k0 k1 k2 k3 s0p a1 a2 a3 a4 := by
  simp only [initialStruct4_state_formula, ha, hb, hc, hd]

theorem initialStruct4_w0_linear_h0 (k0 k1 k2 k3 : Word) (s0 : State) (a1 a2 a3 a4 d : Word) :
    let w := initialStruct4Words k0 k1 k2 k3 s0 a1 a2 a3 a4
    let w' := initialStruct4Words k0 k1 k2 k3 { s0 with h := s0.h + d } a1 a2 a3 a4
    w'[0] = w[0] - d ∧ w'[1] = w[1] ∧ w'[2] = w[2] ∧ w'[3] = w[3] := by
  exact ⟨wordForA_shift_h k0 a1 d s0, rfl, rfl, rfl⟩

theorem initialStruct4_w1_linear_g0 (k0 k1 k2 k3 : Word) (s0 : State) (a1 a2 a3 a4 d : Word) :
    let w := initialStruct4Words k0 k1 k2 k3 s0 a1 a2 a3 a4
    let w' := initialStruct4Words k0 k1 k2 k3 { s0 with g := s0.g + d } a1 a2 a3 a4
    w'[1] = w[1] - d ∧ w'[2] = w[2] ∧ w'[3] = w[3] ∧ (s0.e = 0xffffffff → w'[0] = w[0]) := by
  refine ⟨wordForA_shift_h k1 a2 d (pushA s0 a1), rfl, rfl, ?_⟩
  intro he
  change wordForA k0 {s0 with g := s0.g + d} a1 = wordForA k0 s0 a1
  simp only [wordForA, temp1Base, he, choose_ones]

theorem initialStruct4_w2_linear_f0 (k0 k1 k2 k3 : Word) (s0 : State) (a1 a2 a3 a4 d : Word) :
    let w := initialStruct4Words k0 k1 k2 k3 s0 a1 a2 a3 a4
    let w' := initialStruct4Words k0 k1 k2 k3 { s0 with f := s0.f + d } a1 a2 a3 a4
    w'[2] = w[2] - d ∧ w'[3] = w[3] ∧ (s0.e = 0 → w'[0] = w[0]) := by
  refine ⟨wordForA_shift_h k2 a3 d (pushA (pushA s0 a1) a2), rfl, ?_⟩
  intro he
  change wordForA k0 {s0 with f := s0.f + d} a1 = wordForA k0 s0 a1
  simp only [wordForA, temp1Base, he, choose_zero]

theorem initialStruct4_w3_linear_e0 (k0 k1 k2 k3 : Word) (s0 : State) (a1 a2 a3 a4 d : Word) :
    (initialStruct4Words k0 k1 k2 k3 { s0 with e := s0.e + d } a1 a2 a3 a4)[3] =
      (initialStruct4Words k0 k1 k2 k3 s0 a1 a2 a3 a4)[3] - d := by
  exact wordForA_shift_h k3 a4 d (pushA (pushA (pushA s0 a1) a2) a3)

/-- The two controls change separate input words. The endpoint depends only on u. -/
theorem initialStruct4_bidir_decouple (k0 k1 k2 k3 : Word) (s0 : State) (a1 a2 a3 a4 u v : Word) :
    let s0v := { s0 with h := s0.h + v }
    let base := initialStruct4Words k0 k1 k2 k3 s0 a1 a2 a3 a4
    let both := initialStruct4Words k0 k1 k2 k3 s0v a1 a2 a3 (a4 + u)
    let end0 := initialStruct4 k0 k1 k2 k3 s0 a1 a2 a3 a4
    let endU := initialStruct4 k0 k1 k2 k3 s0 a1 a2 a3 (a4 + u)
    both[0] = base[0] - v ∧ both[1] = base[1] ∧ both[2] = base[2] ∧ both[3] = base[3] + u ∧
      initialStruct4 k0 k1 k2 k3 s0v a1 a2 a3 (a4 + u) = endU ∧
      endU = { end0 with a := end0.a + u, e := end0.e + u } := by
  refine ⟨wordForA_shift_h k0 a1 v s0, rfl, rfl, wordForA_shift_next k3 a4 u _,
    initialStruct4_state_indep_efgh k0 k1 k2 k3 _ s0 a1 a2 a3 (a4 + u) rfl rfl rfl rfl, ?_⟩
  simp only [initialStruct4_state_formula]
  congr 1 <;> simp only [BitVec.sub_eq_add_neg] <;> ac_rfl

def baseWords9 (k : Nat → Word) (s0 : State) (a1 a2 a3 a4 a5 a6 a7 a8 a9 : Word) : Vector Word 9 :=
  plannedWords k s0 #v[a1, a2, a3, a4, a5, a6, a7, a8, a9]

def pertWords9 (k : Nat → Word) (s0 : State) (a1 a2 a3 a4 a5 a6 a7 a8 a9 d : Word) :
    Vector Word 9 :=
  baseWords9 k s0 (a1 + d) a2 a3 a4 a5 a6 a7 a8 a9

theorem localCollision9_state_eq (k : Nat → Word) (s0 : State) (a1 a2 a3 a4 a5 a6 a7 a8 a9 d : Word) :
    runWords k s0 (pertWords9 k s0 a1 a2 a3 a4 a5 a6 a7 a8 a9 d) =
      runWords k s0 (baseWords9 k s0 a1 a2 a3 a4 a5 a6 a7 a8 a9) := by
  simp only [pertWords9, baseWords9, runWords_planned, plannedState_eq_history]
  rfl

theorem localCollision9_w0_shift (k : Nat → Word) (s0 : State) (a1 a2 a3 a4 a5 a6 a7 a8 a9 d : Word) :
    (pertWords9 k s0 a1 a2 a3 a4 a5 a6 a7 a8 a9 d)[0] =
      (baseWords9 k s0 a1 a2 a3 a4 a5 a6 a7 a8 a9)[0] + d := by
  exact wordForA_shift_next (k 0) a1 d s0

theorem localCollision9_nontrivial (k : Nat → Word) (s0 : State) (a1 a2 a3 a4 a5 a6 a7 a8 a9 d : Word)
    (hd : d ≠ 0) :
    pertWords9 k s0 a1 a2 a3 a4 a5 a6 a7 a8 a9 d ≠
      baseWords9 k s0 a1 a2 a3 a4 a5 a6 a7 a8 a9 := by
  intro he
  have hw := localCollision9_w0_shift k s0 a1 a2 a3 a4 a5 a6 a7 a8 a9 d
  rw [he] at hw
  have hz : (baseWords9 k s0 a1 a2 a3 a4 a5 a6 a7 a8 a9)[0] + (0 : Word) =
      (baseWords9 k s0 a1 a2 a3 a4 a5 a6 a7 a8 a9)[0] := BitVec.add_zero _
  exact hd ((BitVec.add_right_inj _).mp (hw.symm.trans hz.symm))

/-- The nine-round construction applies to any base word block. -/
theorem localCollision9_of_words (k : Nat → Word) (s0 : State) (w : Vector Word 9) (d : Word) :
    ∃ p : Vector Word 9, p[0] = w[0] + d ∧ runWords k s0 p = runWords k s0 w := by
  let a : Vector Word 9 := Vector.ofFn fun i => (state (wordAt w) k s0 (i.val + 1)).a
  have hp : plannedWords k s0 a = w := (plannedWords_unique k s0 a w (by
    intro i hi
    rw [wordAt_getElem a i hi]
    simp only [a, Vector.getElem_ofFn])).symm
  have expand (as : Vector Word 9) :
      baseWords9 k s0 as[0] as[1] as[2] as[3] as[4] as[5] as[6] as[7] as[8] = plannedWords k s0 as :=
    congrArg (plannedWords k s0) (Vector.ofFn_getElem (xs := as))
  have hb := (expand a).trans hp
  have hw := localCollision9_w0_shift k s0 a[0] a[1] a[2] a[3] a[4] a[5] a[6] a[7] a[8] d
  have hs := localCollision9_state_eq k s0 a[0] a[1] a[2] a[3] a[4] a[5] a[6] a[7] a[8] d
  exact ⟨_, hw.trans (congrArg (fun words : Vector Word 9 => words[0] + d) hb),
    hs.trans (congrArg (runWords k s0) hb)⟩

theorem step_word_shift (k w d : Word) (s : State) :
    let t := step k w s
    step k (w + d) s = { t with a := t.a + d, e := t.e + d } := by
  dsimp only [step]
  congr 1 <;> ac_rfl

private theorem historyOf_state_succ (words k : Nat → Word) (s : State) (i : Nat) :
    historyOf (state words k s (i + 1)) =
      push (historyOf (state words k s i)) (state words k s (i + 1)).a := by
  rw [state, ← round_eq_step, ← stateOf_historyOf (state words k s i),
    round_nextA, stateOf_push_a]
  simp only [historyOf_stateOf]

private theorem first_a_in_history (words k : Nat → Word) (s : State) (i : Nat) (hi : i < 8) :
    (historyOf (state words k s (i + 1))).coordinates[i]? = some (state words k s 1).a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [historyOf_state_succ]
    change ((state words k s (i + 1 + 1)).a ::
      ((historyOf (state words k s (i + 1))).coordinates.take 7))[i + 1]? = _
    rw [List.getElem?_cons_succ, List.getElem?_take_of_lt (by omega)]
    exact ih (by omega)

/-- A change to the first word remains observable in the full state through round eight. -/
theorem step_word_shift_no_restore_before9 (s : State) (k words pert : Nat → Word)
    (d : Word) (hd : d ≠ 0) (h0 : pert 0 = words 0 + d) (r : Nat) (h1 : 1 ≤ r) (h8 : r ≤ 8) :
    state pert k s r ≠ state words k s r := by
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  have hi : i < 8 := by omega
  intro he
  have hh := congrArg (fun t : State => (historyOf t).coordinates[i]?) he
  rw [first_a_in_history pert k s i hi, first_a_in_history words k s i hi] at hh
  have ha := Option.some.inj hh
  change (step (k 0) (pert 0) s).a = (step (k 0) (words 0) s).a at ha
  rw [h0, step_word_shift] at ha
  exact hd ((BitVec.add_right_inj _).mp (ha.trans (BitVec.add_zero _).symm))

private theorem compensated_step (k w delta : Word) (s p : State) :
    let t := w + temp1Base k s + delta
    step k (w + (temp1Base k s - temp1Base k p) + delta) p =
      ⟨t + temp2 p.a p.b p.c, p.a, p.b, p.c, p.d + t, p.e, p.f, p.g⟩ := by
  have h : w + (temp1Base k s - temp1Base k p) + delta + temp1Base k p =
      w + temp1Base k s + delta := by
    calc
      _ = w + ((temp1Base k s - temp1Base k p) + temp1Base k p) + delta := by ac_rfl
      _ = _ := by rw [BitVec.sub_add_cancel]
  rw [← round_eq_step]
  simp only [round, h]

/-- Keep the second round's e register by canceling the change to t1.
    An additional t2 correction keeps a and passes that correction into e. -/
theorem e_register_absorb_step (k0 k1 w0 w1 d : Word) (s0 : State) :
    let s1 := step k0 w0 s0
    let p1 := step k0 (w0 + d) s0
    let correction := temp1Base k1 s1 - temp1Base k1 p1
    let t2 := temp2 s1.a s1.b s1.c
    let t2p := temp2 p1.a p1.b p1.c
    let s2 := step k1 w1 s1
    let keepE := step k1 (w1 + correction) p1
    let keepA := step k1 (w1 + correction + (t2 - t2p)) p1
    keepE.e = s2.e ∧ keepE.a = s2.a + (t2p - t2) ∧
      keepA.a = s2.a ∧ keepA.e = s2.e + (t2 - t2p) := by
  let s1 := step k0 w0 s0
  let p1 := step k0 (w0 + d) s0
  let correction := temp1Base k1 s1 - temp1Base k1 p1
  let t1 := w1 + temp1Base k1 s1
  let t2 := temp2 s1.a s1.b s1.c
  let t2p := temp2 p1.a p1.b p1.c
  let s2 := step k1 w1 s1
  have he := compensated_step k1 w1 0#32 s1 p1
  simp only [BitVec.add_zero] at he
  have ha := compensated_step k1 w1 (t2 - t2p) s1 p1
  change (step k1 (w1 + correction) p1).e = s2.e ∧
    (step k1 (w1 + correction) p1).a = s2.a + (t2p - t2) ∧
    (step k1 (w1 + correction + (t2 - t2p)) p1).a = s2.a ∧
    (step k1 (w1 + correction + (t2 - t2p)) p1).e = s2.e + (t2 - t2p)
  rw [he, ha]
  change s1.d + t1 = s2.e ∧ t1 + t2p = s2.a + (t2p - t2) ∧
    t1 + (t2 - t2p) + t2p = s2.a ∧ s1.d + (t1 + (t2 - t2p)) = s2.e + (t2 - t2p)
  have hs : s2 = round k1 w1 s1 := (round_eq_step ..).symm
  rw [hs]
  change s1.d + t1 = s1.d + t1 ∧ t1 + t2p = t1 + t2 + (t2p - t2) ∧
    t1 + (t2 - t2p) + t2p = t1 + t2 ∧ s1.d + (t1 + (t2 - t2p)) = s1.d + t1 + (t2 - t2p)
  refine ⟨rfl, ?_, ?_, (BitVec.add_assoc _ _ _).symm⟩
  · rw [BitVec.add_assoc t1, BitVec.add_comm t2, BitVec.sub_add_cancel]
  · rw [BitVec.add_assoc t1, BitVec.sub_add_cancel]

/-- Shifting a1 by d and a5 by -d restores e in round five. -/
theorem localCancellation5_e_eq (k : Nat → Word) (s0 : State) (a1 a2 a3 a4 a5 d : Word) :
    let base := plannedWords k s0 #v[a1, a2, a3, a4, a5]
    let pert := plannedWords k s0 #v[a1 + d, a2, a3, a4, a5 - d]
    pert[0] = base[0] + d ∧ (runWords k s0 pert).e = (runWords k s0 base).e ∧
      (runWords k s0 pert).a = (runWords k s0 base).a - d := by
  refine ⟨wordForA_shift_next (k 0) a1 d s0, ?_, ?_⟩
  · simp only [runWords_planned]
    let t := temp2 a4 a3 a2
    change (a1 + d) + ((a5 - d) - t) = a1 + (a5 - t)
    calc
      _ = a1 + ((a5 - d) + d) - t := by simp only [BitVec.sub_eq_add_neg]; ac_rfl
      _ = _ := by rw [BitVec.sub_add_cancel]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · simp only [runWords_planned]
    rfl

end WordRecurrences.StepInitialStructure
