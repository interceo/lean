import Step20LiftA4

namespace WordRecurrences.Step21ScheduleSplice

open ReferenceSchedule (word word_seed word_step)
open ReferenceRoundState (state step unstep)
open Step20LiftA4 (SliceA4)

def forwardSplice (b : Vector Word 16) (u v : Word) : Vector Word 16 :=
  Vector.ofFn fun i : Fin 16 =>
    if i.val = 4 then b[i.val] + v
    else if i.val = 12 then b[i.val] + u - (smallSigma0 (b[4] + v) - smallSigma0 b[4])
    else b[i.val]

def reverseSplice (b : Vector Word 16) (u v : Word) : Vector Word 16 :=
  Vector.ofFn fun i : Fin 16 =>
    if i.val = 9 then b[i.val] + u
    else if i.val = 10 then b[i.val] + v
    else if i.val = 11 then b[i.val] - (smallSigma1 (word b 16 + u) - smallSigma1 (word b 16))
    else if i.val = 12 then b[i.val] - (smallSigma1 (word b 17 + v) - smallSigma1 (word b 17))
    else b[i.val]

private theorem splice_cancel (x y b : Word) : x + (b - (x - y)) = y + b :=
  calc
    x + (b - (x - y)) = (x - y + y) + (b - (x - y)) := by rw [BitVec.sub_add_cancel]
    _ = y + (b - (x - y) + (x - y)) := by ac_rfl
    _ = y + b := by rw [BitVec.sub_add_cancel]

theorem reverseSplice_shifts_16_17 (b : Vector Word 16) (u v : Word) :
    word (reverseSplice b u v) 16 = word b 16 + u ∧
    word (reverseSplice b u v) 17 = word b 17 + v := by
  constructor <;> simp (disch := decide) [word_step _ 16, word_step _ 17, word_seed, reverseSplice] <;> ac_rfl

theorem reverseSplice_preserves_18_19_20 (b : Vector Word 16) (u v : Word) :
    word (reverseSplice b u v) 18 = word b 18 ∧
    word (reverseSplice b u v) 19 = word b 19 ∧
    word (reverseSplice b u v) 20 = word b 20 := by
  have h18 : word (reverseSplice b u v) 18 = word b 18 := by
    simp (disch := decide) only [word_step _ 18, word_seed, Nat.reduceSub,
      (reverseSplice_shifts_16_17 b u v).1]
    simp [reverseSplice, splice_cancel]
  refine ⟨h18, ?_, ?_⟩
  · simp (disch := decide) only [word_step _ 19, word_seed, Nat.reduceSub,
      (reverseSplice_shifts_16_17 b u v).2]
    simp [reverseSplice, splice_cancel]
  · simp (disch := decide) only [word_step _ 20, word_seed, Nat.reduceSub, h18]
    simp [reverseSplice]

private theorem state_prefix_eq (w₁ w₂ coeff : Nat → Word) (initial : State) (n : Nat)
    (h : ∀ i, i < n → w₁ i = w₂ i) :
    state w₁ coeff initial n = state w₂ coeff initial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [state, state, h n (Nat.lt_succ_self n),
      ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

private theorem step_a_add (k w δ : Word) (s : State) :
    (step k (w + δ) s).a = (step k w s).a + δ := by
  simp only [step]
  ac_rfl

private theorem reverseSplice_shifts_a10 (b : Vector Word 16) (u v : Word)
    (coeff : Nat → Word) (initial : State) :
    (state (word (reverseSplice b u v)) coeff initial 10).a =
      (state (word b) coeff initial 10).a + u := by
  have hp := state_prefix_eq (word (reverseSplice b u v)) (word b) coeff initial 9
    (by
      intro i hi
      simp only [word_seed _ i (by omega), reverseSplice, Vector.getElem_ofFn,
        ite_eq_right (show i ≠ 9 by omega), ite_eq_right (show i ≠ 10 by omega),
        ite_eq_right (show i ≠ 11 by omega), ite_eq_right (show i ≠ 12 by omega)])
  change (step (coeff 9) (word (reverseSplice b u v) 9)
    (state (word (reverseSplice b u v)) coeff initial 9)).a =
    (step (coeff 9) (word b 9) (state (word b) coeff initial 9)).a + u
  rw [hp, word_seed _ 9 (by decide), word_seed _ 9 (by decide)]
  rw [show (reverseSplice b u v)[9] = b[9] + u by simp [reverseSplice]]
  exact step_a_add (coeff 9) b[9] u (state (word b) coeff initial 9)

private theorem history_succ (words coeff : Nat → Word) (initial : State) (i : Nat) :
    historyOf (state words coeff initial (i + 1)) =
      push (historyOf (state words coeff initial i))
        (state words coeff initial (i + 1)).a := by
  rw [state, ← ReferenceRoundState.round_eq_step, ← stateOf_historyOf (state words coeff initial i),
    round_nextA, stateOf_push_a, historyOf_stateOf, historyOf_stateOf]

private theorem oldest_at (words coeff : Nat → Word) (initial : State) (i : Nat) :
    (historyOf (state words coeff initial (i + 7))).x7 =
      (state words coeff initial i).a := by
  simp only [history_succ, push]
  rfl

private theorem previous_eq (w₁ w₂ coeff : Nat → Word) (initial : State) (i : Nat)
    (hs : state w₁ coeff initial (i + 1) = state w₂ coeff initial (i + 1))
    (hw : w₁ i = w₂ i) :
    state w₁ coeff initial i = state w₂ coeff initial i := by
  rw [(ReferenceRoundState.state_succ_eq_iff _ _ _ _ i).mp hs,
    (ReferenceRoundState.state_succ_eq_iff w₂ coeff initial _ i).mp rfl, hw]

private theorem unstep_oldest_balance (k w : Word) (s : State) :
    (historyOf (unstep k w s)).x7 + w = (historyOf (unstep k 0#32 s)).x7 := by
  simp only [unstep, historyOf, BitVec.add_zero]
  rw [← BitVec.sub_sub _ _ w, BitVec.sub_sub _ w _, BitVec.add_comm w,
    ← BitVec.sub_sub _ _ w, BitVec.sub_add_cancel]

private theorem oldest_balance_of_next_eq (w₁ w₂ coeff : Nat → Word) (initial : State) (i : Nat)
    (hs : state w₁ coeff initial (i + 8) = state w₂ coeff initial (i + 8)) :
    (state w₁ coeff initial i).a + w₁ (i + 7) =
      (state w₂ coeff initial i).a + w₂ (i + 7) := by
  rw [← oldest_at w₁ coeff initial i, ← oldest_at w₂ coeff initial i]
  rw [(ReferenceRoundState.state_succ_eq_iff _ _ _ _ (i + 7)).mp hs,
    (ReferenceRoundState.state_succ_eq_iff w₂ coeff initial _ (i + 7)).mp rfl,
    unstep_oldest_balance, unstep_oldest_balance]

theorem reverseSplice_endpoint21_forces_diag (b : Vector Word 16) (u v : Word)
    (coeff : Nat → Word) (initial : State)
    (hend : state (word (reverseSplice b u v)) coeff initial 21 =
      state (word b) coeff initial 21) :
    v = -u := by
  have hw := reverseSplice_preserves_18_19_20 b u v
  have h20 := previous_eq _ _ coeff initial 20 hend hw.2.2
  have h19 := previous_eq _ _ coeff initial 19 h20 hw.2.1
  have h18 := previous_eq _ _ coeff initial 18 h19 hw.1
  have h := oldest_balance_of_next_eq _ _ coeff initial 10 h18
  rw [show 10 + 7 = 17 by decide, (reverseSplice_shifts_16_17 b u v).2,
    reverseSplice_shifts_a10 b u v coeff initial] at h
  have hz : (u + v) + ((state (word b) coeff initial 10).a + word b 17) =
      0#32 + ((state (word b) coeff initial 10).a + word b 17) := by
    rw [BitVec.zero_add]
    exact (by ac_rfl : _ = _).trans h
  exact (BitVec.add_right_inj u).mp
    (((BitVec.add_left_inj _).mp hz).trans (BitVec.add_right_neg u).symm)

theorem forwardSplice_seed_other (b : Vector Word 16) (u v : Word) (i : Nat)
    (hi : i < 16) (h4 : i ≠ 4) (h12 : i ≠ 12) :
    (forwardSplice b u v)[i] = b[i] := by
  simp [forwardSplice, h4, h12]

theorem reverseSplice_seed_other (b : Vector Word 16) (u v : Word) (i : Nat)
    (hi : i < 16) (h9 : i ≠ 9) (h10 : i ≠ 10) (h11 : i ≠ 11) (h12 : i ≠ 12) :
    (reverseSplice b u v)[i] = b[i] := by
  simp [reverseSplice, h9, h10, h11, h12]

theorem forwardSplice_preserves_16_17_18 (b : Vector Word 16) (u v : Word) :
    word (forwardSplice b u v) 16 = word b 16 ∧
    word (forwardSplice b u v) 17 = word b 17 ∧
    word (forwardSplice b u v) 18 = word b 18 := by
  simp (disch := decide) [word_step _ 16, word_step _ 17, word_step _ 18,
    word_seed, forwardSplice]

theorem forwardSplice_shifts_19_20 (b : Vector Word 16) (u v : Word) :
    word (forwardSplice b u v) 19 = word b 19 + u ∧
    word (forwardSplice b u v) 20 = word b 20 + v := by
  constructor
  · simp (disch := decide) only [word_step _ 19, word_seed, Nat.reduceSub,
      (forwardSplice_preserves_16_17_18 b u v).2.1]
    simp [forwardSplice]
    rw [BitVec.add_assoc (smallSigma1 (word b 17)),
      BitVec.add_comm (_ - _) (smallSigma0 (b[4] + v)), splice_cancel]
    ac_rfl
  · simp (disch := decide) only [word_step _ 20, word_seed, Nat.reduceSub,
      (forwardSplice_preserves_16_17_18 b u v).2.2]
    simp [forwardSplice, BitVec.add_assoc]

theorem forwardSplice_v0_shifts_a13 (b : Vector Word 16) (u : Word)
    (coeff : Nat → Word) (initial : State) :
    state (word (forwardSplice b u 0)) coeff initial 12 = state (word b) coeff initial 12 ∧
    (state (word (forwardSplice b u 0)) coeff initial 13).a =
      (state (word b) coeff initial 13).a + u := by
  have hp := state_prefix_eq (word (forwardSplice b u 0)) (word b) coeff initial 12
    (by
      intro i hi
      simp [word_seed _ i (by omega), forwardSplice, show i ≠ 12 by omega])
  refine ⟨hp, ?_⟩
  change (step (coeff 12) (word (forwardSplice b u 0) 12)
    (state (word (forwardSplice b u 0)) coeff initial 12)).a =
    (step (coeff 12) (word b 12) (state (word b) coeff initial 12)).a + u
  rw [hp, word_seed _ 12 (by decide), word_seed _ 12 (by decide),
    show (forwardSplice b u 0)[12] = b[12] + u by simp [forwardSplice]]
  exact step_a_add (coeff 12) b[12] u (state (word b) coeff initial 12)

theorem forwardSplice_v0_endpoint20_obstruction (b : Vector Word 16) (u : Word)
    (coeff : Nat → Word) (initial : State)
    (hend : state (word (forwardSplice b u 0)) coeff initial 20 =
      state (word b) coeff initial 20) :
    u = 0#32 := by
  have h := congrArg (fun s => (historyOf s).x7) hend
  rw [← show 13 + 7 = 20 by decide, oldest_at, oldest_at,
    (forwardSplice_v0_shifts_a13 b u coeff initial).2] at h
  exact (BitVec.add_right_inj _).mp (h.trans (BitVec.add_zero _).symm)

theorem forwardSplice_v0_endpoint21_obstruction (b : Vector Word 16) (u : Word)
    (coeff : Nat → Word) (initial : State)
    (hend : state (word (forwardSplice b u 0)) coeff initial 21 =
      state (word b) coeff initial 21) :
    u = 0#32 := by
  apply forwardSplice_v0_endpoint20_obstruction b u coeff initial
  exact previous_eq _ _ coeff initial 20 hend
    ((forwardSplice_shifts_19_20 b u 0).2.trans (BitVec.add_zero _))

private theorem add_add_difference (t x y x' y' : Word) :
    t + x' + y' = t + x + y + ((y' - y) + (x' - x)) :=
  calc
    t + x' + y' = t + (x' - x + x) + (y' - y + y) := by
      rw [BitVec.sub_add_cancel, BitVec.sub_add_cancel]
    _ = _ := by ac_rfl

/-- Two points in a full-word q0 fiber have the same round-19 checkpoint. -/
theorem a4NeutralFiber (c : SliceA4) (a4 a4' : Word)
    (h : sigma0Difference (c.seed a4')[3] = sigma0Difference (c.seed a4)[3]) :
    let b := c.seed a4
    let b' := c.seed a4'
    word b' 16 = word b 16 ∧ word b' 17 = word b 17 ∧ word b' 18 = word b 18 ∧
    c.after b' 19 = c.after b 19 ∧
    word b' 19 = word b 19 + ((b'[3] - b[3]) + (smallSigma0 b'[4] - smallSigma0 b[4])) ∧
    word b' 20 = word b 20 + ((b'[4] - b[4]) + (smallSigma0 b'[5] - smallSigma0 b[5])) := by
  have h18 : word (c.seed a4') 18 = word (c.seed a4) 18 := by
    rw [Step20LiftA4.word18_eq_sigma0Difference, Step20LiftA4.word18_eq_sigma0Difference,
      ← Step20LiftA4.seed_w3_affine, ← Step20LiftA4.seed_w3_affine, h]
  have h16 := (Step20LiftA4.word16_indep_a4 c a4').trans
    (Step20LiftA4.word16_indep_a4 c a4).symm
  have h17 := (Step20LiftA4.word17_indep_a4 c a4').trans
    (Step20LiftA4.word17_indep_a4 c a4).symm
  refine ⟨h16, h17, h18, ?_, ?_, ?_⟩
  · change step (c.coeff 18) (word (c.seed a4') 18) (c.after (c.seed a4') 18) =
      step (c.coeff 18) (word (c.seed a4) 18) (c.after (c.seed a4) 18)
    simp only [h18, Step20LiftA4.state18_indep_a4]
  · have h12 : (c.seed a4')[12] = (c.seed a4)[12] := rfl
    simp (disch := decide) only [word_step _ 19, word_seed, Nat.reduceSub, h17, h12]
    exact add_add_difference ..
  · simp (disch := decide) only [word_step _ 20, word_seed, Nat.reduceSub, h18,
      (Step20LiftA4.seed_boundary ..).1]
    exact add_add_difference ..

/-- The round-9 selector discards the g term, and the repeated a5 cancels
    the dependence of the h term on a4. -/
theorem impliedWord_selector_fold (k a2 a4 a5 a6 a7 a8 a9 a10 : Word)
    (he : a5 + (a9 - temp2 a8 a7 a6) = 0xffffffff) :
    impliedWord k ⟨a9, a8, a7, a6, a5, a4, a5, a2⟩ a10 =
      impliedWord k ⟨a9, a8, a7, a6, a5, 0#32, a5, a2⟩ a10 - a4 := by
  have hchoose (f g : Word) : choose 0xffffffff f g = f := by
    change choose (BitVec.allOnes 32) f g = f
    simp only [choose, BitVec.allOnes_and, BitVec.not_allOnes, BitVec.zero_and, BitVec.xor_zero]
  have htemp (y : Word) : temp2 a5 y a5 = bigSigma0 a5 + a5 := by
    rw [temp2, majority, BitVec.and_self, BitVec.and_comm y a5,
      BitVec.xor_comm (a5 &&& y) a5, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  simp only [impliedWord, temp1Base, stateOf, he, hchoose, htemp, BitVec.zero_add]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

/-- Prescribed observations with a3 = a5 and a9 chosen to pin e9 to all ones. -/
structure SelectorFold where
  coeff : Nat → Word
  initial : State
  (a1 a2 a5 a6 a7 a8 a10 a11 a12 a13 a14 a15 a16 : Word)

def SelectorFold.a9 (c : SelectorFold) : Word :=
  0xffffffff + temp2 c.a8 c.a7 c.a6 - c.a5

theorem SelectorFold.e9_eq (c : SelectorFold) :
    c.a5 + (c.a9 - temp2 c.a8 c.a7 c.a6) = 0xffffffff := by
  rw [SelectorFold.a9, BitVec.sub_sub, BitVec.add_comm c.a5 (temp2 c.a8 c.a7 c.a6),
    ← BitVec.sub_sub, BitVec.add_sub_cancel, BitVec.add_comm c.a5, BitVec.sub_add_cancel]

def SelectorFold.seed (c : SelectorFold) (a4 : Word) : Vector Word 16 :=
  let obs := [(c.coeff 0, c.a1), (c.coeff 1, c.a2), (c.coeff 2, c.a5), (c.coeff 3, a4),
    (c.coeff 4, c.a5), (c.coeff 5, c.a6), (c.coeff 6, c.a7), (c.coeff 7, c.a8),
    (c.coeff 8, c.a9), (c.coeff 9, c.a10), (c.coeff 10, c.a11), (c.coeff 11, c.a12),
    (c.coeff 12, c.a13), (c.coeff 13, c.a14), (c.coeff 14, c.a15), (c.coeff 15, c.a16)]
  ⟨((impliedInputs (historyOf c.initial) obs).map Prod.snd).toArray, rfl⟩

/-- E16 compares the expanded word with the word implied by a chosen a17. -/
def SelectorFold.E16 (c : SelectorFold) (a4 a17 : Word) : Word :=
  word (c.seed a4) 16 -
    impliedWord (c.coeff 16) ⟨c.a16, c.a15, c.a14, c.a13, c.a12, c.a11, c.a10, c.a9⟩ a17

theorem selectorFold_E16_affine (c : SelectorFold) (a4 a17 : Word) :
    c.E16 a4 a17 = c.E16 0#32 a17 - a4 := by
  simp (disch := decide) only [SelectorFold.E16, word_step _ 16, word_seed, Nat.reduceSub]
  have h9 : (c.seed a4)[9] = (c.seed 0#32)[9] - a4 :=
    impliedWord_selector_fold (c.coeff 9) c.a2 a4 c.a5 c.a6 c.a7 c.a8 c.a9 c.a10 c.e9_eq
  rw [h9, show (c.seed a4)[0] = (c.seed 0#32)[0] from rfl,
    show (c.seed a4)[1] = (c.seed 0#32)[1] from rfl,
    show (c.seed a4)[14] = (c.seed 0#32)[14] from rfl]
  simp only [BitVec.sub_eq_add_neg]
  ac_rfl

theorem selectorFold_E16_solve (c : SelectorFold) (a17 : Word) :
    c.E16 (c.E16 0#32 a17) a17 = 0#32 := by
  rw [selectorFold_E16_affine, BitVec.sub_self]

end WordRecurrences.Step21ScheduleSplice
