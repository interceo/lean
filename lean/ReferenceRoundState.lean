import ReferenceSchedule

namespace WordRecurrences.ReferenceRoundState

/-- The SHA-256 working-register update for one round. -/
def step (k w : Word) (s : State) : State :=
  let t1 := s.h + bigSigma1 s.e + choose s.e s.f s.g + k + w
  let t2 := bigSigma0 s.a + majority s.a s.b s.c
  ⟨t1 + t2, s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩

/-- Reverse one round when its coefficient and schedule word are known. -/
def unstep (k w : Word) (t : State) : State :=
  let t1 := t.a - (bigSigma0 t.b + majority t.b t.c t.d)
  let base := bigSigma1 t.f + choose t.f t.g t.h + k + w
  ⟨t.b, t.c, t.d, t.e - t1, t.f, t.g, t.h, t1 - base⟩

theorem unstep_step (k w : Word) (s : State) : unstep k w (step k w s) = s := by
  cases s
  simp only [step, unstep, BitVec.add_sub_cancel]
  simp only [BitVec.add_assoc, BitVec.add_sub_cancel]

theorem step_unstep (k w : Word) (t : State) : step k w (unstep k w t) = t := by
  cases t
  simp only [step, unstep, BitVec.add_assoc, BitVec.sub_add_cancel]

/-- The state after `r` rounds, with round `i` using `words i` and `coeff i`. -/
def state (words coeff : Nat → Word) (initial : State) : Nat → State
  | 0 => initial
  | i + 1 => step (coeff i) (words i) (state words coeff initial i)

/-- Rewind an indexed segment by using its last word first. -/
def rewind (words coeff : Nat → Word) (start : Nat) : Nat → State → State
  | 0, target => target
  | n + 1, target =>
      rewind words coeff start n (unstep (coeff (start + n)) (words (start + n)) target)

theorem state_succ_eq_iff (words coeff : Nat → Word) (initial target : State) (i : Nat) :
    state words coeff initial (i + 1) = target ↔
      state words coeff initial i = unstep (coeff i) (words i) target := by
  constructor
  · intro h
    rw [← h, state, unstep_step]
  · intro h
    rw [state, h, step_unstep]

/-- Exact checkpoint condition for a target after the specified segment. -/
theorem state_add_eq_iff (words coeff : Nat → Word) (initial target : State) (start n : Nat) :
    state words coeff initial (start + n) = target ↔
      state words coeff initial start = rewind words coeff start n target := by
  induction n generalizing target with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, state_succ_eq_iff, rewind, ih]

/-- The initial state and one-round equations determine every state through round `r`. -/
theorem eq_state_of_initial_and_step (words coeff : Nat → Word) (initial : State)
    (candidate : Nat → State) (r : Nat) (starts : candidate 0 = initial)
    (advances : ∀ i : Nat, i < r → candidate (i + 1) = step (coeff i) (words i) (candidate i)) :
    ∀ i : Nat, i ≤ r → candidate i = state words coeff initial i := by
  intro i inPrefix
  induction i with
  | zero => exact starts
  | succ i ih =>
    rw [advances i inPrefix, state, ih (Nat.le_of_lt inPrefix)]

theorem round_eq_step (k w : Word) (s : State) : round k w s = step k w s := by
  unfold round step temp1Base temp2
  ac_rfl

private theorem state_history_succ (words coeff : Nat → Word) (initial : State) (r : Nat) :
    historyOf (state words coeff initial (r + 1)) =
      push (historyOf (state words coeff initial r)) (state words coeff initial (r + 1)).a := by
  rw [state, ← round_eq_step, ← stateOf_historyOf (state words coeff initial r),
    round_nextA, stateOf_push_a]
  simp only [historyOf_stateOf]

private theorem oldest_after_seven (words coeff : Nat → Word) (initial : State) (r : Nat) :
    (historyOf (state words coeff initial (r + 7))).x7 = (state words coeff initial r).a := by
  change (historyOf (state words coeff initial r.succ.succ.succ.succ.succ.succ.succ)).x7 = _
  simp only [state_history_succ, push]
  rfl

/-- Recover the input at index r from the preceding state and the oldest observation eight rounds later. -/
theorem word_eq_implied_eight (words coeff : Nat → Word) (initial : State) (r : Nat) :
    impliedWord (coeff r) (historyOf (state words coeff initial r))
      (historyOf (state words coeff initial (r + 8))).x7 = words r := by
  rw [oldest_after_seven words coeff initial (r + 1)]
  rw [state, ← round_eq_step, ← stateOf_historyOf (state words coeff initial r),
    round_nextA, stateOf_push_a, historyOf_stateOf, impliedWord_nextA]

private theorem foldl_ofFn_eq_state (words coeff : Nat → Word) (initial : State) (r : Nat) :
    (List.ofFn (fun (i : Fin r) => (coeff i, words i))).foldl
      (fun s kw => round kw.1 kw.2 s) initial = state words coeff initial r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [List.ofFn_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Fin.val_castSucc, Fin.val_last, ih, state]
    exact round_eq_step ..

/-- An indexed word stream and any list agreeing with its prefix give the same state. -/
theorem foldl_eq_state (ws : List Word) (words coeff : Nat → Word) (initial : State)
    (agrees : ∀ i (hi : i < ws.length), ws[i] = words i) :
    (ws.mapIdx fun i w => (coeff i, w)).foldl
      (fun s kw => round kw.1 kw.2 s) initial = state words coeff initial ws.length := by
  have paired : (ws.mapIdx fun i w => (coeff i, w)) =
      List.ofFn (fun (i : Fin ws.length) => (coeff i, words i)) := by
    apply List.ext_getElem (by simp)
    intro i _ _
    simp only [List.getElem_mapIdx, List.getElem_ofFn, agrees]
  simpa only [paired] using foldl_ofFn_eq_state words coeff initial ws.length

/-- Scheduling `n` further words after the seed computes the state after `n + 16` rounds. -/
theorem scheduledState_eq_state_add (n : Nat) (seed : Vector Word 16)
    (coeff : Nat → Word) (initial : State) :
    Schedule.scheduledState n seed coeff initial =
      state (ReferenceSchedule.word seed) coeff initial (n + 16) := by
  simpa only [Schedule.scheduledState, Schedule.rolling_length] using
    foldl_eq_state (Schedule.rolling n seed) (ReferenceSchedule.word seed) coeff initial
      (ReferenceSchedule.rolling_getElem_eq_word seed n)

/-- The indexed SHA-256 state agrees with the rolling computation at every `r ≥ 16`. -/
theorem scheduledState_eq_state (r : Nat) (seed : Vector Word 16)
    (coeff : Nat → Word) (initial : State) (hr : 16 ≤ r) :
    Schedule.scheduledState (r - 16) seed coeff initial =
      state (ReferenceSchedule.word seed) coeff initial r := by
  simpa only [Nat.sub_add_cancel hr] using
    scheduledState_eq_state_add (r - 16) seed coeff initial

end WordRecurrences.ReferenceRoundState
