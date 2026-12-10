import Trajectory

namespace WordRecurrences.Schedule

private def nextWord (window : List Word) : Word :=
  scheduleWord (window.getD 14 0) (window.getD 9 0) (window.getD 1 0) (window.getD 0 0)

/-- Extend the list by reading the last 16 words at each step. -/
def extend : Nat → List Word → List Word
  | 0, words => words
  | n + 1, words =>
    extend n (words ++ [nextWord (words.drop (words.length - 16))])

private def generate : Nat → List Word → List Word
  | 0, _ => []
  | n + 1, window =>
    let next := nextWord window
    next :: generate n (window.tail ++ [next])

/-- Read the additive schedule residuals of a supplied suffix. -/
def residuals (window : List Word) : List Word → List Word
  | [] => []
  | w :: ws => (w - nextWord window) :: residuals (window.tail ++ [w]) ws

/-- Recover a suffix from the same window and its additive residuals. -/
def fromResiduals (window : List Word) : List Word → List Word
  | [] => []
  | d :: ds =>
    let w := d + nextWord window
    w :: fromResiduals (window.tail ++ [w]) ds

theorem residuals_fromResiduals (window ds : List Word) :
    residuals window (fromResiduals window ds) = ds := by
  induction ds generalizing window with
  | nil => rfl
  | cons d ds ih => simp [fromResiduals, residuals, ih, BitVec.add_sub_cancel]

theorem fromResiduals_residuals (window ws : List Word) :
    fromResiduals window (residuals window ws) = ws := by
  induction ws generalizing window with
  | nil => rfl
  | cons w ws ih => simp [fromResiduals, residuals, ih, BitVec.sub_add_cancel]

theorem residuals_append (window pre suffix : List Word) :
    residuals window (pre ++ suffix) =
      residuals window pre ++
        residuals (pre.foldl (fun w x => w.tail ++ [x]) window) suffix := by
  induction pre generalizing window with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, residuals, List.foldl_cons, ih]

/-- Extend a 16-word seed using a rolling window. -/
def rolling (n : Nat) (seed : Vector Word 16) : List Word :=
  seed.toList ++ generate n seed.toList

private theorem fromResiduals_zero (n : Nat) (window : List Word) :
    fromResiduals window (List.replicate n 0) = generate n window := by
  induction n generalizing window with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ, fromResiduals, generate]
    exact ih _

theorem residuals_zero_iff_rolling (seed : Vector Word 16) (suffix : List Word) (n : Nat) :
    residuals seed.toList suffix = List.replicate n 0 ↔
      seed.toList ++ suffix = rolling n seed := by
  simp only [rolling, List.append_cancel_left_eq, ← fromResiduals_zero]
  constructor
  · intro h
    rw [← h, fromResiduals_residuals]
  · intro h
    rw [h, residuals_fromResiduals]

private theorem extend_append (n : Nat) (pre window : List Word) (h : window.length = 16) :
    extend n (pre ++ window) = pre ++ window ++ generate n window := by
  induction n generalizing pre window with
  | zero => simp [extend, generate]
  | succ n ih =>
    cases window with
    | nil => simp at h
    | cons first rest =>
      rw [extend, generate, List.drop_left' (by simp [← h])]
      have hnext : (rest ++ [nextWord (first :: rest)]).length = 16 := by
        simpa using h
      simpa [List.append_assoc] using ih (pre ++ [first]) (rest ++ [nextWord (first :: rest)]) hnext

theorem rolling_eq_extend (n : Nat) (seed : Vector Word 16) :
    rolling n seed = extend n seed.toList := by
  simpa [rolling] using (extend_append n [] seed.toList (by simp)).symm

private theorem length_extend (n : Nat) (words : List Word) :
    (extend n words).length = words.length + n := by
  induction n generalizing words with
  | zero => rfl
  | succ n ih => simp [extend, ih, Nat.add_assoc, Nat.add_comm]

private theorem extend_succ_last (n : Nat) (words : List Word) :
    let prior := extend n words
    extend (n + 1) words = prior ++ [nextWord (prior.drop (prior.length - 16))] := by
  induction n generalizing words with
  | zero => rfl
  | succ n ih => exact ih _

theorem rolling_length (n : Nat) (seed : Vector Word 16) :
    (rolling n seed).length = n + 16 := by
  simp [rolling_eq_extend, length_extend, Nat.add_comm]

private theorem getD_append_left (xs ys : List Word) (i : Nat) (hi : i < xs.length) :
    (xs ++ ys).getD i 0 = xs.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem rolling_step (n : Nat) (seed : Vector Word 16) (i : Nat) (hi : i < n) :
    let words := rolling n seed
    words.getD (i + 16) 0 =
      scheduleWord (words.getD (i + 14) 0) (words.getD (i + 9) 0)
        (words.getD (i + 1) 0) (words.getD i 0) := by
  rw [rolling_eq_extend]
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases earlier : i < n
    · rw [extend_succ_last]
      have hlen : (extend n seed.toList).length = n + 16 := by
        simpa [Nat.add_comm] using length_extend n seed.toList
      dsimp only
      rw [getD_append_left _ _ (i + 16) (by omega),
        getD_append_left _ _ (i + 14) (by omega),
        getD_append_left _ _ (i + 9) (by omega),
        getD_append_left _ _ (i + 1) (by omega),
        getD_append_left _ _ i (by omega)]
      exact ih earlier
    · obtain rfl : i = n := by omega
      rw [extend_succ_last]
      have hlen : (extend i seed.toList).length = i + 16 := by
        simpa [Nat.add_comm] using length_extend i seed.toList
      have h14 := getD_append_left (extend i seed.toList) [nextWord ((extend i seed.toList).drop ((extend i seed.toList).length - 16))] (i + 14) (by omega)
      have h9 := getD_append_left (extend i seed.toList) [nextWord ((extend i seed.toList).drop ((extend i seed.toList).length - 16))] (i + 9) (by omega)
      have h1 := getD_append_left (extend i seed.toList) [nextWord ((extend i seed.toList).drop ((extend i seed.toList).length - 16))] (i + 1) (by omega)
      have h0 := getD_append_left (extend i seed.toList) [nextWord ((extend i seed.toList).drop ((extend i seed.toList).length - 16))] i (by omega)
      dsimp only
      rw [h14, h9, h1, h0]
      have hlast (xs : List Word) (x : Word) : (xs ++ [x]).getD xs.length 0 = x := by
        simp [List.getD_eq_getElem?_getD]
      rw [← hlen, hlast]
      simp only [nextWord, hlen, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
        List.getElem?_drop, Nat.add_zero]

/-- State after the seed and n further scheduled words, with zero-based coefficients. -/
def scheduledState (n : Nat) (seed : Vector Word 16) (coeff : Nat → Word) (initial : State) : State :=
  ((rolling n seed).mapIdx fun i w => (coeff i, w)).foldl (fun s kw => round kw.1 kw.2 s) initial

theorem scheduledState_succ (n : Nat) (seed : Vector Word 16) (coeff : Nat → Word) (initial : State) :
    let ws := rolling n seed
    scheduledState (n+1) seed coeff initial = round (coeff (n+16))
      (scheduleWord (ws.getD (n+14) 0) (ws.getD (n+9) 0) (ws.getD (n+1) 0) (ws.getD n 0))
      (scheduledState n seed coeff initial) := by
  dsimp only
  have append := extend_succ_last n seed.toList
  rw [← rolling_eq_extend, ← rolling_eq_extend] at append
  simp only [scheduledState, append, List.mapIdx_append, List.mapIdx_singleton,
    List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.zero_add, rolling_length,
    nextWord, Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero]

theorem scheduledState_round23 (seed : Vector Word 16) (coeff : Nat → Word) (initial : State) :
    let ws := rolling 6 seed
    scheduledState 7 seed coeff initial = round (coeff 22)
      (scheduleWord (ws.getD 20 0) (ws.getD 15 0) (ws.getD 7 0) (ws.getD 6 0))
      (scheduledState 6 seed coeff initial) :=
  scheduledState_succ 6 seed coeff initial

private theorem rolling_prefix (n extra : Nat) (seed : Vector Word 16) :
    ∃ tail, rolling (n + extra) seed = rolling n seed ++ tail := by
  induction extra with
  | zero => exact ⟨[], by simp⟩
  | succ extra ih =>
    obtain ⟨tail, ht⟩ := ih
    have step := extend_succ_last (n + extra) seed.toList
    rw [← rolling_eq_extend, ← rolling_eq_extend] at step
    rw [Nat.add_succ, step, ht]
    exact ⟨_, List.append_assoc ..⟩

/-- Continue from a saved state using the suffix of the same block schedule. -/
theorem scheduledState_continue (n extra : Nat) (seed : Vector Word 16)
    (coeff : Nat → Word) (initial : State) :
    let tail := (rolling (n + extra) seed).drop (n + 16)
    scheduledState (n + extra) seed coeff initial =
      (tail.mapIdx fun i w => (coeff (i + (n + 16)), w)).foldl
        (fun s kw => round kw.1 kw.2 s) (scheduledState n seed coeff initial) := by
  obtain ⟨tail, ht⟩ := rolling_prefix n extra seed
  have hd : (rolling (n + extra) seed).drop (n + 16) = tail := by
    rw [ht, ← rolling_length n seed, List.drop_left]
  dsimp only
  rw [hd]
  simp only [scheduledState, ht, List.mapIdx_append, List.foldl_append, rolling_length]

private theorem extend_add (n extra : Nat) (words : List Word) :
    extend (n + extra) words = extend extra (extend n words) := by
  induction n generalizing words with
  | zero => simp [extend]
  | succ n ih =>
    simpa only [Nat.succ_add, extend] using
      ih (words ++ [nextWord (words.drop (words.length - 16))])

private theorem rolling_restart_of_split (n extra : Nat) (seed window : Vector Word 16)
    (pre : List Word) (checkpoint : rolling n seed = pre ++ window.toList) :
    rolling (n + extra) seed = pre ++ rolling extra window := by
  rw [rolling_eq_extend, extend_add, ← rolling_eq_extend, checkpoint,
    extend_append extra pre window.toList (by simp)]
  simp only [rolling, List.append_assoc]

/-- The final 16 words of the schedule after generating `n` words. -/
def rollingCheckpoint (n : Nat) (seed : Vector Word 16) : Vector Word 16 :=
  ⟨((rolling n seed).drop n).toArray, by simp [rolling_length]⟩

/-- Restart the schedule at its final 16-word window for any number of further rounds. -/
theorem rolling_restart (n extra : Nat) (seed : Vector Word 16) :
    rolling (n + extra) seed =
      (rolling n seed).take n ++ rolling extra (rollingCheckpoint n seed) := by
  apply rolling_restart_of_split
  simp [rollingCheckpoint]

end WordRecurrences.Schedule
