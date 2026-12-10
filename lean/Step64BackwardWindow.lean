import Trajectory
import Schedule
import ReferenceSchedule
import ReferenceRoundState

namespace WordRecurrences.Step64BackwardWindow

/-- Recover W[k] from the window W[k+1] through W[k+16]. -/
def backwardWord (win : Vector Word 16) : Word :=
  win[15] - (smallSigma1 win[13] + win[8] + smallSigma0 win[0])

private def forwardWord (win : Vector Word 16) : Word :=
  smallSigma1 win[14] + win[9] + smallSigma0 win[1] + win[0]

def stepForwardWin (win : Vector Word 16) : Vector Word 16 :=
  Vector.ofFn fun i => if h : i.val < 15 then win[i.val + 1]'(by omega) else forwardWord win

def stepBackwardWin (win : Vector Word 16) : Vector Word 16 :=
  Vector.ofFn fun i =>
    if i.val = 0 then backwardWord win else win[i.val - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le ..) i.isLt)

theorem stepBackwardWin_stepForwardWin (win : Vector Word 16) :
    stepBackwardWin (stepForwardWin win) = win := by
  apply Vector.ext
  intro i hi
  by_cases h : i = 0
  · subst i
    simp [stepBackwardWin, stepForwardWin, backwardWord, forwardWord]
    let b := smallSigma1 win[14] + win[9] + smallSigma0 win[1]
    exact (congrArg (fun w : Word => w - b) (BitVec.add_comm b win[0])).trans (BitVec.add_sub_cancel ..)
  · have hs : i - 1 < 15 := by omega
    simp [stepBackwardWin, stepForwardWin, h, hs, show i - 1 + 1 = i by omega]

theorem stepForwardWin_stepBackwardWin (win : Vector Word 16) :
    stepForwardWin (stepBackwardWin win) = win := by
  apply Vector.ext
  intro i hi
  by_cases h : i = 15
  · subst i
    simp [stepBackwardWin, stepForwardWin, backwardWord, forwardWord]
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  · have hs : i < 15 := by omega
    simp [stepBackwardWin, stepForwardWin, hs]

def advanceWin : Nat → Vector Word 16 → Vector Word 16
  | 0, win => win
  | n + 1, win => stepForwardWin (advanceWin n win)

def rewindWin : Nat → Vector Word 16 → Vector Word 16
  | 0, win => win
  | n + 1, win => rewindWin n (stepBackwardWin win)

theorem rewindWin_advanceWin (n : Nat) (win : Vector Word 16) :
    rewindWin n (advanceWin n win) = win := by
  induction n generalizing win <;> simp only [advanceWin, rewindWin, stepBackwardWin_stepForwardWin, *]

theorem advanceWin_rewindWin (n : Nat) (win : Vector Word 16) :
    advanceWin n (rewindWin n win) = win := by
  induction n generalizing win <;> simp only [advanceWin, rewindWin, stepForwardWin_stepBackwardWin, *]

/-- The window of indexed schedule words starting at absolute index `start`. -/
def scheduleSlice (seed : Vector Word 16) (start : Nat) : Vector Word 16 :=
  Vector.ofFn fun i : Fin 16 => ReferenceSchedule.word seed (start + i.val)

private theorem stepForwardWin_slice (seed : Vector Word 16) (n : Nat) :
    stepForwardWin (scheduleSlice seed n) = scheduleSlice seed (n + 1) := by
  apply Vector.ext
  intro i hi
  by_cases h : i = 15
  · subst i
    simp [stepForwardWin, scheduleSlice, forwardWord]
    rw [ReferenceSchedule.word_step seed (n + 1 + 15) (by omega),
      show n + 1 + 15 - 2 = n + 14 by omega, show n + 1 + 15 - 7 = n + 9 by omega,
      show n + 1 + 15 - 15 = n + 1 by omega, show n + 1 + 15 - 16 = n by omega]
  · have hs : i < 15 := by omega
    simp [stepForwardWin, scheduleSlice, hs, Nat.add_assoc, Nat.add_comm i 1]

theorem advanceWin_eq_slice (seed : Vector Word 16) (n : Nat) :
    advanceWin n seed = Vector.ofFn (fun i : Fin 16 => ReferenceSchedule.word seed (n + i.val)) := by
  induction n with
  | succ n ih => exact (congrArg stepForwardWin ih).trans (stepForwardWin_slice seed n)
  | zero => exact Vector.ext (fun i hi => by simp [advanceWin, ReferenceSchedule.word_seed seed i hi])

theorem rewindWin_recovers_seed (seed : Vector Word 16) (n : Nat) :
    rewindWin n (Vector.ofFn fun i : Fin 16 => ReferenceSchedule.word seed (n + i.val)) = seed := by
  rw [← advanceWin_eq_slice, rewindWin_advanceWin]

theorem slice_rewindWin (start : Nat) (win : Vector Word 16) :
    scheduleSlice (rewindWin start win) start = win :=
  (advanceWin_eq_slice (rewindWin start win) start).symm.trans (advanceWin_rewindWin start win)

/-- The last sixteen words among the first `R` schedule words, for `R ≥ 16`. -/
def terminalScheduleWindow (R : Nat) (seed : Vector Word 16) : Vector Word 16 :=
  scheduleSlice seed (R - 16)

theorem rewind_terminalScheduleWindow (R : Nat) (seed : Vector Word 16) :
    rewindWin (R - 16) (terminalScheduleWindow R seed) = seed :=
  rewindWin_recovers_seed seed (R - 16)

theorem terminalScheduleWindow_rewind (R : Nat) (win : Vector Word 16) :
    terminalScheduleWindow R (rewindWin (R - 16) win) = win :=
  slice_rewindWin (R - 16) win

/-- Run `n` rounds from the supplied checkpoint using absolute schedule indices. -/
def stateFrom (words coeff : Nat → Word) (sStart : State) (start n : Nat) : State :=
  ReferenceRoundState.state (fun i => words (start + i)) (fun i => coeff (start + i)) sStart n

theorem stateFrom_eq_state_add (words coeff : Nat → Word) (initial : State) (start n : Nat) :
    stateFrom words coeff (ReferenceRoundState.state words coeff initial start) start n =
      ReferenceRoundState.state words coeff initial (start + n) := by
  induction n with
  | succ n ih =>
    rw [Nat.add_succ]
    exact congrArg (ReferenceRoundState.step (coeff (start + n)) (words (start + n))) ih
  | zero => rfl

/-- The sixteen inputs that reach the full checkpoint with the specified last words. -/
def terminalWindow (start : Nat) (coeff : Nat → Word) (sStart sEnd : State)
    (u13 u14 u15 : Word) : Vector Word 16 :=
  ⟨((make16Inputs (fun i => coeff (start + i)) sStart sEnd u13 u14 u15).map Prod.snd).toArray, rfl⟩

private theorem terminalWindow_toList (start : Nat) (coeff : Nat → Word) (sStart sEnd : State)
    (u13 u14 u15 : Word) :
    (terminalWindow start coeff sStart sEnd u13 u14 u15).toList =
      (make16Inputs (fun i => coeff (start + i)) sStart sEnd u13 u14 u15).map Prod.snd :=
  List.toList_toArray

theorem terminalWindow_boundary (start : Nat) (coeff : Nat → Word) (sStart sEnd : State)
    (u13 u14 u15 : Word) :
    let win := terminalWindow start coeff sStart sEnd u13 u14 u15
    win[13] = u13 ∧ win[14] = u14 ∧ win[15] = u15 := by
  let win := terminalWindow start coeff sStart sEnd u13 u14 u15
  have h := make16Inputs_lastWords (fun i => coeff (start + i)) sStart sEnd u13 u14 u15
  simp only [← List.getElem?_map, ← terminalWindow_toList] at h
  have hv (i : Nat) (hi : i < 16) (w : Word) (hw : win.toList[i]? = some w) : win[i] = w := by
    simpa only [List.getElem?_eq_getElem (by simpa using hi : i < win.toList.length),
      Vector.getElem_toList, Option.some.injEq] using hw
  exact ⟨hv 13 (by decide) _ h.1, hv 14 (by decide) _ h.2.1, hv 15 (by decide) _ h.2.2⟩

private theorem run_eq_foldl (s : State) (xs : List (Word × Word)) :
    run s xs = xs.foldl (fun t kw => round kw.1 kw.2 t) s := by
  induction xs generalizing s <;> simp_all only [run, List.foldl_nil, List.foldl_cons]

private theorem terminalWindow_mapIdx (start : Nat) (coeff : Nat → Word) (sStart sEnd : State)
    (u13 u14 u15 : Word) :
    (terminalWindow start coeff sStart sEnd u13 u14 u15).toList.mapIdx (fun i w => (coeff (start + i), w)) =
      make16Inputs (fun i => coeff (start + i)) sStart sEnd u13 u14 u15 := by
  apply List.ext_getElem (by simp [terminalWindow_toList])
  intro i _ hi
  let xs := make16Inputs (fun i => coeff (start + i)) sStart sEnd u13 u14 u15
  have hi' : i < (xs.map Prod.fst).length := by simpa using hi
  have hc : (xs.map Prod.fst)[i] = coeff (start + i) := by
    simp only [xs, make16Inputs_coefficients, List.getElem_map, List.getElem_range]
  simp only [List.getElem_mapIdx, terminalWindow_toList, List.getElem_map, ← hc, xs, Prod.eta]

theorem terminalWindow_hits_target (start : Nat) (coeff : Nat → Word) (sStart sEnd : State)
    (u13 u14 u15 : Word) :
    let win := terminalWindow start coeff sStart sEnd u13 u14 u15
    let seed := rewindWin start win
    stateFrom (ReferenceSchedule.word seed) coeff sStart start 16 = sEnd := by
  let win := terminalWindow start coeff sStart sEnd u13 u14 u15
  let seed := rewindWin start win
  have hs : scheduleSlice seed start = win := slice_rewindWin start win
  have agrees (i : Nat) (hi : i < win.toList.length) :
      win.toList[i] = ReferenceSchedule.word seed (start + i) := by
    have h : i < 16 := by simpa using hi
    simpa only [Vector.getElem_toList, scheduleSlice, Vector.getElem_ofFn] using
      congrArg (fun v : Vector Word 16 => v[i]) hs.symm
  have hf := ReferenceRoundState.foldl_eq_state win.toList
    (fun i => ReferenceSchedule.word seed (start + i)) (fun i => coeff (start + i)) sStart agrees
  have hr : run sStart (make16Inputs (fun i => coeff (start + i)) sStart sEnd u13 u14 u15) =
      stateFrom (ReferenceSchedule.word seed) coeff sStart start 16 := by
    simpa only [win, terminalWindow_mapIdx, ← run_eq_foldl, Vector.length_toList, stateFrom] using hf
  exact hr.symm.trans (make16Inputs_hits_target ..)

/-- Rewind a constructed window to the initial schedule seed. -/
def terminalSeed (start : Nat) (coeff : Nat → Word) (sStart sEnd : State)
    (u13 u14 u15 : Word) : Vector Word 16 :=
  rewindWin start (terminalWindow start coeff sStart sEnd u13 u14 u15)

theorem terminalSeed_boundary (start : Nat) (coeff : Nat → Word) (sStart sEnd : State)
    (u13 u14 u15 : Word) :
    let b := terminalSeed start coeff sStart sEnd u13 u14 u15
    ReferenceSchedule.word b (start + 13) = u13 ∧
      ReferenceSchedule.word b (start + 14) = u14 ∧ ReferenceSchedule.word b (start + 15) = u15 := by
  let win := terminalWindow start coeff sStart sEnd u13 u14 u15
  have hs := slice_rewindWin start win
  have hw (i : Nat) (hi : i < 16) :
      ReferenceSchedule.word (rewindWin start win) (start + i) = win[i] := by
    simpa only [scheduleSlice, Vector.getElem_ofFn] using congrArg (fun w : Vector Word 16 => w[i]) hs
  have hb := terminalWindow_boundary start coeff sStart sEnd u13 u14 u15
  exact ⟨(hw 13 (by decide)).trans hb.1, (hw 14 (by decide)).trans hb.2.1, (hw 15 (by decide)).trans hb.2.2⟩

/-- Choose round-(R-1) registers whose shift matches the requested round-R tail. -/
def tail80Checkpoint (tH tG : Word) (tFLow : BitVec 16)
    (freeA freeB freeC freeD freeH : Word) (freeFHi : BitVec 16) : State :=
  ⟨freeA, freeB, freeC, freeD, freeFHi ++ tFLow, tG, tH, freeH⟩

theorem terminalSeed_hits_tail80 (start : Nat) (coeff : Nat → Word) (sStart : State)
    (tH tG : Word) (tFLow : BitVec 16) (freeA freeB freeC freeD freeH : Word) (freeFHi : BitVec 16)
    (u13 u14 u15 : Word) :
    let sEnd := tail80Checkpoint tH tG tFLow freeA freeB freeC freeD freeH freeFHi
    let seed := terminalSeed start coeff sStart sEnd u13 u14 u15
    let sNext := stateFrom (ReferenceSchedule.word seed) coeff sStart start 17
    sNext.h = tH ∧ sNext.g = tG ∧ sNext.f.setWidth 16 = tFLow := by
  let sEnd := tail80Checkpoint tH tG tFLow freeA freeB freeC freeD freeH freeFHi
  have hs := terminalWindow_hits_target start coeff sStart sEnd u13 u14 u15
  exact ⟨congrArg State.g hs, congrArg State.f hs,
    (congrArg (fun s : State => s.e.setWidth 16) hs).trans BitVec.setWidth_append_eq_right⟩

/-- The prescribed window determines a unique seed, and its next round hits the requested tail. -/
theorem terminalWindow_hits_tail80_roundR (R : Nat) (hR : 17 ≤ R) (coeff : Nat → Word)
    (sStart : State) (tH tG : Word) (tFLow : BitVec 16)
    (freeA freeB freeC freeD freeH : Word) (freeFHi : BitVec 16) (u13 u14 u15 : Word) :
    let start := R - 17
    let sEnd := tail80Checkpoint tH tG tFLow freeA freeB freeC freeD freeH freeFHi
    let win := terminalWindow start coeff sStart sEnd u13 u14 u15
    ∃ seed : Vector Word 16, scheduleSlice seed start = win ∧
      ReferenceSchedule.word seed (R - 4) = u13 ∧
      ReferenceSchedule.word seed (R - 3) = u14 ∧ ReferenceSchedule.word seed (R - 2) = u15 ∧
      (let sNext := stateFrom (ReferenceSchedule.word seed) coeff sStart start 17
       sNext.h = tH ∧ sNext.g = tG ∧ sNext.f.setWidth 16 = tFLow) ∧
      ∀ other : Vector Word 16, scheduleSlice other start = win → other = seed := by
  let sEnd := tail80Checkpoint tH tG tFLow freeA freeB freeC freeD freeH freeFHi
  let win := terminalWindow (R - 17) coeff sStart sEnd u13 u14 u15
  have hb := terminalSeed_boundary (R - 17) coeff sStart sEnd u13 u14 u15
  have ht := terminalSeed_hits_tail80 (R - 17) coeff sStart tH tG tFLow
    freeA freeB freeC freeD freeH freeFHi u13 u14 u15
  refine ⟨rewindWin (R - 17) win, slice_rewindWin _ _, ?_, ?_, ?_, ht, ?_⟩
  · simpa only [terminalSeed, win, show R - 17 + 13 = R - 4 by omega] using hb.1
  · simpa only [terminalSeed, win, show R - 17 + 14 = R - 3 by omega] using hb.2.1
  · simpa only [terminalSeed, win, show R - 17 + 15 = R - 2 by omega] using hb.2.2
  · exact fun other h =>
      (rewindWin_recovers_seed other (R - 17)).symm.trans (congrArg (rewindWin (R - 17)) h)

/-- The observed tail and three boundary words admit distinct seeds. -/
theorem tail80_has_distinct_seeds (start : Nat) (coeff : Nat → Word) (sStart : State)
    (tH tG : Word) (tFLow : BitVec 16) (u13 u14 u15 : Word) :
    let hits := fun seed =>
      let w := ReferenceSchedule.word seed
      let sNext := stateFrom w coeff sStart start 17
      (w (start + 13) = u13 ∧ w (start + 14) = u14 ∧ w (start + 15) = u15) ∧
        sNext.h = tH ∧ sNext.g = tG ∧ sNext.f.setWidth 16 = tFLow
    ∃ x y : Vector Word 16, x ≠ y ∧ hits x ∧ hits y := by
  let endpoint (a : Word) := tail80Checkpoint tH tG tFLow a 0 0 0 0 0
  let seed (a : Word) := terminalSeed start coeff sStart (endpoint a) u13 u14 u15
  have hitEnd (a : Word) := terminalWindow_hits_target start coeff sStart (endpoint a) u13 u14 u15
  have different : seed 0 ≠ seed 1 := fun h =>
    have mid := congrArg (fun b => stateFrom (ReferenceSchedule.word b) coeff sStart start 16) h
    (by decide : (0 : Word) ≠ 1) (congrArg State.a ((hitEnd 0).symm.trans (mid.trans (hitEnd 1))))
  exact ⟨seed 0, seed 1, different,
    ⟨terminalSeed_boundary start coeff sStart (endpoint 0) u13 u14 u15,
      terminalSeed_hits_tail80 start coeff sStart tH tG tFLow 0 0 0 0 0 0 u13 u14 u15⟩,
    ⟨terminalSeed_boundary start coeff sStart (endpoint 1) u13 u14 u15,
      terminalSeed_hits_tail80 start coeff sStart tH tG tFLow 1 0 0 0 0 0 u13 u14 u15⟩⟩

theorem roundR_tail_registers (words coeff : Nat → Word) (initial : State) (R : Nat) (hR : 0 < R) :
    let prev := ReferenceRoundState.state words coeff initial (R - 1)
    let next := ReferenceRoundState.state words coeff initial R
    next.h = prev.g ∧ next.g = prev.f ∧ next.f = prev.e := by
  have hs : ReferenceRoundState.state words coeff initial R =
      ReferenceRoundState.step (coeff (R - 1)) (words (R - 1))
        (ReferenceRoundState.state words coeff initial (R - 1)) :=
    congrArg (ReferenceRoundState.state words coeff initial) (show R = (R - 1) + 1 by omega)
  exact ⟨congrArg State.h hs, congrArg State.g hs, congrArg State.f hs⟩

theorem roundR_tail80_indep_lastWord (words other coeff : Nat → Word) (initial : State)
    (R : Nat) (hR : 4 ≤ R) (agree : ∀ i, i < R - 1 → words i = other i) :
    let s := ReferenceRoundState.state words coeff initial R
    let t := ReferenceRoundState.state other coeff initial R
    s.h = t.h ∧ s.g = t.g ∧ s.f = t.f := by
  have he := ReferenceRoundState.eq_state_of_initial_and_step words coeff initial
    (ReferenceRoundState.state other coeff initial) (R - 1) rfl
    (fun i hi => by rw [ReferenceRoundState.state, agree i hi]) (R - 1) (Nat.le_refl _)
  have hs := roundR_tail_registers words coeff initial R (by omega)
  have ht := roundR_tail_registers other coeff initial R (by omega)
  exact ⟨hs.1.trans ((congrArg State.g he.symm).trans ht.1.symm),
    hs.2.1.trans ((congrArg State.f he.symm).trans ht.2.1.symm),
    hs.2.2.trans ((congrArg State.e he.symm).trans ht.2.2.symm)⟩

theorem roundR_tail96_iff_terminal_window (seed : Vector Word 16) (coeff : Nat → Word)
    (initial : State) (R : Nat) (hR : 17 ≤ R) (tH tG tF : Word) :
    let words := ReferenceSchedule.word seed
    let prev := ReferenceRoundState.state words coeff initial (R - 1)
    let next := ReferenceRoundState.state words coeff initial R
    next.h = tH ∧ next.g = tG ∧ next.f = tF ↔
      prev.g = tH ∧ prev.f = tG ∧ prev.e = tF ∧
        rewindWin (R - 17) (scheduleSlice seed (R - 17)) = seed := by
  have hs := roundR_tail_registers (ReferenceSchedule.word seed) coeff initial R (by omega)
  simp only [hs.1, hs.2.1, hs.2.2, scheduleSlice, rewindWin_recovers_seed, and_true]

theorem roundR_tail80_iff_terminal_window (seed : Vector Word 16) (coeff : Nat → Word)
    (initial : State) (R : Nat) (hR : 17 ≤ R) (tH tG : Word) (tFLow : BitVec 16) :
    let words := ReferenceSchedule.word seed
    let prev := ReferenceRoundState.state words coeff initial (R - 1)
    let next := ReferenceRoundState.state words coeff initial R
    next.h = tH ∧ next.g = tG ∧ next.f.setWidth 16 = tFLow ↔
      prev.g = tH ∧ prev.f = tG ∧ prev.e.setWidth 16 = tFLow ∧
        rewindWin (R - 17) (scheduleSlice seed (R - 17)) = seed := by
  have hs := roundR_tail_registers (ReferenceSchedule.word seed) coeff initial R (by omega)
  simp only [hs.1, hs.2.1, hs.2.2, scheduleSlice, rewindWin_recovers_seed, and_true]

theorem round64_tail80_iff_terminal_window (seed : Vector Word 16) (coeff : Nat → Word)
    (initial : State) (tH tG : Word) (tFLow : BitVec 16) :
    let words := ReferenceSchedule.word seed
    let s63 := ReferenceRoundState.state words coeff initial 63
    let s64 := ReferenceRoundState.state words coeff initial 64
    s64.h = tH ∧ s64.g = tG ∧ s64.f.setWidth 16 = tFLow ↔
      s63.g = tH ∧ s63.f = tG ∧ s63.e.setWidth 16 = tFLow ∧
        rewindWin 47 (Vector.ofFn fun i : Fin 16 => words (47 + i.val)) = seed :=
  roundR_tail80_iff_terminal_window seed coeff initial 64 (by decide) tH tG tFLow

end WordRecurrences.Step64BackwardWindow
