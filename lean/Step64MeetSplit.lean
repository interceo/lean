import Trajectory
import Schedule
import ReferenceSchedule
import ReferenceRoundState

namespace WordRecurrences.Step64MeetSplit

open ReferenceSchedule ReferenceRoundState

/-- Recover the preceding window by solving the schedule recurrence for its oldest word. -/
def backStep (w : Vector Word 16) : Vector Word 16 :=
  Vector.ofFn fun i =>
    if i.val = 0 then w[15] - (smallSigma1 w[13] + w[8] + smallSigma0 w[0])
    else w[i.val - 1]

/-- Advance the window by one schedule word. -/
def fwdStep (w : Vector Word 16) : Vector Word 16 :=
  Vector.ofFn fun i =>
    if h : i.val < 15 then w[i.val + 1]
    else smallSigma1 w[14] + w[9] + smallSigma0 w[1] + w[0]

def seedOfMid : Nat → Vector Word 16 → Vector Word 16
  | 0, w => w
  | m + 1, w => seedOfMid m (backStep w)

def midOfSeed : Nat → Vector Word 16 → Vector Word 16
  | 0, w => w
  | m + 1, w => fwdStep (midOfSeed m w)

theorem backStep_fwdStep (w : Vector Word 16) : backStep (fwdStep w) = w := by
  apply Vector.ext
  intro i hi
  by_cases h : i = 0
  · simp only [backStep, fwdStep, Vector.getElem_ofFn, h, ite_true, Nat.reduceLT, dite_true, dite_false,
      Nat.reduceAdd]
    rw [BitVec.add_comm _ w[0], BitVec.add_sub_cancel]
  · simp only [backStep, fwdStep, Vector.getElem_ofFn, ite_eq_right h,
      dite_eq_left (show i - 1 < 15 by omega), show i - 1 + 1 = i by omega]

theorem fwdStep_backStep (w : Vector Word 16) : fwdStep (backStep w) = w := by
  apply Vector.ext
  intro i hi
  by_cases h : i < 15
  · simp only [fwdStep, backStep, Vector.getElem_ofFn, dite_eq_left h,
      ite_eq_right (show i + 1 ≠ 0 by omega), Nat.add_sub_cancel]
  · simp only [fwdStep, backStep, Vector.getElem_ofFn, show i = 15 by omega,
      Nat.lt_irrefl, dite_false, Nat.reduceSub, reduceCtorEq, ite_false, ite_true]
    rw [BitVec.add_comm, BitVec.sub_add_cancel]

theorem seedOfMid_midOfSeed (m : Nat) (seed : Vector Word 16) :
    seedOfMid m (midOfSeed m seed) = seed := by
  induction m <;> simp only [seedOfMid, midOfSeed, backStep_fwdStep, *]

theorem midOfSeed_seedOfMid (m : Nat) (midWin : Vector Word 16) :
    midOfSeed m (seedOfMid m midWin) = midWin := by
  induction m generalizing midWin <;> simp only [seedOfMid, midOfSeed, fwdStep_backStep, *]

theorem midOfSeed_getElem (m : Nat) (seed : Vector Word 16) (i : Nat) (hi : i < 16) :
    (midOfSeed m seed)[i] = word seed (m + i) := by
  induction m generalizing i with
  | zero => simpa only [midOfSeed, Nat.zero_add] using (word_seed seed i hi).symm
  | succ m ih =>
    by_cases h : i < 15
    · simpa only [midOfSeed, fwdStep, Vector.getElem_ofFn, dite_eq_left h,
        show m + 1 + i = m + (i + 1) by omega] using ih (i + 1) (by omega)
    · have hlast : i = 15 := by omega
      simp only [midOfSeed, fwdStep, Vector.getElem_ofFn, hlast, Nat.lt_irrefl, dite_false, ih,
        Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]
      simpa only [show m + 16 - 2 = m + 14 by omega, show m + 16 - 7 = m + 9 by omega,
        show m + 16 - 15 = m + 1 by omega, Nat.add_sub_cancel] using
        (word_step seed (m + 16) (by omega)).symm

theorem word_seedOfMid_at_mid (m : Nat) (midWin : Vector Word 16) (i : Fin 16) :
    word (seedOfMid m midWin) (m + i.val) = midWin[i] := by
  exact (midOfSeed_getElem m (seedOfMid m midWin) i.val i.isLt).symm.trans
    (congrArg (fun w : Vector Word 16 => w[i.val]) (midOfSeed_seedOfMid m midWin))

def Tail96 (s : State) (tH tG tF : Word) : Prop :=
  s.h = tH ∧ s.g = tG ∧ s.f = tF

def Tail80 (s : State) (tH tG : Word) (tFLow : BitVec 16) : Prop :=
  s.h = tH ∧ s.g = tG ∧ s.f.setWidth 16 = tFLow

def withBoundary (seed : Vector Word 16) (low : BitVec 8) (w14 w15 : Word)
    (p : Prop) : Prop :=
  seed[13].setWidth 8 = low ∧ seed[14] = w14 ∧ seed[15] = w15 ∧ p

def MidSplit96 (R m : Nat) (coeff : Nat → Word) (initial : State) (low : BitVec 8)
    (w14 w15 tH tG tF : Word) : Prop :=
  ∃ (midWin : Vector Word 16) (sMid : State),
    let seed := seedOfMid m midWin
    withBoundary seed low w14 w15
      (state (word seed) coeff initial m = sMid ∧
        ∃ a b c d h : Word, sMid = rewind (word seed) coeff m (R - 1 - m) ⟨a, b, c, d, tF, tG, tH, h⟩)

def MidSplit80 (R m : Nat) (coeff : Nat → Word) (initial : State) (low : BitVec 8)
    (w14 w15 tH tG : Word) (tFLow : BitVec 16) : Prop :=
  ∃ (midWin : Vector Word 16) (sMid : State),
    let seed := seedOfMid m midWin
    withBoundary seed low w14 w15
      (state (word seed) coeff initial m = sMid ∧
        ∃ a b c d e h : Word, e.setWidth 16 = tFLow ∧
          sMid = rewind (word seed) coeff m (R - 1 - m) ⟨a, b, c, d, e, tG, tH, h⟩)

private theorem tail96_step_iff (s : State) (k w tH tG tF : Word) :
    Tail96 (step k w s) tH tG tF ↔ ∃ a b c d h : Word, s = ⟨a, b, c, d, tF, tG, tH, h⟩ := by
  constructor
  · rintro ⟨hh, hg, hf⟩
    exact ⟨s.a, s.b, s.c, s.d, s.h,
      (show s.g = tH from hh) ▸ (show s.f = tG from hg) ▸ (show s.e = tF from hf) ▸ rfl⟩
  · rintro ⟨a, b, c, d, h, rfl⟩
    exact ⟨rfl, rfl, rfl⟩

private theorem tail96_iff_rewind (R m : Nat) (hR : 0 < R) (hm : m ≤ R - 1)
    (words coeff : Nat → Word) (initial : State) (tH tG tF : Word) :
    Tail96 (state words coeff initial R) tH tG tF ↔
      ∃ a b c d h : Word,
        state words coeff initial m = rewind words coeff m (R - 1 - m) ⟨a, b, c, d, tF, tG, tH, h⟩ := by
  have hlast : R - 1 + 1 = R := by omega
  have hs : state words coeff initial R =
      step (coeff (R - 1)) (words (R - 1)) (state words coeff initial (R - 1)) :=
    (congrArg (state words coeff initial) hlast.symm).trans rfl
  have checkpoint (prior : State) : state words coeff initial (R - 1) = prior ↔
      state words coeff initial m = rewind words coeff m (R - 1 - m) prior := by
    simpa only [show m + (R - 1 - m) = R - 1 by omega] using
      state_add_eq_iff words coeff initial prior m (R - 1 - m)
  simp only [hs, tail96_step_iff, checkpoint]

theorem roundR_tail96_iff_midSplit (R m : Nat) (hR : 16 ≤ R) (hm : m ≤ R - 1)
    (coeff : Nat → Word) (initial : State) (low : BitVec 8) (w14 w15 tH tG tF : Word) :
    (∃ seed : Vector Word 16, withBoundary seed low w14 w15
      (Tail96 (state (word seed) coeff initial R) tH tG tF)) ↔
    MidSplit96 R m coeff initial low w14 w15 tH tG tF := by
  constructor
  · rintro ⟨seed, hl, h14, h15, ht⟩
    refine ⟨midOfSeed m seed, state (word (seedOfMid m (midOfSeed m seed))) coeff initial m, ?_⟩
    rw [seedOfMid_midOfSeed]
    exact ⟨hl, h14, h15, rfl,
      (tail96_iff_rewind R m (by omega) hm (word seed) coeff initial tH tG tF).mp ht⟩
  · rintro ⟨midWin, sMid, hl, h14, h15, hs, a, b, c, d, h, hh⟩
    exact ⟨seedOfMid m midWin, hl, h14, h15,
      (tail96_iff_rewind R m (by omega) hm _ coeff initial tH tG tF).mpr
        ⟨a, b, c, d, h, hs.trans hh⟩⟩

theorem roundR_tail80_iff_midSplit (R m : Nat) (hR : 16 ≤ R) (hm : m ≤ R - 1)
    (coeff : Nat → Word) (initial : State) (low : BitVec 8) (w14 w15 tH tG : Word)
    (tFLow : BitVec 16) :
    (∃ seed : Vector Word 16, withBoundary seed low w14 w15
      (Tail80 (state (word seed) coeff initial R) tH tG tFLow)) ↔
    MidSplit80 R m coeff initial low w14 w15 tH tG tFLow := by
  constructor
  · rintro ⟨seed, hl, h14, h15, htH, htG, hlow⟩
    obtain ⟨midWin, sMid, h₁, h₂, h₃, hs, a, b, c, d, h, hh⟩ :=
      (roundR_tail96_iff_midSplit R m hR hm coeff initial low w14 w15 tH tG
        (state (word seed) coeff initial R).f).mp ⟨seed, hl, h14, h15, htH, htG, rfl⟩
    exact ⟨midWin, sMid, h₁, h₂, h₃, hs, a, b, c, d, _, h, hlow, hh⟩
  · rintro ⟨midWin, sMid, hl, h14, h15, hs, a, b, c, d, e, h, hlow, hh⟩
    obtain ⟨seed, h₁, h₂, h₃, htH, htG, hf⟩ :=
      (roundR_tail96_iff_midSplit R m hR hm coeff initial low w14 w15 tH tG e).mpr
        ⟨midWin, sMid, hl, h14, h15, hs, a, b, c, d, h, hh⟩
    exact ⟨seed, h₁, h₂, h₃, htH, htG, hf ▸ hlow⟩

theorem round64_tail96_iff_split32 (coeff : Nat → Word) (initial : State) (low : BitVec 8)
    (w14 w15 tH tG tF : Word) :
    (∃ seed : Vector Word 16, withBoundary seed low w14 w15
      (Tail96 (state (word seed) coeff initial 64) tH tG tF)) ↔
    MidSplit96 64 32 coeff initial low w14 w15 tH tG tF :=
  roundR_tail96_iff_midSplit 64 32 (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    coeff initial low w14 w15 tH tG tF

theorem round64_tail80_iff_split32 (coeff : Nat → Word) (initial : State) (low : BitVec 8)
    (w14 w15 tH tG : Word) (tFLow : BitVec 16) :
    (∃ seed : Vector Word 16, withBoundary seed low w14 w15
      (Tail80 (state (word seed) coeff initial 64) tH tG tFLow)) ↔
    MidSplit80 64 32 coeff initial low w14 w15 tH tG tFLow :=
  roundR_tail80_iff_midSplit 64 32 (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    coeff initial low w14 w15 tH tG tFLow

theorem round64_tail96_iff_split21 (coeff : Nat → Word) (initial : State) (low : BitVec 8)
    (w14 w15 tH tG tF : Word) :
    (∃ seed : Vector Word 16, withBoundary seed low w14 w15
      (Tail96 (state (word seed) coeff initial 64) tH tG tF)) ↔
    MidSplit96 64 21 coeff initial low w14 w15 tH tG tF :=
  roundR_tail96_iff_midSplit 64 21 (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    coeff initial low w14 w15 tH tG tF

theorem round64_tail80_iff_split21 (coeff : Nat → Word) (initial : State) (low : BitVec 8)
    (w14 w15 tH tG : Word) (tFLow : BitVec 16) :
    (∃ seed : Vector Word 16, withBoundary seed low w14 w15
      (Tail80 (state (word seed) coeff initial 64) tH tG tFLow)) ↔
    MidSplit80 64 21 coeff initial low w14 w15 tH tG tFLow :=
  roundR_tail80_iff_midSplit 64 21 (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    coeff initial low w14 w15 tH tG tFLow

/-- The first eight words are free. The remaining eight are fixed. -/
def sparseSeed (u : Vector Word 8) (c8 c15 : Word) : Vector Word 16 :=
  #v[u[0], u[1], u[2], u[3], u[4], u[5], u[6], u[7], c8, 0, 0, 0, 0, 0, 0, c15]

theorem sparse_word16 (u : Vector Word 8) (c8 c15 : Word) :
    word (sparseSeed u c8 c15) 16 = smallSigma1 0 + 0#32 + smallSigma0 u[1] + u[0] := by
  simp (disch := decide) only [word_step, word_seed, Nat.reduceSub]
  rfl

theorem sparse_word16_simplified (u : Vector Word 8) (c8 c15 : Word) :
    word (sparseSeed u c8 c15) 16 = smallSigma0 u[1] + u[0] := by
  simp only [sparse_word16, show smallSigma1 0 = 0#32 by decide, BitVec.zero_add]

theorem sparse_word17 (u : Vector Word 8) (c8 c15 : Word) :
    word (sparseSeed u c8 c15) 17 = smallSigma1 c15 + smallSigma0 u[2] + u[1] := by
  simp (disch := decide) only [word_step, word_seed, Nat.reduceSub]
  exact congrArg (fun x => x + smallSigma0 u[2] + u[1]) (BitVec.add_zero (smallSigma1 c15))

theorem sparse_word18 (u : Vector Word 8) (c8 c15 : Word) :
    word (sparseSeed u c8 c15) 18 =
      smallSigma1 (word (sparseSeed u c8 c15) 16) + smallSigma0 u[3] + u[2] := by
  simp (disch := decide) only [word_step _ 18 (by decide), word_seed, Nat.reduceSub]
  exact congrArg (fun x => x + smallSigma0 u[3] + u[2]) (BitVec.add_zero _)

def sparseEncode16 (coeff : Nat → Word) (initial : State) (c8 c15 : Word)
    (u : Vector Word 8) : State :=
  state (word (sparseSeed u c8 c15)) coeff initial 16

private def fixedTail (c8 c15 : Word) (i : Nat) : Word :=
  if i = 8 then c8 else if i = 15 then c15 else 0

private def first8Coeffs (coeff : Nat → Word) : History :=
  ⟨coeff 7, coeff 6, coeff 5, coeff 4, coeff 3, coeff 2, coeff 1, coeff 0⟩

private def implied8 (coeff : Nat → Word) (initial target : State) : List (Word × Word) :=
  impliedInputs (historyOf initial) (suffix (first8Coeffs coeff) (historyOf target))

private def pack8 (inputs : List (Word × Word)) (hlen : inputs.length = 8) : Vector Word 8 :=
  ⟨(inputs.map Prod.snd).toArray, by simp [hlen]⟩

def sparseDecode16 (coeff : Nat → Word) (initial : State) (c8 c15 : Word)
    (target16 : State) : Vector Word 8 :=
  let s8 := rewind (fixedTail c8 c15) coeff 8 8 target16
  pack8 (implied8 coeff initial s8) rfl

private def prefixInputs (coeff : Nat → Word) (u : Vector Word 8) : List (Word × Word) :=
  [(coeff 0, u[0]), (coeff 1, u[1]), (coeff 2, u[2]), (coeff 3, u[3]),
    (coeff 4, u[4]), (coeff 5, u[5]), (coeff 6, u[6]), (coeff 7, u[7])]

private theorem prefixInputs_pack8 (coeff : Nat → Word) (inputs : List (Word × Word))
    (hlen : inputs.length = 8) (hc : inputs.map Prod.fst = (List.range 8).map coeff) :
    prefixInputs coeff (pack8 inputs hlen) = inputs := by
  change List.ofFn (fun i : Fin 8 => (coeff i.val, (pack8 inputs hlen)[i.val])) = inputs
  apply List.ext_getElem (by simp [hlen])
  intro i hi hj
  have hf := congrArg (fun ws : List Word => ws[i]?) hc
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj,
    List.getElem?_range (hlen ▸ hj), Option.map_some, Option.some.injEq] at hf
  simpa only [List.getElem_ofFn, pack8, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_map] using (Prod.ext hf.symm rfl : (coeff i, inputs[i].2) = inputs[i])

private theorem pack8_prefixInputs (coeff : Nat → Word) (u : Vector Word 8) :
    pack8 (prefixInputs coeff u) (by simp [prefixInputs]) = u := by
  rw [← Vector.toList_inj]
  change (List.ofFn (fun i : Fin 8 => u[i.val])) = u.toList
  exact List.ext_getElem (by simp) (fun _ _ _ => by
    simp only [List.getElem_ofFn, Vector.getElem_toList])

private theorem run_prefixInputs (coeff : Nat → Word) (initial : State)
    (u : Vector Word 8) (c8 c15 : Word) :
    run initial (prefixInputs coeff u) = state (word (sparseSeed u c8 c15)) coeff initial 8 := by
  simp (disch := decide) only [prefixInputs, run, round_eq_step, state, word_seed]
  rfl

private theorem implied8_run_prefixInputs (coeff : Nat → Word) (initial : State)
    (u : Vector Word 8) :
    implied8 coeff initial (run initial (prefixInputs coeff u)) = prefixInputs coeff u := by
  let h := historyOf initial
  have hs : suffix (first8Coeffs coeff)
        (historyOf (run (stateOf h) (prefixInputs coeff u))) =
      observedSteps (stateOf h) (prefixInputs coeff u) := by
    simp only [prefixInputs, run, observedSteps, round_nextA, historyOf_stateOf,
      first8Coeffs, suffix, push]
    rfl
  exact (congrArg (impliedInputs h) (by simpa only [h, stateOf_historyOf] using hs)).trans
    (by simpa only [h, stateOf_historyOf] using impliedInputs_observedSteps h (prefixInputs coeff u))

private theorem rewind_sparse_tail (coeff : Nat → Word) (u : Vector Word 8) (c8 c15 : Word)
    (target16 : State) :
    rewind (word (sparseSeed u c8 c15)) coeff 8 8 target16 =
      rewind (fixedTail c8 c15) coeff 8 8 target16 := by
  simp (disch := decide) only [rewind, Nat.reduceAdd, word_seed]
  rfl

theorem sparseEncode16_decode16 (coeff : Nat → Word) (initial : State) (c8 c15 : Word)
    (target16 : State) :
    sparseEncode16 coeff initial c8 c15 (sparseDecode16 coeff initial c8 c15 target16) =
      target16 := by
  let s8 := rewind (fixedTail c8 c15) coeff 8 8 target16
  let u := pack8 (implied8 coeff initial s8) rfl
  apply (state_add_eq_iff (word (sparseSeed u c8 c15)) coeff initial target16 8 8).mpr
  rw [rewind_sparse_tail, ← run_prefixInputs,
    show prefixInputs coeff u = implied8 coeff initial s8 from prefixInputs_pack8 coeff _ rfl rfl]
  exact run_to_target initial s8 [] (first8Coeffs coeff)

theorem sparseDecode16_encode16 (coeff : Nat → Word) (initial : State) (c8 c15 : Word)
    (u : Vector Word 8) :
    sparseDecode16 coeff initial c8 c15 (sparseEncode16 coeff initial c8 c15 u) = u := by
  let target := sparseEncode16 coeff initial c8 c15 u
  have hs : state (word (sparseSeed u c8 c15)) coeff initial 8 =
      rewind (word (sparseSeed u c8 c15)) coeff 8 8 target :=
    (state_add_eq_iff _ _ _ target 8 8).mp rfl
  rw [← Vector.toList_inj]
  change (implied8 coeff initial (rewind (fixedTail c8 c15) coeff 8 8 target)).map Prod.snd = u.toList
  rw [← rewind_sparse_tail coeff u c8 c15, ← hs, ← run_prefixInputs,
    implied8_run_prefixInputs]
  exact congrArg Vector.toList (pack8_prefixInputs coeff u)

theorem sparse_step16_bijective (coeff : Nat → Word) (initial : State) (c8 c15 : Word) :
    Function.Injective (sparseEncode16 coeff initial c8 c15) ∧
      Function.Surjective (sparseEncode16 coeff initial c8 c15) := by
  exact ⟨fun _ _ h => (sparseDecode16_encode16 coeff initial c8 c15 _).symm.trans
      ((congrArg (sparseDecode16 coeff initial c8 c15) h).trans (sparseDecode16_encode16 coeff initial c8 c15 _)),
    fun target => ⟨_, sparseEncode16_decode16 coeff initial c8 c15 target⟩⟩

theorem sparseEncode16_eq_iff_decode16 (coeff : Nat → Word) (initial target16 : State)
    (c8 c15 : Word) (u : Vector Word 8) :
    sparseEncode16 coeff initial c8 c15 u = target16 ↔
      u = sparseDecode16 coeff initial c8 c15 target16 := by
  exact ⟨fun h => (sparseDecode16_encode16 coeff initial c8 c15 u).symm.trans
      (congrArg (sparseDecode16 coeff initial c8 c15) h),
    fun h => h.symm ▸ sparseEncode16_decode16 coeff initial c8 c15 target16⟩

def stateToVec8 (s : State) : Vector Word 8 :=
  #v[s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h]

/-- Feed the translated inner state into the free words of the sparse outer block. -/
def twoPassState (R1 R2 : Nat) (coeff : Nat → Word) (initial : State)
    (innerSeed : Vector Word 16) (c8 c15 : Word) : State :=
  let u := stateToVec8 (translateState (state (word innerSeed) coeff initial R1) initial)
  state (word (sparseSeed u c8 c15)) coeff initial R2

theorem twoPass_tail80_iff_outer (R1 R2 : Nat) (coeff : Nat → Word) (initial : State)
    (innerSeed : Vector Word 16) (c8 c15 tH tG : Word) (tFLow : BitVec 16) :
    Tail80 (twoPassState R1 R2 coeff initial innerSeed c8 c15) tH tG tFLow ↔
      ∃ u : Vector Word 8,
        u = stateToVec8 (translateState (state (word innerSeed) coeff initial R1) initial) ∧
        Tail80 (state (word (sparseSeed u c8 c15)) coeff initial R2) tH tG tFLow := by
  exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, rfl, h⟩ => h⟩

theorem twoPass_step16_eq_iff_decode16 (R1 : Nat) (coeff : Nat → Word) (initial target16 : State)
    (innerSeed : Vector Word 16) (c8 c15 : Word) :
    twoPassState R1 16 coeff initial innerSeed c8 c15 = target16 ↔
      stateToVec8 (translateState (state (word innerSeed) coeff initial R1) initial) =
        sparseDecode16 coeff initial c8 c15 target16 := by
  exact sparseEncode16_eq_iff_decode16 coeff initial target16 c8 c15 _

end WordRecurrences.Step64MeetSplit
