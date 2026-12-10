import Schedule
import ReferenceRoundState
import Meet21
import Trajectory21Complete
import Step21Measures

namespace WordRecurrences.Step22Measures

open Schedule21

/-- The first fourteen observations precede the eight observations in the final history. -/
def inputs22 (coeff : Nat → Word) (initial target : History) (early : Vector Word 14) :
    List (Word × Word) :=
  impliedInputs initial
    ([(coeff 0, early[0]), (coeff 1, early[1]), (coeff 2, early[2]), (coeff 3, early[3]),
      (coeff 4, early[4]), (coeff 5, early[5]), (coeff 6, early[6]), (coeff 7, early[7]),
      (coeff 8, early[8]), (coeff 9, early[9]), (coeff 10, early[10]), (coeff 11, early[11]),
      (coeff 12, early[12]), (coeff 13, early[13])] ++
      suffix ⟨coeff 21, coeff 20, coeff 19, coeff 18, coeff 17, coeff 16, coeff 15, coeff 14⟩ target)

def word22 (coeff : Nat → Word) (initial target : History) (early : Vector Word 14)
    (i : Nat) : Word :=
  ((inputs22 coeff initial target early).map Prod.snd).getD i 0

def block22 (coeff : Nat → Word) (initial target : History) (early : Vector Word 14) :
    Vector Word 16 :=
  Vector.ofFn fun i => word22 coeff initial target early i.val

private def scheduleEquations (w : Nat → Word) : Prop :=
  scheduleWord (w 14) (w 9) (w 1) (w 0) = w 16 ∧
  scheduleWord (w 15) (w 10) (w 2) (w 1) = w 17 ∧
  scheduleWord (w 16) (w 11) (w 3) (w 2) = w 18 ∧
  scheduleWord (w 17) (w 12) (w 4) (w 3) = w 19 ∧
  scheduleWord (w 18) (w 13) (w 5) (w 4) = w 20 ∧
  scheduleWord (w 19) (w 14) (w 6) (w 5) = w 21

def valid22 (coeff : Nat → Word) (initial target : History) (early : Vector Word 14)
    (low : BitVec 8) (w14 w15 : Word) : Prop :=
  let w := word22 coeff initial target early
  (w 13).setWidth 8 = low ∧ w 14 = w14 ∧ w 15 = w15 ∧ scheduleEquations w

instance (coeff : Nat → Word) (initial target : History) (early : Vector Word 14)
    (low : BitVec 8) (w14 w15 : Word) : Decidable (valid22 coeff initial target early low w14 w15) := by
  unfold valid22 scheduleEquations
  infer_instance

theorem inputs22_hits_target (coeff : Nat → Word) (initial target : History)
    (early : Vector Word 14) :
    run (stateOf initial) (inputs22 coeff initial target early) = stateOf target := by
  simp only [inputs22, run_impliedInputs, runHistory_suffix]

private theorem inputs22_coefficients (coeff : Nat → Word) (initial target : History)
    (early : Vector Word 14) :
    (inputs22 coeff initial target early).map Prod.fst = (List.range 22).map coeff := by rfl

private theorem inputs22_length (coeff : Nat → Word) (initial target : History)
    (early : Vector Word 14) : (inputs22 coeff initial target early).length = 22 := by
  simpa using congrArg List.length (inputs22_coefficients coeff initial target early)

private def readWords (n : Nat) (words : List Word) : Vector Word n :=
  Vector.ofFn fun i => words.getD i.val 0

def trajectoryEarly22 (steps : List (Word × Word)) : Vector Word 14 :=
  let a := fun i => (steps.getD i (0, 0)).2
  #v[a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9, a 10, a 11, a 12, a 13]

theorem inputs22_observed_complete (coeff : Nat → Word) (initial target : History)
    (inputs : List (Word × Word))
    (hcoeff : inputs.map Prod.fst = (List.range 22).map coeff)
    (htarget : run (stateOf initial) inputs = stateOf target) :
    inputs22 coeff initial target (trajectoryEarly22 (observedSteps (stateOf initial) inputs)) =
      inputs := by
  cases inputs with
  | nil => simp at hcoeff
  | cons kw rest =>
    have hc : kw.1 = coeff 0 ∧ rest.map Prod.fst = (List.range 21).map (fun i => coeff (i + 1)) :=
      List.cons.inj hcoeff
    let a1 := nextA kw.1 kw.2 initial
    have ht : run (stateOf (push initial a1)) rest = stateOf target := by
      simpa only [run, round_nextA, a1] using htarget
    have ho : observedSteps (stateOf initial) (kw :: rest) =
        (kw.1, a1) :: observedSteps (stateOf (push initial a1)) rest := by
      simp only [observedSteps, round_nextA, stateOf_push_a, a1]
    rw [ho]
    let steps := observedSteps (stateOf (push initial a1)) rest
    change (coeff 0, impliedWord (coeff 0) initial a1) ::
      inputs21 (fun i => coeff (i + 1)) (push initial a1) (trajectoryEarly21 steps)
        (steps.getD 5 (0, 0)).2 target = kw :: rest
    exact List.cons.injEq _ _ _ _ |>.mpr ⟨Prod.ext hc.1.symm
      (hc.1 ▸ impliedWord_nextA kw.1 kw.2 initial),
      inputs21_observed_complete (fun i => coeff (i + 1)) (push initial a1) target rest hc.2 ht⟩

/-- The seed coordinates contain 344 bits. -/
abbrev SeedTail22 := Vector Word 10 × BitVec 24

/-- The target history and the 280 free bits of its early observations. -/
abbrev TargetTail22 := History × (Vector Word 8 × BitVec 24)

private def target21 (target : History) (a14 : Word) : History :=
  ⟨target.x1, target.x2, target.x3, target.x4, target.x5, target.x6, target.x7, a14⟩

/-- Supply a4, a5, a9 through a14 and the high bits of a6. Recover a8, a7 and the low byte of a6. -/
def byteTail22 (coeff : Nat → Word) (target : History) (free : Vector Word 8)
    (high : BitVec 24) (low : BitVec 8) (w14 w15 : Word) : Vector Word 11 :=
  (meetByteTail21 coeff (target21 target free[7]) free.pop high low w14 w15).push free[7]

def byteTailParams22 (tail : Vector Word 11) : Vector Word 8 × BitVec 24 :=
  let params := meetByteTailParams21 tail.pop
  (params.1.push tail[10], params.2)

def earlyWithTail22 (a1 a2 a3 : Word) (tail : Vector Word 11) : Vector Word 14 :=
  #v[a1, a2, a3, tail[0], tail[1], tail[2], tail[3], tail[4], tail[5],
    tail[6], tail[7], tail[8], tail[9], tail[10]]

private def observedTail (steps : List (Word × Word)) : Vector Word 11 :=
  let a := fun i => (steps.getD i (0, 0)).2
  #v[a 3, a 4, a 5, a 6, a 7, a 8, a 9, a 10, a 11, a 12, a 13]

private theorem earlyWithTail22_push (a1 a2 a3 a14 : Word) (tail : Vector Word 10) :
    earlyWithTail22 a1 a2 a3 (tail.push a14) =
      #v[a1, a2, a3, tail[0], tail[1], tail[2], tail[3], tail[4], tail[5],
        tail[6], tail[7], tail[8], tail[9], a14] := by
  simp (disch := decide) only [earlyWithTail22, Vector.getElem_push_lt, Vector.getElem_push_eq]

private theorem boundaryWords22_eq21 (coeff : Nat → Word) (initial target : History)
    (a1 a2 a3 a14 : Word) (tail : Vector Word 10) :
    let right := meetRightContext21 a3 tail
    let w := word21 coeff initial (target21 target a14) (meetEarly21 (a1, a2) right) right[3]
    let w' := word22 coeff initial target (earlyWithTail22 a1 a2 a3 (tail.push a14))
    (w' 13, w' 14, w' 15) = (w 13, w 14, w 15) := by
  rw [earlyWithTail22_push]
  rfl

private theorem byteTail22_words (coeff : Nat → Word) (initial target : History)
    (a1 a2 a3 : Word) (free : Vector Word 8) (high : BitVec 24)
    (low : BitVec 8) (w14 w15 : Word) :
    let w := word22 coeff initial target (earlyWithTail22 a1 a2 a3
      (byteTail22 coeff target free high low w14 w15))
    (w 13).setWidth 8 = low ∧ w 14 = w14 ∧ w 15 = w15 := by
  have hw := boundaryWords22_eq21 coeff initial target a1 a2 a3 free[7]
    (meetByteTail21 coeff (target21 target free[7]) free.pop high low w14 w15)
  have hp := meetByteTail21_words coeff initial (target21 target free[7]) (a1, a2) a3
    free.pop high low w14 w15
  exact ⟨(congrArg (fun t : Word × Word × Word => t.1.setWidth 8) hw).trans hp.1,
    (congrArg (fun t => t.2.1) hw).trans hp.2.1,
    (congrArg (fun t => t.2.2) hw).trans hp.2.2⟩

private theorem byteTailParams22_build (coeff : Nat → Word) (target : History)
    (free : Vector Word 8) (high : BitVec 24) (low : BitVec 8) (w14 w15 : Word) :
    byteTailParams22 (byteTail22 coeff target free high low w14 w15) = (free, high) := by
  simp only [byteTailParams22, byteTail22, Vector.pop_push, Vector.getElem_push_eq,
    meetByteTailParams21_build, show free.pop.push free[7] = free from Vector.push_pop_back free]

private theorem meetByteTail_roundTrip (coeff : Nat → Word) (initial target : History)
    (a1 a2 a3 : Word) (tail : Vector Word 10) (low : BitVec 8) (w14 w15 : Word)
    (h : let w := word21 coeff initial target (meetEarly21 (a1, a2) (meetRightContext21 a3 tail))
            (meetRightContext21 a3 tail)[3]
         (w 13).setWidth 8 = low ∧ w 14 = w14 ∧ w 15 = w15) :
    let params := meetByteTailParams21 tail
    meetByteTail21 coeff target params.1 params.2 low w14 w15 = tail := by
  have hs : meetShapedTail21 coeff target (meetFreeTail21 tail) w14 w15 = tail :=
    h.2.1 ▸ h.2.2 ▸ meetShapedTail21_complete coeff initial target (a1, a2) a3 tail
  let fill := fun (t : Vector Word 10) =>
    let e := meetEarly21 (0, 0) (meetRightContext21 0 t)
    let a6 := tail[2].extractLsb' 8 24 ++ ((offset13 coeff e target).setWidth 8 - low)
    #v[t[0], t[1], a6, t[3], t[4], t[5], t[6], t[7], t[8], t[9]]
  refine (congrArg fill hs).trans ?_
  have ha := (word13_low_iff_a6 coeff initial target
    (meetEarly21 (a1, a2) (meetRightContext21 a3 tail)) tail[2] low).mp h.1
  apply Vector.ext
  intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
      i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | exact ha.symm

private theorem byteTail22_roundTrip (coeff : Nat → Word) (initial target : History)
    (a1 a2 a3 : Word) (tail : Vector Word 11) (low : BitVec 8) (w14 w15 : Word)
    (h : let w := word22 coeff initial target (earlyWithTail22 a1 a2 a3 tail)
         (w 13).setWidth 8 = low ∧ w 14 = w14 ∧ w 15 = w15) :
    let params := byteTailParams22 tail
    byteTail22 coeff target params.1 params.2 low w14 w15 = tail := by
  let t := tail.pop
  have hsplit : t.push tail[10] = tail := Vector.push_pop_back tail
  have hw := boundaryWords22_eq21 coeff initial target a1 a2 a3 tail[10] t
  rw [hsplit] at hw
  have hr := meetByteTail_roundTrip coeff initial (target21 target tail[10]) a1 a2 a3
    t low w14 w15 ⟨(congrArg (fun x : Word × Word × Word => x.1.setWidth 8) hw).symm.trans h.1,
      (congrArg (fun x => x.2.1) hw).symm.trans h.2.1,
      (congrArg (fun x => x.2.2) hw).symm.trans h.2.2⟩
  simpa only [byteTail22, byteTailParams22, Vector.getElem_push_eq, Vector.pop_push] using
    (congrArg (fun t => Vector.push t tail[10]) hr).trans hsplit

private def prefixWords (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word) :
    List Word :=
  (impliedInputs initial [(coeff 0, a1), (coeff 1, a2), (coeff 2, a3)]).map Prod.snd

private def seedWords (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (seed : SeedTail22) : List Word :=
  prefixWords coeff initial a1 a2 a3 ++ seed.1.toList ++ [seed.2 ++ low, w14, w15]

private def residualInputs (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (source : SeedTail22 × Vector Word 6) :
    List (Word × Word) :=
  let seed := seedWords coeff initial a1 a2 a3 low w14 w15 source.1
  ((List.range 22).map coeff).zip (seed ++ Schedule.fromResiduals seed source.2.toList)

private def tailInputs (coeff : Nat → Word) (initial target : History)
    (a1 a2 a3 : Word) (tail : Vector Word 11) : List (Word × Word) :=
  inputs22 coeff initial target (earlyWithTail22 a1 a2 a3 tail)

private def targetInputs (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (dest : TargetTail22) : List (Word × Word) :=
  tailInputs coeff initial dest.1 a1 a2 a3
    (byteTail22 coeff dest.1 dest.2.1 dest.2.2 low w14 w15)

private def decodeWords (words : List Word) : SeedTail22 × Vector Word 6 :=
  let residuals := Schedule.residuals (words.take 16) (words.drop 16)
  ((readWords 10 ((words.drop 3).take 10), (words.getD 13 0).extractLsb' 8 24),
    readWords 6 residuals)

/-- Extend the seed by the supplied additive residuals and read off the target coordinates.
The fixed observations `a1`, `a2`, and `a3` determine the first three seed words. -/
def forwardResidual22 (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (source : SeedTail22 × Vector Word 6) : TargetTail22 :=
  let inputs := residualInputs coeff initial a1 a2 a3 low w14 w15 source
  (historyOf (run (stateOf initial) inputs),
    byteTailParams22 (observedTail (observedSteps (stateOf initial) inputs)))

/-- Recover the seed and its additive residuals from the reconstructed input words. -/
def inverseResidual22 (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (dest : TargetTail22) : SeedTail22 × Vector Word 6 :=
  decodeWords ((targetInputs coeff initial a1 a2 a3 low w14 w15 dest).map Prod.snd)

private theorem length_fromResiduals (window ds : List Word) :
    (Schedule.fromResiduals window ds).length = ds.length := by
  induction ds generalizing window <;> simp [Schedule.fromResiduals, *]

private theorem length_residuals (window ws : List Word) :
    (Schedule.residuals window ws).length = ws.length := by
  induction ws generalizing window <;> simp [Schedule.residuals, *]

private theorem length_seedWords (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (seed : SeedTail22) :
    (seedWords coeff initial a1 a2 a3 low w14 w15 seed).length = 16 := by
  simp [seedWords, prefixWords, impliedInputs]

private theorem residualInputs_words (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (source : SeedTail22 × Vector Word 6) :
    let seed := seedWords coeff initial a1 a2 a3 low w14 w15 source.1
    (residualInputs coeff initial a1 a2 a3 low w14 w15 source).map Prod.snd =
      seed ++ Schedule.fromResiduals seed source.2.toList := by
  exact List.map_snd_zip (by simp [length_seedWords, length_fromResiduals])

private theorem seedWords_padding (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (seed : SeedTail22) (suffix : List Word) :
    let words := seedWords coeff initial a1 a2 a3 low w14 w15 seed ++ suffix
    (words.getD 13 0).setWidth 8 = low ∧ words.getD 14 0 = w14 ∧ words.getD 15 0 = w15 :=
  by
    simp [seedWords, prefixWords, impliedInputs, List.getD_eq_getElem?_getD,
      List.append_assoc, List.getElem?_append_right]
    exact BitVec.setWidth_append_eq_right

private theorem tailInputs_forward (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (source : SeedTail22 × Vector Word 6) :
    let inputs := residualInputs coeff initial a1 a2 a3 low w14 w15 source
    tailInputs coeff initial (historyOf (run (stateOf initial) inputs)) a1 a2 a3
      (observedTail (observedSteps (stateOf initial) inputs)) = inputs := by
  let inputs := residualInputs coeff initial a1 a2 a3 low w14 w15 source
  have hc : inputs.map Prod.fst = (List.range 22).map coeff :=
    List.map_fst_zip (by simp [length_seedWords, length_fromResiduals])
  have hs : inputs =
      impliedInputs initial [(coeff 0, a1), (coeff 1, a2), (coeff 2, a3)] ++ inputs.drop 3 := rfl
  have hobs (xs : List (Word × Word)) :
      let steps := observedSteps (stateOf initial)
        (impliedInputs initial [(coeff 0, a1), (coeff 1, a2), (coeff 2, a3)] ++ xs)
      trajectoryEarly22 steps = earlyWithTail22 a1 a2 a3 (observedTail steps) := by
    simp only [trajectoryEarly22, observedTail, earlyWithTail22, impliedInputs, List.cons_append,
      List.nil_append, observedSteps, round_impliedWord, stateOf_push_a, List.getD_cons_zero,
      List.getD_cons_succ]
    rfl
  have he : trajectoryEarly22 (observedSteps (stateOf initial) inputs) =
      earlyWithTail22 a1 a2 a3 (observedTail (observedSteps (stateOf initial) inputs)) :=
    hs.symm ▸ hobs (inputs.drop 3)
  exact (congrArg (inputs22 coeff initial (historyOf (run (stateOf initial) inputs))) he.symm).trans
    (inputs22_observed_complete coeff initial _ inputs hc (stateOf_historyOf _).symm)

private theorem targetInputs_forward (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (source : SeedTail22 × Vector Word 6) :
    targetInputs coeff initial a1 a2 a3 low w14 w15
      (forwardResidual22 coeff initial a1 a2 a3 low w14 w15 source) =
    residualInputs coeff initial a1 a2 a3 low w14 w15 source := by
  let inputs := residualInputs coeff initial a1 a2 a3 low w14 w15 source
  have hrep := tailInputs_forward coeff initial a1 a2 a3 low w14 w15 source
  have hpad := seedWords_padding coeff initial a1 a2 a3 low w14 w15 source.1
    (Schedule.fromResiduals (seedWords coeff initial a1 a2 a3 low w14 w15 source.1) source.2.toList)
  have hwords := residualInputs_words coeff initial a1 a2 a3 low w14 w15 source
  rw [← hwords, ← hrep] at hpad
  have ht := byteTail22_roundTrip coeff initial (historyOf (run (stateOf initial) inputs))
    a1 a2 a3 (observedTail (observedSteps (stateOf initial) inputs)) low w14 w15 hpad
  exact (congrArg (tailInputs coeff initial _ a1 a2 a3) ht).trans hrep

private theorem ofFn_getD (words : List Word) (n : Nat) (hlen : words.length = n) :
    List.ofFn (fun i : Fin n => words.getD i.val 0) = words := by
  subst n
  simp [List.getD_eq_getElem?_getD]

private theorem toList_readWords (words : List Word) (n : Nat) (hlen : words.length = n) :
    (readWords n words).toList = words := by
  simpa only [readWords, Vector.toList_ofFn] using ofFn_getD words n hlen

private theorem decode_residualInputs (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (source : SeedTail22 × Vector Word 6) :
    decodeWords ((residualInputs coeff initial a1 a2 a3 low w14 w15 source).map Prod.snd) =
      source := by
  rcases source with ⟨⟨free, high⟩, ds⟩
  simp only [residualInputs_words, decodeWords, List.take_left' (length_seedWords ..),
    List.drop_left' (length_seedWords ..), Schedule.residuals_fromResiduals, Prod.mk.injEq,
    ← Vector.toList_inj, toList_readWords _ _ Vector.length_toList, and_true]
  simp [seedWords, prefixWords, impliedInputs, List.append_assoc,
    List.getD_eq_getElem?_getD, toList_readWords _ _ Vector.length_toList]
  exact BitVec.extractLsb'_append_eq_left

theorem inverse_forwardResidual22 (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (source : SeedTail22 × Vector Word 6) :
    inverseResidual22 coeff initial a1 a2 a3 low w14 w15
      (forwardResidual22 coeff initial a1 a2 a3 low w14 w15 source) = source := by
  simp only [inverseResidual22, targetInputs_forward, decode_residualInputs]

private theorem take16_split (words : List Word) (hlen : words.length = 22) :
    words.take 16 = words.take 3 ++ (words.drop 3).take 10 ++
      [words.getD 13 0, words.getD 14 0, words.getD 15 0] := by
  rw [← ofFn_getD words 22 hlen]
  rfl

private theorem seedWords_decode (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (words : List Word) (hlen : words.length = 22)
    (hprefix : words.take 3 = prefixWords coeff initial a1 a2 a3)
    (hpad : (words.getD 13 0).setWidth 8 = low ∧ words.getD 14 0 = w14 ∧ words.getD 15 0 = w15) :
    seedWords coeff initial a1 a2 a3 low w14 w15 (decodeWords words).1 = words.take 16 := by
  have h10 : ((words.drop 3).take 10).length = 10 := by simp [hlen]
  have h13 : (words.getD 13 0).extractLsb' 8 24 ++ low = words.getD 13 0 :=
    (congrArg (fun b : BitVec 8 => (words.getD 13 0).extractLsb' 8 24 ++ b)
      hpad.1).symm.trans (BitVec.eq_extractLsb'_append_extractLsb' (words.getD 13 0) 24 (by decide)).symm
  simpa only [seedWords, decodeWords, toList_readWords _ _ h10, h13, hpad.2.1, hpad.2.2,
    ← hprefix] using (take16_split words hlen).symm

private theorem residualInputs_inverse (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (dest : TargetTail22) :
    residualInputs coeff initial a1 a2 a3 low w14 w15
      (inverseResidual22 coeff initial a1 a2 a3 low w14 w15 dest) =
    targetInputs coeff initial a1 a2 a3 low w14 w15 dest := by
  let inputs := targetInputs coeff initial a1 a2 a3 low w14 w15 dest
  let words := inputs.map Prod.snd
  have hc : inputs.map Prod.fst = (List.range 22).map coeff := inputs22_coefficients ..
  have hlen : words.length = 22 := by simp [words, inputs, targetInputs, tailInputs, inputs22_length]
  have hpad : (words.getD 13 0).setWidth 8 = low ∧ words.getD 14 0 = w14 ∧ words.getD 15 0 = w15 :=
    byteTail22_words coeff initial dest.1 a1 a2 a3 dest.2.1 dest.2.2 low w14 w15
  have hseed := seedWords_decode coeff initial a1 a2 a3 low w14 w15 words hlen rfl hpad
  have hres : (Schedule.residuals (words.take 16) (words.drop 16)).length = 6 := by
    simp [length_residuals, hlen]
  have hzip : ((List.range 22).map coeff).zip words = inputs := by
    simpa only [List.unzip_fst, List.unzip_snd, hc, words] using List.zip_unzip inputs
  change ((List.range 22).map coeff).zip
    (seedWords coeff initial a1 a2 a3 low w14 w15 (decodeWords words).1 ++
      Schedule.fromResiduals (seedWords coeff initial a1 a2 a3 low w14 w15 (decodeWords words).1)
        (decodeWords words).2.toList) = inputs
  simp only [hseed, show (decodeWords words).2.toList = _ from toList_readWords _ _ hres,
    Schedule.fromResiduals_residuals, List.take_append_drop, hzip]

private theorem observedTail_tailInputs (coeff : Nat → Word) (initial target : History)
    (a1 a2 a3 : Word) (tail : Vector Word 11) :
    observedTail (observedSteps (stateOf initial) (tailInputs coeff initial target a1 a2 a3 tail)) =
      tail := by
  simp only [tailInputs, inputs22, observedSteps_impliedInputs]
  apply Vector.ext
  intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
      i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem forward_inverseResidual22 (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (dest : TargetTail22) :
    forwardResidual22 coeff initial a1 a2 a3 low w14 w15
      (inverseResidual22 coeff initial a1 a2 a3 low w14 w15 dest) = dest := by
  simp only [forwardResidual22, residualInputs_inverse, targetInputs, observedTail_tailInputs,
    byteTailParams22_build]
  simp only [tailInputs, inputs22_hits_target, historyOf_stateOf, Prod.eta]

def zeroResiduals22 : Vector Word 6 := Vector.replicate 6 0

private theorem decodeWords_zero_iff (words : List Word) (hlen : words.length = 22) :
    (decodeWords words).2 = zeroResiduals22 ↔ scheduleEquations (fun i => words.getD i 0) := by
  obtain ⟨w, rfl⟩ : ∃ w : Fin 22 → Word, List.ofFn w = words :=
    ⟨_, ofFn_getD words 22 hlen⟩
  change (#v[w 16 - scheduleWord (w 14) (w 9) (w 1) (w 0),
    w 17 - scheduleWord (w 15) (w 10) (w 2) (w 1),
    w 18 - scheduleWord (w 16) (w 11) (w 3) (w 2),
    w 19 - scheduleWord (w 17) (w 12) (w 4) (w 3),
    w 20 - scheduleWord (w 18) (w 13) (w 5) (w 4),
    w 21 - scheduleWord (w 19) (w 14) (w 6) (w 5)] : Vector Word 6) = #v[0, 0, 0, 0, 0, 0] ↔
    scheduleEquations (fun i => (List.ofFn w).getD i 0)
  simp [scheduleEquations, ← Vector.toList_inj, BitVec.sub_eq_iff_eq_add,
    List.getD_eq_getElem?_getD]
  simp only [eq_comm]

theorem inverseResidual22_zero_iff_valid22 (coeff : Nat → Word) (initial : History)
    (a1 a2 a3 : Word) (low : BitVec 8) (w14 w15 : Word) (dest : TargetTail22) :
    let early := earlyWithTail22 a1 a2 a3 (byteTail22 coeff dest.1 dest.2.1 dest.2.2 low w14 w15)
    (inverseResidual22 coeff initial a1 a2 a3 low w14 w15 dest).2 = zeroResiduals22 ↔
      valid22 coeff initial dest.1 early low w14 w15 := by
  let early := earlyWithTail22 a1 a2 a3 (byteTail22 coeff dest.1 dest.2.1 dest.2.2 low w14 w15)
  let words := (inputs22 coeff initial dest.1 early).map Prod.snd
  change (decodeWords words).2 = zeroResiduals22 ↔ valid22 coeff initial dest.1 early low w14 w15
  rw [decodeWords_zero_iff words (by simp [words, inputs22_length])]
  have hp := byteTail22_words coeff initial dest.1 a1 a2 a3 dest.2.1 dest.2.2 low w14 w15
  exact ⟨fun h => ⟨hp.1, hp.2.1, hp.2.2, h⟩, fun h => h.2.2.2⟩

theorem count_valid_tails22_eq_seed_count (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (seeds : List SeedTail22) (dests : List TargetTail22)
    (hseeds : seeds.Nodup) (hdests : dests.Nodup)
    (allSeeds : ∀ seed, seed ∈ seeds) (allDests : ∀ dest, dest ∈ dests) :
    (dests.countP fun dest =>
      let early := earlyWithTail22 a1 a2 a3 (byteTail22 coeff dest.1 dest.2.1 dest.2.2 low w14 w15)
      decide (valid22 coeff initial dest.1 early low w14 w15)) = seeds.length := by
  let forward := forwardResidual22 coeff initial a1 a2 a3 low w14 w15
  let inverse := inverseResidual22 coeff initial a1 a2 a3 low w14 w15
  let encode := fun seed : SeedTail22 => forward (seed, zeroResiduals22)
  have hleft (seed : SeedTail22) : inverse (encode seed) = (seed, zeroResiduals22) :=
    inverse_forwardResidual22 coeff initial a1 a2 a3 low w14 w15 _
  have hright (dest : TargetTail22) : forward (inverse dest) = dest :=
    forward_inverseResidual22 coeff initial a1 a2 a3 low w14 w15 dest
  have hn : (seeds.map encode).Nodup := List.pairwise_map.mpr (hseeds.imp (fun ne eq => ne (by
    simpa only [hleft] using congrArg (fun dest => (inverse dest).1) eq)))
  rw [List.countP_eq_length_filter, ← List.length_map (f := encode)]
  refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup (List.Pairwise.filter _ hdests) hn).2 ?_)
  intro dest
  simp only [List.mem_filter, decide_eq_true_eq, List.mem_map, allDests dest, true_and,
    ← inverseResidual22_zero_iff_valid22 coeff initial a1 a2 a3 low w14 w15 dest]
  exact ⟨fun hz => ⟨(inverse dest).1, allSeeds _,
    (congrArg forward
      (show ((inverse dest).1, zeroResiduals22) = inverse dest from Prod.ext rfl hz.symm)).trans
        (hright dest)⟩,
    fun ⟨seed, _, h⟩ =>
      (congrArg (fun t => (inverse t).2) h).symm.trans (congrArg Prod.snd (hleft seed))⟩

set_option exponentiation.threshold 536 in
theorem exact_counts22 :
    (2 : Nat) ^ 344 = 2 ^ 256 * 2 ^ 88 ∧
    (2 : Nat) ^ 88 * 2 ^ 192 = 2 ^ 280 ∧
    (2 : Nat) ^ 344 * 2 ^ 192 = 2 ^ 256 * 2 ^ 280 := by
  exact ⟨(Nat.pow_add 2 256 88).symm, Nat.pow_add 2 88 192 |>.symm,
    (Nat.pow_add 2 344 192).symm.trans (Nat.pow_add 2 256 280)⟩

private theorem toList_block22 (coeff : Nat → Word) (initial target : History)
    (early : Vector Word 14) :
    (block22 coeff initial target early).toList =
      ((inputs22 coeff initial target early).map Prod.snd).take 16 := by
  let words := (inputs22 coeff initial target early).map Prod.snd
  have hlen : (words.take 16).length = 16 := by simp [words, inputs22_length]
  simpa only [block22, word22, readWords, Vector.toList_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_take, ite_eq_left (Fin.isLt _)] using toList_readWords (words.take 16) 16 hlen

private theorem run_eq_foldl (initial : State) (inputs : List (Word × Word)) :
    run initial inputs = inputs.foldl (fun s kw => round kw.1 kw.2 s) initial := by
  induction inputs generalizing initial <;> simp [run, *]

private theorem scheduledState_eq_run_zip (n : Nat) (seed : Vector Word 16)
    (coeff : Nat → Word) (initial : State) :
    Schedule.scheduledState n seed coeff initial =
      run initial (((List.range (n + 16)).map coeff).zip (Schedule.rolling n seed)) := by
  rw [Schedule.scheduledState, run_eq_foldl]
  congr 1
  exact List.ext_getElem (by simp [Schedule.rolling_length])
    (fun i _ _ => by simp only [List.getElem_mapIdx, List.getElem_zip, List.getElem_map, List.getElem_range])

private theorem scheduleEquations_iff_rolling (words : List Word) (hlen : words.length = 22)
    (seed : Vector Word 16) (hseed : seed.toList = words.take 16) :
    scheduleEquations (fun i => words.getD i 0) ↔ words = Schedule.rolling 6 seed := by
  rw [← decodeWords_zero_iff words hlen, ← Vector.toList_inj]
  change (readWords 6 (Schedule.residuals (words.take 16) (words.drop 16))).toList =
    zeroResiduals22.toList ↔ words = Schedule.rolling 6 seed
  rw [toList_readWords _ _ (by simp [length_residuals, hlen]), zeroResiduals22,
    Vector.toList_replicate, ← hseed, Schedule.residuals_zero_iff_rolling, hseed,
    List.take_append_drop]

theorem valid22_scheduledState6 (coeff : Nat → Word) (initial target : History)
    (early : Vector Word 14) (low : BitVec 8) (w14 w15 : Word)
    (h : valid22 coeff initial target early low w14 w15) :
    let b := block22 coeff initial target early
    Schedule.scheduledState 6 b coeff (stateOf initial) = stateOf target ∧
      b[13].setWidth 8 = low ∧ b[14] = w14 ∧ b[15] = w15 := by
  let b := block22 coeff initial target early
  let inputs := inputs22 coeff initial target early
  have hw : inputs.map Prod.snd = Schedule.rolling 6 b :=
    (scheduleEquations_iff_rolling _ (by simp [inputs22_length]) b
      (toList_block22 coeff initial target early)).mp h.2.2.2
  have hzip : ((List.range 22).map coeff).zip (Schedule.rolling 6 b) = inputs := by
    simpa only [List.unzip_fst, List.unzip_snd, show inputs.map Prod.fst = _ from inputs22_coefficients .., hw] using
      List.zip_unzip inputs
  refine ⟨(scheduledState_eq_run_zip 6 b coeff (stateOf initial)).trans
    ((congrArg (run (stateOf initial)) hzip).trans (inputs22_hits_target ..)), ?_⟩
  simpa only [block22, Vector.getElem_ofFn] using
    (show (word22 coeff initial target early 13).setWidth 8 = low ∧
      word22 coeff initial target early 14 = w14 ∧ word22 coeff initial target early 15 = w15 from
      ⟨h.1, h.2.1, h.2.2.1⟩)

theorem rolling22_recover (coeff : Nat → Word) (initial target : History)
    (seed : Vector Word 16) (low : BitVec 8) (w14 w15 : Word)
    (hpadding : seed[13].setWidth 8 = low ∧ seed[14] = w14 ∧ seed[15] = w15)
    (htarget : Schedule.scheduledState 6 seed coeff (stateOf initial) = stateOf target) :
    let inputs := ((List.range 22).map coeff).zip (Schedule.rolling 6 seed)
    let early := trajectoryEarly22 (observedSteps (stateOf initial) inputs)
    valid22 coeff initial target early low w14 w15 ∧
      inputs22 coeff initial target early = inputs ∧ block22 coeff initial target early = seed := by
  let inputs := ((List.range 22).map coeff).zip (Schedule.rolling 6 seed)
  let early := trajectoryEarly22 (observedSteps (stateOf initial) inputs)
  have hrep : inputs22 coeff initial target early = inputs :=
    inputs22_observed_complete coeff initial target inputs
      (List.map_fst_zip (by simp [Schedule.rolling_length]))
      ((scheduledState_eq_run_zip 6 seed coeff (stateOf initial)).symm.trans htarget)
  have hw : (inputs22 coeff initial target early).map Prod.snd = Schedule.rolling 6 seed :=
    (congrArg (List.map Prod.snd) hrep).trans (List.map_snd_zip (by simp [Schedule.rolling_length]))
  have hb : block22 coeff initial target early = seed := by
    rw [← Vector.toList_inj, toList_block22, hw, Schedule.rolling, List.take_left' Vector.length_toList]
  have he := (scheduleEquations_iff_rolling ((inputs22 coeff initial target early).map Prod.snd)
    (by simp [inputs22_length]) seed (hb ▸ toList_block22 coeff initial target early)).mpr hw
  have hp := hb.symm ▸ hpadding
  simp only [block22, Vector.getElem_ofFn] at hp
  exact ⟨⟨hp.1, hp.2.1, hp.2.2, he⟩, hrep, hb⟩

def block21Seed (coeff : Nat → Word) (initial target : State) (early : Vector Word 12)
    (a6 : Word) : Vector Word 16 :=
  Vector.ofFn fun i => word21 coeff (historyOf initial) (historyOf target) early a6 i.val

theorem valid21_step22_tail_registers (coeff : Nat → Word) (initial target : State)
    (early : Vector Word 12) (a6 : Word) (low : BitVec 8) (w14 w15 : Word)
    (h : valid21 coeff (historyOf initial) (historyOf target) early a6 low w14 w15) :
    let b := block21Seed coeff initial target early a6
    let s22 := ReferenceRoundState.state (ReferenceSchedule.word b) coeff initial 22
    b[13].setWidth 8 = low ∧ b[14] = w14 ∧ b[15] = w15 ∧
      s22.f = target.e ∧ s22.g = target.f ∧ s22.h = target.g := by
  let b := block21Seed coeff initial target early a6
  let zero : State := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  have hz : untranslateState target zero = target := by simp [untranslateState, zero]
  have hv := valid21_translated_target coeff initial target zero early a6 low w14 w15
    (hz.symm ▸ h)
  rw [hz] at hv
  have hzero (s : State) : translateState s zero = s := by simp [translateState, zero]
  have hs : ReferenceRoundState.state (ReferenceSchedule.word b) coeff initial 21 = target :=
    (ReferenceRoundState.scheduledState_eq_state_add 5 b coeff initial).symm.trans
      ((scheduledState_eq_run_zip 5 b coeff initial).trans ((hzero _).symm.trans hv.2))
  refine ⟨hv.1.1, hv.1.2.1, hv.1.2.2, ?_⟩
  rw [show ReferenceRoundState.state (ReferenceSchedule.word b) coeff initial 22 =
    ReferenceRoundState.step (coeff 21) (ReferenceSchedule.word b 21)
      (ReferenceRoundState.state (ReferenceSchedule.word b) coeff initial 21) from rfl, hs]
  exact ⟨rfl, rfl, rfl⟩

theorem meetValidated21_step22_tail_registers (coeff : Nat → Word) (initial target : State)
    (lefts : List (Word × Word)) (left : Word × Word) (right : Vector Word 11)
    (low : BitVec 8) (w14 w15 : Word)
    (h : left ∈ meetValidated21 coeff (historyOf initial) (historyOf target) lefts right low w14 w15) :
    ∃ b : Vector Word 16,
      let s22 := ReferenceRoundState.state (ReferenceSchedule.word b) coeff initial 22
      b[13].setWidth 8 = low ∧ b[14] = w14 ∧ b[15] = w15 ∧
        (s22.f, s22.g, s22.h) = (target.e, target.f, target.g) := by
  let hv := valid21_step22_tail_registers coeff initial target (meetEarly21 left right) right[3]
    low w14 w15 (meetValidated21_sound coeff (historyOf initial) (historyOf target) lefts left
      right low w14 w15 h)
  exact ⟨_, hv.1, hv.2.1, hv.2.2.1,
    Prod.ext hv.2.2.2.1 (Prod.ext hv.2.2.2.2.1 hv.2.2.2.2.2)⟩

def seedWith13 (first13 : Vector Word 13) (w13 w14 w15 : Word) : Vector Word 16 :=
  Vector.ofFn fun i =>
    if h : i.val < 13 then first13[i.val]
    else if i.val = 13 then w13 else if i.val = 14 then w14 else w15

theorem word21_indep_w13 (first13 : Vector Word 13) (w13 w13' w14 w15 : Word) :
    ReferenceSchedule.word (seedWith13 first13 w13 w14 w15) 21 =
      ReferenceSchedule.word (seedWith13 first13 w13' w14 w15) 21 := by
  simp [ReferenceSchedule.word21_from_seed, seedWith13]

def w21Of (first13 : Vector Word 13) (w14 w15 : Word) : Word :=
  ReferenceSchedule.word (seedWith13 first13 0 w14 w15) 21

def pred21 (coeff : Nat → Word) (first13 : Vector Word 13) (w14 w15 : Word)
    (target : State) : State :=
  ReferenceRoundState.unstep (coeff 21) (w21Of first13 w14 w15) target

theorem step22_eq_iff_step21_pred (coeff : Nat → Word) (initial target : State)
    (first13 : Vector Word 13) (w13 w14 w15 : Word) :
    let w := ReferenceSchedule.word (seedWith13 first13 w13 w14 w15)
    ReferenceRoundState.state w coeff initial 22 = target ↔
      ReferenceRoundState.state w coeff initial 21 = pred21 coeff first13 w14 w15 target := by
  simpa only [pred21, w21Of, word21_indep_w13 first13 w13 0 w14 w15] using
    (ReferenceRoundState.state_succ_eq_iff
      (ReferenceSchedule.word (seedWith13 first13 w13 w14 w15)) coeff initial target 21)

/-- The oldest observation at checkpoint 21 is the new a register of round 13. -/
def candidateW13 (coeff : Nat → Word) (initial : State) (first13 : Vector Word 13)
    (w14 w15 : Word) (target : State) : Word :=
  let s13 := ReferenceRoundState.state (ReferenceSchedule.word (seedWith13 first13 0 w14 w15))
    coeff initial 13
  impliedWord (coeff 13) (historyOf s13) (historyOf (pred21 coeff first13 w14 w15 target)).x7

private theorem state13_indep_w13 (coeff : Nat → Word) (initial : State)
    (first13 : Vector Word 13) (w13 w14 w15 : Word) :
    ReferenceRoundState.state (ReferenceSchedule.word (seedWith13 first13 w13 w14 w15))
        coeff initial 13 =
      ReferenceRoundState.state (ReferenceSchedule.word (seedWith13 first13 0 w14 w15))
        coeff initial 13 := by
  refine ReferenceRoundState.eq_state_of_initial_and_step _ _ _
    (ReferenceRoundState.state (ReferenceSchedule.word (seedWith13 first13 w13 w14 w15))
      coeff initial) 13 rfl ?_ 13 (by decide)
  intro i hi
  simp only [ReferenceRoundState.state, ReferenceSchedule.word_seed _ i (show i < 16 by omega),
    seedWith13, Vector.getElem_ofFn, dite_eq_left hi]

theorem step21_pred_forces_candidateW13 (coeff : Nat → Word) (initial target : State)
    (first13 : Vector Word 13) (w13 w14 w15 : Word)
    (h : ReferenceRoundState.state (ReferenceSchedule.word (seedWith13 first13 w13 w14 w15))
      coeff initial 21 = pred21 coeff first13 w14 w15 target) :
    w13 = candidateW13 coeff initial first13 w14 w15 target := by
  simpa only [show ReferenceSchedule.word (seedWith13 first13 w13 w14 w15) 13 = w13 from
    by simp [ReferenceSchedule.word_seed _ 13 (by decide), seedWith13], candidateW13, state13_indep_w13, h] using
    (ReferenceRoundState.word_eq_implied_eight
      (ReferenceSchedule.word (seedWith13 first13 w13 w14 w15)) coeff initial 13).symm

theorem step22_eq_iff_candidateW13 (coeff : Nat → Word) (initial target : State)
    (first13 : Vector Word 13) (w13 w14 w15 : Word) :
    let candidate := candidateW13 coeff initial first13 w14 w15 target
    ReferenceRoundState.state (ReferenceSchedule.word (seedWith13 first13 w13 w14 w15))
        coeff initial 22 = target ↔
      w13 = candidate ∧
      ReferenceRoundState.state (ReferenceSchedule.word (seedWith13 first13 candidate w14 w15))
        coeff initial 21 = pred21 coeff first13 w14 w15 target := by
  dsimp only
  exact (step22_eq_iff_step21_pred coeff initial target first13 w13 w14 w15).trans
    ⟨fun h =>
      let hc := step21_pred_forces_candidateW13 coeff initial target first13 w13 w14 w15 h
      ⟨hc, hc ▸ h⟩,
      fun ⟨hc, h⟩ => hc.symm ▸ h⟩

end WordRecurrences.Step22Measures
