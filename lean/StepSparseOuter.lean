import Step64DiffusionCone

namespace WordRecurrences.StepSparseOuter

open ReferenceSchedule (word word_seed word_step)
open ReferenceRoundState (state rewind)
open Step64DiffusionCone (dependsOn shiftSeed word_shift_indep_of_not_depends)

private def tailWord (c8 c15 : Word) (i : Nat) : Word :=
  if i = 8 then c8 else if i = 15 then c15 else 0#32

def sparseBlock (c8 c15 : Word) (x : Vector Word 8) : Vector Word 16 :=
  Vector.ofFn fun i => if h : i.val < 8 then x[i.val] else tailWord c8 c15 i.val

private theorem sparse_word_seed (c8 c15 : Word) (x : Vector Word 8) (i : Nat) (hi : i < 16) :
    word (sparseBlock c8 c15 x) i = if h : i < 8 then x[i] else tailWord c8 c15 i := by
  rw [word_seed _ _ hi, sparseBlock, Vector.getElem_ofFn]

theorem sparse_word16 (c8 c15 : Word) (x : Vector Word 8) :
    let w := word (sparseBlock c8 c15 x)
    w 16 = smallSigma0 x[1] + x[0] := by
  simp (disch := decide) only [word_step _ 16, Nat.reduceSub, sparse_word_seed, Nat.reduceLT,
    ↓reduceDIte, tailWord, Nat.reduceEqDiff, ↓reduceIte,
    show smallSigma1 0#32 = 0#32 from rfl, BitVec.zero_add]

theorem sparse_word17 (c8 c15 : Word) (x : Vector Word 8) :
    let w := word (sparseBlock c8 c15 x)
    w 17 = smallSigma1 c15 + smallSigma0 x[2] + x[1] := by
  simp (disch := decide) only [word_step _ 17, Nat.reduceSub, sparse_word_seed, Nat.reduceLT,
    ↓reduceDIte, tailWord, Nat.reduceEqDiff, ↓reduceIte, BitVec.add_zero]

theorem sparse_word18 (c8 c15 : Word) (x : Vector Word 8) :
    let w := word (sparseBlock c8 c15 x)
    w 18 = smallSigma1 (w 16) + smallSigma0 x[3] + x[2] := by
  simp (disch := decide) only [word_step _ 18, Nat.reduceSub, sparse_word_seed, Nat.reduceLT,
    ↓reduceDIte, tailWord, Nat.reduceEqDiff, ↓reduceIte, BitVec.add_zero]

theorem sparse_word19 (c8 c15 : Word) (x : Vector Word 8) :
    let w := word (sparseBlock c8 c15 x)
    w 19 = smallSigma1 (w 17) + smallSigma0 x[4] + x[3] := by
  simp (disch := decide) only [word_step _ 19, Nat.reduceSub, sparse_word_seed, Nat.reduceLT,
    ↓reduceDIte, tailWord, Nat.reduceEqDiff, ↓reduceIte, BitVec.add_zero]

theorem sparse_word20 (c8 c15 : Word) (x : Vector Word 8) :
    let w := word (sparseBlock c8 c15 x)
    w 20 = smallSigma1 (w 18) + smallSigma0 x[5] + x[4] := by
  simp (disch := decide) only [word_step _ 20, Nat.reduceSub, sparse_word_seed, Nat.reduceLT,
    ↓reduceDIte, tailWord, Nat.reduceEqDiff, ↓reduceIte, BitVec.add_zero]

theorem sparse_word21 (c8 c15 : Word) (x : Vector Word 8) :
    let w := word (sparseBlock c8 c15 x)
    w 21 = smallSigma1 (w 19) + smallSigma0 x[6] + x[5] := by
  simp (disch := decide) only [word_step _ 21, Nat.reduceSub, sparse_word_seed, Nat.reduceLT,
    ↓reduceDIte, tailWord, Nat.reduceEqDiff, ↓reduceIte, BitVec.add_zero]

theorem sparse_word22 (c8 c15 : Word) (x : Vector Word 8) :
    let w := word (sparseBlock c8 c15 x)
    w 22 = smallSigma1 (w 20) + c15 + smallSigma0 x[7] + x[6] := by
  simp (disch := decide) only [word_step _ 22, Nat.reduceSub, sparse_word_seed, Nat.reduceLT,
    ↓reduceDIte, tailWord, Nat.reduceEqDiff, ↓reduceIte]

theorem sparse_word23 (c8 c15 : Word) (x : Vector Word 8) :
    let w := word (sparseBlock c8 c15 x)
    w 23 = smallSigma1 (w 21) + w 16 + smallSigma0 c8 + x[7] := by
  simp (disch := decide) only [word_step _ 23, Nat.reduceSub, sparse_word_seed, Nat.reduceLT, ↓reduceDIte,
    tailWord, ↓reduceIte]

def shiftSparseInput (x : Vector Word 8) (j : Fin 8) (d : Word) : Vector Word 8 :=
  x.set j.val (x[j.val] + d)

private theorem sparseBlock_shift (c8 c15 : Word) (x : Vector Word 8) (j : Fin 8) (d : Word) :
    sparseBlock c8 c15 (shiftSparseInput x j d) =
      shiftSeed (sparseBlock c8 c15 x) ⟨j.val, by omega⟩ d := by
  apply Vector.ext
  intro i hi
  simp only [shiftSeed, Vector.getElem_ofFn, ← Fin.val_inj]
  change (sparseBlock c8 c15 (shiftSparseInput x j d))[i] =
    if i = j.val then (sparseBlock c8 c15 x)[i] + d else (sparseBlock c8 c15 x)[i]
  by_cases hj : i = j.val
  case neg =>
    by_cases h : i < 8 <;>
      simp [sparseBlock, shiftSparseInput, Vector.getElem_set, h, hj, Ne.symm hj]
  case pos =>
    simp [sparseBlock, shiftSparseInput, Vector.getElem_set, hj, j.isLt]

private theorem dependsOn7_16_to_21 : ∀ i : Fin 6, dependsOn 7 (16 + i.val) = false := by
  decide +kernel

theorem sparse_word16_to21_indep_x7 (c8 c15 : Word) (x : Vector Word 8) (d : Word)
    (i : Nat) (lo : 16 ≤ i) (hi : i ≤ 21) :
    word (sparseBlock c8 c15 (shiftSparseInput x 7 d)) i = word (sparseBlock c8 c15 x) i := by
  rw [sparseBlock_shift]
  apply word_shift_indep_of_not_depends
  simpa only [Fin.val_mk, Nat.add_sub_of_le lo] using! dependsOn7_16_to_21 ⟨i - 16, by omega⟩

theorem sparse_shift0_word16 (c8 c15 : Word) (x : Vector Word 8) (d : Word) :
    let w0 := word (sparseBlock c8 c15 x)
    let w1 := word (sparseBlock c8 c15 (shiftSparseInput x 0 d))
    w1 16 = w0 16 + d ∧ w1 17 = w0 17 := by
  simp only [sparse_word16, sparse_word17, shiftSparseInput, Vector.getElem_set, Fin.val_zero,
    Nat.reduceEqDiff, ↓reduceIte, BitVec.add_assoc, and_self]

theorem sparse_shift7_word22 (c8 c15 : Word) (x : Vector Word 8) (d : Word) :
    let w0 := word (sparseBlock c8 c15 x)
    let w1 := word (sparseBlock c8 c15 (shiftSparseInput x 7 d))
    w1 22 = w0 22 - smallSigma0 x[7] + smallSigma0 (x[7] + d) := by
  simp only [sparse_word22, sparse_word16_to21_indep_x7 c8 c15 x d 20 (by decide) (by decide)]
  simp only [shiftSparseInput, Vector.getElem_set, show (7 : Fin 8).val = 7 from rfl,
    Nat.reduceEqDiff, ↓reduceIte]
  rw [← BitVec.add_zero (_ + x[6]), ← BitVec.add_left_neg (smallSigma0 x[7]), BitVec.sub_eq_add_neg]
  ac_rfl

theorem sparse_shift7_word23 (c8 c15 : Word) (x : Vector Word 8) (d : Word) :
    let w0 := word (sparseBlock c8 c15 x)
    let w1 := word (sparseBlock c8 c15 (shiftSparseInput x 7 d))
    w1 23 = w0 23 + d := by
  simp only [sparse_word23, sparse_word16_to21_indep_x7 c8 c15 x d 21 (by decide) (by decide),
    sparse_word16_to21_indep_x7 c8 c15 x d 16 (by decide) (by decide)]
  simp only [shiftSparseInput, Vector.getElem_set, show (7 : Fin 8).val = 7 from rfl, ↓reduceIte,
    BitVec.add_assoc]

/-- The first schedule index whose cone contains all eight free seed indices. -/
def sparseFullDiffusionIndex : Nat := 22

theorem sparse_full_diffusion_holds :
    ∀ j : Fin 8, ∀ i : Fin 64, sparseFullDiffusionIndex ≤ i.val → dependsOn j.val i.val = true := by
  decide +kernel

theorem sparse_full_diffusion_minimal :
    ∃ j : Fin 8, dependsOn j.val (sparseFullDiffusionIndex - 1) = false :=
  ⟨7, by decide +kernel⟩

abbrev sparseState (coeff : Nat → Word) (initial : State) (c8 c15 : Word)
    (x : Vector Word 8) (n : Nat) : State :=
  state (word (sparseBlock c8 c15 x)) coeff initial n

private def prefixCoeffs (coeff : Nat → Word) : History :=
  ⟨coeff 7, coeff 6, coeff 5, coeff 4, coeff 3, coeff 2, coeff 1, coeff 0⟩

private def prefixInputs (coeff : Nat → Word) (initial target8 : State) : List (Word × Word) :=
  impliedInputs (historyOf initial) (suffix (prefixCoeffs coeff) (historyOf target8))

private def prefixInput (coeff : Nat → Word) (initial target8 : State) : Vector Word 8 :=
  ⟨((prefixInputs coeff initial target8).map Prod.snd).toArray, rfl⟩

/-- Rewind the fixed suffix, then recover the eight inputs from the target history. -/
def sparseInputOfState16 (coeff : Nat → Word) (initial : State) (c8 c15 : Word)
    (target16 : State) : Vector Word 8 :=
  prefixInput coeff initial (rewind (tailWord c8 c15) coeff 8 8 target16)

private def prefixPairs (coeff : Nat → Word) (x : Vector Word 8) : List (Word × Word) :=
  List.ofFn fun (i : Fin 8) => (coeff i.val, x[i.val])

private theorem run_eq_foldl (s : State) (inputs : List (Word × Word)) :
    run s inputs = inputs.foldl (fun t kw => round kw.1 kw.2 t) s := by
  induction inputs generalizing s
  all_goals simp_all only [run, List.foldl_nil, List.foldl_cons]

private theorem prefixPairs_mapIdx (coeff : Nat → Word) (x : Vector Word 8) :
    x.toList.mapIdx (fun i w => (coeff i, w)) = prefixPairs coeff x := by
  apply List.ext_getElem (by simp [prefixPairs])
  intro i _ _
  simp only [prefixPairs, List.getElem_mapIdx, Vector.getElem_toList, List.getElem_ofFn]

private theorem state8_eq_run (coeff : Nat → Word) (initial : State) (c8 c15 : Word)
    (x : Vector Word 8) :
    sparseState coeff initial c8 c15 x 8 = run initial (prefixPairs coeff x) := by
  rw [← prefixPairs_mapIdx, run_eq_foldl]
  have agrees (i : Nat) (hi : i < x.toList.length) : x.toList[i] = word (sparseBlock c8 c15 x) i := by
    have h8 : i < 8 := by simpa only [Vector.length_toList] using hi
    rw [Vector.getElem_toList, sparse_word_seed _ _ _ i (by omega), dite_eq_left h8]
  simpa only [Vector.length_toList] using
    (ReferenceRoundState.foldl_eq_state x.toList (word (sparseBlock c8 c15 x)) coeff initial agrees).symm

private theorem prefixInput_words (coeff : Nat → Word) (initial target8 : State) :
    (prefixInput coeff initial target8).toList = (prefixInputs coeff initial target8).map Prod.snd :=
  List.toList_toArray

private theorem prefixInputs_coeffs (coeff : Nat → Word) (initial target8 : State) :
    (prefixInputs coeff initial target8).map Prod.fst = (List.range 8).map coeff := rfl

private theorem prefixPairs_inputs (coeff : Nat → Word) (initial target8 : State) :
    prefixPairs coeff (prefixInput coeff initial target8) = prefixInputs coeff initial target8 := by
  rw [← prefixPairs_mapIdx, prefixInput_words]
  apply List.ext_getElem (by simp)
  intro i _ hi
  have hc : ((prefixInputs coeff initial target8).map Prod.fst)[i]'(by simpa using hi) = coeff i := by
    simp only [prefixInputs_coeffs, List.getElem_map, List.getElem_range]
  simp only [List.getElem_mapIdx, List.getElem_map, ← hc]

private theorem prefix_reaches (coeff : Nat → Word) (initial target8 : State) (c8 c15 : Word) :
    sparseState coeff initial c8 c15 (prefixInput coeff initial target8) 8 = target8 := by
  rw [state8_eq_run, prefixPairs_inputs]
  exact run_to_target initial target8 [] (prefixCoeffs coeff)

private theorem observed_prefix (coeff : Nat → Word) (h : History) (x : Vector Word 8) :
    observedSteps (stateOf h) (prefixPairs coeff x) =
      suffix (prefixCoeffs coeff) (historyOf (run (stateOf h) (prefixPairs coeff x))) := by
  rw [show prefixPairs coeff x =
    [(coeff 0, x[0]), (coeff 1, x[1]), (coeff 2, x[2]), (coeff 3, x[3]),
     (coeff 4, x[4]), (coeff 5, x[5]), (coeff 6, x[6]), (coeff 7, x[7])] from rfl]
  simp only [observedSteps, run, round_nextA, stateOf_push_a, historyOf_stateOf]
  rfl

private theorem prefixInputs_of_run (coeff : Nat → Word) (h : History) (x : Vector Word 8) :
    prefixInputs coeff (stateOf h) (run (stateOf h) (prefixPairs coeff x)) =
      prefixPairs coeff x := by
  rw [prefixInputs, ← observed_prefix, historyOf_stateOf, impliedInputs_observedSteps]

private theorem prefixPairs_words (coeff : Nat → Word) (x : Vector Word 8) :
    (prefixPairs coeff x).map Prod.snd = x.toList := by
  rw [prefixPairs, List.map_ofFn, ← Vector.toList_ofFn]
  exact congrArg Vector.toList Vector.ofFn_getElem

private theorem prefix_inverse (coeff : Nat → Word) (initial : State) (c8 c15 : Word)
    (x : Vector Word 8) :
    prefixInput coeff initial (sparseState coeff initial c8 c15 x 8) = x := by
  rw [state8_eq_run, ← Vector.toList_inj, prefixInput_words,
    show prefixInputs coeff initial (run initial (prefixPairs coeff x)) = prefixPairs coeff x by
      simpa only [stateOf_historyOf] using prefixInputs_of_run coeff (historyOf initial) x,
    prefixPairs_words]

private theorem rewind_sparse_tail (coeff : Nat → Word) (c8 c15 : Word) (x : Vector Word 8)
    (n : Nat) (hn : n ≤ 8) (target : State) :
    rewind (word (sparseBlock c8 c15 x)) coeff 8 n target =
      rewind (tailWord c8 c15) coeff 8 n target := by
  induction n generalizing target with
  | zero => rfl
  | succ n ih =>
    rw [rewind, rewind, sparse_word_seed _ _ _ (8 + n) (by omega),
      dite_eq_right (by omega), ih (by omega)]

theorem sparse_state16_bijection (coeff : Nat → Word) (initial : State) (c8 c15 : Word) :
    (∀ target16, sparseState coeff initial c8 c15
      (sparseInputOfState16 coeff initial c8 c15 target16) 16 = target16) ∧
    (∀ x, sparseInputOfState16 coeff initial c8 c15
      (sparseState coeff initial c8 c15 x 16) = x) := by
  constructor
  case right =>
    intro x
    have h := (ReferenceRoundState.state_add_eq_iff (word (sparseBlock c8 c15 x))
      coeff initial (sparseState coeff initial c8 c15 x 16) 8 8).mp rfl
    rw [rewind_sparse_tail coeff c8 c15 x 8 (by decide)] at h
    exact (congrArg (prefixInput coeff initial) h.symm).trans
      (prefix_inverse coeff initial c8 c15 x)
  case left =>
    intro target16
    apply (ReferenceRoundState.state_add_eq_iff _ coeff initial target16 8 8).mpr
    rw [rewind_sparse_tail coeff c8 c15 _ 8 (by decide)]
    exact prefix_reaches coeff initial _ c8 c15

private theorem sparseInputOfState16_injective (coeff : Nat → Word) (initial : State) (c8 c15 : Word) :
    Function.Injective (sparseInputOfState16 coeff initial c8 c15) :=
  Function.LeftInverse.injective (g := fun x => sparseState coeff initial c8 c15 x 16)
    (sparse_state16_bijection coeff initial c8 c15).1

/-- Free state-16 coordinates: a, b, c, d, h. -/
def sparseStep17Family (coeff : Nat → Word) (initial : State) (c8 c15 tf tg th : Word) :
    Word × Word × Word × Word × Word → Vector Word 8
  | (a, b, c, d, h) => sparseInputOfState16 coeff initial c8 c15 ⟨a, b, c, d, tf, tg, th, h⟩

/-- Free state-16 coordinates: a, b, c, d, g, h. -/
def sparseStep18Family (coeff : Nat → Word) (initial : State) (c8 c15 tg th : Word) :
    Word × Word × Word × Word × Word × Word → Vector Word 8
  | (a, b, c, d, g, h) => sparseInputOfState16 coeff initial c8 c15 ⟨a, b, c, d, tg, th, g, h⟩

/-- Free state-16 coordinates: a, b, c, d, f, g, h. -/
def sparseStep19Family (coeff : Nat → Word) (initial : State) (c8 c15 th : Word) :
    Word × Word × Word × Word × Word × Word × Word → Vector Word 8
  | (a, b, c, d, f, g, h) => sparseInputOfState16 coeff initial c8 c15 ⟨a, b, c, d, th, f, g, h⟩

-- Each round copies e, f, g into f, g, h.
theorem sparse_step17_family_spec (coeff : Nat → Word) (initial : State) (c8 c15 tf tg th : Word) :
    let family := sparseStep17Family coeff initial c8 c15 tf tg th
    Function.Injective family ∧ ∀ p,
      let s := sparseState coeff initial c8 c15 (family p) 17
      s.f = tf ∧ s.g = tg ∧ s.h = th := by
  constructor
  case right =>
    rintro ⟨a, b, c, d, h⟩
    have hs := (sparse_state16_bijection coeff initial c8 c15).1 ⟨a, b, c, d, tf, tg, th, h⟩
    exact ⟨congrArg State.e hs, congrArg State.f hs, congrArg State.g hs⟩
  case left =>
    rintro ⟨a, b, c, d, h⟩ ⟨a', b', c', d', h'⟩ he
    exact congrArg (fun s : State => (s.a, s.b, s.c, s.d, s.h))
      (sparseInputOfState16_injective coeff initial c8 c15 he)

theorem sparse_step18_family_spec (coeff : Nat → Word) (initial : State) (c8 c15 tg th : Word) :
    let family := sparseStep18Family coeff initial c8 c15 tg th
    Function.Injective family ∧ ∀ p,
      let s := sparseState coeff initial c8 c15 (family p) 18
      s.g = tg ∧ s.h = th := by
  constructor
  case right =>
    rintro ⟨a, b, c, d, g, h⟩
    have hs := (sparse_state16_bijection coeff initial c8 c15).1 ⟨a, b, c, d, tg, th, g, h⟩
    exact ⟨congrArg State.e hs, congrArg State.f hs⟩
  case left =>
    rintro ⟨a, b, c, d, g, h⟩ ⟨a', b', c', d', g', h'⟩ he
    exact congrArg (fun s : State => (s.a, s.b, s.c, s.d, s.g, s.h))
      (sparseInputOfState16_injective coeff initial c8 c15 he)

theorem sparse_step19_family_spec (coeff : Nat → Word) (initial : State) (c8 c15 th : Word) :
    let family := sparseStep19Family coeff initial c8 c15 th
    Function.Injective family ∧ ∀ p, (sparseState coeff initial c8 c15 (family p) 19).h = th := by
  constructor
  case right =>
    rintro ⟨a, b, c, d, f, g, h⟩
    exact congrArg State.e ((sparse_state16_bijection coeff initial c8 c15).1 ⟨a, b, c, d, th, f, g, h⟩)
  case left =>
    rintro ⟨a, b, c, d, f, g, h⟩ ⟨a', b', c', d', f', g', h'⟩ he
    exact congrArg (fun s : State => (s.a, s.b, s.c, s.d, s.f, s.g, s.h))
      (sparseInputOfState16_injective coeff initial c8 c15 he)

theorem sparse_step17_arbitrary_fgh (coeff : Nat → Word) (initial : State) (c8 c15 tf tg th : Word) :
    ∃ x : Vector Word 8, let s := sparseState coeff initial c8 c15 x 17
      s.f = tf ∧ s.g = tg ∧ s.h = th :=
  ⟨sparseStep17Family coeff initial c8 c15 tf tg th (0, 0, 0, 0, 0),
    (sparse_step17_family_spec coeff initial c8 c15 tf tg th).2 _⟩

theorem sparse_step18_arbitrary_gh (coeff : Nat → Word) (initial : State) (c8 c15 tg th : Word) :
    ∃ x : Vector Word 8, let s := sparseState coeff initial c8 c15 x 18
      s.g = tg ∧ s.h = th :=
  ⟨sparseStep18Family coeff initial c8 c15 tg th (0, 0, 0, 0, 0, 0),
    (sparse_step18_family_spec coeff initial c8 c15 tg th).2 _⟩

theorem sparse_step19_arbitrary_h (coeff : Nat → Word) (initial : State) (c8 c15 th : Word) :
    ∃ x : Vector Word 8, (sparseState coeff initial c8 c15 x 19).h = th :=
  ⟨sparseStep19Family coeff initial c8 c15 th (0, 0, 0, 0, 0, 0, 0),
    (sparse_step19_family_spec coeff initial c8 c15 th).2 _⟩

end WordRecurrences.StepSparseOuter
