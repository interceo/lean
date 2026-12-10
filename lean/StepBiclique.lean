import StepInitialStructure
import StepSpliceCut

namespace WordRecurrences.StepBiclique

open ReferenceRoundState (state step rewind)
open Step64BackwardWindow (stateFrom stateFrom_eq_state_add)
open StepSpliceCut (RingClosed IndirectMatch3 removeOffset)
open StepInitialStructure (initialStruct4 initialStruct4Words wordForA)

/-- Each pair of controls connects its left checkpoint to its right checkpoint. -/
structure ProductGrid (I J : Type) (coeff : Nat → Word) (m L : Nat) where
  leftState : I → State
  rightState : J → State
  words : I → J → Nat → Word
  grid_correct : ∀ i j, stateFrom (words i j) coeff (leftState i) m L = rightState j

/-- Only the right control is needed before the cut and only the left control
    is needed in the initial prefix and after the cut. -/
def SeparableOutside {I J : Type} {coeff : Nat → Word} {m L : Nat}
    (grid : ProductGrid I J coeff m L) (p R : Nat)
    (fwdWords : J → Nat → Word) (bwdWords : I → Nat → Word) : Prop :=
  (∀ i j t, m + L ≤ t → t < p → grid.words i j t = fwdWords j t) ∧
  (∀ i j t, (t < m ∨ p ≤ t ∧ t < R) → grid.words i j t = bwdWords i t)

private theorem rewind_agree (words other coeff : Nat → Word) (start n : Nat) (s : State)
    (h : ∀ i, i < n → words (start + i) = other (start + i)) :
    rewind words coeff start n s = rewind other coeff start n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [rewind, rewind, h n (Nat.lt_succ_self n)]
    exact ih _ (fun i hi => h i (by omega))

private theorem state_prefix_agree (words other coeff otherCoeff : Nat → Word) (s : State) (n : Nat)
    (hw : ∀ i, i < n → words i = other i) (hk : ∀ i, i < n → coeff i = otherCoeff i) :
    state words coeff s n = state other otherCoeff s n := by
  exact ReferenceRoundState.eq_state_of_initial_and_step other otherCoeff s (state words coeff s) n rfl
    (fun i hi => by rw [state, hw i hi, hk i hi]) n (Nat.le_refl n)

private theorem grid_state_at_cut {I J : Type} {coeff : Nat → Word} {m L : Nat}
    (grid : ProductGrid I J coeff m L) (p : Nat) (hp : m + L ≤ p) (i : I) (j : J)
    (fwd bwd : Nat → Word)
    (hf : ∀ t, m + L ≤ t → t < p → grid.words i j t = fwd t)
    (hb : ∀ t, t < m → grid.words i j t = bwd t) :
    let s0 := rewind bwd coeff 0 m (grid.leftState i)
    state (grid.words i j) coeff s0 p = stateFrom fwd coeff (grid.rightState j) (m + L) (p - (m + L)) := by
  let w := grid.words i j
  let s0 := rewind bwd coeff 0 m (grid.leftState i)
  have hm : state w coeff s0 m = grid.leftState i := by
    simpa only [Nat.zero_add] using
      (ReferenceRoundState.state_add_eq_iff w coeff s0 (grid.leftState i) 0 m).mpr
        (rewind_agree w bwd coeff 0 m (grid.leftState i) (fun i hi => by
          simpa only [Nat.zero_add] using hb i hi)).symm
  have hEnd : state w coeff s0 (m + L) = grid.rightState j := by
    rw [← stateFrom_eq_state_add, hm]
    exact grid.grid_correct i j
  have hFull : stateFrom w coeff (grid.rightState j) (m + L) (p - (m + L)) = state w coeff s0 p := by
    simpa only [hEnd, show m + L + (p - (m + L)) = p by omega] using
      stateFrom_eq_state_add w coeff s0 (m + L) (p - (m + L))
  exact hFull.symm.trans (state_prefix_agree _ _ _ _ _ _
    (fun i hi => hf (m + L + i) (by omega) (by omega)) (fun _ _ => rfl))

private theorem closure_iff_checkpoint (words bwd coeff : Nat → Word) (s0 targetDiff : State)
    (p R : Nat) (hp : p ≤ R) (hb : ∀ t, p ≤ t → t < R → words t = bwd t) :
    RingClosed words coeff s0 targetDiff R ↔
      state words coeff s0 p = rewind bwd coeff p (R - p) (removeOffset targetDiff s0) := by
  rw [StepSpliceCut.ringClosed_iff]
  have h := ReferenceRoundState.state_add_eq_iff words coeff s0 (removeOffset targetDiff s0) p (R - p)
  rw [show p + (R - p) = R by omega,
    rewind_agree words bwd coeff p (R - p) (removeOffset targetDiff s0)
      (fun i hi => hb (p + i) (by omega) (by omega))] at h
  exact h

theorem productGrid_spliceCut_iff {I J : Type} {coeff : Nat → Word} {m L : Nat}
    (grid : ProductGrid I J coeff m L) (p R : Nat) (hp : m + L ≤ p) (hr : p ≤ R)
    (fwdWords : J → Nat → Word) (bwdWords : I → Nat → Word)
    (h : SeparableOutside grid p R fwdWords bwdWords) (i : I) (j : J) (targetDiff : State) :
    let s0 := rewind (bwdWords i) coeff 0 m (grid.leftState i)
    let sFwd := stateFrom (fwdWords j) coeff (grid.rightState j) (m + L) (p - (m + L))
    let sBwd := rewind (bwdWords i) coeff p (R - p) (removeOffset targetDiff s0)
    translateState (state (grid.words i j) coeff s0 R) s0 = targetDiff ↔ sFwd = sBwd := by
  let w := grid.words i j
  let s0 := rewind (bwdWords i) coeff 0 m (grid.leftState i)
  have hf := grid_state_at_cut grid p hp i j (fwdWords j) (bwdWords i)
    (h.1 i j) (fun t ht => h.2 i j t (Or.inl ht))
  have hc := closure_iff_checkpoint w (bwdWords i) coeff s0 targetDiff p R hr
    (fun t hlo hhi => h.2 i j t (Or.inr ⟨hlo, hhi⟩))
  rw [hf] at hc
  exact hc

theorem productGrid_indirect3_necessary {I J : Type} {coeff : Nat → Word} {m L : Nat}
    (grid : ProductGrid I J coeff m L) (p R : Nat) (hp : m + L ≤ p) (hr : p + 3 ≤ R)
    (fwdWords : J → Nat → Word) (bwdWords : I → Nat → Word) (i : I) (j : J) (targetDiff : State)
    (hf : ∀ t, m + L ≤ t → t < p → grid.words i j t = fwdWords j t)
    (hb : ∀ t, (t < m ∨ p + 3 ≤ t ∧ t < R) → grid.words i j t = bwdWords i t) :
    let s0 := rewind (bwdWords i) coeff 0 m (grid.leftState i)
    let sFwd := stateFrom (fwdWords j) coeff (grid.rightState j) (m + L) (p - (m + L))
    let sBwd3 := rewind (bwdWords i) coeff (p + 3) (R - (p + 3)) (removeOffset targetDiff s0)
    translateState (state (grid.words i j) coeff s0 R) s0 = targetDiff → IndirectMatch3 sFwd sBwd3 := by
  let w := grid.words i j
  let s0 := rewind (bwdWords i) coeff 0 m (grid.leftState i)
  let sFwd := stateFrom (fwdWords j) coeff (grid.rightState j) (m + L) (p - (m + L))
  let sBwd3 := rewind (bwdWords i) coeff (p + 3) (R - (p + 3)) (removeOffset targetDiff s0)
  change RingClosed w coeff s0 targetDiff R → IndirectMatch3 sFwd sBwd3
  intro hc
  have hb' : state w coeff s0 (p + 3) = sBwd3 :=
    (closure_iff_checkpoint w (bwdWords i) coeff s0 targetDiff (p + 3) R hr
      (fun t hlo hhi => hb t (Or.inr ⟨hlo, hhi⟩))).mp hc
  have hf' : state w coeff s0 p = sFwd :=
    grid_state_at_cut grid p hp i j (fwdWords j) (bwdWords i) hf (fun t ht => hb t (Or.inl ht))
  rw [← hf', ← hb']
  exact StepSpliceCut.indirectMatch3_word_free (coeff p) (coeff (p + 1)) (coeff (p + 2))
    (w p) (w (p + 1)) (w (p + 2)) (state w coeff s0 p)

private def withWindow {L : Nat} (outside : Nat → Word) (m : Nat) (block : Vector Word L)
    (t : Nat) : Word :=
  if h : m ≤ t ∧ t < m + L then block[t - m]'(by omega) else outside t

private theorem withWindow_at {L : Nat} (outside : Nat → Word) (m : Nat) (block : Vector Word L)
    (i : Nat) (hi : i < L) : withWindow outside m block (m + i) = block[i] := by
  simp only [withWindow, dite_eq_left (show m ≤ m + i ∧ m + i < m + L by omega),
    Nat.add_sub_cancel_left]

private theorem withWindow_outside {L : Nat} (outside : Nat → Word) (m : Nat) (block : Vector Word L)
    (t : Nat) (h : t < m ∨ m + L ≤ t) : withWindow outside m block t = outside t := by
  exact dite_eq_right (by omega)

private theorem stateFrom_window4 (coeff outside : Nat → Word) (m : Nat) (s : State)
    (a1 a2 a3 a4 : Word) :
    let block := initialStruct4Words (coeff m) (coeff (m + 1)) (coeff (m + 2)) (coeff (m + 3)) s a1 a2 a3 a4
    stateFrom (withWindow outside m block) coeff s m 4 =
      initialStruct4 (coeff m) (coeff (m + 1)) (coeff (m + 2)) (coeff (m + 3)) s a1 a2 a3 a4 := by
  let block := initialStruct4Words (coeff m) (coeff (m + 1)) (coeff (m + 2)) (coeff (m + 3)) s a1 a2 a3 a4
  change state (fun i => withWindow outside m block (m + i)) (fun i => coeff (m + i)) s 4 =
    state (fun i => block.toList.getD i 0) (fun i => [coeff m, coeff (m + 1), coeff (m + 2), coeff (m + 3)].getD i 0) s 4
  apply state_prefix_agree
  · intro j hj
    rw [withWindow_at _ _ _ j hj]
    simp only [List.getD_eq_getElem?_getD, Vector.getElem?_toList, Vector.getElem?_eq_getElem hj, Option.getD_some]
  · intro j hj
    have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;> rfl

private theorem stateFrom_window_push {L : Nat} (coeff outside : Nat → Word) (m : Nat)
    (s : State) (block : Vector Word L) (w : Word) :
    stateFrom (withWindow outside m (block.push w)) coeff s m (L + 1) =
      step (coeff (m + L)) w (stateFrom (withWindow outside m block) coeff s m L) := by
  change step (coeff (m + L)) (withWindow outside m (block.push w) (m + L))
    (stateFrom (withWindow outside m (block.push w)) coeff s m L) = _
  rw [withWindow_at _ _ _ L (Nat.lt_succ_self L), Vector.getElem_push_last]
  apply congrArg (step (coeff (m + L)) w)
  apply state_prefix_agree
  · intro i hi
    rw [withWindow_at _ _ _ i (by omega : i < L + 1), withWindow_at _ _ _ i hi, Vector.getElem_push_lt hi]
  · intros
    rfl

/-- Two full-word controls for a four-round window. -/
def productGrid4 (coeff outside : Nat → Word) (m : Nat) (base : State)
    (a1 a2 a3 a4 : Word) : ProductGrid Word Word coeff m 4 where
  leftState v := { base with h := base.h + v }
  rightState u := initialStruct4 (coeff m) (coeff (m + 1)) (coeff (m + 2)) (coeff (m + 3)) base a1 a2 a3 (a4 + u)
  words v u := withWindow outside m
    (initialStruct4Words (coeff m) (coeff (m + 1)) (coeff (m + 2)) (coeff (m + 3))
      { base with h := base.h + v } a1 a2 a3 (a4 + u))
  grid_correct := by
    intro v u
    exact (stateFrom_window4 coeff outside m { base with h := base.h + v } a1 a2 a3 (a4 + u)).trans
      (StepInitialStructure.initialStruct4_bidir_decouple (coeff m) (coeff (m + 1)) (coeff (m + 2))
        (coeff (m + 3)) base a1 a2 a3 a4 u v).2.2.2.2.1

theorem productGrid4_words (coeff outside : Nat → Word) (m : Nat) (base : State)
    (a1 a2 a3 a4 v u : Word) :
    let grid := productGrid4 coeff outside m base a1 a2 a3 a4
    let w := initialStruct4Words (coeff m) (coeff (m + 1)) (coeff (m + 2)) (coeff (m + 3)) base a1 a2 a3 a4
    grid.words v u m = w[0] - v ∧ grid.words v u (m + 1) = w[1] ∧
      grid.words v u (m + 2) = w[2] ∧ grid.words v u (m + 3) = w[3] + u := by
  have h := StepInitialStructure.initialStruct4_bidir_decouple
    (coeff m) (coeff (m + 1)) (coeff (m + 2)) (coeff (m + 3)) base a1 a2 a3 a4 u v
  exact ⟨(withWindow_at _ _ _ 0 (by decide : 0 < 4)).trans h.1,
    (withWindow_at _ _ _ 1 (by decide : 1 < 4)).trans h.2.1,
    (withWindow_at _ _ _ 2 (by decide : 2 < 4)).trans h.2.2.1,
    (withWindow_at _ _ _ 3 (by decide : 3 < 4)).trans h.2.2.2.1⟩

theorem productGrid4_right_shift (coeff outside : Nat → Word) (m : Nat) (base : State)
    (a1 a2 a3 a4 u : Word) :
    let grid := productGrid4 coeff outside m base a1 a2 a3 a4
    let t := grid.rightState 0
    grid.rightState u = { t with a := t.a + u, e := t.e + u } := by
  simpa only [productGrid4, show a4 + (0 : Word) = a4 from BitVec.add_zero a4] using
    (StepInitialStructure.initialStruct4_bidir_decouple (coeff m) (coeff (m + 1)) (coeff (m + 2))
      (coeff (m + 3)) base a1 a2 a3 a4 u 0).2.2.2.2.2

private def chLeft (base : State) (v : Word × Word) : State :=
  { base with h := base.h + v.1, g := base.g + v.2 }

private def chBlock4 (coeff : Nat → Word) (m : Nat) (base : State) (a1 a2 a3 a4 : Word)
    (v : Word × Word) : Vector Word 4 :=
  let w := initialStruct4Words (coeff m) (coeff (m + 1)) (coeff (m + 2)) (coeff (m + 3)) base a1 a2 a3 a4
  #v[w[0] - v.1, w[1] - v.2, w[2], w[3]]

private theorem chBlock4_eq (coeff : Nat → Word) (m : Nat) (base : State) (he : base.e = 0xffffffff)
    (a1 a2 a3 a4 : Word) (v : Word × Word) :
    chBlock4 coeff m base a1 a2 a3 a4 v =
      initialStruct4Words (coeff m) (coeff (m + 1)) (coeff (m + 2)) (coeff (m + 3))
        (chLeft base v) a1 a2 a3 a4 := by
  let mid := { base with g := base.g + v.2 }
  have hg := StepInitialStructure.initialStruct4_w1_linear_g0
    (coeff m) (coeff (m + 1)) (coeff (m + 2)) (coeff (m + 3)) base a1 a2 a3 a4 v.2
  have hh := StepInitialStructure.initialStruct4_w0_linear_h0
    (coeff m) (coeff (m + 1)) (coeff (m + 2)) (coeff (m + 3)) mid a1 a2 a3 a4 v.1
  apply Vector.ext
  intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact (hh.1.trans (congrArg (· - v.1) (hg.2.2.2 he))).symm
  · exact (hh.2.1.trans hg.1).symm
  · exact (hh.2.2.1.trans hg.2.1).symm
  · exact (hh.2.2.2.trans hg.2.2.1).symm

/-- The all-ones selector makes the initial h and g shifts separate. -/
def productGrid5_ch (coeff outside : Nat → Word) (m : Nat) (base : State) (he : base.e = 0xffffffff)
    (a1 a2 a3 a4 a5 : Word) : ProductGrid (Word × Word) Word coeff m 5 :=
  let s4 := initialStruct4 (coeff m) (coeff (m + 1)) (coeff (m + 2)) (coeff (m + 3)) base a1 a2 a3 a4
  let fifth := fun u => wordForA (coeff (m + 4)) s4 (a5 + u)
  { leftState := chLeft base
    rightState := fun u => step (coeff (m + 4)) (fifth u) s4
    words := fun v u => withWindow outside m ((chBlock4 coeff m base a1 a2 a3 a4 v).push (fifth u))
    grid_correct := by
      intro v u
      rw [stateFrom_window_push, chBlock4_eq coeff m base he, stateFrom_window4]
      rw [StepInitialStructure.initialStruct4_state_indep_efgh
        (coeff m) (coeff (m + 1)) (coeff (m + 2)) (coeff (m + 3))
        (chLeft base v) base a1 a2 a3 a4 rfl rfl rfl rfl] }

private theorem wordForA_shift (k a u : Word) (s : State) :
    wordForA k s (a + u) = wordForA k s a + u := by
  simp only [wordForA, BitVec.sub_eq_add_neg]
  ac_rfl

theorem productGrid5_ch_words (coeff outside : Nat → Word) (m : Nat) (base : State) (he : base.e = 0xffffffff)
    (a1 a2 a3 a4 a5 : Word) (v : Word × Word) (u : Word) :
    let grid := productGrid5_ch coeff outside m base he a1 a2 a3 a4 a5
    let w := initialStruct4Words (coeff m) (coeff (m + 1)) (coeff (m + 2)) (coeff (m + 3)) base a1 a2 a3 a4
    let s4 := initialStruct4 (coeff m) (coeff (m + 1)) (coeff (m + 2)) (coeff (m + 3)) base a1 a2 a3 a4
    grid.words v u m = w[0] - v.1 ∧ grid.words v u (m + 1) = w[1] - v.2 ∧
      grid.words v u (m + 2) = w[2] ∧ grid.words v u (m + 3) = w[3] ∧
      grid.words v u (m + 4) = wordForA (coeff (m + 4)) s4 a5 + u := by
  let grid := productGrid5_ch coeff outside m base he a1 a2 a3 a4 a5
  let s4 := initialStruct4 (coeff m) (coeff (m + 1)) (coeff (m + 2)) (coeff (m + 3)) base a1 a2 a3 a4
  let block := (chBlock4 coeff m base a1 a2 a3 a4 v).push (wordForA (coeff (m + 4)) s4 (a5 + u))
  have h (i : Nat) (hi : i < 5) : grid.words v u (m + i) = block[i] :=
    withWindow_at outside m block i hi
  exact ⟨(h 0 (by decide)).trans (Vector.getElem_push_lt (by decide : 0 < 4)),
    (h 1 (by decide)).trans (Vector.getElem_push_lt (by decide : 1 < 4)),
    (h 2 (by decide)).trans (Vector.getElem_push_lt (by decide : 2 < 4)),
    (h 3 (by decide)).trans (Vector.getElem_push_lt (by decide : 3 < 4)),
    (h 4 (by decide)).trans (Vector.getElem_push_last.trans (wordForA_shift _ _ _ _))⟩

theorem productGrid5_ch_right_shift (coeff outside : Nat → Word) (m : Nat) (base : State)
    (he : base.e = 0xffffffff) (a1 a2 a3 a4 a5 u : Word) :
    let grid := productGrid5_ch coeff outside m base he a1 a2 a3 a4 a5
    let t := grid.rightState 0
    grid.rightState u = { t with a := t.a + u, e := t.e + u } := by
  let s4 := initialStruct4 (coeff m) (coeff (m + 1)) (coeff (m + 2)) (coeff (m + 3)) base a1 a2 a3 a4
  have hz (w : Word) : w + 0 = w := BitVec.add_zero w
  simpa only [productGrid5_ch, hz, wordForA_shift] using
    StepInitialStructure.step_word_shift (coeff (m + 4)) (wordForA (coeff (m + 4)) s4 a5) u s4

theorem productGrid4_words_injective (coeff outside : Nat → Word) (m : Nat) (base : State)
    (a1 a2 a3 a4 : Word) :
    Function.Injective (fun vu : Word × Word => (productGrid4 coeff outside m base a1 a2 a3 a4).words vu.1 vu.2) := by
  intro x y he
  have hx := productGrid4_words coeff outside m base a1 a2 a3 a4 x.1 x.2
  have hy := productGrid4_words coeff outside m base a1 a2 a3 a4 y.1 y.2
  exact Prod.ext ((BitVec.sub_right_inj _).mp (hx.1.symm.trans ((congrArg (· m) he).trans hy.1)))
    ((BitVec.add_right_inj _).mp (hx.2.2.2.symm.trans ((congrArg (· (m + 3)) he).trans hy.2.2.2)))

theorem productGrid5_ch_words_injective (coeff outside : Nat → Word) (m : Nat) (base : State)
    (he : base.e = 0xffffffff) (a1 a2 a3 a4 a5 : Word) :
    Function.Injective (fun vu : (Word × Word) × Word =>
      (productGrid5_ch coeff outside m base he a1 a2 a3 a4 a5).words vu.1 vu.2) := by
  intro x y eq
  have hx := productGrid5_ch_words coeff outside m base he a1 a2 a3 a4 a5 x.1 x.2
  have hy := productGrid5_ch_words coeff outside m base he a1 a2 a3 a4 a5 y.1 y.2
  exact Prod.ext
    (Prod.ext ((BitVec.sub_right_inj _).mp (hx.1.symm.trans ((congrArg (· m) eq).trans hy.1)))
      ((BitVec.sub_right_inj _).mp (hx.2.1.symm.trans ((congrArg (· (m + 1)) eq).trans hy.2.1))))
    ((BitVec.add_right_inj _).mp (hx.2.2.2.2.symm.trans ((congrArg (· (m + 4)) eq).trans hy.2.2.2.2)))

private def wordControl (n : Nat) (i : Fin (2 ^ (32 + n))) : Word × BitVec n :=
  let x := BitVec.ofFin i
  (x.extractLsb' n 32, x.extractLsb' 0 n)

private theorem wordControl_bijective (n : Nat) : Function.Injective (wordControl n) ∧ Function.Surjective (wordControl n) := by
  have recover (x : BitVec (32 + n)) : x.extractLsb' n 32 ++ x.extractLsb' 0 n = x := by
    apply BitVec.eq_of_toNat_eq
    simpa only [BitVec.toNat_cast, BitVec.toNat_append, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.add_sub_cancel_left] using
      congrArg BitVec.toNat (BitVec.eq_extractLsb'_append_extractLsb' x 32 (Nat.le_add_right 32 n)).symm
  constructor
  · intro i j h
    exact congrArg BitVec.toFin ((recover (BitVec.ofFin i)).symm.trans
      ((congrArg (fun p : Word × BitVec n => p.1 ++ p.2) h).trans (recover (BitVec.ofFin j))))
  · rintro ⟨a, b⟩
    exact ⟨(a ++ b).toFin, Prod.ext BitVec.extractLsb'_append_eq_left BitVec.extractLsb'_append_eq_right⟩

private def threeWordControls (i : Fin (2 ^ 96)) : (Word × Word) × Word :=
  let p := wordControl 64 i
  (wordControl 32 p.2.toFin, p.1)

private theorem threeWordControls_bijective : Function.Injective threeWordControls ∧ Function.Surjective threeWordControls := by
  constructor
  · intro i j h
    apply (wordControl_bijective 64).1
    exact Prod.ext (congrArg Prod.snd h)
      (congrArg BitVec.ofFin ((wordControl_bijective 32).1 (congrArg Prod.fst h)))
  · rintro ⟨left, right⟩
    obtain ⟨lo, hlo⟩ := (wordControl_bijective 32).2 left
    obtain ⟨i, hi⟩ := (wordControl_bijective 64).2 (right, BitVec.ofFin lo)
    exact ⟨i, Prod.ext
      (by simpa only [threeWordControls, hi, BitVec.toFin_ofFin] using hlo)
      (congrArg Prod.fst hi)⟩

private theorem grid_exact_index {I J : Type} {coeff : Nat → Word} {m L N : Nat}
    (grid : ProductGrid I J coeff m L) (label : Fin N → I × J) (hl : Function.Injective label ∧ Function.Surjective label)
    (hi : Function.Injective (fun vu : I × J => grid.words vu.1 vu.2)) :
    ∃ index : Fin N → (Nat → Word), Function.Injective index ∧
      ∀ w, (∃ i, index i = w) ↔ ∃ v u, grid.words v u = w := by
  refine ⟨fun i => grid.words (label i).1 (label i).2, fun _ _ h => hl.1 (hi h), ?_⟩
  intro w
  exact ⟨fun ⟨i, h⟩ => ⟨(label i).1, (label i).2, h⟩,
    fun ⟨v, u, h⟩ => let ⟨i, he⟩ := hl.2 (v, u)
      ⟨i, (congrArg (fun vu : I × J => grid.words vu.1 vu.2) he).trans h⟩⟩

theorem productGrid4_size (coeff outside : Nat → Word) (m : Nat) (base : State)
    (a1 a2 a3 a4 : Word) :
    let grid := productGrid4 coeff outside m base a1 a2 a3 a4
    ∃ index : Fin (2 ^ 64) → (Nat → Word), Function.Injective index ∧
      ∀ w, (∃ i, index i = w) ↔ ∃ v u, grid.words v u = w :=
  grid_exact_index _ (wordControl 32) (wordControl_bijective 32)
    (productGrid4_words_injective coeff outside m base a1 a2 a3 a4)

theorem productGrid5_ch_size (coeff outside : Nat → Word) (m : Nat) (base : State)
    (he : base.e = 0xffffffff) (a1 a2 a3 a4 a5 : Word) :
    let grid := productGrid5_ch coeff outside m base he a1 a2 a3 a4 a5
    ∃ index : Fin (2 ^ 96) → (Nat → Word), Function.Injective index ∧
      ∀ w, (∃ i, index i = w) ↔ ∃ v u, grid.words v u = w :=
  grid_exact_index _ threeWordControls threeWordControls_bijective
    (productGrid5_ch_words_injective coeff outside m base he a1 a2 a3 a4 a5)

private theorem separableOutside_of_common {I J : Type} {coeff : Nat → Word} {m L : Nat}
    (grid : ProductGrid I J coeff m L) (p R : Nat) (hp : m + L ≤ p) (outside : Nat → Word)
    (h : ∀ i j t, (t < m ∨ m + L ≤ t) → grid.words i j t = outside t) :
    SeparableOutside grid p R (fun _ => outside) (fun _ => outside) :=
  ⟨fun i j t ht _ => h i j t (Or.inr ht),
    fun i j t ht => h i j t (ht.imp id (fun hh => Nat.le_trans hp hh.1))⟩

theorem productGrid4_separableOutside (coeff outside : Nat → Word) (m p R : Nat) (hp : m + 4 ≤ p)
    (base : State) (a1 a2 a3 a4 : Word) :
    SeparableOutside (productGrid4 coeff outside m base a1 a2 a3 a4) p R
      (fun _ => outside) (fun _ => outside) :=
  separableOutside_of_common _ p R hp outside (fun _ _ t h => withWindow_outside _ _ _ t h)

theorem productGrid5_ch_separableOutside (coeff outside : Nat → Word) (m p R : Nat) (hp : m + 5 ≤ p)
    (base : State) (he : base.e = 0xffffffff) (a1 a2 a3 a4 a5 : Word) :
    SeparableOutside (productGrid5_ch coeff outside m base he a1 a2 a3 a4 a5) p R
      (fun _ => outside) (fun _ => outside) :=
  separableOutside_of_common _ p R hp outside (fun _ _ t h => withWindow_outside _ _ _ t h)

/-- Evaluate each endpoint key once, then compare the cached keys. -/
def matchingPairs {I J K : Type} [DecidableEq K] (xs : List I) (ys : List J)
    (f : J → K) (g : I → K) : List (I × J) :=
  let left := xs.map fun i => (i, g i)
  let right := ys.map fun j => (j, f j)
  left.flatMap fun (i, a) => right.filterMap fun (j, b) => if b = a then some (i, j) else none

theorem mem_matchingPairs_iff {I J K : Type} [DecidableEq K] (xs : List I) (ys : List J)
    (f : J → K) (g : I → K) (i : I) (j : J) :
    (i, j) ∈ matchingPairs xs ys f g ↔ i ∈ xs ∧ j ∈ ys ∧ f j = g i := by
  simp only [matchingPairs, List.mem_flatMap, List.mem_map, List.mem_filterMap]
  constructor
  · rintro ⟨_, ⟨i', hi, rfl⟩, _, ⟨j', hj, rfl⟩, h⟩
    split at h
    · rename_i hkey
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨hi, hj, hkey⟩
    · cases h
  · rintro ⟨hi, hj, h⟩
    exact ⟨(i, g i), ⟨i, hi, rfl⟩, (j, f j), ⟨j, hj, rfl⟩, by simp only [h, ite_true]⟩

theorem matchingPairs_sound {I J K : Type} [DecidableEq K] (xs : List I) (ys : List J)
    (f : J → K) (g : I → K) (i : I) (j : J) (h : (i, j) ∈ matchingPairs xs ys f g) : f j = g i :=
  ((mem_matchingPairs_iff xs ys f g i j).mp h).2.2

theorem mem_matchingPairs_productGrid_iff {I J : Type} {coeff : Nat → Word} {m L : Nat}
    (grid : ProductGrid I J coeff m L) (p R : Nat) (hp : m + L ≤ p) (hr : p ≤ R)
    (fwdWords : J → Nat → Word) (bwdWords : I → Nat → Word)
    (h : SeparableOutside grid p R fwdWords bwdWords) (xs : List I) (ys : List J) (i : I) (j : J)
    (targetDiff : State) :
    let start := fun i => rewind (bwdWords i) coeff 0 m (grid.leftState i)
    let f := fun j => stateFrom (fwdWords j) coeff (grid.rightState j) (m + L) (p - (m + L))
    let g := fun i => rewind (bwdWords i) coeff p (R - p) (removeOffset targetDiff (start i))
    (i, j) ∈ matchingPairs xs ys f g ↔
      i ∈ xs ∧ j ∈ ys ∧ translateState (state (grid.words i j) coeff (start i) R) (start i) = targetDiff := by
  have hcut := productGrid_spliceCut_iff grid p R hp hr fwdWords bwdWords h i j targetDiff
  dsimp only at hcut ⊢
  rw [mem_matchingPairs_iff, ← hcut]

/-- Count endpoint evaluations by their table entries, and pair tests by the table product. -/
theorem evaluation_cost_add_vs_mul {I J K : Type} (xs : List I) (ys : List J) (f : J → K) (g : I → K) :
    let left := xs.map fun i => (i, g i)
    let right := ys.map fun j => (j, f j)
    left.length + right.length = xs.length + ys.length ∧
      (left.flatMap fun l => right.map (fun r => (l, r))).length = xs.length * ys.length := by
  simp only [List.length_map, List.length_flatMap, List.map_const', List.sum_replicate_nat, and_self]

theorem evaluation_cost_powers {I J : Type} (xs : List I) (ys : List J) (a b : Nat)
    (hx : xs.length = 2 ^ a) (hy : ys.length = 2 ^ b) :
    xs.length + ys.length = 2 ^ a + 2 ^ b ∧ xs.length * ys.length = 2 ^ (a + b) := by
  rw [hx, hy, Nat.pow_add]
  exact ⟨rfl, rfl⟩

/-- The factor 2^(min a b - 1) as an inequality with no rounding. -/
theorem evaluation_speedup_cross_mul (a b : Nat) :
    (2 ^ a + 2 ^ b) * 2 ^ min a b ≤ 2 * 2 ^ (a + b) := by
  have ha : (2 : Nat) ^ a ≤ 2 ^ max a b := Nat.pow_le_pow_right (by decide) (by omega)
  have hb : (2 : Nat) ^ b ≤ 2 ^ max a b := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ (2 ^ max a b + 2 ^ max a b) * 2 ^ min a b := Nat.mul_le_mul_right _ (Nat.add_le_add ha hb)
    _ = _ := by
      rw [← Nat.two_mul, Nat.mul_assoc, ← Nat.pow_add, show max a b + min a b = a + b by omega]

/-- For nontrivial tables the same lower bound holds with natural-number division. -/
theorem evaluation_speedup_lower_bound (a b : Nat) (h : 0 < min a b) :
    2 ^ (min a b - 1) ≤ 2 ^ (a + b) / (2 ^ a + 2 ^ b) := by
  have hpos : 0 < (2 : Nat) ^ a + 2 ^ b := Nat.add_pos_left (Nat.pow_pos (by decide)) _
  apply (Nat.le_div_iff_mul_le hpos).mpr
  have he : (2 : Nat) ^ min a b = 2 * 2 ^ (min a b - 1) :=
    (congrArg (fun n => (2 : Nat) ^ n) (show min a b = (min a b - 1).succ by omega)).trans Nat.pow_succ'
  have hc := evaluation_speedup_cross_mul a b
  rw [he] at hc
  apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hc

end WordRecurrences.StepBiclique
