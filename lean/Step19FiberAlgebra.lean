import ReferenceRoundState
import Q0Fiber
import Q0Ordered

namespace WordRecurrences.Step19FiberAlgebra

open Schedule21

private def parity (v : Word) : Bool :=
  (v.getLsbD 0 ^^ v.getLsbD 4) ^^ v.getLsbD 15

-- The low 16 output bits of the upper-half linear map have the parity 0 ⊕ 4 ⊕ 15.
private def lowHalf (y : BitVec 16) (lo : BitVec 15) : Word :=
  let l := lo.setWidth 32
  l ||| ((BitVec.ofBool (parity ((l + y.setWidth 32) ^^^ smallSigma0 l))).setWidth 32 <<< 15)

private def low16Word (y : BitVec 16) (p : BitVec 15 × Bool) : Word :=
  let lo := lowHalf y p.1
  let v := ((lo + y.setWidth 32) ^^^ smallSigma0 lo).setWidth 16
  lo ||| q0High ((BitVec.ofBool p.2 ++ v).setWidth 32)

private theorem low16Word_spec (y : BitVec 16) (lo : BitVec 15) (free : Bool) :
    (sigma0Difference (low16Word y (lo, free))).setWidth 16 = y := by
  simp only [low16Word, lowHalf, q0High, parity, sigma0Difference, smallSigma0]
  bv_decide

def low16Encode (y : BitVec 16) (p : BitVec 15 × Bool) :
    {x : Word // (sigma0Difference x).setWidth 16 = y} :=
  ⟨low16Word y p, low16Word_spec y p.1 p.2⟩

private def freeBit (x : Word) : Bool :=
  (smallSigma0 (x &&& 0xffff0000) ^^^ (x &&& 0xffff0000)).getLsbD 16

def low16Decode (y : BitVec 16) (x : {x : Word // (sigma0Difference x).setWidth 16 = y}) :
    BitVec 15 × Bool :=
  (x.val.setWidth 15, freeBit x.val)

theorem low16Encode_decode (y : BitVec 16)
    (x : {x : Word // (sigma0Difference x).setWidth 16 = y}) :
    low16Encode y (low16Decode y x) = x := by
  apply Subtype.ext
  have hx := x.property
  change low16Word y (x.val.setWidth 15, freeBit x.val) = x.val
  simp only [low16Word, lowHalf, freeBit, q0High, parity, sigma0Difference, smallSigma0] at *
  bv_decide

theorem low16Decode_encode (y : BitVec 16) (p : BitVec 15 × Bool) :
    low16Decode y (low16Encode y p) = p := by
  obtain ⟨lo, free⟩ := p
  simp only [low16Decode, low16Encode, Prod.mk.injEq, low16Word, lowHalf, freeBit,
    q0High, parity, smallSigma0]
  bv_decide

/-- A fixed 16-step checkpoint with prescribed final seed words and first observation. -/
structure Slice where
  coeff : Nat → Word
  initial : State
  state16 : State
  low : BitVec 8
  w14 : Word
  w15 : Word
  a1 : Word
  hi : BitVec 24

namespace Slice

private abbrev checkpoint (c : Slice) : History := historyOf c.state16

def a8 (c : Slice) : Word :=
  let h := c.checkpoint
  impliedWord (c.coeff 15) ⟨h.x1, h.x2, h.x3, h.x4, h.x5, h.x6, h.x7, 0⟩ h.x0 - c.w15

def a7 (c : Slice) : Word :=
  let h := c.checkpoint
  impliedWord (c.coeff 14) ⟨h.x2, h.x3, h.x4, h.x5, h.x6, h.x7, c.a8, 0⟩ h.x1 - c.w14

def a6 (c : Slice) : Word :=
  let h := c.checkpoint
  impliedWord (c.coeff 13) ⟨h.x3, h.x4, h.x5, h.x6, h.x7, c.a8, c.a7, 0⟩ h.x2 -
    (c.hi ++ c.low)

private def observations (c : Slice) (a2 a3 a4 a5 : Word) : List (Word × Word) :=
  [(c.coeff 0, c.a1), (c.coeff 1, a2), (c.coeff 2, a3), (c.coeff 3, a4),
   (c.coeff 4, a5), (c.coeff 5, c.a6), (c.coeff 6, c.a7), (c.coeff 7, c.a8)]

private def tailCoeffs (c : Slice) : History :=
  ⟨c.coeff 15, c.coeff 14, c.coeff 13, c.coeff 12, c.coeff 11, c.coeff 10, c.coeff 9, c.coeff 8⟩

private def inputs (c : Slice) (a2 a3 a4 a5 : Word) : List (Word × Word) :=
  impliedInputs (historyOf c.initial)
    (c.observations a2 a3 a4 a5 ++ suffix c.tailCoeffs c.checkpoint)

def seed (c : Slice) (a2 a3 a4 a5 : Word) : Vector Word 16 :=
  ⟨((c.inputs a2 a3 a4 a5).map Prod.snd).toArray, rfl⟩

private theorem run_eq_foldl (s : State) (inputs : List (Word × Word)) :
    run s inputs = inputs.foldl (fun t kw => round kw.1 kw.2 t) s := by
  induction inputs generalizing s
  all_goals simp_all only [run, List.foldl_nil, List.foldl_cons]

private theorem seed_toList (c : Slice) (a2 a3 a4 a5 : Word) :
    (c.seed a2 a3 a4 a5).toList = (c.inputs a2 a3 a4 a5).map Prod.snd :=
  List.toList_toArray

private theorem oldest_for_word (k : Word) (h : History) (next want : Word) :
    impliedWord k { h with x7 := impliedWord k { h with x7 := 0#32 } next - want } next =
      want := by
  rw [impliedWord_oldest, BitVec.sub_eq_iff_eq_add, BitVec.add_comm want, BitVec.sub_add_cancel]

theorem seed_boundary (c : Slice) (a2 a3 a4 a5 : Word) :
    (c.seed a2 a3 a4 a5)[13] = c.hi ++ c.low ∧
    (c.seed a2 a3 a4 a5)[14] = c.w14 ∧ (c.seed a2 a3 a4 a5)[15] = c.w15 := by
  exact ⟨
    oldest_for_word (c.coeff 13)
      ⟨c.checkpoint.x3, c.checkpoint.x4, c.checkpoint.x5, c.checkpoint.x6,
        c.checkpoint.x7, c.a8, c.a7, 0⟩ c.checkpoint.x2 (c.hi ++ c.low),
    oldest_for_word (c.coeff 14)
      ⟨c.checkpoint.x2, c.checkpoint.x3, c.checkpoint.x4, c.checkpoint.x5,
        c.checkpoint.x6, c.checkpoint.x7, c.a8, 0⟩ c.checkpoint.x1 c.w14,
    oldest_for_word (c.coeff 15)
      ⟨c.checkpoint.x1, c.checkpoint.x2, c.checkpoint.x3, c.checkpoint.x4,
        c.checkpoint.x5, c.checkpoint.x6, c.checkpoint.x7, 0⟩ c.checkpoint.x0 c.w15⟩

private theorem inputs_coeffs (c : Slice) (a2 a3 a4 a5 : Word) :
    (c.inputs a2 a3 a4 a5).map Prod.fst = (List.range 16).map c.coeff := rfl

private theorem inputs_mapIdx (c : Slice) (a2 a3 a4 a5 : Word) :
    (c.seed a2 a3 a4 a5).toList.mapIdx (fun i w => (c.coeff i, w)) =
      c.inputs a2 a3 a4 a5 := by
  apply List.ext_getElem (by simp [seed_toList])
  intro i _ hi
  have hi' : i < ((c.inputs a2 a3 a4 a5).map Prod.fst).length := by simpa using hi
  have hc : ((c.inputs a2 a3 a4 a5).map Prod.fst)[i] = c.coeff i := by
    simp only [inputs_coeffs, List.getElem_map, List.getElem_range]
  simp only [List.getElem_mapIdx, seed_toList, List.getElem_map, ← hc]

theorem state16_eq (c : Slice) (a2 a3 a4 a5 : Word) :
    ReferenceRoundState.state (ReferenceSchedule.word (c.seed a2 a3 a4 a5))
      c.coeff c.initial 16 = c.state16 := by
  rw [← ReferenceRoundState.scheduledState_eq_state_add 0, Schedule.scheduledState,
    show Schedule.rolling 0 (c.seed a2 a3 a4 a5) = (c.seed a2 a3 a4 a5).toList from rfl,
    c.inputs_mapIdx, ← run_eq_foldl]
  exact run_to_target c.initial c.state16 (c.observations a2 a3 a4 a5) c.tailCoeffs


def selector (c : Slice) : Word :=
  0xffffffff - (c.checkpoint.x7 - temp2 c.a8 c.a7 c.a6)

def selectedSeed (c : Slice) (a2 a3 : Word) : Vector Word 16 :=
  c.seed a2 a3 c.selector c.selector

private def w0 (c : Slice) : Word :=
  impliedWord (c.coeff 0) (historyOf c.initial) c.a1

def b1 (c : Slice) : Word :=
  impliedWord (c.coeff 1) (push (historyOf c.initial) c.a1) 0

def b2 (c : Slice) (a2 : Word) : Word :=
  impliedWord (c.coeff 2) (push (push (historyOf c.initial) c.a1) a2) 0

private def w9Base (c : Slice) (a3 a4 a5 : Word) : Word :=
  let h := c.checkpoint
  impliedWord (c.coeff 9) ⟨h.x7, c.a8, c.a7, c.a6, a5, a4, a3, 0⟩ h.x6

private def w10Base (c : Slice) : Word :=
  let h := c.checkpoint
  impliedWord (c.coeff 10) ⟨h.x6, h.x7, c.a8, c.a7, c.a6, c.selector, c.selector, 0⟩ h.x5

private def base16 (c : Slice) (a3 a4 a5 : Word) : Word :=
  c.w0 + smallSigma1 c.w14 + (c.w9Base a3 a4 a5 + c.b1)

def rhs16 (c : Slice) (a3 a4 a5 want : Word) : Word :=
  want - c.base16 a3 a4 a5

private def base17 (c : Slice) (a2 : Word) : Word :=
  (a2 + c.b1) + smallSigma1 c.w15 + (c.w10Base + c.b2 a2)

def rhs17 (c : Slice) (a2 want : Word) : Word :=
  want - c.base17 a2

private theorem impliedWord_next (k : Word) (h : History) (next : Word) :
    impliedWord k h next = next + impliedWord k h 0#32 := by
  simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]

private theorem seed_w0 (c : Slice) (a2 a3 a4 a5 : Word) :
    (c.seed a2 a3 a4 a5)[0] = c.w0 := rfl

private theorem seed_w1 (c : Slice) (a2 a3 a4 a5 : Word) :
    (c.seed a2 a3 a4 a5)[1] = a2 + c.b1 :=
  impliedWord_next ..

private theorem seed_w2 (c : Slice) (a2 a3 a4 a5 : Word) :
    (c.seed a2 a3 a4 a5)[2] = a3 + c.b2 a2 :=
  impliedWord_next ..

private theorem seed_w9 (c : Slice) (a2 a3 a4 a5 : Word) :
    (c.seed a2 a3 a4 a5)[9] = c.w9Base a3 a4 a5 - a2 := by
  exact impliedWord_oldest (c.coeff 9)
    ⟨c.checkpoint.x7, c.a8, c.a7, c.a6, a5, a4, a3, 0⟩ c.checkpoint.x6 a2

private theorem selected_w9 (c : Slice) (a2 a3 : Word) :
    (c.selectedSeed a2 a3)[9] = c.w9Base 0 c.selector c.selector - a2 := by
  exact w9_affine18 (c.coeff 9) c.checkpoint.x7 c.a8 c.a7 c.a6 c.checkpoint.x6 a2 a3

private theorem selected_w10 (c : Slice) (a2 a3 : Word) :
    (c.selectedSeed a2 a3)[10] = c.w10Base - a3 := by
  exact impliedWord_oldest (c.coeff 10)
    ⟨c.checkpoint.x6, c.checkpoint.x7, c.a8, c.a7, c.a6, c.selector, c.selector, 0⟩ c.checkpoint.x5 a3

private theorem word16_schedule (seed : Vector Word 16) :
    ReferenceSchedule.word seed 16 = scheduleWord seed[14] seed[9] seed[1] seed[0] := by
  simp (disch := decide) only [ReferenceSchedule.word_step seed 16, Nat.reduceSub,
    ReferenceSchedule.word_seed, scheduleWord]
  exact BitVec.add_comm ..

private theorem word17_schedule (seed : Vector Word 16) :
    ReferenceSchedule.word seed 17 = scheduleWord seed[15] seed[10] seed[2] seed[1] := by
  simp (disch := decide) only [ReferenceSchedule.word_step seed 17, Nat.reduceSub,
    ReferenceSchedule.word_seed, scheduleWord]
  exact BitVec.add_comm ..

theorem word16_eq_iff (c : Slice) (a2 a3 a4 a5 want : Word) :
    ReferenceSchedule.word (c.seed a2 a3 a4 a5) 16 = want ↔
      a2 + c.b1 ∈ q0Solutions (c.rhs16 a3 a4 a5 want) := by
  rw [word16_schedule, (c.seed_boundary a2 a3 a4 a5).2.1, seed_w9, seed_w1, seed_w0,
    mem_q0Solutions, schedule16_isolate, rhs16, base16]

theorem selected_word16_indep_a3 (c : Slice) (a2 a3 a3' : Word) :
    ReferenceSchedule.word (c.selectedSeed a2 a3) 16 =
      ReferenceSchedule.word (c.selectedSeed a2 a3') 16 := by
  rw [word16_schedule, word16_schedule, selected_w9, selected_w9]
  simp only [selectedSeed, (seed_boundary ..).2.1, seed_w1, seed_w0]

private theorem reconstruct_low (x y : Word) :
    (reconstructQ0 x y).setWidth 16 = x.setWidth 16 := by
  simp only [reconstructQ0, q0High]
  bv_decide

private theorem q0_nodup (y : Word) : (q0Solutions y).Nodup := by
  unfold q0Solutions
  apply List.pairwise_filterMap.mpr
  apply (List.nodup_range (n := 65536)).imp_of_mem
  intro n m hn hm hne x hx z hz
  rintro rfl
  have recover (i : Nat) (hi : i ∈ List.range 65536)
      (hs : (if sigma0Difference (reconstructQ0 (BitVec.ofNat 32 i) y) = y
        then some (reconstructQ0 (BitVec.ofNat 32 i) y) else none) = some x) :
      (x.setWidth 16).toNat = i := by
    have he : reconstructQ0 (BitVec.ofNat 32 i) y = x := by
      split at hs <;> simp_all only [Option.some.injEq, reduceCtorEq]
    rw [← he, reconstruct_low, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    simp only [Nat.mod_eq_of_lt (List.mem_range.mp hi : i < 2 ^ 16),
      Nat.mod_eq_of_lt (Nat.lt_trans (List.mem_range.mp hi) (by decide : 65536 < 2 ^ 32))]
  exact hne ((recover n hn hx).symm.trans (recover m hm hz))

private theorem roots_length (y : Word) : (q0SolutionsOrdered y).length ≤ 2048 := by
  rw [q0SolutionsOrdered_eq]
  exact q0Fiber_length_le_2048 _ y (q0_nodup y) (fun x hx => (mem_q0Solutions x y).1 hx)

private theorem mem_shifted_roots (x b y : Word) :
    x ∈ (q0SolutionsOrdered y).map (· - b) ↔ x + b ∈ q0Solutions y := by
  simp only [List.mem_map, q0SolutionsOrdered_eq, BitVec.sub_eq_iff_eq_add, exists_eq_right]

def firstRoots (c : Slice) (want : Word) : List Word :=
  (q0SolutionsOrdered (c.rhs16 0 c.selector c.selector want)).map (· - c.b1)

def secondRoots (c : Slice) (a2 want : Word) : List Word :=
  (q0SolutionsOrdered (c.rhs17 a2 want)).map (· - c.b2 a2)

private theorem selected_word17_value (c : Slice) (a2 a3 : Word) :
    ReferenceSchedule.word (c.selectedSeed a2 a3) 17 =
      sigma0Difference (a3 + c.b2 a2) + c.base17 a2 := by
  rw [word17_schedule, selected_w10, selectedSeed, (seed_boundary ..).2.2, seed_w2, seed_w1]
  exact (schedule16_isolate ..).2 (BitVec.add_sub_cancel ..).symm

theorem selected_word16_iff (c : Slice) (a2 a3 want : Word) :
    ReferenceSchedule.word (c.selectedSeed a2 a3) 16 = want ↔ a2 ∈ c.firstRoots want := by
  rw [c.selected_word16_indep_a3 a2 a3 0, selectedSeed, word16_eq_iff, firstRoots,
    mem_shifted_roots]

theorem selected_word17_iff (c : Slice) (a2 a3 want : Word) :
    ReferenceSchedule.word (c.selectedSeed a2 a3) 17 = want ↔ a3 ∈ c.secondRoots a2 want := by
  rw [selected_word17_value, secondRoots, mem_shifted_roots, mem_q0Solutions, rhs17,
    BitVec.eq_sub_iff_add_eq]

theorem firstRoots_length (c : Slice) (want : Word) : (c.firstRoots want).length ≤ 2048 := by
  simpa only [firstRoots, List.length_map] using roots_length (c.rhs16 0 c.selector c.selector want)

theorem secondRoots_length (c : Slice) (a2 want : Word) : (c.secondRoots a2 want).length ≤ 2048 := by
  simpa only [secondRoots, List.length_map] using roots_length (c.rhs17 a2 want)

end Slice

def eBase (coeff : Nat → Word) (i : Nat) (s : State) : Word :=
  s.d + temp1Base (coeff i) s

private theorem step_e (coeff : Nat → Word) (i : Nat) (s : State) (w : Word) :
    (ReferenceRoundState.step (coeff i) w s).e = w + eBase coeff i s := by
  simp only [ReferenceRoundState.step, eBase, temp1Base]
  ac_rfl

namespace Slice

abbrev after (c : Slice) (seed : Vector Word 16) (n : Nat) : State :=
  ReferenceRoundState.state (ReferenceSchedule.word seed) c.coeff c.initial n

private theorem after_succ (c : Slice) (seed : Vector Word 16) (i : Nat) :
    c.after seed (i + 1) = ReferenceRoundState.step (c.coeff i)
      (ReferenceSchedule.word seed i) (c.after seed i) := rfl

private theorem after17 (c : Slice) (a2 a3 a4 a5 : Word) :
    c.after (c.seed a2 a3 a4 a5) 17 = ReferenceRoundState.step (c.coeff 16)
      (ReferenceSchedule.word (c.seed a2 a3 a4 a5) 16) c.state16 := by
  rw [after_succ c _ 16, show c.after (c.seed a2 a3 a4 a5) 16 = c.state16 from c.state16_eq ..]

def wanted16 (c : Slice) (targetE17 : Word) : Word :=
  targetE17 - eBase c.coeff 16 c.state16

def target17 (c : Slice) (targetE17 : Word) : State :=
  ReferenceRoundState.step (c.coeff 16) (c.wanted16 targetE17) c.state16

def wanted17 (c : Slice) (targetE17 targetE18 : Word) : Word :=
  targetE18 - eBase c.coeff 17 (c.target17 targetE17)

def target18 (c : Slice) (targetE17 targetE18 : Word) : State :=
  ReferenceRoundState.step (c.coeff 17)
    (c.wanted17 targetE17 targetE18) (c.target17 targetE17)

def wanted18Low (c : Slice) (targetE17 targetE18 : Word) (targetE19Low : BitVec 16) :
    BitVec 16 :=
  (targetE19Low.setWidth 32 - eBase c.coeff 18 (c.target18 targetE17 targetE18)).setWidth 16

def rhs17Low (c : Slice) (a2 targetE17 : Word) (targetE18Low : BitVec 16) : BitVec 16 :=
  (targetE18Low.setWidth 32 - (c.base17 a2 + eBase c.coeff 17 (c.target17 targetE17))).setWidth 16

end Slice

theorem step18_e17_eq_iff (c : Slice) (a2 a3 a4 a5 targetE17 : Word) :
    (c.after (c.seed a2 a3 a4 a5) 17).e = targetE17 ↔
      ReferenceSchedule.word (c.seed a2 a3 a4 a5) 16 = c.wanted16 targetE17 := by
  rw [Slice.after17, step_e, Slice.wanted16, BitVec.eq_sub_iff_add_eq]

theorem step18_e17_roots_iff (c : Slice) (a2 a3 a4 a5 targetE17 : Word) :
    (c.after (c.seed a2 a3 a4 a5) 17).e = targetE17 ↔
      a2 + c.b1 ∈ q0Solutions (c.rhs16 a3 a4 a5 (c.wanted16 targetE17)) :=
  (step18_e17_eq_iff ..).trans (c.word16_eq_iff ..)

theorem step18_e17_length_le (c : Slice) (a3 a4 a5 targetE17 : Word) (xs : List Word)
    (hnd : xs.Nodup) (hmem : ∀ a2 ∈ xs, (c.after (c.seed a2 a3 a4 a5) 17).e = targetE17) :
    xs.length ≤ 2048 := by
  exact Nat.le_trans (hnd.length_le_of_subset (fun a2 ha =>
    (Slice.mem_shifted_roots ..).2 ((step18_e17_roots_iff ..).1 (hmem a2 ha))))
    (by simpa only [List.length_map] using Slice.roots_length (c.rhs16 a3 a4 a5 (c.wanted16 targetE17)))

theorem sigma0Difference_ne_three (x : Word) : sigma0Difference x ≠ 3 := by
  simp only [sigma0Difference, smallSigma0]
  bv_decide

theorem sigma0Difference_not_surjective : ∃ y : Word, ∀ x : Word, sigma0Difference x ≠ y :=
  ⟨3, sigma0Difference_ne_three⟩

theorem step18_e17_targets_vary (c : Slice) (a3 a4 a5 : Word) :
    (∃ targetE17, ∀ a2, (c.after (c.seed a2 a3 a4 a5) 17).e ≠ targetE17) ∧
      (∃ targetE17 a2, (c.after (c.seed a2 a3 a4 a5) 17).e = targetE17) := by
  refine ⟨⟨3 + c.base16 a3 a4 a5 + eBase c.coeff 16 c.state16, ?_⟩, ⟨_, 0, rfl⟩⟩
  intro a2 hit
  have hx := (step18_e17_roots_iff ..).1 hit
  exact sigma0Difference_ne_three _ (by
    simpa only [mem_q0Solutions, Slice.rhs16, Slice.wanted16, BitVec.add_sub_cancel] using hx)

private theorem selected_e17_iff (c : Slice) (a2 a3 targetE17 : Word) :
    (c.after (c.selectedSeed a2 a3) 17).e = targetE17 ↔
      a2 ∈ c.firstRoots (c.wanted16 targetE17) :=
  (step18_e17_eq_iff ..).trans (c.selected_word16_iff ..)

private theorem selected_after17 (c : Slice) (a2 a3 targetE17 : Word)
    (h : a2 ∈ c.firstRoots (c.wanted16 targetE17)) :
    c.after (c.selectedSeed a2 a3) 17 = c.target17 targetE17 := by
  rw [Slice.selectedSeed, Slice.after17, ← Slice.selectedSeed,
    (c.selected_word16_iff ..).2 h, Slice.target17]

private theorem low16_add_eq_iff (x b : Word) (y : BitVec 16) :
    (x + b).setWidth 16 = y ↔ x.setWidth 16 = (y.setWidth 32 - b).setWidth 16 := by
  bv_decide

theorem step19_low_iff (c : Slice) (a2 a3 targetE17 : Word) (targetE18Low : BitVec 16)
    (h : a2 ∈ c.firstRoots (c.wanted16 targetE17)) :
    (c.after (c.selectedSeed a2 a3) 18).e.setWidth 16 = targetE18Low ↔
      (sigma0Difference (a3 + c.b2 a2)).setWidth 16 = c.rhs17Low a2 targetE17 targetE18Low := by
  rw [Slice.after_succ c _ 17, selected_after17 c a2 a3 targetE17 h, step_e,
    c.selected_word17_value, BitVec.add_assoc, low16_add_eq_iff, Slice.rhs17Low]

abbrev Slice.Low18Fiber (c : Slice) (a2 : Word) (targetE18Low : BitVec 16) :=
  {a3 : Word // (c.after (c.selectedSeed a2 a3) 18).e.setWidth 16 = targetE18Low}

def step19_lift_encode (c : Slice) (a2 targetE17 : Word) (targetE18Low : BitVec 16)
    (h : a2 ∈ c.firstRoots (c.wanted16 targetE17)) (p : BitVec 15 × Bool) :
    c.Low18Fiber a2 targetE18Low :=
  let x := low16Encode (c.rhs17Low a2 targetE17 targetE18Low) p
  ⟨x.val - c.b2 a2, by
    apply (step19_low_iff c a2 (x.val - c.b2 a2) targetE17 targetE18Low h).2
    simpa only [BitVec.sub_add_cancel] using x.property⟩

def step19_lift_decode (c : Slice) (a2 targetE17 : Word) (targetE18Low : BitVec 16)
    (h : a2 ∈ c.firstRoots (c.wanted16 targetE17)) (a3 : c.Low18Fiber a2 targetE18Low) :
    BitVec 15 × Bool :=
  low16Decode (c.rhs17Low a2 targetE17 targetE18Low)
    ⟨a3.val + c.b2 a2, (step19_low_iff c a2 a3.val targetE17 targetE18Low h).1 a3.property⟩

theorem step19_lift_encode_decode (c : Slice) (a2 targetE17 : Word) (targetE18Low : BitVec 16)
    (h : a2 ∈ c.firstRoots (c.wanted16 targetE17)) (a3 : c.Low18Fiber a2 targetE18Low) :
    step19_lift_encode c a2 targetE17 targetE18Low h
      (step19_lift_decode c a2 targetE17 targetE18Low h a3) = a3 := by
  apply Subtype.ext
  exact (congrArg (fun x => x.val - c.b2 a2)
    (low16Encode_decode _ ⟨a3.val + c.b2 a2,
      (step19_low_iff c a2 a3.val targetE17 targetE18Low h).1 a3.property⟩)).trans
    (BitVec.add_sub_cancel ..)

theorem step19_lift_decode_encode (c : Slice) (a2 targetE17 : Word) (targetE18Low : BitVec 16)
    (h : a2 ∈ c.firstRoots (c.wanted16 targetE17)) (p : BitVec 15 × Bool) :
    step19_lift_decode c a2 targetE17 targetE18Low h
      (step19_lift_encode c a2 targetE17 targetE18Low h p) = p := by
  exact (congrArg (low16Decode _) (Subtype.ext (BitVec.sub_add_cancel ..))).trans
    (low16Decode_encode ..)

theorem step19_exists_a3_of_step17 (c : Slice) (a2 targetE17 : Word) (targetE18Low : BitVec 16)
    (h : a2 ∈ c.firstRoots (c.wanted16 targetE17)) :
    ∃ a3, (c.after (c.selectedSeed a2 a3) 17).e = targetE17 ∧
      (c.after (c.selectedSeed a2 a3) 18).e.setWidth 16 = targetE18Low := by
  let a3 := step19_lift_encode c a2 targetE17 targetE18Low h (0, false)
  exact ⟨a3.val, (selected_e17_iff ..).2 h, a3.property⟩

private theorem selected_e18_iff (c : Slice) (a2 a3 targetE17 targetE18 : Word)
    (h : a2 ∈ c.firstRoots (c.wanted16 targetE17)) :
    (c.after (c.selectedSeed a2 a3) 18).e = targetE18 ↔
      a3 ∈ c.secondRoots a2 (c.wanted17 targetE17 targetE18) := by
  rw [Slice.after_succ c _ 17, selected_after17 c a2 a3 targetE17 h, step_e,
    ← BitVec.eq_sub_iff_add_eq, ← c.selected_word17_iff, Slice.wanted17]

theorem step19_full_iff (c : Slice) (a2 a3 targetE17 targetE18 : Word) :
    (c.after (c.selectedSeed a2 a3) 17).e = targetE17 ∧
    (c.after (c.selectedSeed a2 a3) 18).e = targetE18 ↔
      a2 ∈ c.firstRoots (c.wanted16 targetE17) ∧
      a3 ∈ c.secondRoots a2 (c.wanted17 targetE17 targetE18) := by
  rw [selected_e17_iff]
  exact and_congr_right (selected_e18_iff c a2 a3 targetE17 targetE18)

private theorem selected_after18 (c : Slice) (a2 a3 targetE17 targetE18 : Word)
    (h₁ : a2 ∈ c.firstRoots (c.wanted16 targetE17))
    (h₂ : a3 ∈ c.secondRoots a2 (c.wanted17 targetE17 targetE18)) :
    c.after (c.selectedSeed a2 a3) 18 = c.target18 targetE17 targetE18 := by
  rw [Slice.after_succ c _ 17, selected_after17 c a2 a3 targetE17 h₁,
    (c.selected_word17_iff ..).2 h₂, Slice.target18]

theorem step20_two_full_one_low16_iff (c : Slice) (a2 a3 targetE17 targetE18 : Word)
    (targetE19Low : BitVec 16) :
    (c.after (c.selectedSeed a2 a3) 17).e = targetE17 ∧
    (c.after (c.selectedSeed a2 a3) 18).e = targetE18 ∧
    (c.after (c.selectedSeed a2 a3) 19).e.setWidth 16 = targetE19Low ↔
      a2 ∈ c.firstRoots (c.wanted16 targetE17) ∧
      a3 ∈ c.secondRoots a2 (c.wanted17 targetE17 targetE18) ∧
      (ReferenceSchedule.word (c.selectedSeed a2 a3) 18).setWidth 16 =
        c.wanted18Low targetE17 targetE18 targetE19Low := by
  rw [← and_assoc, ← and_assoc, step19_full_iff]
  apply and_congr_right
  rintro ⟨h₁, h₂⟩
  rw [Slice.after_succ c _ 18, selected_after18 c a2 a3 targetE17 targetE18 h₁ h₂,
    step_e, low16_add_eq_iff, Slice.wanted18Low]

private def unpack16 (x : BitVec 16) : BitVec 15 × Bool :=
  (x.setWidth 15, x.getLsbD 15)

private def pack16 (p : BitVec 15 × Bool) : BitVec 16 :=
  BitVec.ofBool p.2 ++ p.1

private theorem pack16_unpack16 (x : BitVec 16) : pack16 (unpack16 x) = x := by
  simp only [pack16, unpack16]
  bv_decide

private theorem unpack16_pack16 (p : BitVec 15 × Bool) : unpack16 (pack16 p) = p := by
  obtain ⟨lo, free⟩ := p
  simp only [pack16, unpack16, Prod.mk.injEq]
  bv_decide

theorem step19_lift_cardinality (c : Slice) (a2 targetE17 : Word) (targetE18Low : BitVec 16)
    (h : a2 ∈ c.firstRoots (c.wanted16 targetE17)) :
    ∃ f : Fin (2 ^ 16) → c.Low18Fiber a2 targetE18Low,
      Function.Injective f ∧ Function.Surjective f := by
  refine ⟨fun i => step19_lift_encode c a2 targetE17 targetE18Low h (unpack16 (BitVec.ofFin i)),
    ?_, ?_⟩
  · intro i j he
    simpa only [step19_lift_decode_encode, pack16_unpack16, BitVec.toFin_ofFin] using
      congrArg (fun a3 => (pack16 (step19_lift_decode c a2 targetE17 targetE18Low h a3)).toFin) he
  · intro a3
    exact ⟨(pack16 (step19_lift_decode c a2 targetE17 targetE18Low h a3)).toFin, by
      simp only [BitVec.ofFin_toFin, unpack16_pack16, step19_lift_encode_decode]⟩

def step19FullSolutions (c : Slice) (targetE17 targetE18 : Word) : List (Word × Word) :=
  (c.firstRoots (c.wanted16 targetE17)).flatMap fun a2 =>
    (c.secondRoots a2 (c.wanted17 targetE17 targetE18)).map fun a3 => (a2, a3)

theorem mem_step19FullSolutions (c : Slice) (targetE17 targetE18 : Word) (p : Word × Word) :
    p ∈ step19FullSolutions c targetE17 targetE18 ↔
      (c.after (c.selectedSeed p.1 p.2) 17).e = targetE17 ∧
      (c.after (c.selectedSeed p.1 p.2) 18).e = targetE18 := by
  obtain ⟨a2, a3⟩ := p
  simp only [step19FullSolutions, step19_full_iff, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨_, h₁, _, h₂, rfl, rfl⟩
    exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨a2, h₁, a3, h₂, rfl, rfl⟩

def step20Solutions (c : Slice) (targetE17 targetE18 : Word) (targetE19Low : BitVec 16) :
    List (Word × Word) :=
  (step19FullSolutions c targetE17 targetE18).filter fun p =>
    decide ((ReferenceSchedule.word (c.selectedSeed p.1 p.2) 18).setWidth 16 =
      c.wanted18Low targetE17 targetE18 targetE19Low)

theorem mem_step20Solutions (c : Slice) (targetE17 targetE18 : Word) (targetE19Low : BitVec 16)
    (p : Word × Word) :
    p ∈ step20Solutions c targetE17 targetE18 targetE19Low ↔
      (c.after (c.selectedSeed p.1 p.2) 17).e = targetE17 ∧
      (c.after (c.selectedSeed p.1 p.2) 18).e = targetE18 ∧
      (c.after (c.selectedSeed p.1 p.2) 19).e.setWidth 16 = targetE19Low := by
  simp only [step20Solutions, List.mem_filter, mem_step19FullSolutions, step19_full_iff,
    decide_eq_true_eq, and_assoc, step20_two_full_one_low16_iff]

private theorem flatMap_length_bound {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (bound : ∀ x, (f x).length ≤ n) : (xs.flatMap f).length ≤ xs.length * n := by
  induction xs
  case cons x xs ih =>
    simpa only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
      using Nat.add_le_add (bound x) ih
  case nil => simp

theorem step19_full_length_le (c : Slice) (targetE17 targetE18 : Word) :
    (step19FullSolutions c targetE17 targetE18).length ≤ 2048 * 2048 := by
  apply Nat.le_trans (flatMap_length_bound _ _ 2048 _)
  · exact Nat.mul_le_mul_right 2048 (c.firstRoots_length _)
  · simpa only [List.length_map] using c.secondRoots_length (want := c.wanted17 targetE17 targetE18)

theorem step20_two_full_one_low16_length_le (c : Slice) (targetE17 targetE18 : Word)
    (targetE19Low : BitVec 16) :
    (step20Solutions c targetE17 targetE18 targetE19Low).length ≤ 2048 * 2048 := by
  exact Nat.le_trans (List.length_filter_le ..) (step19_full_length_le ..)

end WordRecurrences.Step19FiberAlgebra
