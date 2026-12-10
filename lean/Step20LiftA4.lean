import Step19FiberAlgebra

namespace WordRecurrences.Step20LiftA4

open Step19FiberAlgebra
open Schedule21 (q0SolutionsOrdered q0SolutionsOrdered_eq q0Fiber_length_le_2048)

structure SliceA4 where
  coeff : Nat → Word
  initial : State
  low : BitVec 8
  w14 : Word
  w15 : Word
  a1 : Word
  a2 : Word
  a6 : Word
  a7 : Word
  a8 : Word
  a11 : Word
  a12 : Word
  a13 : Word
  hi : BitVec 24

def SliceA4.a3 (c : SliceA4) : Word := c.a6
def SliceA4.a5 (c : SliceA4) : Word := c.a6
def SliceA4.a9 (c : SliceA4) : Word := temp2 c.a8 c.a7 c.a6 - c.a6
def SliceA4.a10 (c : SliceA4) : Word := 0xffffffff + temp2 c.a9 c.a8 c.a7 - c.a6

def SliceA4.h13 (c : SliceA4) : History :=
  ⟨c.a13, c.a12, c.a11, c.a10, c.a9, c.a8, c.a7, c.a6⟩

def SliceA4.state14 (c : SliceA4) : State := round (c.coeff 13) (c.hi ++ c.low) (stateOf c.h13)
def SliceA4.state15 (c : SliceA4) : State := round (c.coeff 14) c.w14 c.state14
def SliceA4.state16 (c : SliceA4) : State := round (c.coeff 15) c.w15 c.state15

def SliceA4.a14 (c : SliceA4) : Word := c.state14.a
def SliceA4.a15 (c : SliceA4) : Word := c.state15.a
def SliceA4.a16 (c : SliceA4) : Word := c.state16.a

def SliceA4.observations (c : SliceA4) (a4 : Word) : List (Word × Word) :=
  [(c.coeff 0, c.a1), (c.coeff 1, c.a2), (c.coeff 2, c.a3), (c.coeff 3, a4),
   (c.coeff 4, c.a5), (c.coeff 5, c.a6), (c.coeff 6, c.a7), (c.coeff 7, c.a8),
   (c.coeff 8, c.a9), (c.coeff 9, c.a10), (c.coeff 10, c.a11), (c.coeff 11, c.a12),
   (c.coeff 12, c.a13), (c.coeff 13, c.a14), (c.coeff 14, c.a15), (c.coeff 15, c.a16)]

def SliceA4.inputs (c : SliceA4) (a4 : Word) : List (Word × Word) :=
  impliedInputs (historyOf c.initial) (c.observations a4)

def SliceA4.seed (c : SliceA4) (a4 : Word) : Vector Word 16 :=
  ⟨((c.inputs a4).map Prod.snd).toArray, rfl⟩

abbrev SliceA4.after (c : SliceA4) (seed : Vector Word 16) (n : Nat) : State :=
  ReferenceRoundState.state (ReferenceSchedule.word seed) c.coeff c.initial n

private theorem round_history (k w : Word) (h : History) (s : State) (hs : s = stateOf h) :
    round k w s = stateOf (push h (round k w s).a) :=
  hs.symm ▸ round_nextA k w h

private theorem boundary_word (k w : Word) (h : History) (s : State) (hs : s = stateOf h) :
    impliedWord k h (round k w s).a = w :=
  hs.symm ▸ impliedWord_nextA k w h

private def SliceA4.h14 (c : SliceA4) : History := push c.h13 c.a14
private def SliceA4.h15 (c : SliceA4) : History := push c.h14 c.a15

private theorem state14_history (c : SliceA4) : c.state14 = stateOf c.h14 :=
  round_history _ _ c.h13 _ rfl

private theorem state15_history (c : SliceA4) : c.state15 = stateOf c.h15 :=
  round_history _ _ c.h14 _ (state14_history c)

private theorem state16_history (c : SliceA4) : c.state16 = stateOf (push c.h15 c.a16) :=
  round_history _ _ c.h15 _ (state15_history c)

theorem seed_boundary (c : SliceA4) (a4 : Word) :
    (c.seed a4)[13] = c.hi ++ c.low ∧ (c.seed a4)[14] = c.w14 ∧ (c.seed a4)[15] = c.w15 :=
  ⟨boundary_word _ _ c.h13 _ rfl, boundary_word _ _ c.h14 _ (state14_history c),
    boundary_word _ _ c.h15 _ (state15_history c)⟩

private theorem run_eq_foldl (s : State) (inputs : List (Word × Word)) :
    run s inputs = inputs.foldl (fun t kw => round kw.1 kw.2 t) s := by
  induction inputs generalizing s
  all_goals simp_all only [run, List.foldl_nil, List.foldl_cons]

private theorem seed_toList (c : SliceA4) (a4 : Word) :
    (c.seed a4).toList = (c.inputs a4).map Prod.snd :=
  List.toList_toArray

private theorem inputs_coeffs (c : SliceA4) (a4 : Word) :
    (c.inputs a4).map Prod.fst = (List.range 16).map c.coeff := rfl

private theorem inputs_mapIdx (c : SliceA4) (a4 : Word) :
    (c.seed a4).toList.mapIdx (fun i w => (c.coeff i, w)) = c.inputs a4 := by
  apply List.ext_getElem (by simp [seed_toList])
  intro i _ hi
  have hc : ((c.inputs a4).map Prod.fst)[i]'(by simpa using hi) = c.coeff i := by
    simp only [inputs_coeffs, List.getElem_map, List.getElem_range]
  simp only [List.getElem_mapIdx, seed_toList, List.getElem_map, ← hc]

theorem state16_eq (c : SliceA4) (a4 : Word) :
    ReferenceRoundState.state (ReferenceSchedule.word (c.seed a4))
      c.coeff c.initial 16 = c.state16 := by
  rw [← ReferenceRoundState.scheduledState_eq_state_add 0, Schedule.scheduledState,
    show Schedule.rolling 0 (c.seed a4) = (c.seed a4).toList from rfl,
    inputs_mapIdx, ← run_eq_foldl, SliceA4.inputs, ← stateOf_historyOf c.initial,
    historyOf_stateOf, run_impliedInputs, state16_history]
  rfl

private theorem choose_zero (y z : Word) : choose 0#32 y z = z := by
  simp only [choose, BitVec.zero_and, BitVec.not_zero, BitVec.allOnes_and, BitVec.zero_xor]

private theorem choose_ones (y z : Word) : choose 0xffffffff y z = y := by
  change choose (BitVec.allOnes 32) y z = y
  simp only [choose, BitVec.allOnes_and, BitVec.not_allOnes, BitVec.zero_and, BitVec.xor_zero]

private theorem majority_first_two (x z : Word) : majority x x z = x := by
  simp only [majority, BitVec.and_self, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem majority_first_third (x y : Word) : majority x y x = x := by
  rw [majority, BitVec.and_self, BitVec.and_comm y x, BitVec.xor_comm (x &&& y) x,
    BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem temp2_first_two (x z : Word) : temp2 x x z = bigSigma0 x + x :=
  congrArg (bigSigma0 x + ·) (majority_first_two x z)

private theorem temp2_first_third (x y : Word) : temp2 x y x = bigSigma0 x + x :=
  congrArg (bigSigma0 x + ·) (majority_first_third x y)

private theorem selector_value (x t s : Word) : x + (s + t - x - t) = s := by
  rw [BitVec.sub_sub, BitVec.add_comm x t, ← BitVec.sub_sub, BitVec.add_sub_cancel,
    BitVec.add_comm x, BitVec.sub_add_cancel]

private theorem selector9 (c : SliceA4) :
    c.a6 + (c.a9 - temp2 c.a8 c.a7 c.a6) = 0#32 := by
  simpa only [SliceA4.a9, BitVec.zero_add] using selector_value c.a6 (temp2 c.a8 c.a7 c.a6) 0#32

private theorem selector10 (c : SliceA4) :
    c.a6 + (c.a10 - temp2 c.a9 c.a8 c.a7) = 0xffffffff :=
  selector_value c.a6 (temp2 c.a9 c.a8 c.a7) 0xffffffff

theorem seed_w0_w1_w2_indep_a4 (c : SliceA4) (a4 : Word) :
    (c.seed a4)[0] = (c.seed 0)[0] ∧ (c.seed a4)[1] = (c.seed 0)[1] ∧
    (c.seed a4)[2] = (c.seed 0)[2] :=
  ⟨rfl, rfl, rfl⟩

theorem seed_w9_indep_a4 (c : SliceA4) (a4 : Word) :
    (c.seed a4)[9] = (c.seed 0)[9] := by
  change impliedWord (c.coeff 9) ⟨c.a9, c.a8, c.a7, c.a6, c.a6, a4, c.a6, c.a2⟩ c.a10 =
    impliedWord (c.coeff 9) ⟨c.a9, c.a8, c.a7, c.a6, c.a6, 0, c.a6, c.a2⟩ c.a10
  simp only [impliedWord, temp1Base, stateOf, selector9, choose_zero,
    temp2_first_two, temp2_first_third]

theorem seed_w10_indep_a4 (c : SliceA4) (a4 : Word) :
    (c.seed a4)[10] = (c.seed 0)[10] := by
  change impliedWord (c.coeff 10) ⟨c.a10, c.a9, c.a8, c.a7, c.a6, c.a6, a4, c.a6⟩ c.a11 =
    impliedWord (c.coeff 10) ⟨c.a10, c.a9, c.a8, c.a7, c.a6, c.a6, 0, c.a6⟩ c.a11
  simp only [impliedWord, temp1Base, stateOf, selector10, choose_ones, temp2_first_two]

theorem word16_indep_a4 (c : SliceA4) (a4 : Word) :
    ReferenceSchedule.word (c.seed a4) 16 = ReferenceSchedule.word (c.seed 0) 16 := by
  simp (disch := decide) only [ReferenceSchedule.word_step _ 16, Nat.reduceSub,
    ReferenceSchedule.word_seed, (seed_boundary ..).2.1, seed_w9_indep_a4 c a4,
    (seed_w0_w1_w2_indep_a4 c a4).1, (seed_w0_w1_w2_indep_a4 c a4).2.1]

theorem word17_indep_a4 (c : SliceA4) (a4 : Word) :
    ReferenceSchedule.word (c.seed a4) 17 = ReferenceSchedule.word (c.seed 0) 17 := by
  simp (disch := decide) only [ReferenceSchedule.word_step _ 17, Nat.reduceSub,
    ReferenceSchedule.word_seed, (seed_boundary ..).2.2, seed_w10_indep_a4 c a4,
    (seed_w0_w1_w2_indep_a4 c a4).2.1, (seed_w0_w1_w2_indep_a4 c a4).2.2]

private theorem after_succ (c : SliceA4) (seed : Vector Word 16) (n : Nat) :
    c.after seed (n + 1) =
      ReferenceRoundState.step (c.coeff n) (ReferenceSchedule.word seed n) (c.after seed n) :=
  rfl

theorem state17_indep_a4 (c : SliceA4) (a4 : Word) :
    c.after (c.seed a4) 17 = c.after (c.seed 0) 17 := by
  simp only [after_succ c _ 16, state16_eq, word16_indep_a4 c a4]

theorem state18_indep_a4 (c : SliceA4) (a4 : Word) :
    c.after (c.seed a4) 18 = c.after (c.seed 0) 18 := by
  simp only [after_succ c _ 17, state17_indep_a4 c a4, word17_indep_a4 c a4]

def SliceA4.b3 (c : SliceA4) : Word := (c.seed 0)[3]

theorem seed_w3_affine (c : SliceA4) (a4 : Word) :
    (c.seed a4)[3] = a4 + c.b3 := by
  let h := push (push (push (historyOf c.initial) c.a1) c.a2) c.a3
  change impliedWord (c.coeff 3) h a4 = a4 + impliedWord (c.coeff 3) h 0#32
  simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]

def SliceA4.w11Base (c : SliceA4) : Word := (c.seed 0)[11]

theorem seed_w11_affine (c : SliceA4) (a4 : Word) :
    (c.seed a4)[11] = c.w11Base - a4 :=
  impliedWord_oldest (c.coeff 11) ⟨c.a11, c.a10, c.a9, c.a8, c.a7, c.a6, c.a5, 0⟩ c.a12 a4

def SliceA4.base18 (c : SliceA4) : Word :=
  (c.seed 0)[2] + smallSigma1 (ReferenceSchedule.word (c.seed 0) 16) + (c.w11Base + c.b3)

theorem word18_eq_sigma0Difference (c : SliceA4) (a4 : Word) :
    ReferenceSchedule.word (c.seed a4) 18 = sigma0Difference (a4 + c.b3) + c.base18 := by
  simp (disch := decide) only [ReferenceSchedule.word_step _ 18, Nat.reduceSub,
    ReferenceSchedule.word_seed, word16_indep_a4 c a4, seed_w11_affine, seed_w3_affine,
    (seed_w0_w1_w2_indep_a4 c a4).2.2]
  exact (BitVec.add_comm ..).trans ((schedule16_isolate ..).2 (BitVec.add_sub_cancel ..).symm)

private def SliceA4.e19Offset (c : SliceA4) : Word :=
  c.base18 + eBase c.coeff 18 (c.after (c.seed 0) 18)

private theorem e19_eq (c : SliceA4) (a4 : Word) :
    (c.after (c.seed a4) 19).e = sigma0Difference (a4 + c.b3) + c.e19Offset := by
  simp only [after_succ c _ 18, state18_indep_a4 c a4, word18_eq_sigma0Difference,
    ReferenceRoundState.step, SliceA4.e19Offset, eBase, temp1Base]
  ac_rfl

def SliceA4.rhs18Low (c : SliceA4) (targetE19Low : BitVec 16) : BitVec 16 :=
  targetE19Low - c.e19Offset.setWidth 16

theorem step20_e19_low_iff (c : SliceA4) (a4 : Word) (targetE19Low : BitVec 16) :
    (c.after (c.seed a4) 19).e.setWidth 16 = targetE19Low ↔
      (sigma0Difference (a4 + c.b3)).setWidth 16 = c.rhs18Low targetE19Low := by
  rw [e19_eq, BitVec.setWidth_add _ _ (by decide), SliceA4.rhs18Low, BitVec.eq_sub_iff_add_eq]

abbrev SliceA4.Low19Fiber (c : SliceA4) (targetE19Low : BitVec 16) :=
  {a4 : Word // (c.after (c.seed a4) 19).e.setWidth 16 = targetE19Low}

def step20_lift_encode (c : SliceA4) (targetE19Low : BitVec 16) (p : BitVec 15 × Bool) :
    c.Low19Fiber targetE19Low :=
  let x := low16Encode (c.rhs18Low targetE19Low) p
  ⟨x.val - c.b3, by
    simpa only [step20_e19_low_iff, BitVec.sub_add_cancel] using x.property⟩

def step20_lift_decode (c : SliceA4) (targetE19Low : BitVec 16) (a4 : c.Low19Fiber targetE19Low) :
    BitVec 15 × Bool :=
  low16Decode (c.rhs18Low targetE19Low)
    ⟨a4.val + c.b3, (step20_e19_low_iff c a4.val targetE19Low).mp a4.property⟩

theorem step20_lift_encode_decode (c : SliceA4) (targetE19Low : BitVec 16)
    (a4 : c.Low19Fiber targetE19Low) :
    step20_lift_encode c targetE19Low (step20_lift_decode c targetE19Low a4) = a4 := by
  apply Subtype.ext
  exact (congrArg (fun x => x.val - c.b3)
    (low16Encode_decode _ ⟨a4.val + c.b3,
      (step20_e19_low_iff c a4.val targetE19Low).mp a4.property⟩)).trans
    (BitVec.add_sub_cancel ..)

theorem step20_lift_decode_encode (c : SliceA4) (targetE19Low : BitVec 16) (p : BitVec 15 × Bool) :
    step20_lift_decode c targetE19Low (step20_lift_encode c targetE19Low p) = p := by
  exact (congrArg (low16Decode _) (Subtype.ext (BitVec.sub_add_cancel ..))).trans
    (low16Decode_encode ..)

private def unpack16 (x : BitVec 16) : BitVec 15 × Bool :=
  (x.setWidth 15, x.getLsbD 15)

private def pack16 (p : BitVec 15 × Bool) : BitVec 16 :=
  BitVec.ofBool p.2 ++ p.1

private theorem pack16_unpack16 (x : BitVec 16) : pack16 (unpack16 x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < 15
  case neg =>
    simp only [pack16, unpack16, BitVec.getLsbD_append, show i = 15 by omega,
      Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, BitVec.getLsbD_ofBool, decide_true, Bool.true_and]
  case pos =>
    simp only [pack16, unpack16, BitVec.getLsbD_append, ite_eq_left h, BitVec.getLsbD_setWidth,
      decide_eq_true h, Bool.true_and]

private theorem unpack16_pack16 (p : BitVec 15 × Bool) : unpack16 (pack16 p) = p := by
  rcases p with ⟨lo, free⟩
  simp only [unpack16, pack16, BitVec.setWidth_append, Nat.le_refl, ↓reduceDIte,
    BitVec.setWidth_eq, BitVec.getLsbD_append, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self,
    BitVec.getLsbD_ofBool, decide_true, Bool.true_and]

def step20Family (c : SliceA4) (targetE19Low : BitVec 16) (i : Fin (2 ^ 16)) : Vector Word 16 :=
  c.seed (step20_lift_encode c targetE19Low (unpack16 (BitVec.ofFin i))).val

theorem step20Family_injective (c : SliceA4) (targetE19Low : BitVec 16) :
    Function.Injective (step20Family c targetE19Low) := by
  intro i j h
  have ha := congrArg (fun s : Vector Word 16 => s[3] - c.b3) h
  simp only [step20Family, seed_w3_affine, BitVec.add_sub_cancel] at ha
  simpa only [step20_lift_decode_encode, pack16_unpack16, BitVec.toFin_ofFin] using
    congrArg (fun a4 => (pack16 (step20_lift_decode c targetE19Low a4)).toFin) (Subtype.ext ha)

theorem step20Family_spec (c : SliceA4) (targetE19Low : BitVec 16) (i : Fin (2 ^ 16)) :
    let seed := step20Family c targetE19Low i
    seed[13] = c.hi ++ c.low ∧ seed[14] = c.w14 ∧ seed[15] = c.w15 ∧
    (c.after seed 17).e = (c.after (c.seed 0) 17).e ∧
    (c.after seed 18).e = (c.after (c.seed 0) 18).e ∧
    (c.after seed 19).e.setWidth 16 = targetE19Low := by
  let a4 := step20_lift_encode c targetE19Low (unpack16 (BitVec.ofFin i))
  have hb := seed_boundary c a4.val
  exact ⟨hb.1, hb.2.1, hb.2.2, congrArg State.e (state17_indep_a4 c a4.val),
    congrArg State.e (state18_indep_a4 c a4.val), a4.property⟩

theorem step20Family_complete (c : SliceA4) (targetE19Low : BitVec 16) (a4 : c.Low19Fiber targetE19Low) :
    ∃ i : Fin (2 ^ 16), step20Family c targetE19Low i = c.seed a4.val := by
  refine ⟨(pack16 (step20_lift_decode c targetE19Low a4)).toFin, ?_⟩
  simp only [step20Family, BitVec.ofFin_toFin, unpack16_pack16, step20_lift_encode_decode]

def SliceA4.rhs18 (c : SliceA4) (targetE19 : Word) : Word :=
  targetE19 - c.e19Offset

def SliceA4.a4Roots (c : SliceA4) (targetE19 : Word) : List Word :=
  (q0SolutionsOrdered (c.rhs18 targetE19)).map (· - c.b3)

theorem step20_e19_full_iff (c : SliceA4) (a4 targetE19 : Word) :
    (c.after (c.seed a4) 19).e = targetE19 ↔ a4 ∈ c.a4Roots targetE19 := by
  simp only [e19_eq, SliceA4.a4Roots, List.mem_map, q0SolutionsOrdered_eq,
    BitVec.sub_eq_iff_eq_add, exists_eq_right, mem_q0Solutions, SliceA4.rhs18, BitVec.eq_sub_iff_add_eq]

private theorem reconstruct_low16 (x y : Word) :
    (reconstructQ0 x y).setWidth 16 = x.setWidth 16 := by
  simp only [reconstructQ0, q0High, BitVec.setWidth_or, BitVec.setWidth_xor, BitVec.setWidth_and,
    BitVec.setWidth_shiftLeft_of_le (by decide : 16 ≤ 32),
    show (0xffff : Word).setWidth 16 = BitVec.allOnes 16 from rfl,
    show (0x00010000 : Word).setWidth 16 = 0#16 from rfl,
    show (0x00060000 : Word).setWidth 16 = 0#16 from rfl,
    show (0xfff80000 : Word).setWidth 16 = 0#16 from rfl,
    BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero, BitVec.zero_shiftLeft, BitVec.xor_zero]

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
    rw [← he, reconstruct_low16, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans (List.mem_range.mp hi) (by decide : 65536 < 2 ^ 32)),
      Nat.mod_eq_of_lt (List.mem_range.mp hi : i < 2 ^ 16)]
  exact hne ((recover n hn hx).symm.trans (recover m hm hz))

theorem a4Roots_length_le (c : SliceA4) (targetE19 : Word) :
    (c.a4Roots targetE19).length ≤ 2048 := by
  rw [SliceA4.a4Roots, List.length_map, q0SolutionsOrdered_eq]
  exact q0Fiber_length_le_2048 _ _ (q0_nodup _) (fun x hx => (mem_q0Solutions x _).mp hx)

end WordRecurrences.Step20LiftA4
