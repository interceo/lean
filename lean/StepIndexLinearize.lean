import Trajectory
import ReferenceSchedule
import ReferenceRoundState
import Schedule

namespace WordRecurrences.StepIndexLinearize

private theorem setWidth_shiftLeft_zero {w m : Nat} (x : BitVec w) (s : Nat) (hm : m ≤ s) :
    (x <<< s).setWidth m = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, show i < s by omega]

theorem add_shiftLeft_getLsbD_lt (x δ : Word) (s i : Nat) (hi : i < s) :
    (x + (δ <<< s)).getLsbD i = x.getLsbD i := by
  by_cases hw : i < 32
  · have h := BitVec.setWidth_add x (δ <<< s) (show i + 1 ≤ 32 by omega)
    simp only [setWidth_shiftLeft_zero δ s (show i + 1 ≤ s by omega)] at h
    simpa [BitVec.getLsbD_setWidth] using congrArg (fun y : BitVec (i + 1) => y.getLsbD i) h
  · simp only [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt hw)]

theorem choose_indep_second_topMask (e f g δ : Word) (s : Nat)
    (he : ∀ i, s ≤ i → i < 32 → e.getLsbD i = false) :
    choose e (f + (δ <<< s)) g = choose e f g := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hs : i < s
  · simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, add_shiftLeft_getLsbD_lt _ _ _ _ hs]
  · simp [choose, he i (Nat.le_of_not_gt hs) hi]

private theorem majority_swapLast (a b c : Word) : majority a b c = majority a c b := by
  unfold majority
  ac_rfl

theorem majority_indep_topMask (a b c δ : Word) (s : Nat)
    (hab : ∀ i, s ≤ i → i < 32 → a.getLsbD i = b.getLsbD i) :
    majority a b (c + (δ <<< s)) = majority a b c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hs : i < s
  · simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, add_shiftLeft_getLsbD_lt _ _ _ _ hs]
  · simp [majority, hab i (Nat.le_of_not_gt hs) hi]

/-- Only the selector and majority bits that can see the high perturbation need to agree. -/
theorem impliedWord_indep_x5_topMask (k x0 x1 x2 x3 x4 x5 x6 x7 nxt δ : Word) (s : Nat)
    (he : ∀ i, s ≤ i → i < 32 → (x4 + (x0 - temp2 x1 x2 x3)).getLsbD i = false)
    (h34 : ∀ i, s ≤ i → i < 32 → x3.getLsbD i = x4.getLsbD i)
    (h46 : ∀ i, s ≤ i → i < 32 → x4.getLsbD i = x6.getLsbD i) :
    impliedWord k ⟨x0, x1, x2, x3, x4, x5 + (δ <<< s), x6, x7⟩ nxt =
      impliedWord k ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ nxt := by
  have hg : temp2 x3 x4 (x5 + (δ <<< s)) = temp2 x3 x4 x5 := by
    simp only [temp2, majority_indep_topMask _ _ _ _ _ h34]
  have hh : temp2 x4 (x5 + (δ <<< s)) x6 = temp2 x4 x5 x6 := by
    simp only [temp2, majority_swapLast x4 _ x6, majority_indep_topMask _ _ _ _ _ h46]
  have hf : x5 + (δ <<< s) + (x1 - temp2 x2 x3 x4) =
      (x5 + (x1 - temp2 x2 x3 x4)) + (δ <<< s) := by ac_rfl
  simp only [impliedWord, temp1Base, stateOf, hg, hh, hf,
    choose_indep_second_topMask _ _ _ _ _ he]

theorem choose_topMask_eq (e f g δ : Word) (s : Nat)
    (he : ∀ i, s ≤ i → i < 32 → e.getLsbD i = false) :
    (∀ i, i < s → (choose e f (g + (δ <<< s))).getLsbD i = (choose e f g).getLsbD i) ∧
    (∀ i, s ≤ i → i < 32 →
      (choose e f (g + (δ <<< s))).getLsbD i = (g + (δ <<< s)).getLsbD i) := by
  constructor
  · intro i hs
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, add_shiftLeft_getLsbD_lt _ _ _ _ hs]
  · intro i hs hi
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      he i hs hi, decide_eq_true hi, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_xor]

private theorem choose_zero (f g : Word) : choose 0 f g = g := by
  change choose 0#32 f g = g
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_zero, decide_eq_true hi, Bool.false_and, Bool.not_false, Bool.true_and,
    Bool.false_xor]

private theorem choose_ones (f g : Word) : choose 0xffffffff f g = f := by
  change choose (BitVec.allOnes 32) f g = f
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_allOnes, decide_eq_true hi, Bool.true_and, Bool.not_true, Bool.false_and,
    Bool.xor_false]

private theorem carry_shiftLeft_zero (x δ : Word) (s i : Nat) (hi : i ≤ s) :
    BitVec.carry i x (δ <<< s) false = false := by
  induction i with
  | zero => simp only [BitVec.carry_zero]
  | succ i ih =>
    simp [BitVec.carry_succ, ih (by omega), BitVec.getLsbD_shiftLeft, show i < s by omega]

private theorem carry_shiftLeft_congr (x y δ : Word) (s : Nat)
    (hxy : ∀ i, s ≤ i → i < 32 → x.getLsbD i = y.getLsbD i) (i : Nat) (hi : i ≤ 32) :
    BitVec.carry i x (δ <<< s) false = BitVec.carry i y (δ <<< s) false := by
  induction i with
  | zero => simp only [BitVec.carry_zero]
  | succ i ih =>
    by_cases hs : i < s
    · simp only [carry_shiftLeft_zero _ _ _ _ (by omega : i + 1 ≤ s)]
    · rw [BitVec.carry_succ, BitVec.carry_succ, ih (by omega), hxy i (by omega) (by omega)]

/-- A top-only addition selects the same high bits and cannot carry out of the low slice. -/
theorem choose_linear_third_topMask (e f g δ : Word) (s : Nat)
    (he : ∀ i, s ≤ i → i < 32 → e.getLsbD i = false) :
    choose e f (g + (δ <<< s)) = choose e f g + (δ <<< s) := by
  have high : ∀ i, s ≤ i → i < 32 → (choose e f g).getLsbD i = g.getLsbD i := by
    simpa using (choose_topMask_eq e f g 0 s he).2
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hs : i < s
  · rw [(choose_topMask_eq e f g δ s he).1 i hs, add_shiftLeft_getLsbD_lt _ _ _ _ hs]
  · have hs' := Nat.le_of_not_gt hs
    rw [(choose_topMask_eq e f g δ s he).2 i hs' hi, BitVec.getLsbD_add hi,
      BitVec.getLsbD_add hi (choose e f g), high i hs' hi,
      carry_shiftLeft_congr _ _ _ _ high i (by omega)]

private theorem temp2_repeat (a c : Word) : temp2 a a c = bigSigma0 a + a := by
  have hm : majority a a c = a := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [majority]
  simp only [temp2, hm]

theorem impliedWord_indep_x5 (k x0 x1 x2 x3 x4 x5 x6 x7 nxt : Word)
    (he : x4 + (x0 - temp2 x1 x2 x3) = 0) (h34 : x4 = x3) (h46 : x6 = x4) :
    impliedWord k ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ nxt =
      impliedWord k ⟨x0, x1, x2, x3, x4, 0, x6, x7⟩ nxt := by
  simpa using impliedWord_indep_x5_topMask k x0 x1 x2 x3 x4 0 x6 x7 nxt x5 0
    (by simp [he]) (by simp [h34]) (by simp [h46])

/-- The two fixed inputs of the majority in h are x4 and x5. -/
theorem impliedWord_translate_x6 (k x0 x1 x2 x3 x4 x5 x6 x7 nxt d : Word)
    (he : x4 + (x0 - temp2 x1 x2 x3) = 0) (h45 : x4 = x5) :
    impliedWord k ⟨x0, x1, x2, x3, x4, x5, x6 + d, x7⟩ nxt =
      impliedWord k ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ nxt - d := by
  subst x5
  simp only [impliedWord, temp1Base, stateOf, he, choose_zero, temp2_repeat]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

theorem impliedWord_linear_x6 (k x0 x1 x2 x3 x4 x5 x6 x7 nxt : Word)
    (he : x4 + (x0 - temp2 x1 x2 x3) = 0) (h45 : x4 = x5) :
    impliedWord k ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ nxt =
      impliedWord k ⟨x0, x1, x2, x3, x4, x5, 0, x7⟩ nxt - x6 := by
  simpa using impliedWord_translate_x6 k x0 x1 x2 x3 x4 x5 0 x7 nxt x6 he h45

theorem impliedWord_indep_x6 (k x0 x1 x2 x3 x4 x5 x6 x7 nxt : Word)
    (he : x4 + (x0 - temp2 x1 x2 x3) = 0xffffffff) (h45 : x4 = x5) :
    impliedWord k ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ nxt =
      impliedWord k ⟨x0, x1, x2, x3, x4, x5, 0, x7⟩ nxt := by
  subst x5
  simp only [impliedWord, temp1Base, stateOf, he, choose_ones, temp2_repeat]

/-- The two original x6 claims fail when only x3 and x4 are locked. -/
theorem x6_x3_lock_counterexamples :
    let h0 : History := ⟨0, 0, 0, 0, 0, 1, 1, 0⟩
    let h1 : History := { h0 with x0 := 0xffffffff }
    h0.x4 = h0.x3 ∧ (stateOf h0).e = 0 ∧
      impliedWord 0 h0 0 ≠ impliedWord 0 {h0 with x6 := 0} 0 - h0.x6 ∧
      h1.x4 = h1.x3 ∧ (stateOf h1).e = 0xffffffff ∧
      impliedWord 0 h1 0 ≠ impliedWord 0 {h1 with x6 := 0} 0 := by
  decide

/-- The free observation moves from x5 to x6 in the next history. -/
theorem consecutive_kill_one_linear_next (h : History) (k0 k1 a1 a2 : Word)
    (he0 : (stateOf h).e = 0) (he1 : (stateOf (push h a1)).e = 0)
    (h34 : h.x4 = h.x3) (h46 : h.x6 = h.x4) :
    let base := { h with x5 := 0 }
    impliedWord k0 h a1 = impliedWord k0 base a1 ∧
      impliedWord k1 (push h a1) a2 = impliedWord k1 (push base a1) a2 - h.x5 := by
  cases h
  exact ⟨impliedWord_indep_x5 _ _ _ _ _ _ _ _ _ _ he0 h34 h46,
    impliedWord_linear_x6 _ _ _ _ _ _ _ _ _ _ he1 h34.symm⟩

/-- The free observation moves from x5 to x6 and then to x7. -/
theorem consecutive_kill_two_linear_third (h : History) (k0 k1 k2 a1 a2 a3 : Word)
    (he0 : (stateOf h).e = 0) (he1 : (stateOf (push h a1)).e = 0xffffffff)
    (h34 : h.x4 = h.x3) (h46 : h.x6 = h.x4) :
    let base := { h with x5 := 0 }
    impliedWord k0 h a1 = impliedWord k0 base a1 ∧
      impliedWord k1 (push h a1) a2 = impliedWord k1 (push base a1) a2 ∧
      impliedWord k2 (push (push h a1) a2) a3 =
        impliedWord k2 (push (push base a1) a2) a3 - h.x5 := by
  cases h with
  | mk x0 x1 x2 x3 x4 x5 x6 x7 =>
    exact ⟨impliedWord_indep_x5 _ _ _ _ _ _ _ _ _ _ he0 h34 h46,
      impliedWord_indep_x6 _ _ _ _ _ _ _ _ _ _ he1 h34.symm,
      impliedWord_oldest k2 ⟨a2, a1, x0, x1, x2, x3, x4, 0⟩ a3 x5⟩

private theorem impliedInputs_length (initial : History) (steps : List (Word × Word)) :
    (impliedInputs initial steps).length = steps.length := by
  induction steps generalizing initial <;> simp [impliedInputs, *]

private def observationSeed (coeff : Nat → Word) (initial : History) (obs : List Word)
    (hlen : obs.length = 14) (w14 w15 : Word) : Vector Word 16 :=
  let steps := obs.mapIdx fun i a => (coeff i, a)
  let words := (impliedInputs initial steps).map Prod.snd
  ⟨(words ++ [w14, w15]).toArray, by simp [words, steps, impliedInputs_length, hlen]⟩

private theorem observationSeed_get (coeff : Nat → Word) (initial : History) (obs : List Word)
    (hlen : obs.length = 14) (w14 w15 : Word) (i : Nat) (hi : i < 14) :
    (observationSeed coeff initial obs hlen w14 w15)[i]'(by omega) =
      ((impliedInputs initial (obs.mapIdx fun j a => (coeff j, a))).map Prod.snd)[i]'
        (by simpa [impliedInputs_length, hlen] using hi) := by
  simp only [observationSeed, Vector.getElem_mk, List.getElem_toArray]
  exact List.getElem_append_left (by simpa [impliedInputs_length, hlen] using hi)

/-- The free observations for the a5 slice. The chosen a14 determines W[13]. -/
structure SliceA5 where
  a1 : Word
  a2 : Word
  a3 : Word
  a7 : Word
  a8 : Word
  a9 : Word
  a12 : Word
  a13 : Word
  a14 : Word

namespace SliceA5

def a10 (p : SliceA5) : Word := temp2 p.a9 p.a8 p.a7 - p.a7

def a11 (p : SliceA5) : Word := temp2 p.a10 p.a9 p.a8 - p.a7

private def history13 (p : SliceA5) : History :=
  ⟨p.a13, p.a12, p.a11, p.a10, p.a9, p.a8, p.a7, p.a7⟩

def w13 (p : SliceA5) (coeff : Nat → Word) : Word :=
  impliedWord (coeff 13) p.history13 p.a14

/-- Choose the high 24 bits of W[13], preserving its low byte and deriving a14. -/
def withHigh13 (p : SliceA5) (coeff : Nat → Word) (hi : BitVec 24) : SliceA5 :=
  {p with a14 := nextA (coeff 13) (hi ++ (p.w13 coeff).setWidth 8) p.history13}

/-- Fill the first fourteen rounds from observations and append the last two inputs. -/
def seed (p : SliceA5) (coeff : Nat → Word) (initial : History) (w14 w15 a5 : Word) :
    Vector Word 16 :=
  observationSeed coeff initial
    [p.a1, p.a2, p.a3, p.a7, a5, p.a7, p.a7, p.a8, p.a9, p.a10, p.a11, p.a12, p.a13, p.a14]
    rfl w14 w15

end SliceA5

private theorem shape_e_zero (b t : Word) : b + (t - b - t) = 0 := by
  calc
    b + (t - b - t) = (t - b) + b - t := by simp only [BitVec.sub_eq_add_neg]; ac_rfl
    _ = 0 := by rw [BitVec.sub_add_cancel, BitVec.sub_self]; rfl

theorem sliceA5_w10_indep_a5 (p : SliceA5) (coeff : Nat → Word) (initial : History)
    (w14 w15 a5 : Word) :
    (p.seed coeff initial w14 w15 a5)[10] = (p.seed coeff initial w14 w15 0)[10] := by
  simp only [SliceA5.seed, observationSeed_get _ _ _ _ _ _ 10 (by decide), List.mapIdx_cons,
    impliedInputs, List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero, push,
    Nat.reduceAdd]
  exact impliedWord_indep_x5 _ _ _ _ _ _ _ _ _ _ (shape_e_zero ..) rfl rfl

theorem sliceA5_w11_linear_a5 (p : SliceA5) (coeff : Nat → Word) (initial : History)
    (w14 w15 a5 : Word) :
    (p.seed coeff initial w14 w15 a5)[11] = (p.seed coeff initial w14 w15 0)[11] - a5 := by
  simp only [SliceA5.seed, observationSeed_get _ _ _ _ _ _ 11 (by decide), List.mapIdx_cons,
    impliedInputs, List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero, push,
    Nat.reduceAdd]
  exact impliedWord_linear_x6 _ _ _ _ _ _ _ _ _ _ (shape_e_zero ..) rfl

private theorem observationSeed_tail (coeff : Nat → Word) (initial : History) (obs : List Word)
    (hlen : obs.length = 14) (w14 w15 : Word) (i : Nat) (hi : i < 2) :
    (observationSeed coeff initial obs hlen w14 w15)[14 + i]'(by omega) = [w14, w15][i] := by
  simp only [observationSeed, Vector.getElem_mk, List.getElem_toArray]
  rw [List.getElem_append_right (by simp [impliedInputs_length, hlen])]
  simp [impliedInputs_length, hlen]

private theorem observationSeed_get15 (coeff : Nat → Word) (initial : History) (obs : List Word)
    (hlen : obs.length = 14) (w14 w15 : Word) :
    (observationSeed coeff initial obs hlen w14 w15)[15] = w15 :=
  observationSeed_tail coeff initial obs hlen w14 w15 1 (by decide)

theorem sliceA5_w17_indep_a5 (p : SliceA5) (coeff : Nat → Word) (initial : History)
    (w14 w15 a5 : Word) :
    ReferenceSchedule.word (p.seed coeff initial w14 w15 a5) 17 =
      ReferenceSchedule.word (p.seed coeff initial w14 w15 0) 17 := by
  simp (disch := decide) only [ReferenceSchedule.word_step _ 17 (by decide), Nat.reduceSub,
    ReferenceSchedule.word_seed, sliceA5_w10_indep_a5]
  simp only [SliceA5.seed, observationSeed_get15, observationSeed_get _ _ _ _ _ _ 1 (by decide),
    observationSeed_get _ _ _ _ _ _ 2 (by decide), List.mapIdx_cons, impliedInputs,
    List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero]

theorem sliceA5_w13 (p : SliceA5) (coeff : Nat → Word) (initial : History)
    (w14 w15 a5 : Word) :
    (p.seed coeff initial w14 w15 a5)[13] = p.w13 coeff := by
  simp only [SliceA5.seed, observationSeed_get _ _ _ _ _ _ 13 (by decide), List.mapIdx_cons,
    impliedInputs, List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero, push,
    Nat.reduceAdd, SliceA5.w13, SliceA5.history13]

theorem sliceA5_withHigh13_w13 (p : SliceA5) (coeff : Nat → Word) (initial : History)
    (w14 w15 a5 : Word) (hi : BitVec 24) :
    ((p.withHigh13 coeff hi).seed coeff initial w14 w15 a5)[13] =
      hi ++ (p.w13 coeff).setWidth 8 := by
  rw [sliceA5_w13]
  exact impliedWord_nextA ..

theorem sliceA5_tail_words (p : SliceA5) (coeff : Nat → Word) (initial : History)
    (w14 w15 a5 : Word) :
    let seed := p.seed coeff initial w14 w15 a5
    seed[13] = p.w13 coeff ∧ seed[14] = w14 ∧ seed[15] = w15 :=
  ⟨sliceA5_w13 p coeff initial w14 w15 a5,
    observationSeed_tail coeff initial _ rfl w14 w15 0 (by decide),
    observationSeed_get15 coeff initial _ rfl w14 w15⟩

/-- The free observations for the a6 slice, with a5, a7, and a8 equal. -/
structure SliceA6High where
  a1 : Word
  a2 : Word
  a3 : Word
  a4 : Word
  a7 : Word
  a9 : Word
  a10 : Word
  a13 : Word
  a14 : Word

namespace SliceA6High

def a11 (p : SliceA6High) : Word := temp2 p.a10 p.a9 p.a7 - p.a7

def a12 (p : SliceA6High) : Word := temp2 p.a11 p.a10 p.a9 - p.a7

private def history13 (p : SliceA6High) : History :=
  ⟨p.a13, p.a12, p.a11, p.a10, p.a9, p.a7, p.a7, 0⟩

def a6Base (p : SliceA6High) (coeff : Nat → Word) (hi : BitVec 24) (low : BitVec 8) : Word :=
  hi ++ ((impliedWord (coeff 13) p.history13 p.a14).setWidth 8 - low)

def a6 (p : SliceA6High) (coeff : Nat → Word) (hi : BitVec 24) (low : BitVec 8) (δ : BitVec 24) :
    Word :=
  p.a6Base coeff hi low + (δ.setWidth 32 <<< 8)

def seed (p : SliceA6High) (coeff : Nat → Word) (initial : History)
    (w14 w15 : Word) (hi : BitVec 24) (low : BitVec 8) (δ : BitVec 24) : Vector Word 16 :=
  observationSeed coeff initial
    [p.a1, p.a2, p.a3, p.a4, p.a7, p.a6 coeff hi low δ, p.a7, p.a7, p.a9, p.a10,
      p.a11, p.a12, p.a13, p.a14] rfl w14 w15

end SliceA6High

private theorem sliceA6_a6_zero (p : SliceA6High) (coeff : Nat → Word)
    (hi : BitVec 24) (low : BitVec 8) : p.a6 coeff hi low 0 = p.a6Base coeff hi low := by
  simp [SliceA6High.a6]

theorem sliceA6_w11_indep_hi (p : SliceA6High) (coeff : Nat → Word) (initial : History)
    (w14 w15 : Word) (hi : BitVec 24) (low : BitVec 8) (δ : BitVec 24) :
    (p.seed coeff initial w14 w15 hi low δ)[11] = (p.seed coeff initial w14 w15 hi low 0)[11] := by
  simp only [SliceA6High.seed, observationSeed_get _ _ _ _ _ _ 11 (by decide), List.mapIdx_cons,
    impliedInputs, List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero, push,
    Nat.reduceAdd, sliceA6_a6_zero]
  rw [SliceA6High.a6]
  exact impliedWord_indep_x5_topMask _ _ _ _ _ _ _ _ _ _ _ _
    (by simp [SliceA6High.a11, shape_e_zero]) (by simp) (by simp)

theorem sliceA6_w12_linear_hi (p : SliceA6High) (coeff : Nat → Word) (initial : History)
    (w14 w15 : Word) (hi : BitVec 24) (low : BitVec 8) (δ : BitVec 24) :
    (p.seed coeff initial w14 w15 hi low δ)[12] =
      (p.seed coeff initial w14 w15 hi low 0)[12] - (δ.setWidth 32 <<< 8) := by
  simp only [SliceA6High.seed, observationSeed_get _ _ _ _ _ _ 12 (by decide), List.mapIdx_cons,
    impliedInputs, List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero, push,
    Nat.reduceAdd, sliceA6_a6_zero]
  rw [SliceA6High.a6]
  exact impliedWord_translate_x6 _ _ _ _ _ _ _ _ _ _ _ (shape_e_zero ..) rfl

theorem sliceA6_a6_low8 (p : SliceA6High) (coeff : Nat → Word)
    (hi : BitVec 24) (low : BitVec 8) (δ : BitVec 24) :
    (p.a6 coeff hi low δ).setWidth 8 = (p.a6Base coeff hi low).setWidth 8 := by
  simp [SliceA6High.a6, BitVec.setWidth_add _ _ (by decide : 8 ≤ 32),
    setWidth_shiftLeft_zero _ 8 (by decide : 8 ≤ 8)]

private theorem setWidth_sub {n m : Nat} (h : m ≤ n) (x y : BitVec n) :
    (x - y).setWidth m = x.setWidth m - y.setWidth m := by
  apply BitVec.eq_sub_iff_add_eq.mpr
  rw [← BitVec.setWidth_add _ _ h, BitVec.sub_add_cancel]

theorem sliceA6_w13_low8 (p : SliceA6High) (coeff : Nat → Word) (initial : History)
    (w14 w15 : Word) (hi : BitVec 24) (low : BitVec 8) (δ : BitVec 24) :
    ((p.seed coeff initial w14 w15 hi low δ)[13]).setWidth 8 = low := by
  simp only [SliceA6High.seed, observationSeed_get _ _ _ _ _ _ 13 (by decide), List.mapIdx_cons,
    impliedInputs, List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero, push,
    Nat.reduceAdd]
  have hw :
      impliedWord (coeff 13) {p.history13 with x7 := p.a6 coeff hi low δ} p.a14 =
        impliedWord (coeff 13) p.history13 p.a14 - p.a6 coeff hi low δ :=
    impliedWord_oldest (coeff 13) p.history13 p.a14 _
  change (impliedWord (coeff 13) {p.history13 with x7 := p.a6 coeff hi low δ} p.a14).setWidth 8 = low
  rw [hw, setWidth_sub (by decide : 8 ≤ 32), sliceA6_a6_low8]
  simp only [SliceA6High.a6Base, BitVec.setWidth_append_eq_right, BitVec.sub_eq_iff_eq_add]
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

end WordRecurrences.StepIndexLinearize
