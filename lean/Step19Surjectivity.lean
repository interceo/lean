import Step19FiberAlgebra
import Q0Fiber
import Q0Ordered
import ReferenceRoundState
import Trajectory

namespace WordRecurrences.Step19Surjectivity

open ReferenceRoundState (state step)
open ReferenceSchedule (word)
open Step19FiberAlgebra
open Schedule21

private def before17 (target : State) (a9 : Word) : History :=
  let h := historyOf target
  ⟨h.x1, h.x2, h.x3, h.x4, h.x5, h.x6, h.x7, a9⟩

private def slice17 (coeff : Nat → Word) (initial target : State) (low : BitVec 8)
    (w14 w15 a9 : Word) (hi : BitVec 24) : Slice :=
  ⟨coeff, initial, stateOf (before17 target a9), low, w14, w15, 0, hi⟩

private def balanced (c : Slice) : Word :=
  temp2 c.a8 c.a7 c.a6 - (historyOf c.state16).x7

private theorem word16_balanced (c : Slice) (a3 : Word) :
    word (c.seed 0 a3 (balanced c) (balanced c)) 16 =
      word (c.seed 0 0 (balanced c) (balanced c)) 16 - a3 := by
  have w9 : (c.seed 0 a3 (balanced c) (balanced c))[9] =
      (c.seed 0 0 (balanced c) (balanced c))[9] - a3 := by
    let a5 := balanced c
    let h := historyOf c.state16
    let k := c.coeff 9
    change impliedWord k ⟨h.x7, c.a8, c.a7, c.a6, a5, a5, a3, 0⟩ h.x6 =
      impliedWord k ⟨h.x7, c.a8, c.a7, c.a6, a5, a5, 0, 0⟩ h.x6 - a3
    simp only [impliedWord, temp1Base, stateOf]
    rw [show a5 + (h.x7 - temp2 c.a8 c.a7 c.a6) = 0#32 by
      simp only [show a5 = temp2 c.a8 c.a7 c.a6 - h.x7 from rfl,
        BitVec.sub_eq_add_neg, ← BitVec.add_assoc]
      rw [← BitVec.sub_eq_add_neg _ h.x7, BitVec.sub_add_cancel, BitVec.add_comm, BitVec.add_left_neg]]
    have choose_zero (y z : Word) : choose 0#32 y z = z := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
        BitVec.getLsbD_zero, decide_true, Bool.not_false, Bool.false_and, Bool.true_and,
        Bool.false_xor]
    simp [choose_zero, temp2, majority, BitVec.xor_assoc, BitVec.sub_sub]
    ac_rfl
  simp (disch := decide) only [ReferenceSchedule.word_step _ 16, Nat.reduceSub,
    ReferenceSchedule.word_seed, w9, (Slice.seed_boundary ..).2.1]
  rw [show (c.seed 0 a3 (balanced c) (balanced c))[1] =
      (c.seed 0 0 (balanced c) (balanced c))[1] from rfl,
    show (c.seed 0 a3 (balanced c) (balanced c))[0] =
      (c.seed 0 0 (balanced c) (balanced c))[0] from rfl]
  simp only [BitVec.sub_eq_add_neg]
  ac_rfl

/-- Use the free observation at round 3 to match the first expanded word. -/
def block17 (coeff : Nat → Word) (initial target : State) (low : BitVec 8)
    (w14 w15 a9 : Word) (hi : BitVec 24) : Vector Word 16 :=
  let h := before17 target a9
  let c := slice17 coeff initial target low w14 w15 a9 hi
  let a5 := balanced c
  let want := impliedWord (coeff 16) h target.a
  c.seed 0 (word (c.seed 0 0 a5 a5) 16 - want) a5 a5

theorem block17_spec (coeff : Nat → Word) (initial target : State) (low : BitVec 8)
    (w14 w15 a9 : Word) (hi : BitVec 24) :
    let seed := block17 coeff initial target low w14 w15 a9 hi
    seed[13] = hi ++ low ∧ seed[14] = w14 ∧ seed[15] = w15 ∧
      state (word seed) coeff initial 17 = target := by
  refine ⟨(Slice.seed_boundary ..).1, (Slice.seed_boundary ..).2.1,
    (Slice.seed_boundary ..).2.2, ?_⟩
  let c := slice17 coeff initial target low w14 w15 a9 hi
  let h := before17 target a9
  let want := impliedWord (coeff 16) h target.a
  let a5 := balanced c
  let a3 := word (c.seed 0 0 a5 a5) 16 - want
  change step (coeff 16) (word (c.seed 0 a3 a5 a5) 16)
    (state (word (c.seed 0 a3 a5 a5)) c.coeff c.initial 16) = target
  rw [c.state16_eq 0 a3 a5 a5, word16_balanced c a3, ← ReferenceRoundState.round_eq_step]
  change round (coeff 16) (word (c.seed 0 0 a5 a5) 16 -
    (word (c.seed 0 0 a5 a5) 16 - want)) (stateOf h) = target
  have cancel (x y : Word) : x - (x - y) = y := by
    rw [BitVec.sub_eq_iff_eq_add, BitVec.add_comm y, BitVec.sub_add_cancel]
  rw [cancel, round_impliedWord]
  exact stateOf_historyOf target

theorem step17_arbitrary_reachable (coeff : Nat → Word) (initial target : State)
    (low : BitVec 8) (w14 w15 : Word) :
    ∃ seed : Vector Word 16, seed[13].setWidth 8 = low ∧ seed[14] = w14 ∧ seed[15] = w15 ∧
      state (word seed) coeff initial 17 = target := by
  obtain ⟨hb, h14, h15, ht⟩ := block17_spec coeff initial target low w14 w15 0 0
  refine ⟨block17 coeff initial target low w14 w15 0 0, ?_, h14, h15, ht⟩
  rw [hb]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, ite_eq_left, Bool.true_and,
    decide_true]

theorem step18_arbitrary_fgh_reachable (coeff : Nat → Word) (initial : State)
    (low : BitVec 8) (w14 w15 t17 t16 t15 : Word) :
    ∃ seed : Vector Word 16, seed[13].setWidth 8 = low ∧ seed[14] = w14 ∧ seed[15] = w15 ∧
      let s := state (word seed) coeff initial 18
      s.f = t17 ∧ s.g = t16 ∧ s.h = t15 := by
  obtain ⟨seed, hb, h14, h15, ht⟩ := step17_arbitrary_reachable coeff initial
    ⟨0, 0, 0, 0, t17, t16, t15, 0⟩ low w14 w15
  exact ⟨seed, hb, h14, h15, congrArg State.e ht, congrArg State.f ht, congrArg State.g ht⟩

theorem step19_arbitrary_gh_reachable (coeff : Nat → Word) (initial : State)
    (low : BitVec 8) (w14 w15 t17 t16 : Word) :
    ∃ seed : Vector Word 16, seed[13].setWidth 8 = low ∧ seed[14] = w14 ∧ seed[15] = w15 ∧
      let s := state (word seed) coeff initial 19
      s.g = t17 ∧ s.h = t16 := by
  obtain ⟨seed, hb, h14, h15, hf, hg, _⟩ :=
    step18_arbitrary_fgh_reachable coeff initial low w14 w15 t17 t16 0
  exact ⟨seed, hb, h14, h15, hf, hg⟩

theorem step20_arbitrary_h_reachable (coeff : Nat → Word) (initial : State)
    (low : BitVec 8) (w14 w15 t17 : Word) :
    ∃ seed : Vector Word 16, seed[13].setWidth 8 = low ∧ seed[14] = w14 ∧ seed[15] = w15 ∧
      (state (word seed) coeff initial 20).h = t17 := by
  obtain ⟨seed, hb, h14, h15, hg, _⟩ :=
    step19_arbitrary_gh_reachable coeff initial low w14 w15 t17 0
  exact ⟨seed, hb, h14, h15, hg⟩

theorem sigma0Difference_zero : sigma0Difference 0 = 0 := by
  rfl

theorem mem_q0Solutions_zero : (0 : Word) ∈ q0Solutions 0 :=
  (mem_q0Solutions 0 0).2 sigma0Difference_zero

theorem firstRoots_nonempty_of_zero_rhs (c : Slice) (targetE17 : Word)
    (h : c.rhs16 0 c.selector c.selector (c.wanted16 targetE17) = 0) :
    (-c.b1) ∈ c.firstRoots (c.wanted16 targetE17) := by
  rw [Slice.firstRoots, h, q0SolutionsOrdered_eq]
  exact List.mem_map.mpr ⟨0, mem_q0Solutions_zero, BitVec.zero_sub _⟩

theorem sigma0Difference_image_witnesses :
    (0 : Word) ∈ q0Solutions 0 ∧ (0x27f42515 : Word) ∈ q0Solutions 0 ∧
      ([0x99e21d00, 0xb48ae000, 0xe6e3fd00] : List Word).Nodup ∧
      (∀ x ∈ ([0x99e21d00, 0xb48ae000, 0xe6e3fd00] : List Word), x ∈ q0Solutions 0xfb6d84e2) ∧
      ∀ x : Word, sigma0Difference x ≠ 3 := by
  refine ⟨mem_q0Solutions_zero, (mem_q0Solutions ..).2 (by decide), by decide, ?_,
    sigma0Difference_ne_three⟩
  intro x hx
  exact (mem_q0Solutions ..).2 ((q0ZeroByteTriple x).2 (by simpa using hx)).1

theorem sigma0Difference_low16_surjective (y : BitVec 16) :
    ∃ x : Word, (sigma0Difference x).setWidth 16 = y :=
  let x := low16Encode y (0, false)
  ⟨x.val, x.property⟩

private def liftIndex (i : Fin (2 ^ 16)) : BitVec 15 × Bool :=
  let x := BitVec.ofFin i
  (x.setWidth 15, x.getLsbD 15)

/-- One seed for each choice of the sixteen free bits of the low-half lift. -/
def step19Family (c : Slice) (a2 t1 : Word) (t2Low : BitVec 16)
    (h : a2 ∈ c.firstRoots (c.wanted16 t1)) (i : Fin (2 ^ 16)) : Vector Word 16 :=
  c.selectedSeed a2 (step19_lift_encode c a2 t1 t2Low h (liftIndex i)).val

private theorem pack_liftIndex (i : Fin (2 ^ 16)) :
    (BitVec.ofBool (liftIndex i).2 ++ (liftIndex i).1).toFin = i := by
  have packed (x : BitVec 16) : BitVec.ofBool (x.getLsbD 15) ++ x.setWidth 15 = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro n hn
    rw [BitVec.getLsbD_append]
    split
    · rename_i hn'
      simp only [BitVec.getLsbD_setWidth, hn', decide_true, Bool.true_and]
    · rw [show n = 15 by omega]
      simp
  simpa only [liftIndex, BitVec.toFin_ofFin] using congrArg BitVec.toFin (packed (BitVec.ofFin i))

theorem step19Family_injective (c : Slice) (a2 t1 : Word) (t2Low : BitVec 16)
    (h : a2 ∈ c.firstRoots (c.wanted16 t1)) :
    Function.Injective (step19Family c a2 t1 t2Low h) := by
  intro i j he
  let enc := step19_lift_encode c a2 t1 t2Low h
  have ha3 : enc (liftIndex i) = enc (liftIndex j) := by
    apply Subtype.ext
    have hw := congrArg (fun s : Vector Word 16 => s[2]) he
    let hist := push (push (historyOf c.initial) c.a1) a2
    change impliedWord (c.coeff 2) hist (enc (liftIndex i)).val =
      impliedWord (c.coeff 2) hist (enc (liftIndex j)).val at hw
    simpa only [impliedWord, BitVec.sub_left_inj] using hw
  have hp := congrArg (step19_lift_decode c a2 t1 t2Low h) ha3
  simp only [enc, step19_lift_decode_encode] at hp
  simpa only [pack_liftIndex] using
    congrArg (fun p : BitVec 15 × Bool => (BitVec.ofBool p.2 ++ p.1).toFin) hp

theorem step19Family_spec (c : Slice) (a2 t0 t1 : Word) (t2Low : BitVec 16)
    (h0 : c.state16.e = t0) (h : a2 ∈ c.firstRoots (c.wanted16 t1))
    (i : Fin (2 ^ 16)) :
    let seed := step19Family c a2 t1 t2Low h i
    seed[13] = c.hi ++ c.low ∧ seed[14] = c.w14 ∧ seed[15] = c.w15 ∧
      (c.after seed 16).e = t0 ∧ (c.after seed 17).e = t1 ∧
      (c.after seed 18).e.setWidth 16 = t2Low := by
  let a3 := step19_lift_encode c a2 t1 t2Low h (liftIndex i)
  have hb := c.seed_boundary a2 a3.val c.selector c.selector
  refine ⟨hb.1, hb.2.1, hb.2.2, ?_, ?_, a3.property⟩
  · exact (congrArg State.e (c.state16_eq a2 a3.val c.selector c.selector)).trans h0
  · exact (step18_e17_eq_iff c a2 a3.val c.selector c.selector t1).2
      ((c.selected_word16_iff a2 a3.val (c.wanted16 t1)).2 h)

theorem step19_exists_family_of_nonempty_firstRoots (c : Slice) (t0 t1 : Word)
    (t2Low : BitVec 16) (h0 : c.state16.e = t0)
    (h : (c.firstRoots (c.wanted16 t1)).isEmpty = false) :
    ∃ family : Fin (2 ^ 16) → Vector Word 16, Function.Injective family ∧
      ∀ i, let seed := family i
        seed[13] = c.hi ++ c.low ∧ seed[14] = c.w14 ∧ seed[15] = c.w15 ∧
          (c.after seed 16).e = t0 ∧ (c.after seed 17).e = t1 ∧
          (c.after seed 18).e.setWidth 16 = t2Low := by
  have hne : c.firstRoots (c.wanted16 t1) ≠ [] := by
    intro he
    simp [he] at h
  let a2 := (c.firstRoots (c.wanted16 t1)).head hne
  have ha2 : a2 ∈ c.firstRoots (c.wanted16 t1) := List.head_mem hne
  exact ⟨step19Family c a2 t1 t2Low ha2, step19Family_injective c a2 t1 t2Low ha2,
    step19Family_spec c a2 t0 t1 t2Low h0 ha2⟩

end WordRecurrences.Step19Surjectivity
