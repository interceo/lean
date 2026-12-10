import Step64MeetSplit
import StepSparseOuter

namespace WordRecurrences.StepSparseMitm

open ReferenceRoundState ReferenceSchedule Step64MeetSplit

/-- The preimage of a final-state predicate under the sparse outer pass. -/
def InducedInnerSet (R2 : Nat) (coeff : Nat → Word) (initial : State) (c8 c15 : Word)
    (P : State → Prop) : Vector Word 8 → Prop :=
  fun u => P (state (word (sparseSeed u c8 c15)) coeff initial R2)

theorem twoPass_prop_iff_inner_in_set (R1 R2 : Nat) (coeff : Nat → Word) (initial : State)
    (innerSeed : Vector Word 16) (c8 c15 : Word) (P : State → Prop) :
    P (twoPassState R1 R2 coeff initial innerSeed c8 c15) ↔
      InducedInnerSet R2 coeff initial c8 c15 P
        (stateToVec8 (translateState (state (word innerSeed) coeff initial R1) initial)) :=
  Iff.rfl

theorem inner_last4_determines_outer_seed (R1 : Nat) (hR1 : 4 ≤ R1)
    (coeff : Nat → Word) (initial : State) (innerSeed : Vector Word 16) :
    let s := state (word innerSeed) coeff initial
    let u := stateToVec8 (translateState (s R1) initial)
    u[0] = (s R1).a + initial.a ∧
    u[1] = (s (R1 - 1)).a + initial.b ∧
    u[2] = (s (R1 - 2)).a + initial.c ∧
    u[3] = (s (R1 - 3)).a + initial.d ∧
    u[4] = (s R1).e + initial.e ∧
    u[5] = (s (R1 - 1)).e + initial.f ∧
    u[6] = (s (R1 - 2)).e + initial.g ∧
    u[7] = (s (R1 - 3)).e + initial.h := by
  obtain ⟨r, rfl⟩ : ∃ r : Nat, R1 = r + 3 := ⟨R1 - 3, by omega⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def vec8ToState (u : Vector Word 8) : State :=
  ⟨u[0], u[1], u[2], u[3], u[4], u[5], u[6], u[7]⟩

private theorem vec8ToState_stateToVec8 (s : State) : vec8ToState (stateToVec8 s) = s := rfl

private theorem stateToVec8_vec8ToState (u : Vector Word 8) : stateToVec8 (vec8ToState u) = u := by
  apply Vector.ext
  intro i hi
  have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def outerBridge16 (coeff : Nat → Word) (initial : State) (c8 c15 : Word)
    (sInner : State) : State :=
  sparseEncode16 coeff initial c8 c15 (stateToVec8 (translateState sInner initial))

def outerBridge16Inv (coeff : Nat → Word) (initial : State) (c8 c15 : Word)
    (sOuter16 : State) : State :=
  untranslateState (vec8ToState (sparseDecode16 coeff initial c8 c15 sOuter16)) initial

theorem outerBridge16_inv (coeff : Nat → Word) (initial : State) (c8 c15 : Word) (sOuter16 : State) :
    outerBridge16 coeff initial c8 c15 (outerBridge16Inv coeff initial c8 c15 sOuter16) =
      sOuter16 := by
  simp only [outerBridge16, outerBridge16Inv, translateState_remove, stateToVec8_vec8ToState,
    sparseEncode16_decode16]

theorem outerBridge16Inv_bridge (coeff : Nat → Word) (initial : State) (c8 c15 : Word)
    (sInner : State) :
    outerBridge16Inv coeff initial c8 c15 (outerBridge16 coeff initial c8 c15 sInner) =
      sInner := by
  simp only [outerBridge16, outerBridge16Inv, sparseDecode16_encode16, vec8ToState_stateToVec8,
    untranslateState, translateState, BitVec.add_sub_cancel]

/-- Continue with absolute coefficient and word indices starting at `start`. -/
def stateFrom (words coeff : Nat → Word) (checkpoint : State) (start : Nat) : Nat → State
  | 0 => checkpoint
  | n + 1 => step (coeff (start + n)) (words (start + n)) (stateFrom words coeff checkpoint start n)

private theorem state_eq_stateFrom (words coeff : Nat → Word) (initial : State) (start n : Nat) :
    state words coeff initial (start + n) =
      stateFrom words coeff (state words coeff initial start) start n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, state, stateFrom, ih]

theorem twoPass_from_outer16 (R1 R2 : Nat) (hR2 : 16 ≤ R2) (coeff : Nat → Word)
    (initial : State) (innerSeed : Vector Word 16) (c8 c15 : Word) :
    let sInner := state (word innerSeed) coeff initial R1
    let u := stateToVec8 (translateState sInner initial)
    twoPassState R1 R2 coeff initial innerSeed c8 c15 =
      stateFrom (word (sparseSeed u c8 c15)) coeff (outerBridge16 coeff initial c8 c15 sInner)
        16 (R2 - 16) := by
  let u := stateToVec8 (translateState (state (word innerSeed) coeff initial R1) initial)
  simpa only [twoPassState, outerBridge16, sparseEncode16, u, show 16 + (R2 - 16) = R2 by omega] using
    state_eq_stateFrom (word (sparseSeed u c8 c15)) coeff initial 16 (R2 - 16)

theorem twoPass_outer16_eq_iff_inner (R1 : Nat) (coeff : Nat → Word) (initial target16 : State)
    (innerSeed : Vector Word 16) (c8 c15 : Word) :
    twoPassState R1 16 coeff initial innerSeed c8 c15 = target16 ↔
      state (word innerSeed) coeff initial R1 = outerBridge16Inv coeff initial c8 c15 target16 := by
  let sInner := state (word innerSeed) coeff initial R1
  exact ⟨fun h => (outerBridge16Inv_bridge coeff initial c8 c15 sInner).symm.trans
      (congrArg (outerBridge16Inv coeff initial c8 c15) h),
    fun h => (congrArg (outerBridge16 coeff initial c8 c15) h).trans
      (outerBridge16_inv coeff initial c8 c15 target16)⟩

def SparseValidMid (m : Nat) (c8 c15 : Word) (midWin : Vector Word 16) : Prop :=
  let s := seedOfMid m midWin
  s[8] = c8 ∧ s[9] = 0 ∧ s[10] = 0 ∧ s[11] = 0 ∧ s[12] = 0 ∧ s[13] = 0 ∧
    s[14] = 0 ∧ s[15] = c15

instance (m : Nat) (c8 c15 : Word) (midWin : Vector Word 16) :
    Decidable (SparseValidMid m c8 c15 midWin) := by
  unfold SparseValidMid
  infer_instance

theorem sparseSeed_eq_sparseBlock (u : Vector Word 8) (c8 c15 : Word) :
    sparseSeed u c8 c15 = StepSparseOuter.sparseBlock c8 c15 u := by
  rfl

theorem sparseSeed_iff_validMid (m : Nat) (c8 c15 : Word) (midWin : Vector Word 16) :
    (∃ u : Vector Word 8, seedOfMid m midWin = sparseSeed u c8 c15) ↔
      SparseValidMid m c8 c15 midWin := by
  constructor
  · rintro ⟨u, h⟩
    rw [SparseValidMid, h]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨h8, h9, h10, h11, h12, h13, h14, h15⟩
    refine ⟨(seedOfMid m midWin).take 8, ?_⟩
    rw [sparseSeed_eq_sparseBlock]
    apply Vector.ext
    intro i hi
    by_cases h : i < 8
    · simp only [StepSparseOuter.sparseBlock, Vector.getElem_ofFn, dite_eq_left h]
      exact (Vector.getElem_take (xs := seedOfMid m midWin) (j := 8) h).symm
    · simp only [StepSparseOuter.sparseBlock, Vector.getElem_ofFn, dite_eq_right h]
      have indices : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
      rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

def SparseMidSplit (R2 m : Nat) (coeff : Nat → Word) (initial : State) (c8 c15 tH tG : Word)
    (tFLow : BitVec 16) : Prop :=
  ∃ midWin : Vector Word 16, SparseValidMid m c8 c15 midWin ∧
    ∃ a b c d e h : Word, e.setWidth 16 = tFLow ∧
      state (word (seedOfMid m midWin)) coeff initial m =
        rewind (word (seedOfMid m midWin)) coeff m (R2 - 1 - m) ⟨a, b, c, d, e, tG, tH, h⟩

private theorem tail80_iff_rewind (R m : Nat) (hR : 0 < R) (hm : m ≤ R - 1)
    (words coeff : Nat → Word) (initial : State) (tH tG : Word) (tFLow : BitVec 16) :
    Tail80 (state words coeff initial R) tH tG tFLow ↔
      ∃ a b c d e h : Word, e.setWidth 16 = tFLow ∧
        state words coeff initial m = rewind words coeff m (R - 1 - m) ⟨a, b, c, d, e, tG, tH, h⟩ := by
  let prior := state words coeff initial (R - 1)
  have hstep : state words coeff initial R = step (coeff (R - 1)) (words (R - 1)) prior :=
    (congrArg (state words coeff initial) (show R = R - 1 + 1 by omega)).trans rfl
  have checkpoint (s : State) : prior = s ↔
      state words coeff initial m = rewind words coeff m (R - 1 - m) s := by
    simpa only [show m + (R - 1 - m) = R - 1 by omega] using
      state_add_eq_iff words coeff initial s m (R - 1 - m)
  simp only [hstep, ← checkpoint]
  exact ⟨fun ⟨hh, hg, hf⟩ =>
    ⟨prior.a, prior.b, prior.c, prior.d, prior.e, prior.h, hf,
      (show prior.g = tH from hh) ▸ (show prior.f = tG from hg) ▸ rfl⟩,
    fun ⟨_, _, _, _, _, _, hf, h⟩ => h.symm ▸ ⟨rfl, rfl, hf⟩⟩

theorem outer_tail80_iff_sparseMidSplit (R2 m : Nat) (hR2 : 16 ≤ R2) (hm : m ≤ R2 - 1)
    (coeff : Nat → Word) (initial : State) (c8 c15 tH tG : Word) (tFLow : BitVec 16) :
    (∃ u : Vector Word 8, Tail80 (state (word (sparseSeed u c8 c15)) coeff initial R2) tH tG tFLow) ↔
      SparseMidSplit R2 m coeff initial c8 c15 tH tG tFLow := by
  constructor
  · rintro ⟨u, h⟩
    let midWin := midOfSeed m (sparseSeed u c8 c15)
    have hs : seedOfMid m midWin = sparseSeed u c8 c15 := seedOfMid_midOfSeed ..
    refine ⟨midWin, (sparseSeed_iff_validMid m c8 c15 midWin).mp ⟨u, hs⟩, ?_⟩
    exact hs.symm ▸ (tail80_iff_rewind R2 m (by omega) hm _ coeff initial tH tG tFLow).mp h
  · rintro ⟨midWin, hmid, hrewind⟩
    obtain ⟨u, hs⟩ := (sparseSeed_iff_validMid m c8 c15 midWin).mpr hmid
    exact ⟨u, hs ▸ (tail80_iff_rewind R2 m (by omega) hm _ coeff initial tH tG tFLow).mpr hrewind⟩

theorem outer64_tail80_iff_sparseSplit32 (coeff : Nat → Word) (initial : State)
    (c8 c15 tH tG : Word) (tFLow : BitVec 16) :
    (∃ u : Vector Word 8, Tail80 (state (word (sparseSeed u c8 c15)) coeff initial 64) tH tG tFLow) ↔
      SparseMidSplit 64 32 coeff initial c8 c15 tH tG tFLow :=
  outer_tail80_iff_sparseMidSplit 64 32 (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    coeff initial c8 c15 tH tG tFLow

theorem outer64_tail80_iff_sparseSplit22 (coeff : Nat → Word) (initial : State)
    (c8 c15 tH tG : Word) (tFLow : BitVec 16) :
    (∃ u : Vector Word 8, Tail80 (state (word (sparseSeed u c8 c15)) coeff initial 64) tH tG tFLow) ↔
      SparseMidSplit 64 22 coeff initial c8 c15 tH tG tFLow :=
  outer_tail80_iff_sparseMidSplit 64 22 (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    coeff initial c8 c15 tH tG tFLow

end WordRecurrences.StepSparseMitm
