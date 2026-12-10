import Step20LiftA4
import Step19FiberAlgebra
import Q0Fiber
import Q0Ordered
import ReferenceRoundState
import Trajectory

namespace WordRecurrences.Step21SliceA4

open Step19FiberAlgebra (eBase)
open Schedule21 (q0SolutionsOrdered q0SolutionsOrdered_eq)

abbrev SliceA4 := Step20LiftA4.SliceA4

def SliceA4.withA2 (c : SliceA4) (a2 : Word) : SliceA4 :=
  {c with a2 := a2}

def SliceA4.b1 (c : SliceA4) : Word :=
  impliedWord (c.coeff 1) (push (historyOf c.initial) c.a1) 0

private def h9Base (c : SliceA4) : History :=
  ⟨c.a9, c.a8, c.a7, c.a6, c.a6, 0, c.a6, 0⟩

private def w9Base (c : SliceA4) : Word :=
  impliedWord (c.coeff 9) (h9Base c) c.a10

def SliceA4.base16 (c : SliceA4) : Word :=
  (c.seed 0)[0] + smallSigma1 c.w14 + (w9Base c + c.b1)

export SliceA4 (withA2)

private theorem seed_w1 (c : SliceA4) (a2 a4 : Word) :
    ((c.withA2 a2).seed a4)[1] = a2 + c.b1 := by
  let h := push (historyOf c.initial) c.a1
  change impliedWord (c.coeff 1) h a2 = a2 + impliedWord (c.coeff 1) h 0#32
  simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]

private theorem seed_w9_zero (c : SliceA4) (a2 : Word) :
    ((c.withA2 a2).seed 0)[9] = w9Base c - a2 :=
  impliedWord_oldest (c.coeff 9) (h9Base c) c.a10 a2

private theorem seed_w0 (c : SliceA4) (a2 a4 : Word) :
    ((c.withA2 a2).seed a4)[0] = (c.seed 0)[0] := rfl

theorem sliceA4_word16_eq_sigma0Difference (c : SliceA4) (a2 a4 : Word) :
    ReferenceSchedule.word ((c.withA2 a2).seed a4) 16 =
      sigma0Difference (a2 + c.b1) + c.base16 := by
  rw [Step20LiftA4.word16_indep_a4 (c.withA2 a2) a4]
  simp (disch := decide) only [ReferenceSchedule.word_step _ 16, Nat.reduceSub,
    ReferenceSchedule.word_seed, (Step20LiftA4.seed_boundary ..).2.1, seed_w0, seed_w1, seed_w9_zero]
  exact (BitVec.add_comm ..).trans ((schedule16_isolate ..).2 (BitVec.add_sub_cancel ..).symm)

private theorem after_succ (c : SliceA4) (seed : Vector Word 16) (n : Nat) :
    c.after seed (n + 1) =
      ReferenceRoundState.step (c.coeff n) (ReferenceSchedule.word seed n) (c.after seed n) :=
  rfl

private def e17Offset (c : SliceA4) : Word :=
  c.base16 + eBase c.coeff 16 c.state16

private theorem e17_eq (c : SliceA4) (a2 a4 : Word) :
    ((c.withA2 a2).after ((c.withA2 a2).seed a4) 17).e =
      sigma0Difference (a2 + c.b1) + e17Offset c := by
  simp only [after_succ (c.withA2 a2) _ 16, Step20LiftA4.state16_eq,
    sliceA4_word16_eq_sigma0Difference, ReferenceRoundState.step, e17Offset, eBase, temp1Base]
  ac_rfl

def a2RootsA4 (c : SliceA4) (t1 : Word) : List Word :=
  (q0SolutionsOrdered (t1 - e17Offset c)).map (· - c.b1)

theorem mem_a2RootsA4 (c : SliceA4) (t1 a2 a4 : Word) :
    a2 ∈ a2RootsA4 c t1 ↔ ((c.withA2 a2).after ((c.withA2 a2).seed a4) 17).e = t1 := by
  simp only [a2RootsA4, List.mem_map, q0SolutionsOrdered_eq, BitVec.sub_eq_iff_eq_add,
    exists_eq_right, mem_q0Solutions, e17_eq, BitVec.eq_sub_iff_add_eq]

private theorem rhs18_translate (c : SliceA4) (y : Word) : c.rhs18 (y - c.rhs18 0) = y := by
  simp [Step20LiftA4.SliceA4.rhs18, BitVec.add_sub_cancel]

theorem a2RootsA4_length_le (c : SliceA4) (t1 : Word) :
    (a2RootsA4 c t1).length ≤ 2048 := by
  let y := t1 - e17Offset c
  simpa only [Step20LiftA4.SliceA4.a4Roots, List.length_map, rhs18_translate, a2RootsA4] using
    Step20LiftA4.a4Roots_length_le c (y - c.rhs18 0)

/-- Each a2 root has a 16-bit family, with a fixed state at round 18 throughout that family. -/
theorem step20_a2_a4_joint_lift (c : SliceA4) (t1 a2 : Word)
    (ha2 : a2 ∈ a2RootsA4 c t1) (t3Low : BitVec 16) :
    let slice := c.withA2 a2
    let family := Step20LiftA4.step20Family slice t3Low
    Function.Injective family ∧ ∀ i : Fin (2 ^ 16),
      let seed := family i
      seed[13] = c.hi ++ c.low ∧ seed[14] = c.w14 ∧ seed[15] = c.w15 ∧
        (slice.after seed 17).e = t1 ∧ slice.after seed 18 = slice.after (slice.seed 0) 18 ∧
        (slice.after seed 19).e.setWidth 16 = t3Low := by
  refine ⟨Step20LiftA4.step20Family_injective .., ?_⟩
  intro i
  have hs := Step20LiftA4.step20Family_spec (c.withA2 a2) t3Low i
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1.trans ((mem_a2RootsA4 c t1 a2 0).mp ha2),
    by simp only [Step20LiftA4.step20Family, Step20LiftA4.state18_indep_a4], hs.2.2.2.2.2⟩

/-- Distinct a2 roots give disjoint seed families, as W[1] recovers a2. -/
theorem step20_a2_a4_families_injective (c : SliceA4) (t3Low : BitVec 16) :
    Function.Injective (fun p : Word × Fin (2 ^ 16) =>
      Step20LiftA4.step20Family (c.withA2 p.1) t3Low p.2) := by
  rintro ⟨a2, i⟩ ⟨b2, j⟩ h
  have ha := congrArg (fun s : Vector Word 16 => s[1] - c.b1) h
  simp only [Step20LiftA4.step20Family, seed_w1, BitVec.add_sub_cancel] at ha
  subst b2
  exact congrArg (Prod.mk a2) (Step20LiftA4.step20Family_injective (c.withA2 a2) t3Low h)

theorem step20_a2_a4_joint_lift_complete (c : SliceA4) (t1 a2 a4 : Word) (t3Low : BitVec 16) :
    let slice := c.withA2 a2
    let seed := slice.seed a4
    (slice.after seed 17).e = t1 ∧ (slice.after seed 19).e.setWidth 16 = t3Low ↔
      a2 ∈ a2RootsA4 c t1 ∧
        ∃ i : Fin (2 ^ 16), Step20LiftA4.step20Family slice t3Low i = seed := by
  constructor
  · intro h
    exact ⟨(mem_a2RootsA4 c t1 a2 a4).mpr h.1,
      Step20LiftA4.step20Family_complete (c.withA2 a2) t3Low ⟨a4, h.2⟩⟩
  · rintro ⟨ha2, i, hs⟩
    have h := (step20_a2_a4_joint_lift c t1 a2 ha2 t3Low).2 i
    exact ⟨hs ▸ h.2.2.2.1, hs ▸ h.2.2.2.2.2⟩

private theorem step21_tail_registers (c : SliceA4) (seed : Vector Word 16) :
    (c.after seed 21).h = (c.after seed 18).e ∧
      (c.after seed 21).g = (c.after seed 19).e ∧
      (c.after seed 21).f = (c.after seed 20).e :=
  ⟨rfl, rfl, rfl⟩

theorem step21_hg_iff_a4Roots (c : SliceA4) (tH tG a4 : Word)
    (h18 : (c.after (c.seed 0) 18).e = tH) :
    (c.after (c.seed a4) 21).h = tH ∧ (c.after (c.seed a4) 21).g = tG ↔
      a4 ∈ c.a4Roots tG := by
  have ht := step21_tail_registers c (c.seed a4)
  simp only [ht.1, ht.2.1, Step20LiftA4.state18_indep_a4 c a4, h18, true_and,
    Step20LiftA4.step20_e19_full_iff]

def step21Solutions80 (c : SliceA4) (tG : Word) (tFLow : BitVec 16) : List Word :=
  (c.a4Roots tG).filter fun a4 => decide ((c.after (c.seed a4) 20).e.setWidth 16 = tFLow)

theorem mem_step21Solutions80 (c : SliceA4) (tH tG : Word) (tFLow : BitVec 16)
    (a4 : Word) (h18 : (c.after (c.seed 0) 18).e = tH) :
    a4 ∈ step21Solutions80 c tG tFLow ↔
      (c.after (c.seed a4) 21).h = tH ∧ (c.after (c.seed a4) 21).g = tG ∧
        (c.after (c.seed a4) 21).f.setWidth 16 = tFLow := by
  simp only [step21Solutions80, List.mem_filter, decide_eq_true_eq,
    ← step21_hg_iff_a4Roots c tH tG a4 h18, (step21_tail_registers c (c.seed a4)).2.2, and_assoc]

theorem step21Solutions80_length_le (c : SliceA4) (tG : Word) (tFLow : BitVec 16) :
    (step21Solutions80 c tG tFLow).length ≤ 2048 :=
  Nat.le_trans (List.length_filter_le ..) (Step20LiftA4.a4Roots_length_le c tG)

theorem step21Solutions80_sound (c : SliceA4) (tH tG : Word) (tFLow : BitVec 16) (a4 : Word)
    (h18 : (c.after (c.seed 0) 18).e = tH) (ha4 : a4 ∈ step21Solutions80 c tG tFLow) :
    let seed := c.seed a4
    let s := c.after seed 21
    seed[13] = c.hi ++ c.low ∧ seed[14] = c.w14 ∧ seed[15] = c.w15 ∧
      s.h = tH ∧ s.g = tG ∧ s.f.setWidth 16 = tFLow := by
  have hb := Step20LiftA4.seed_boundary c a4
  exact ⟨hb.1, hb.2.1, hb.2.2, (mem_step21Solutions80 c tH tG tFLow a4 h18).mp ha4⟩

end WordRecurrences.Step21SliceA4
