import ReferenceRoundState

namespace WordRecurrences.Step64DiffusionCone

open ReferenceSchedule (word word_seed word_step)

def shiftSeed (seed : Vector Word 16) (j : Fin 16) (δ : Word) : Vector Word 16 :=
  Vector.ofFn fun i => if i = j then seed[i] + δ else seed[i]

/-- Whether input index `j` is an ancestor of schedule index `i`. -/
def dependsOn (j : Nat) (i : Nat) : Bool :=
  if i < 16 then decide (i = j)
  else dependsOn j (i - 2) || dependsOn j (i - 7) ||
    dependsOn j (i - 15) || dependsOn j (i - 16)
termination_by i
decreasing_by all_goals omega

private theorem dependsOn_seed (j i : Nat) (hi : i < 16) :
    dependsOn j i = decide (i = j) := by
  rw [dependsOn, ite_eq_left hi]

private theorem dependsOn_step (j i : Nat) (hi : 16 ≤ i) :
    dependsOn j i = (dependsOn j (i - 2) || dependsOn j (i - 7) ||
      dependsOn j (i - 15) || dependsOn j (i - 16)) := by
  rw [dependsOn, ite_eq_right (Nat.not_lt_of_ge hi)]

private theorem word_shift_seed (seed : Vector Word 16) (j : Fin 16) (δ : Word)
    (i : Nat) (hi : i < 16) :
    word (shiftSeed seed j δ) i = if i = j.val then word seed i + δ else word seed i := by
  simp only [word_seed _ _ hi, shiftSeed, Vector.getElem_ofFn, ← Fin.val_inj]
  rfl

theorem word_shift_indep_of_not_depends (seed : Vector Word 16) (j : Fin 16) (δ : Word)
    (i : Nat) (h : dependsOn j.val i = false) :
    word (shiftSeed seed j δ) i = word seed i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi : i < 16
    case neg =>
      simp only [dependsOn_step j.val i (by omega), Bool.or_eq_false_iff] at h
      rw [word_step (shiftSeed seed j δ) i (by omega), word_step seed i (by omega),
        ih _ (by omega) h.1.1.1, ih _ (by omega) h.1.1.2, ih _ (by omega) h.1.2,
        ih _ (by omega) h.2]
    case pos =>
      rw [dependsOn_seed j.val i hi] at h
      rw [word_shift_seed seed j δ i hi, ite_eq_right (of_decide_eq_false h)]

private theorem triangular_cone : ∀ k : Fin 5,
    (∀ m : Fin 5, m.val < k.val → dependsOn (9 + k.val) (16 + m.val) = false) ∧
    dependsOn (9 + k.val) (16 + k.val + 1) = false ∧
    dependsOn (9 + k.val) (16 + k.val - 2) = false ∧
    dependsOn (9 + k.val) (16 + k.val - 15) = false ∧
    dependsOn (9 + k.val) (16 + k.val - 16) = false := by
  decide +kernel

theorem triangular_jacobian_9_to_13 (seed : Vector Word 16) (δ : Word) (k : Fin 5) :
    let j : Fin 16 := ⟨9 + k.val, by omega⟩
    let shifted := word (shiftSeed seed j δ)
    (∀ i, 16 ≤ i → i < 16 + k.val → shifted i = word seed i) ∧
    shifted (16 + k.val) = word seed (16 + k.val) + δ ∧
    shifted (16 + k.val + 1) = word seed (16 + k.val + 1) := by
  intro j shifted
  obtain ⟨earlier, next, prev2, prev15, prev16⟩ := triangular_cone k
  have prev7 : 16 + k.val - 7 = j.val := (show 16 + k.val - 7 = 9 + k.val by omega)
  have diagonal : shifted (16 + k.val) = word seed (16 + k.val) + δ := by
    change word (shiftSeed seed j δ) (16 + k.val) = word seed (16 + k.val) + δ
    rw [word_step (shiftSeed seed j δ) _ (by omega), word_step seed _ (by omega),
      word_shift_indep_of_not_depends seed j δ _ prev2,
      word_shift_indep_of_not_depends seed j δ _ prev15,
      word_shift_indep_of_not_depends seed j δ _ prev16,
      prev7, word_shift_seed seed j δ _ j.isLt, ite_eq_left rfl]
    ac_rfl
  refine ⟨?_, diagonal, word_shift_indep_of_not_depends seed j δ _ next⟩
  intro i lo hi
  apply word_shift_indep_of_not_depends
  simpa only [Fin.val_mk, Nat.add_sub_of_le lo] using
    earlier ⟨i - 16, by omega⟩ (show i - 16 < k.val by omega)

theorem shift9_word16 (seed : Vector Word 16) (δ : Word) :
    let shifted := word (shiftSeed seed 9 δ)
    shifted 16 = word seed 16 + δ ∧ shifted 17 = word seed 17 :=
  (triangular_jacobian_9_to_13 seed δ 0).2

theorem shift10_word17 (seed : Vector Word 16) (δ : Word) :
    let shifted := word (shiftSeed seed 10 δ)
    shifted 16 = word seed 16 ∧ shifted 17 = word seed 17 + δ ∧ shifted 18 = word seed 18 :=
  let h := triangular_jacobian_9_to_13 seed δ 1
  ⟨h.1 16 (by decide) (by decide), h.2⟩

theorem shift11_word18 (seed : Vector Word 16) (δ : Word) :
    let shifted := word (shiftSeed seed 11 δ)
    shifted 16 = word seed 16 ∧ shifted 17 = word seed 17 ∧
    shifted 18 = word seed 18 + δ ∧ shifted 19 = word seed 19 :=
  let h := triangular_jacobian_9_to_13 seed δ 2
  ⟨h.1 16 (by decide) (by decide), h.1 17 (by decide) (by decide), h.2⟩

theorem shift12_word19 (seed : Vector Word 16) (δ : Word) :
    let shifted := word (shiftSeed seed 12 δ)
    shifted 16 = word seed 16 ∧ shifted 17 = word seed 17 ∧ shifted 18 = word seed 18 ∧
    shifted 19 = word seed 19 + δ ∧ shifted 20 = word seed 20 :=
  let h := triangular_jacobian_9_to_13 seed δ 3
  ⟨h.1 16 (by decide) (by decide), h.1 17 (by decide) (by decide),
    h.1 18 (by decide) (by decide), h.2⟩

theorem shift13_word20 (seed : Vector Word 16) (δ : Word) :
    let shifted := word (shiftSeed seed 13 δ)
    shifted 16 = word seed 16 ∧ shifted 17 = word seed 17 ∧ shifted 18 = word seed 18 ∧
    shifted 19 = word seed 19 ∧ shifted 20 = word seed 20 + δ ∧ shifted 21 = word seed 21 :=
  let h := triangular_jacobian_9_to_13 seed δ 4
  ⟨h.1 16 (by decide) (by decide), h.1 17 (by decide) (by decide),
    h.1 18 (by decide) (by decide), h.1 19 (by decide) (by decide), h.2⟩

theorem state_indep_of_seed_shift_through (seed : Vector Word 16) (j : Fin 16) (δ : Word)
    (coeff : Nat → Word) (initial : State) (n : Nat) (hn : n ≤ j.val) :
    ReferenceRoundState.state (word (shiftSeed seed j δ)) coeff initial n =
      ReferenceRoundState.state (word seed) coeff initial n := by
  refine ReferenceRoundState.eq_state_of_initial_and_step (word seed) coeff initial _ j.val
    rfl ?_ n hn
  intro i hi
  rw [ReferenceRoundState.state, word_shift_seed seed j δ i (Nat.lt_trans hi j.isLt),
    ite_eq_right (Nat.ne_of_lt hi)]

theorem state_indep_of_seed_shift_above (seed : Vector Word 16) (j : Fin 16) (δ : Word)
    (coeff : Nat → Word) (initial : State) :
    ReferenceRoundState.state (word (shiftSeed seed j δ)) coeff initial j.val =
      ReferenceRoundState.state (word seed) coeff initial j.val :=
  state_indep_of_seed_shift_through seed j δ coeff initial j.val (Nat.le_refl _)

/-- The first schedule index with all 16 seed indices in its dependency cone. -/
def fullDiffusionIndex : Nat := 26

theorem full_diffusion_holds :
    ∀ j : Fin 16, ∀ i : Fin 64, fullDiffusionIndex ≤ i.val → dependsOn j.val i.val = true := by
  decide +kernel

theorem full_diffusion_minimal : ∃ j : Fin 16, dependsOn j.val (fullDiffusionIndex - 1) = false :=
  ⟨13, by decide +kernel⟩

theorem noninterference_at_23_25 :
    dependsOn 13 21 = false ∧ dependsOn 13 23 = false ∧ dependsOn 13 25 = false := by
  decide +kernel

theorem full_diffusion_at_64 : ∀ j : Fin 16, dependsOn j.val 62 = true ∧ dependsOn j.val 63 = true :=
  fun j => ⟨full_diffusion_holds j 62 (by decide), full_diffusion_holds j 63 (by decide)⟩

end WordRecurrences.Step64DiffusionCone
