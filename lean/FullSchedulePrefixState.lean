import ReferenceRoundState

namespace WordRecurrences.ReferenceRoundState

/-- Every prefix of the full 64-word schedule computes the corresponding indexed state. -/
theorem foldl_full_schedule_prefix_eq_state (r : Nat) (bounded : r ≤ 64)
    (seed : Vector Word 16) (coeff : Nat → Word) (initial : State) :
    let words := (Schedule.rolling 48 seed).take r
    (words.mapIdx fun i w => (coeff i, w)).foldl
      (fun s kw => round kw.1 kw.2 s) initial =
      state (ReferenceSchedule.word seed) coeff initial r := by
  intro words
  have prefixLength : words.length = r := by
    simp only [words, List.length_take, Schedule.rolling_length, Nat.min_eq_left bounded]
  have agrees : ∀ i (inside : i < words.length), words[i] = ReferenceSchedule.word seed i := by
    intro i inside
    simpa only [words, List.getElem_take] using
      ReferenceSchedule.rolling_getElem_eq_word seed 48 i (by rw [Schedule.rolling_length]; omega)
  simpa only [prefixLength] using
    foldl_eq_state words (ReferenceSchedule.word seed) coeff initial agrees

end WordRecurrences.ReferenceRoundState
