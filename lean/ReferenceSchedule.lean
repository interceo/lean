import Schedule

namespace WordRecurrences.ReferenceSchedule

private def sigma0 (x : Word) : Word :=
  x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)

private def sigma1 (x : Word) : Word :=
  x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)

/-- The SHA-256 schedule word at absolute index `i`. -/
def word (seed : Vector Word 16) (i : Nat) : Word :=
  if h : i < 16 then seed[i]
  else sigma1 (word seed (i - 2)) + word seed (i - 7) +
    sigma0 (word seed (i - 15)) + word seed (i - 16)
termination_by i
decreasing_by all_goals omega

theorem word_seed (seed : Vector Word 16) (i : Nat) (h : i < 16) :
    word seed i = seed[i] := by
  rw [word, dite_eq_left h]

theorem word_step (seed : Vector Word 16) (i : Nat) (h : 16 ≤ i) :
    word seed i = smallSigma1 (word seed (i - 2)) + word seed (i - 7) +
      smallSigma0 (word seed (i - 15)) + word seed (i - 16) := by
  rw [word, dite_eq_right (Nat.not_lt_of_ge h)]
  rfl

private theorem rolling_getD_eq_word (seed : Vector Word 16) (n i : Nat)
    (inside : i < (Schedule.rolling n seed).length) :
    (Schedule.rolling n seed).getD i 0 = word seed i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases seedIndex : i < 16
    · have inSeed : i < seed.toList.length := by simpa using seedIndex
      rw [word_seed seed i seedIndex]
      simp only [Schedule.rolling, List.getD_eq_getElem?_getD, List.getElem?_append_left inSeed,
        List.getElem?_eq_getElem inSeed, Option.getD_some, Vector.getElem_toList]
    · have bound : i < n + 16 := by simpa only [Schedule.rolling_length] using inside
      have step := Schedule.rolling_step n seed (i - 16) (by omega)
      have atIndex : (Schedule.rolling n seed).getD i 0 =
          scheduleWord ((Schedule.rolling n seed).getD (i - 2) 0)
            ((Schedule.rolling n seed).getD (i - 7) 0)
            ((Schedule.rolling n seed).getD (i - 15) 0) ((Schedule.rolling n seed).getD (i - 16) 0) := by
        simpa only [show i - 16 + 16 = i by omega, show i - 16 + 14 = i - 2 by omega,
          show i - 16 + 9 = i - 7 by omega, show i - 16 + 1 = i - 15 by omega] using step
      rw [atIndex, word_step seed i (Nat.le_of_not_gt seedIndex),
        ih (i - 2) (by omega) (by omega), ih (i - 7) (by omega) (by omega),
        ih (i - 15) (by omega) (by omega), ih (i - 16) (by omega) (by omega)]
      unfold scheduleWord
      ac_rfl

/-- Every word in the rolling schedule agrees with the indexed SHA-256 specification. -/
theorem rolling_getElem_eq_word (seed : Vector Word 16) (n i : Nat)
    (inside : i < (Schedule.rolling n seed).length) :
    (Schedule.rolling n seed)[i] = word seed i := by
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some] using
    rolling_getD_eq_word seed n i inside

/-- The 23rd round uses `W[22]`, whose dependencies are `W[20], W[15], W[7], W[6]`. -/
theorem rolling_word22 (seed : Vector Word 16) :
    (Schedule.rolling 7 seed)[22]'(by rw [Schedule.rolling_length]; decide) =
      smallSigma1 (word seed 20) + seed[15] + smallSigma0 seed[7] + seed[6] := by
  rw [rolling_getElem_eq_word, word_step seed 22 (by decide)]
  rw [word_seed seed 15 (by decide), word_seed seed 7 (by decide), word_seed seed 6 (by decide)]

/-- The 22nd round's word depends only on the indicated seed words. -/
theorem word21_from_seed (seed : Vector Word 16) :
    word seed 21 =
      smallSigma1
        (smallSigma1
          (smallSigma1 seed[15] + seed[10] + smallSigma0 seed[2] + seed[1]) +
          seed[12] + smallSigma0 seed[4] + seed[3]) +
      seed[14] + smallSigma0 seed[6] + seed[5] := by
  simp (disch := decide) only [word_step, word_seed, Nat.reduceSub]

end WordRecurrences.ReferenceSchedule
