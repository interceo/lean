import Schedule

namespace WordRecurrences.Schedule

/-- Generating more words preserves the seed and every previously generated word. -/
theorem rolling_take_prefix (n extra : Nat) (seed : Vector Word 16) :
    (rolling (n + extra) seed).take (n + 16) = rolling n seed := by
  have checkpoint : (rollingCheckpoint n seed).toList = (rolling n seed).drop n := by
    simp only [rollingCheckpoint, Vector.toList_mk]
  rw [rolling_restart n extra seed, rolling.eq_def extra (rollingCheckpoint n seed),
    checkpoint, ← List.append_assoc, List.take_append_drop, ← rolling_length n seed, List.take_left]

/-- A word already in range has the same value after extending the schedule. -/
theorem rolling_getD_prefix (n extra : Nat) (seed : Vector Word 16) (i : Nat)
    (inPrefix : i < n + 16) :
    (rolling (n + extra) seed).getD i 0 = (rolling n seed).getD i 0 := by
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left inPrefix] using
    congrArg (fun words : List Word => words.getD i 0) (rolling_take_prefix n extra seed)

/-- Every word used by rounds `0` through `r - 1` agrees with the full SHA-256 schedule. -/
theorem rolling_getD_eq_full (seed : Vector Word 16) (r i : Nat)
    (first : 24 ≤ r) (last : r ≤ 64) (available : i < r) :
    (rolling 48 seed).getD i 0 = (rolling (r - 16) seed).getD i 0 := by
  have full : (r - 16) + (64 - r) = 48 := by omega
  exact full ▸ rolling_getD_prefix (r - 16) (64 - r) seed i (by omega)

/-- For `W[23]` and later, keeping more rounds preserves the word at its first appearance. -/
theorem rolling_getD_eq_first_generated (seed : Vector Word 16) (r i : Nat)
    (first : 23 ≤ i) (available : i < r) (last : r ≤ 64) :
    (rolling (r - 16) seed).getD i 0 = (rolling (i + 1 - 16) seed).getD i 0 :=
  (rolling_getD_eq_full seed r i (by omega) last available).symm.trans
    (rolling_getD_eq_full seed (i + 1) i (by omega) (by omega) (Nat.lt_succ_self i))

end WordRecurrences.Schedule
