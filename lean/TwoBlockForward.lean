import Schedule

namespace WordRecurrences.TwoBlockForward

inductive Step where
  | round (coeff word : Word)
  | feedForward

/-- The accumulator stores the block's initial state and its current round state. -/
def Step.apply (acc : State × State) : Step → State × State
  | .round k w => (acc.1, WordRecurrences.round k w acc.2)
  | .feedForward =>
    let output := translateState acc.2 acc.1
    (output, output)

/-- Steps for `16 + extra` rounds, with a fresh schedule and zero-based coefficients. -/
def blockSteps (extra : Nat) (block : Vector Word 16) (coeff : Nat → Word) : List Step :=
  ((Schedule.rolling extra block).mapIdx fun i w => (coeff i, w)).map
    fun kw => .round kw.1 kw.2

private theorem foldl_blockSteps (extra : Nat) (block : Vector Word 16) (coeff : Nat → Word)
    (offset state : State) :
    (blockSteps extra block coeff).foldl Step.apply (offset, state) =
      (offset, Schedule.scheduledState extra block coeff state) := by
  rw [blockSteps, List.foldl_map, Schedule.scheduledState]
  exact List.foldl_hom (Prod.mk offset) (fun _ _ => rfl)

/-- The first block's feed-forward output supplies both fields of the next checkpoint. -/
theorem first_block_checkpoint (extra : Nat) (block : Vector Word 16)
    (coeff : Nat → Word) (iv : State) :
    let chained := translateState (Schedule.scheduledState extra block coeff iv) iv
    (blockSteps extra block coeff ++ [Step.feedForward]).foldl Step.apply (iv, iv) =
      (chained, chained) := by
  simp only [List.foldl_append, foldl_blockSteps, List.foldl_cons, List.foldl_nil, Step.apply]

/-- A single fold through the block boundary retains the correct IV for the second block. -/
theorem two_blocks_state (extra₁ extra₂ : Nat) (block₁ block₂ : Vector Word 16)
    (coeff₁ coeff₂ : Nat → Word) (iv : State) :
    let chained := translateState (Schedule.scheduledState extra₁ block₁ coeff₁ iv) iv
    ((blockSteps extra₁ block₁ coeff₁ ++ [Step.feedForward]) ++ blockSteps extra₂ block₂ coeff₂).foldl
      Step.apply (iv, iv) =
      (chained, Schedule.scheduledState extra₂ block₂ coeff₂ chained) := by
  rw [List.foldl_append, first_block_checkpoint, foldl_blockSteps]

/-- Including the last feed-forward gives the blockwise output in the same fold. -/
theorem two_blocks_feed_forward (extra₁ extra₂ : Nat) (block₁ block₂ : Vector Word 16)
    (coeff₁ coeff₂ : Nat → Word) (iv : State) :
    let chained := translateState (Schedule.scheduledState extra₁ block₁ coeff₁ iv) iv
    ((((blockSteps extra₁ block₁ coeff₁ ++ [Step.feedForward]) ++ blockSteps extra₂ block₂ coeff₂) ++
      [Step.feedForward]).foldl Step.apply (iv, iv)).2 =
      translateState (Schedule.scheduledState extra₂ block₂ coeff₂ chained) chained := by
  rw [List.foldl_append, two_blocks_state]
  rfl

end WordRecurrences.TwoBlockForward
