import FullSchedulePrefixState
import SchedulePrefix

namespace WordRecurrences.ReferenceBlockChain

/-- A 16-word block with `extra` rounds after the first 16 and zero-based coefficients. -/
structure Block where
  words : Vector Word 16
  extra : Nat
  coeff : Nat → Word

/-- Run a block with the rolling schedule and add its starting state word by word. -/
def rollingBlock (iv : State) (block : Block) : State :=
  translateState (Schedule.scheduledState block.extra block.words block.coeff iv) iv

/-- Run a block with the indexed schedule and add its starting state word by word. -/
def indexedBlock (iv : State) (block : Block) : State :=
  translateState
    (ReferenceRoundState.state (ReferenceSchedule.word block.words) block.coeff iv (block.extra + 16))
    iv

/-- Feed each rolling block's output forward as the IV of the next block. -/
def rolling (blocks : List Block) (iv : State) : State :=
  blocks.foldl rollingBlock iv

/-- Feed each indexed block's output forward as the IV of the next block. -/
def indexed (blocks : List Block) (iv : State) : State :=
  blocks.foldl indexedBlock iv

theorem rollingBlock_eq_indexedBlock (iv : State) (block : Block) :
    rollingBlock iv block = indexedBlock iv block :=
  congrArg (fun s => translateState s iv)
    (ReferenceRoundState.scheduledState_eq_state_add block.extra block.words block.coeff iv)

/-- The two chains agree after any list of blocks, with feed-forward at every block boundary. -/
theorem rolling_eq_indexed (blocks : List Block) (iv : State) :
    rolling blocks iv = indexed blocks iv := by
  induction blocks generalizing iv with
  | nil => rfl
  | cons block rest ih =>
    change rolling rest (rollingBlock iv block) = indexed rest (indexedBlock iv block)
    rw [rollingBlock_eq_indexedBlock, ih]

/-- A 16-word block with a round count from 0 to 64 and zero-based coefficients. -/
structure PrefixBlock where
  words : Vector Word 16
  rounds : Fin 65
  coeff : Nat → Word

def rollingPrefixBlock (iv : State) (block : PrefixBlock) : State :=
  let words := (Schedule.rolling 48 block.words).take block.rounds.val
  let state := (words.mapIdx fun i w => (block.coeff i, w)).foldl
    (fun s kw => round kw.1 kw.2 s) iv
  translateState state iv

def indexedPrefixBlock (iv : State) (block : PrefixBlock) : State :=
  translateState
    (ReferenceRoundState.state (ReferenceSchedule.word block.words) block.coeff iv block.rounds.val) iv

theorem rollingPrefixBlock_eq_indexedPrefixBlock (iv : State) (block : PrefixBlock) :
    rollingPrefixBlock iv block = indexedPrefixBlock iv block :=
  congrArg (fun s => translateState s iv)
    (ReferenceRoundState.foldl_full_schedule_prefix_eq_state block.rounds.val
      (Nat.le_of_lt_succ block.rounds.isLt) block.words block.coeff iv)

theorem rollingPrefixBlock_zero (iv : State) (words : Vector Word 16) (coeff : Nat → Word) :
    rollingPrefixBlock iv ⟨words, 0, coeff⟩ = translateState iv iv := rfl

/-- A chain agrees with its indexed computation when each block chooses its own prefix. -/
theorem rollingPrefix_eq_indexedPrefix (blocks : List PrefixBlock) (iv : State) :
    blocks.foldl rollingPrefixBlock iv = blocks.foldl indexedPrefixBlock iv := by
  induction blocks generalizing iv with
  | nil => rfl
  | cons block rest ih =>
    simp only [List.foldl_cons, rollingPrefixBlock_eq_indexedPrefixBlock, ih]

/-- At an overlapping round count the prefix and original rolling computations agree. -/
theorem rollingPrefixBlock_eq_rollingBlock (iv : State) (block : Block) (bounded : block.extra ≤ 48) :
    rollingPrefixBlock iv ⟨block.words, ⟨block.extra + 16, by omega⟩, block.coeff⟩ =
      rollingBlock iv block := by
  have schedulePrefix := Schedule.rolling_take_prefix block.extra (48 - block.extra) block.words
  rw [Nat.add_sub_of_le bounded] at schedulePrefix
  simp only [rollingPrefixBlock, rollingBlock, Schedule.scheduledState, schedulePrefix]

end WordRecurrences.ReferenceBlockChain
