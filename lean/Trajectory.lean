import Std
import Std.Tactic.BVDecide

namespace WordRecurrences

abbrev Word := BitVec 32

namespace ObservationMask

/-- All assignments to a normalized observation mask, in coordinate order. -/
def assignments : List (Option Bool) → List (List Bool)
  | [] => [[]]
  | some b :: mask => (assignments mask).map (b :: ·)
  | none :: mask =>
    let tail := assignments mask
    tail.map (false :: ·) ++ tail.map (true :: ·)

theorem assignments_length (mask : List (Option Bool)) :
    (assignments mask).length = 2 ^ mask.count none := by
  induction mask with
  | nil => rfl
  | cons bit mask ih =>
    cases bit <;> simp [assignments, ih, Nat.pow_succ, Nat.mul_two]

def Matches : List (Option Bool) → List Bool → Prop
  | [], [] => True
  | m :: mask, b :: bits => (m = none ∨ m = some b) ∧ Matches mask bits
  | _, _ => False

theorem mem_assignments (mask : List (Option Bool)) (bits : List Bool) :
    bits ∈ assignments mask ↔ Matches mask bits := by
  induction mask generalizing bits with
  | nil => cases bits <;> simp [assignments, Matches]
  | cons m mask ih =>
    cases m <;> cases bits with
    | nil => simp [assignments, Matches]
    | cons b bs => cases b <;> simp [assignments, Matches, ih] <;> grind

theorem assignments_nodup (mask : List (Option Bool)) : (assignments mask).Nodup := by
  induction mask with
  | nil => simp [assignments]
  | cons m mask ih =>
    have prep (b : Bool) : ((assignments mask).map (b :: ·)).Nodup := by
      simpa [List.Nodup, List.pairwise_map] using ih
    cases m with
    | some b => exact prep b
    | none =>
      apply List.nodup_append.mpr
      exact ⟨prep false, prep true, by simp⟩

/-- Each group lists all readings attributed to a single bit position. -/
def groupedCount : List (List Bool) → Nat
  | [] => 1
  | [] :: groups => 2 * groupedCount groups
  | (b :: readings) :: groups =>
    if readings.all (· == b) then groupedCount groups else 0

def consistent : List (List Bool) → Bool
  | [] => true
  | [] :: groups => consistent groups
  | (b :: readings) :: groups => readings.all (· == b) && consistent groups

theorem groupedCount_eq (groups : List (List Bool)) :
    groupedCount groups = if consistent groups then 2 ^ groups.count [] else 0 := by
  induction groups with
  | nil => rfl
  | cons g groups ih =>
    cases g with
    | nil =>
      cases hc : consistent groups <;>
        simp [consistent, groupedCount, ih, hc, Nat.pow_succ, Nat.mul_comm]
    | cons b readings =>
      cases hr : readings.all (· == b) <;> cases hc : consistent groups <;>
        simp [consistent, groupedCount, ih, hc, hr]

theorem groupedCount_assignments (groups : List (List Bool)) :
    groupedCount groups =
      (if consistent groups then assignments (groups.map List.head?) else []).length := by
  have count_heads : (groups.map List.head?).count none = groups.count [] := by
    induction groups with
    | nil => rfl
    | cons g groups ih => cases g <;> simp [ih]
  rw [groupedCount_eq]
  cases hc : consistent groups <;> simp [assignments_length, count_heads]

/-- Each chosen bit must equal every reading at its position. -/
def Agrees : List (List Bool) → List Bool → Prop
  | [], [] => True
  | readings :: groups, b :: bits => (∀ v ∈ readings, v = b) ∧ Agrees groups bits
  | _, _ => False

theorem agrees_iff (groups : List (List Bool)) (bits : List Bool) :
    Agrees groups bits ↔ consistent groups = true ∧ Matches (groups.map List.head?) bits := by
  induction groups generalizing bits with
  | nil => cases bits <;> simp [Agrees, consistent, Matches]
  | cons g groups ih =>
    cases g <;> cases bits <;> simp [Agrees, consistent, Matches, ih] <;> grind

theorem mem_grouped_assignments (groups : List (List Bool)) (bits : List Bool) :
    bits ∈ (if consistent groups then assignments (groups.map List.head?) else []) ↔
      Agrees groups bits := by
  rw [agrees_iff]
  cases hc : consistent groups <;> simp [mem_assignments]

def readingsAt {α : Type} [DecidableEq α] (readings : List (α × Bool)) (k : α) : List Bool :=
  (readings.filter (fun r => r.1 = k)).map Prod.snd

theorem mem_readingsAt {α : Type} [DecidableEq α] (readings : List (α × Bool)) (k : α) (b : Bool) :
    b ∈ readingsAt readings k ↔ (k,b) ∈ readings := by
  simp [readingsAt, List.mem_map, List.mem_filter]

theorem agrees_readingsAt {α : Type} [DecidableEq α] (keys : List α)
    (readings : List (α × Bool)) (value : α → Bool) :
    Agrees (keys.map (readingsAt readings)) (keys.map value) ↔
      ∀ k ∈ keys, ∀ b, (k,b) ∈ readings → b = value k := by
  induction keys with
  | nil => simp [Agrees]
  | cons k ks ih =>
    simp [Agrees, mem_readingsAt, ih]

end ObservationMask

structure State where
  a : Word
  b : Word
  c : Word
  d : Word
  e : Word
  f : Word
  g : Word
  h : Word
  deriving DecidableEq, Repr

def choose (x y z : Word) : Word :=
  (x &&& y) ^^^ (~~~x &&& z)

/-- Complementary Boolean selector identities from the Swan formalization. -/
theorem choose_complementary_networks (s a b : Word) :
    choose s a b = ((s &&& a) ||| (~~~s &&& b)) ∧
    ~~~(choose s a b) = ((s &&& ~~~a) ||| (~~~s &&& ~~~b)) := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    cases hs : s[i] <;> simp [choose, hi, hs]

def majority (x y z : Word) : Word :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- The selector and majority have the same XOR difference in their first argument. -/
theorem choose_majority_first_arg (x x' y z : Word) :
    let diff := (x ^^^ x') &&& (y ^^^ z)
    (choose x y z ^^^ choose x' y z) = diff ∧
      (majority x y z ^^^ majority x' y z) = diff := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    cases hx : x[i] <;> cases hx' : x'[i] <;> cases hy : y[i] <;> cases hz : z[i] <;>
    simp [choose, majority, hi, hx, hx', hy, hz]

/-- The XOR of the two Boolean outputs is independent of their common first input. -/
theorem choose_xor_majority (x y z : Word) :
    choose x y z ^^^ majority x y z = ~~~y &&& z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases hx : x[i] <;> cases hy : y[i] <;> cases hz : z[i] <;>
    simp [choose, majority, hi, hx, hy, hz]

/-- Coordinates exposing both Boolean outputs of a state as independent words. -/
structure BooleanCoordinates where
  maj : Word
  ch : Word
  ab : Word
  ac : Word
  selector : Word
  fg : Word
  d : Word
  h : Word

def booleanCoordinates (s : State) : BooleanCoordinates :=
  ⟨majority s.a s.b s.c, choose s.e s.f s.g, s.a ^^^ s.b, s.a ^^^ s.c,
    s.e, s.f ^^^ s.g, s.d, s.h⟩

def BooleanCoordinates.toState (u : BooleanCoordinates) : State :=
  let a := u.maj ^^^ (u.ab &&& u.ac)
  let g := u.ch ^^^ (u.selector &&& u.fg)
  ⟨a, a ^^^ u.ab, a ^^^ u.ac, u.d, u.selector, g ^^^ u.fg, g, u.h⟩

theorem booleanCoordinates_toState (u : BooleanCoordinates) :
    booleanCoordinates u.toState = u := by
  cases u
  simp only [booleanCoordinates, BooleanCoordinates.toState, BooleanCoordinates.mk.injEq,
    choose, majority]
  bv_decide

theorem toState_booleanCoordinates (s : State) :
    (booleanCoordinates s).toState = s := by
  cases s
  simp only [booleanCoordinates, BooleanCoordinates.toState, State.mk.injEq, choose, majority]
  bv_decide

def bigSigma0 (x : Word) : Word :=
  x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22

def bigSigma1 (x : Word) : Word :=
  x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25

def temp2 (a b c : Word) : Word := bigSigma0 a + majority a b c

def temp1Base (k : Word) (s : State) : Word :=
  s.h + (bigSigma1 s.e + choose s.e s.f s.g + k)

def round (k w : Word) (s : State) : State :=
  let t1 := w + temp1Base k s
  ⟨t1 + temp2 s.a s.b s.c, s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩

-- The eight most recent values of the a register, newest first.
structure History where
  x0 : Word
  x1 : Word
  x2 : Word
  x3 : Word
  x4 : Word
  x5 : Word
  x6 : Word
  x7 : Word
  deriving DecidableEq, Repr

def stateOf (x : History) : State :=
  ⟨x.x0, x.x1, x.x2, x.x3,
    x.x4 + (x.x0 - temp2 x.x1 x.x2 x.x3),
    x.x5 + (x.x1 - temp2 x.x2 x.x3 x.x4),
    x.x6 + (x.x2 - temp2 x.x3 x.x4 x.x5),
    x.x7 + (x.x3 - temp2 x.x4 x.x5 x.x6)⟩

def historyOf (s : State) : History :=
  let x4 := s.e - (s.a - temp2 s.b s.c s.d)
  let x5 := s.f - (s.b - temp2 s.c s.d x4)
  let x6 := s.g - (s.c - temp2 s.d x4 x5)
  let x7 := s.h - (s.d - temp2 x4 x5 x6)
  ⟨s.a, s.b, s.c, s.d, x4, x5, x6, x7⟩

def push (x : History) (next : Word) : History :=
  ⟨next, x.x0, x.x1, x.x2, x.x3, x.x4, x.x5, x.x6⟩

def impliedWord (k : Word) (x : History) (next : Word) : Word :=
  next - temp2 x.x0 x.x1 x.x2 - temp1Base k (stateOf x)

theorem impliedWord_residual_shift (k : Word) (h : History) (next delta predicted : Word) :
    impliedWord k h (next + delta) - predicted =
      (impliedWord k h next - predicted) + delta := by
  simp only [impliedWord, BitVec.sub_eq_add_neg]
  ac_rfl

theorem round_impliedWord (k : Word) (x : History) (next : Word) :
    round k (impliedWord k x next) (stateOf x) = stateOf (push x next) := by
  simp only [round, impliedWord, stateOf, push, BitVec.sub_add_cancel]

theorem historyOf_stateOf (x : History) : historyOf (stateOf x) = x := by
  simp only [historyOf, stateOf, BitVec.add_sub_cancel]

theorem stateOf_historyOf (s : State) : stateOf (historyOf s) = s := by
  simp only [historyOf, stateOf, BitVec.sub_add_cancel]

/-- The bijection between histories and states descends to their first five words. -/
theorem stateOf_first_five_iff (x y : History) :
    { stateOf x with f := 0, g := 0, h := 0 } = { stateOf y with f := 0, g := 0, h := 0 } ↔
      { x with x5 := 0, x6 := 0, x7 := 0 } = { y with x5 := 0, x6 := 0, x7 := 0 } := by
  constructor
  · intro hs
    have he := congrArg (fun s => { historyOf s with x5 := 0, x6 := 0, x7 := 0 }) hs
    change { historyOf (stateOf x) with x5 := 0, x6 := 0, x7 := 0 } =
      { historyOf (stateOf y) with x5 := 0, x6 := 0, x7 := 0 } at he
    simpa only [historyOf_stateOf] using he
  · intro hx
    exact congrArg (fun z => { stateOf z with f := 0, g := 0, h := 0 }) hx

/-- The bijection between histories and states descends to their first six words. -/
theorem stateOf_first_six_iff (x y : History) :
    { stateOf x with g := 0, h := 0 } = { stateOf y with g := 0, h := 0 } ↔
      { x with x6 := 0, x7 := 0 } = { y with x6 := 0, x7 := 0 } := by
  constructor
  · intro hs
    have he := congrArg (fun s => { historyOf s with x6 := 0, x7 := 0 }) hs
    change { historyOf (stateOf x) with x6 := 0, x7 := 0 } =
      { historyOf (stateOf y) with x6 := 0, x7 := 0 } at he
    simpa only [historyOf_stateOf] using he
  · intro hx
    exact congrArg (fun z => { stateOf z with g := 0, h := 0 }) hx

/-- The bijection between histories and states descends to their first seven words. -/
theorem stateOf_first_seven_iff (x y : History) :
    { stateOf x with h := 0 } = { stateOf y with h := 0 } ↔
      { x with x7 := 0 } = { y with x7 := 0 } := by
  constructor
  · intro hs
    have he := congrArg (fun s => { historyOf s with x7 := 0 }) hs
    change { historyOf (stateOf x) with x7 := 0 } =
      { historyOf (stateOf y) with x7 := 0 } at he
    simpa only [historyOf_stateOf] using he
  · intro hx
    exact congrArg (fun z => { stateOf z with h := 0 }) hx

theorem impliedWord_oldest (k : Word) (x : History) (next oldest : Word) :
    impliedWord k { x with x7 := oldest } next =
      impliedWord k { x with x7 := 0#32 } next - oldest := by
  simp only [impliedWord, temp1Base, stateOf]
  simp only [BitVec.zero_add, BitVec.sub_sub]
  ac_rfl

def run (s : State) : List (Word × Word) → State
  | [] => s
  | (k, w) :: steps => run (round k w s) steps

-- Each step specifies its round constant and next a register.
def impliedInputs (x : History) : List (Word × Word) → List (Word × Word)
  | [] => []
  | (k, next) :: steps => (k, impliedWord k x next) :: impliedInputs (push x next) steps

def runHistory (x : History) : List (Word × Word) → History
  | [] => x
  | (_, next) :: steps => runHistory (push x next) steps

/-- History coordinates from newest to oldest. -/
def History.coordinates (h : History) : List Word :=
  [h.x0, h.x1, h.x2, h.x3, h.x4, h.x5, h.x6, h.x7]

/-- At every length the history is the last eight observations, padded on the
    older side by the starting history when fewer than eight steps have run. -/
theorem runHistory_coordinates (h : History) (steps : List (Word × Word)) :
    (runHistory h steps).coordinates =
      ((steps.map Prod.snd).reverse ++ h.coordinates).take 8 := by
  induction steps generalizing h with
  | nil => rfl
  | cons step rest ih =>
    rw [runHistory, ih]
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    have hp : (push h step.2).coordinates = (step.2 :: h.coordinates).take 8 := rfl
    rw [hp, List.take_append, List.take_append, List.take_take,
      Nat.min_eq_left (Nat.sub_le 8 _)]

/-- Zero-based source index of a coordinate after any observation prefix. -/
theorem runHistory_coordinate_at (h : History) (steps : List (Word × Word)) (i : Fin 8) :
    (runHistory h steps).coordinates[i.val]? =
      if i.val < steps.length then (steps.map Prod.snd)[steps.length - 1 - i.val]?
      else h.coordinates[i.val - steps.length]? := by
  rw [runHistory_coordinates, List.getElem?_take_of_lt i.isLt]
  split <;> rename_i hi
  · rw [List.getElem?_append_left (by simpa using hi),
      List.getElem?_reverse (by simpa using hi)]
    simp only [List.length_map]
  · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt hi)]
    simp

/-- Resolve a measurement against the full observation sequence at any valid time. -/
theorem observation_bit_at (h : History) (steps : List (Word × Word)) (t : Nat)
    (ht : t ≤ steps.length) (i : Fin 8) (j : Fin 32) :
    ((runHistory h (steps.take t)).coordinates[i.val]?).map (·.getLsbD j.val) =
      if i.val < t then (steps[t - 1 - i.val]?).map (fun p => p.2.getLsbD j.val)
      else (h.coordinates[i.val - t]?).map (·.getLsbD j.val) := by
  rw [runHistory_coordinate_at, List.length_take_of_le ht]
  split <;> rename_i hi
  · rw [List.getElem?_map, List.getElem?_take_of_lt (by omega)]
    simp [Option.map_map, Function.comp_def]
  · rfl

/-- A bit can be read later along the same history coordinate diagonal. -/
theorem observation_bit_delay (h : History) (steps : List (Word × Word)) (t d : Nat)
    (ht : t + d ≤ steps.length) (i : Fin 8) (hi : i.val + d < 8) (j : Fin 32) :
    ((runHistory h (steps.take (t + d))).coordinates[i.val + d]?).map (·.getLsbD j.val) =
      ((runHistory h (steps.take t)).coordinates[i.val]?).map (·.getLsbD j.val) := by
  rw [observation_bit_at h steps (t + d) ht ⟨i.val + d, hi⟩ j,
    observation_bit_at h steps t (by omega) i j]
  by_cases hc : i.val < t
  · have hd : i.val + d < t + d := by omega
    simp only [hd, hc, ite_true]
    rw [show t + d - 1 - (i.val + d) = t - 1 - i.val by omega]
  · have hd : ¬ i.val + d < t + d := by omega
    simp only [hd, hc, ite_false, Nat.add_sub_add_right]

structure TimedReading where
  time : Nat
  coordinate : Fin 8
  bit : Fin 32
  value : Bool

/-- All timed readings hold exactly when both the fixed and observed bits agree. -/
theorem timed_readings_iff (h : History) (steps : List (Word × Word)) (rs : List TimedReading)
    (within : ∀ r ∈ rs, r.time ≤ steps.length) :
    (∀ r ∈ rs, ((runHistory h (steps.take r.time)).coordinates[r.coordinate.val]?).map
      (·.getLsbD r.bit.val) = some r.value) ↔
    (∀ r ∈ rs, r.time ≤ r.coordinate.val →
      (h.coordinates[r.coordinate.val - r.time]?).map (·.getLsbD r.bit.val) = some r.value) ∧
    (∀ r ∈ rs, r.coordinate.val < r.time →
      (steps[r.time - 1 - r.coordinate.val]?).map (fun p => p.2.getLsbD r.bit.val) =
        some r.value) := by
  constructor
  · intro hall
    constructor <;> intro r hr hi <;> have he := hall r hr <;>
      rw [observation_bit_at h steps r.time (within r hr) r.coordinate r.bit] at he
    · simpa only [ite_eq_right (Nat.not_lt_of_ge hi)] using he
    · simpa only [ite_eq_left hi] using he
  · rintro ⟨fixed, observed⟩ r hr
    rw [observation_bit_at h steps r.time (within r hr)]
    split
    · exact observed r hr ‹_›
    · exact fixed r hr (by omega)

def bitTableOfWords {n : Nat} (words : Fin n → Word) (t : Fin n) (j : Fin 32) : Bool :=
  (words t)[j.val]

def wordsOfBitTable {n : Nat} (bits : Fin n → Fin 32 → Bool) (t : Fin n) : Word :=
  (BitVec.ofBoolListLE (List.ofFn (bits t))).cast (by simp)

theorem bitTable_words_roundtrip {n : Nat} (bits : Fin n → Fin 32 → Bool) :
    bitTableOfWords (wordsOfBitTable bits) = bits := by
  funext t j
  change ((BitVec.ofBoolListLE (List.ofFn (bits t))).cast _).getLsbD j.val = _
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn]
  simp only [j.isLt, dite_true, Option.getD_some]


theorem words_bitTable_roundtrip {n : Nat} (words : Fin n → Word) :
    wordsOfBitTable (bitTableOfWords words) = words := by
  funext t
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact congrFun (congrFun (bitTable_words_roundtrip (bitTableOfWords words)) t) ⟨i, hi⟩

abbrev ReadingTable := Std.HashMap (Nat × Fin 32) Bool

private def recordBit (seen : ReadingTable) (k : Nat × Fin 32) (b : Bool) : Option ReadingTable :=
  match seen[k]? with
  | none => some (seen.insert k b)
  | some old => if old = b then some seen else none

private theorem recordBit_lookup (seen out : ReadingTable) (k q : Nat × Fin 32) (b : Bool)
    (ok : recordBit seen k b = some out) :
    out[q]? = if q = k then some b else seen[q]? := by
  unfold recordBit at ok
  cases hk : seen[k]? with
  | none =>
    simp [hk] at ok
    subst out
    rw [Std.HashMap.getElem?_insert]
    by_cases h : q = k
    · subst q; simp
    · simp [h, Ne.symm h]
  | some old =>
    by_cases he : old = b <;> simp [hk, he] at ok
    subst out
    by_cases h : q = k <;> simp_all

private def ExtendsTable (v : Nat × Fin 32 → Bool) (seen : ReadingTable) : Prop :=
  ∀ k b, seen[k]? = some b → v k = b

private theorem recordBit_models (seen : ReadingTable) (k : Nat × Fin 32) (b : Bool)
    (v : Nat × Fin 32 → Bool) :
    (∃ out, recordBit seen k b = some out ∧ ExtendsTable v out) ↔
      ExtendsTable v seen ∧ v k = b := by
  cases hk : seen[k]? with
  | none =>
    simp [recordBit, hk]
    unfold ExtendsTable
    simp only [Std.HashMap.getElem?_insert, beq_iff_eq]
    constructor
    · intro he
      constructor
      · intro q c hc
        have hn : k ≠ q := by rintro rfl; simp [hk] at hc
        exact he q c (by simpa [hn] using hc)
      · exact he k b (by simp)
    · rintro ⟨he, hb⟩ q c hc
      by_cases h : k = q
      · subst q; simp_all
      · exact he q c (by simpa [h] using hc)
  | some old =>
    by_cases h : old = b
    · subst old
      simp [recordBit, hk]
      exact fun he => he k b hk
    · simp [recordBit, hk, h]
      intro he hb
      exact h ((he k old hk).symm.trans hb)

private def collectReadings (h : History) : List TimedReading → ReadingTable → Option ReadingTable
  | [], seen => some seen
  | r :: rs, seen =>
    if r.coordinate.val < r.time then
      (recordBit seen (r.time - 1 - r.coordinate.val, r.bit) r.value).bind
        (collectReadings h rs)
    else if (h.coordinates[r.coordinate.val - r.time]?).map (·.getLsbD r.bit.val) = some r.value then
      collectReadings h rs seen
    else none

def TimedReading.Holds (r : TimedReading) (h : History) (v : Nat × Fin 32 → Bool) : Prop :=
  if r.coordinate.val < r.time then v (r.time - 1 - r.coordinate.val, r.bit) = r.value
  else (h.coordinates[r.coordinate.val - r.time]?).map (·.getLsbD r.bit.val) = some r.value

private theorem collectReadings_models (h : History) (rs : List TimedReading)
    (seen : ReadingTable) (v : Nat × Fin 32 → Bool) :
    (∃ out, collectReadings h rs seen = some out ∧ ExtendsTable v out) ↔
      ExtendsTable v seen ∧ ∀ r ∈ rs, r.Holds h v := by
  induction rs generalizing seen with
  | nil => simp [collectReadings]
  | cons r rs ih =>
    simp only [collectReadings, List.forall_mem_cons]
    rw [TimedReading.Holds.eq_1 r h v]
    split <;> rename_i cond
    · have step := recordBit_models seen (r.time - 1 - r.coordinate.val, r.bit) r.value v
      cases hu : recordBit seen (r.time - 1 - r.coordinate.val, r.bit) r.value with
      | none => simp [hu] at step; simp; grind
      | some mid =>
        simp [hu] at step
        simp only [Option.bind_some, ih, step, and_assoc]
    · split <;> rename_i fixed
      · simp only [ih, fixed, true_and]
      · simp only [fixed, false_and, and_false]; simp

private theorem collectReadings_domain (h : History) (rs : List TimedReading)
    (seen out : ReadingTable) (ok : collectReadings h rs seen = some out) (q : Nat × Fin 32) :
    out[q]?.isSome = true ↔ seen[q]?.isSome = true ∨
      ∃ r ∈ rs, r.coordinate.val < r.time ∧ q = (r.time - 1 - r.coordinate.val, r.bit) := by
  induction rs generalizing seen with
  | nil => simp [collectReadings] at ok; subst out; simp
  | cons r rs ih =>
    simp only [collectReadings] at ok
    split at ok
    · rename_i hi
      cases hu : recordBit seen (r.time - 1 - r.coordinate.val, r.bit) r.value with
      | none => simp [hu] at ok
      | some mid =>
        simp only [hu, Option.bind_some] at ok
        rw [ih mid ok, recordBit_lookup seen mid _ q _ hu]
        by_cases he : q = (r.time - 1 - r.coordinate.val, r.bit) <;>
          simp [he, hi] <;> grind
    · rename_i hi
      split at ok
      · rw [ih seen ok]
        simp [hi]
      · contradiction

/-- For readings within the horizon, return the base-two exponent of the
    number of compatible free-input trajectories, or none on contradiction. -/
def freeBitExponent (h : History) (n : Nat) (rs : List TimedReading)
    (_within : ∀ r ∈ rs, r.time ≤ n) : Option Nat :=
  (collectReadings h rs {}).map fun seen => n * 32 - seen.size

theorem freeBitExponent_isSome_iff (h : History) (n : Nat) (rs : List TimedReading)
    (within : ∀ r ∈ rs, r.time ≤ n) :
    (freeBitExponent h n rs within).isSome = true ↔ ∃ v, ∀ r ∈ rs, r.Holds h v := by
  cases hc : collectReadings h rs {} with
  | none =>
    constructor
    · simp [freeBitExponent, hc]
    · rintro ⟨v, hv⟩
      have ex := (collectReadings_models h rs {} v).mpr ⟨by simp [ExtendsTable], hv⟩
      simp [hc] at ex
  | some out =>
    simp only [freeBitExponent, hc, Option.map_some, Option.isSome_some, true_iff]
    let v : Nat × Fin 32 → Bool := fun q => out[q]?.getD false
    refine ⟨v, ((collectReadings_models h rs {} v).mp ⟨out, hc, ?_⟩).2⟩
    intro q b hb
    simp [v, hb]

def observationKeys (n : Nat) : List (Nat × Fin 32) :=
  (List.range n).flatMap fun t => (List.finRange 32).map (t, ·)

private theorem observationKeys_succ (n : Nat) :
    observationKeys (n+1) = observationKeys n ++ (List.finRange 32).map (n, ·) := by
  simp [observationKeys, List.range_succ, List.flatMap_append]

theorem observationKeys_length (n : Nat) : (observationKeys n).length = n * 32 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [observationKeys_succ, ih, Nat.succ_mul]

theorem observationKeys_at (n t : Nat) (ht : t < n) (j : Fin 32) :
    (observationKeys n)[t * 32 + j.val]? = some (t,j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [observationKeys_succ]
    by_cases h : t < n
    · rw [List.getElem?_append_left (by rw [observationKeys_length]; omega)]
      exact ih h
    · have he : t = n := by omega
      subst t
      rw [List.getElem?_append_right (by rw [observationKeys_length]; omega),
        observationKeys_length, Nat.add_sub_cancel_left]
      have hj : j.val < (List.finRange 32).length := by simp
      simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem_finRange,
        Option.map_some]
      rfl

theorem flatBits_recover (n : Nat) (value : Nat × Fin 32 → Bool) (t : Fin n) (j : Fin 32) :
    ((observationKeys n).map value)[t.val * 32 + j.val]? = some (value (t.val,j)) := by
  rw [List.getElem?_map, observationKeys_at n t.val t.isLt j]
  rfl

theorem flatBits_rebuild (n : Nat) (bits : List Bool) (hlen : bits.length = n * 32) :
    (observationKeys n).map (fun k => bits.getD (k.1 * 32 + k.2.val) false) = bits := by
  apply List.ext_getElem
  · simp [observationKeys_length, hlen]
  · intro i hm hi
    have ht : i / 32 < n := by omega
    let j : Fin 32 := ⟨i % 32, by omega⟩
    have idx : i / 32 * 32 + j.val = i := by dsimp [j]; omega
    have he := flatBits_recover n (fun k => bits.getD (k.1 * 32 + k.2.val) false)
      ⟨i / 32, ht⟩ j
    simp only [idx] at he
    rw [List.getElem?_eq_getElem hm] at he
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some] using Option.some.inj he


def timedBitPairs (rs : List TimedReading) : List ((Nat × Fin 32) × Bool) :=
  (rs.filter fun r => r.coordinate.val < r.time).map fun r =>
    ((r.time - 1 - r.coordinate.val, r.bit), r.value)

/-- The returned exponent is independent of the order used to enumerate the
    distinct measured positions. -/
theorem freeBitExponent_value (h : History) (n : Nat) (rs : List TimedReading)
    (within : ∀ r ∈ rs, r.time ≤ n) (e : Nat) (ok : freeBitExponent h n rs within = some e)
    (positions : List (Nat × Fin 32)) (unique : positions.Nodup)
    (covers : ∀ q, q ∈ positions ↔ q ∈ (timedBitPairs rs).map Prod.fst) :
    e = n * 32 - positions.length := by
  cases hc : collectReadings h rs {} with
  | none => simp [freeBitExponent, hc] at ok
  | some out =>
    have perm : out.keys.Perm positions := by
      apply (List.perm_ext_iff_of_nodup out.nodup_keys unique).mpr
      intro q
      rw [Std.HashMap.mem_keys, Std.HashMap.mem_iff_isSome_getElem?,
        collectReadings_domain h rs {} out hc q, covers]
      simp [timedBitPairs, List.mem_map, List.mem_filter, eq_comm, and_assoc]
    have size := perm.length_eq
    rw [Std.HashMap.length_keys] at size
    simpa [freeBitExponent, hc, size, eq_comm] using ok

theorem timed_groups_iff (rs : List TimedReading) (n : Nat)
    (within : ∀ r ∈ rs, r.time ≤ n) (value : Nat × Fin 32 → Bool) :
    ObservationMask.Agrees
      ((observationKeys n).map (ObservationMask.readingsAt (timedBitPairs rs)))
      ((observationKeys n).map value) ↔
      ∀ r ∈ rs, r.coordinate.val < r.time →
        r.value = value (r.time - 1 - r.coordinate.val, r.bit) := by
  rw [ObservationMask.agrees_readingsAt]
  constructor
  · intro hall r hr hi
    apply hall
    · simp [observationKeys, List.mem_flatMap, List.mem_map]
      have := within r hr
      omega
    · exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simpa using hi⟩, rfl⟩
  · intro hall k _ b hb
    obtain ⟨r, hr, he⟩ := List.mem_map.mp hb
    obtain ⟨hr, hi⟩ := List.mem_filter.mp hr
    cases he
    exact hall r hr (by simpa using hi)

theorem runHistory_five (h : History) (k₁ k₂ k₃ k₄ k₅ a₁ a₂ a₃ a₄ a₅ : Word) :
    runHistory h [(k₁, a₁), (k₂, a₂), (k₃, a₃), (k₄, a₄), (k₅, a₅)] =
      ⟨a₅, a₄, a₃, a₂, a₁, h.x0, h.x1, h.x2⟩ := rfl

theorem run_impliedInputs (x : History) (steps : List (Word × Word)) :
    run (stateOf x) (impliedInputs x steps) = stateOf (runHistory x steps) := by
  induction steps generalizing x with
  | nil => rfl
  | cons step steps ih =>
    rcases step with ⟨k, next⟩
    simp only [run, impliedInputs, runHistory, round_impliedWord, ih]

def nextA (k w : Word) (x : History) : Word :=
  w + temp1Base k (stateOf x) + temp2 x.x0 x.x1 x.x2

theorem nextA_oldest (k w : Word) (x : History) (oldest : Word) :
    nextA k w { x with x7 := oldest } = oldest + nextA k w { x with x7 := 0#32 } := by
  simp only [nextA, temp1Base, stateOf, BitVec.zero_add]
  ac_rfl

/-- With coefficient and input fixed, every final history has one predecessor. -/
theorem fixed_round_unique_history (k w : Word) (t : History) :
    ∃ h, push h (nextA k w h) = t ∧ ∀ g, push g (nextA k w g) = t → g = h := by
  let base : History := ⟨t.x1, t.x2, t.x3, t.x4, t.x5, t.x6, t.x7, 0⟩
  refine ⟨{base with x7 := t.x0 - nextA k w base}, ?_, ?_⟩
  · rw [nextA_oldest]
    change push _ (t.x0 - nextA k w base + nextA k w base) = t
    rw [BitVec.sub_add_cancel]
    rfl
  · intro g hg
    cases g with
    | mk a b c d e f u v =>
      cases hg
      congr 1
      change v = nextA k w { (⟨a,b,c,d,e,f,u,0⟩ : History) with x7 := v } -
        nextA k w ⟨a,b,c,d,e,f,u,0⟩
      rw [nextA_oldest]
      exact (BitVec.add_sub_cancel v (nextA k w ⟨a,b,c,d,e,f,u,0⟩)).symm

/-- On a fixed low-byte class, the upper 24 bits after translation distinguish all words. -/
theorem translated_high24_injective (x y offset : Word) (low : x.setWidth 8 = y.setWidth 8)
    (high : (x + offset).extractLsb' 8 24 = (y + offset).extractLsb' 8 24) : x = y := by
  have lower (v : Word) : v.extractLsb' 0 8 = v.setWidth 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  have lows : (x + offset).extractLsb' 0 8 = (y + offset).extractLsb' 0 8 := by
    simp only [lower, BitVec.setWidth_add _ _ (by decide : 8 ≤ 32), low]
  have sums : (x + offset).extractLsb' 8 24 ++ (x + offset).extractLsb' 0 8 =
      (y + offset).extractLsb' 8 24 ++ (y + offset).extractLsb' 0 8 := by rw [high, lows]
  simp only [BitVec.extractLsb'_append_extractLsb'] at sums
  simpa only [BitVec.add_sub_cancel] using congrArg (· - offset) sums

/-- Fixing complementary slices of two summands leaves one pair per translated sum. -/
theorem split_sum_unique_widths {hiWidth loWidth : Nat}
    (upper : BitVec hiWidth) (lower : BitVec loWidth) (offset target : BitVec (hiWidth + loWidth)) :
    ∃ p : BitVec loWidth × BitVec hiWidth,
      (upper ++ p.1) + (p.2 ++ lower) + offset = target ∧
      ∀ q : BitVec loWidth × BitVec hiWidth,
        (upper ++ q.1) + (q.2 ++ lower) + offset = target → q = p := by
  let total := target - offset
  let lo := total.setWidth loWidth - lower
  let rest := total - (upper ++ lo)
  have cut (a : BitVec hiWidth) (b : BitVec loWidth) : (a ++ b).setWidth loWidth = b := by
    rw [BitVec.setWidth_append]; simp
  have sum : rest + (upper ++ lo) = total := BitVec.sub_add_cancel _ _
  have lowSum := congrArg (BitVec.setWidth loWidth) sum
  rw [BitVec.setWidth_add _ _ (by omega), cut] at lowSum
  have restLow : rest.setWidth loWidth = lower := by
    have eq := congrArg (· - lo) lowSum
    rw [BitVec.add_sub_cancel] at eq
    rw [eq]
    change total.setWidth loWidth - (total.setWidth loWidth - lower) = lower
    grind
  have slice : rest.extractLsb' 0 loWidth = rest.setWidth loWidth := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  have join : rest.extractLsb' loWidth hiWidth ++ lower = rest := by
    rw [← restLow, ← slice]
    exact BitVec.extractLsb'_append_extractLsb'
  refine ⟨(lo, rest.extractLsb' loWidth hiWidth), ?_, ?_⟩
  · change (upper ++ lo) + (rest.extractLsb' loWidth hiWidth ++ lower) + offset = target
    rw [join, BitVec.add_comm (upper ++ lo), sum, BitVec.sub_add_cancel]
  · rintro ⟨a,b⟩ h
    change (upper ++ a) + (b ++ lower) + offset = target at h
    have hs := congrArg (· - offset) h
    rw [BitVec.add_sub_cancel] at hs
    have hl := congrArg (BitVec.setWidth loWidth) hs
    rw [BitVec.setWidth_add _ _ (by omega), cut, cut] at hl
    have ha := congrArg (· - lower) hl
    rw [BitVec.add_sub_cancel] at ha
    change a = lo at ha
    subst a
    have hb := congrArg (· - (upper ++ lo)) hs
    rw [BitVec.add_comm (upper ++ lo), BitVec.add_sub_cancel] at hb
    change b ++ lower = rest at hb
    have high := congrArg (BitVec.extractLsb' loWidth hiWidth) hb
    rw [BitVec.extractLsb'_append_eq_left] at high
    exact Prod.ext rfl high

theorem split_sum_unique (upper : BitVec 24) (lower : BitVec 8) (offset target : Word) :
    ∃ p : BitVec 8 × BitVec 24,
      (upper ++ p.1) + (p.2 ++ lower) + offset = target ∧
      ∀ q : BitVec 8 × BitVec 24,
        (upper ++ q.1) + (q.2 ++ lower) + offset = target → q = p :=
  split_sum_unique_widths upper lower offset target

/-- The seven recent coordinates and the complementary fixed slices determine
    exactly one pair of remaining slices for each next observation. -/
theorem nextA_split_unique (k : Word) (x : History) (upper : BitVec 24)
    (lower : BitVec 8) (target : Word) :
    let step := fun (p : BitVec 8 × BitVec 24) =>
      nextA k (p.2 ++ lower) { x with x7 := upper ++ p.1 }
    ∃ p, step p = target ∧ ∀ q, step q = target → q = p := by
  let offset := temp1Base k (stateOf { x with x7 := 0#32 }) + temp2 x.x0 x.x1 x.x2
  have shift (p : BitVec 8 × BitVec 24) :
      nextA k (p.2 ++ lower) { x with x7 := upper ++ p.1 } =
        (upper ++ p.1) + (p.2 ++ lower) + offset := by
    rw [nextA_oldest]
    simp only [offset, nextA, BitVec.add_assoc]
  simpa only [shift] using split_sum_unique upper lower offset target

theorem impliedWord_nextA (k w : Word) (x : History) :
    impliedWord k x (nextA k w x) = w := by
  simp only [impliedWord, nextA, BitVec.add_sub_cancel]

/-- Compatibility of two consecutive snapshots when the input low byte is prescribed. -/
theorem adjacent_histories_byte_iff (k : Word) (h t : History) (low : BitVec 8) :
    (∃ w : Word, w.setWidth 8 = low ∧ push h (nextA k w h) = t) ↔
      push h t.x0 = t ∧ (impliedWord k h t.x0).setWidth 8 = low := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨rfl, (congrArg (fun x : Word => x.setWidth 8) (impliedWord_nextA k w h)).trans hw⟩
  · rintro ⟨shift, byte⟩
    refine ⟨_, byte, ?_⟩
    simpa only [nextA, impliedWord, BitVec.sub_add_cancel] using shift

def ByteAdjacent (k : Word) (low : BitVec 8) (h t : History) : Prop :=
  ∃ w : Word, w.setWidth 8 = low ∧ push h (nextA k w h) = t

/-- Two neighborhoods with a common snapshot contain each other's snapshots. -/
theorem adjacent_byte_rectangle (k : Word) (low : BitVec 8) (h g s t : History)
    (hs : ByteAdjacent k low h s) (gs : ByteAdjacent k low g s)
    (ht : ByteAdjacent k low h t) : ByteAdjacent k low g t := by
  obtain ⟨hshift, hb⟩ := (adjacent_histories_byte_iff k h s low).mp hs
  obtain ⟨gshift, gb⟩ := (adjacent_histories_byte_iff k g s low).mp gs
  obtain ⟨tshift, tb⟩ := (adjacent_histories_byte_iff k h t low).mp ht
  apply (adjacent_histories_byte_iff k g t low).mpr
  constructor
  · have eq := congrArg (fun z : History => { z with x0 := t.x0 })
        (gshift.trans hshift.symm)
    exact eq.trans tshift
  · unfold impliedWord at hb gb tb ⊢
    generalize temp2 h.x0 h.x1 h.x2 = a at hb tb
    generalize temp1Base k (stateOf h) = b at hb tb
    generalize temp2 g.x0 g.x1 g.x2 = c at gb ⊢
    generalize temp1Base k (stateOf g) = d at gb ⊢
    bv_decide

/-- On complete bipartite components a statistic determined by either endpoint
    is exactly a function of the component label. -/
theorem common_statistic_factors {C L R A : Type} (l₀ : L) (r₀ : R)
    (left : C → L → A) (right : C → R → A) :
    (∀ c l r, left c l = right c r) ↔
      ∃ f : C → A, (∀ c l, left c l = f c) ∧ (∀ c r, right c r = f c) := by
  constructor
  · intro agrees
    refine ⟨fun c => left c l₀, ?_, ?_⟩
    · intro c l
      exact (agrees c l r₀).trans (agrees c l₀ r₀).symm
    · intro c r
      exact (agrees c l₀ r).symm
  · rintro ⟨f, hl, hr⟩ c l r
    exact (hl c l).trans (hr c r).symm

theorem round_nextA (k w : Word) (x : History) :
    round k w (stateOf x) = stateOf (push x (nextA k w x)) := by
  simpa only [impliedWord_nextA] using round_impliedWord k x (nextA k w x)

theorem stateOf_push_a (x : History) (next : Word) :
    (stateOf (push x next)).a = next := rfl

def observedSteps (s : State) : List (Word × Word) → List (Word × Word)
  | [] => []
  | (k, w) :: steps =>
    let after := round k w s
    (k, after.a) :: observedSteps after steps

theorem impliedInputs_observedSteps (x : History) (inputs : List (Word × Word)) :
    impliedInputs x (observedSteps (stateOf x) inputs) = inputs := by
  induction inputs generalizing x with
  | nil => rfl
  | cons input rest ih =>
    simp only [observedSteps, round_nextA, stateOf_push_a, impliedInputs, impliedWord_nextA, ih]

theorem observedSteps_impliedInputs (h : History) (steps : List (Word × Word)) :
    observedSteps (stateOf h) (impliedInputs h steps) = steps := by
  induction steps generalizing h with
  | nil => rfl
  | cons step rest ih =>
    obtain ⟨k, next⟩ := step
    simp only [impliedInputs, observedSteps, round_impliedWord, stateOf_push_a, ih]

theorem run_coordinates (h : History) (inputs : List (Word × Word)) :
    (historyOf (run (stateOf h) inputs)).coordinates =
      (((observedSteps (stateOf h) inputs).map Prod.snd).reverse ++ h.coordinates).take 8 := by
  have hr := run_impliedInputs h (observedSteps (stateOf h) inputs)
  rw [impliedInputs_observedSteps] at hr
  rw [hr, historyOf_stateOf, runHistory_coordinates]

/-- Five rounds preserve the three newest starting coordinates in chronological shift order. -/
theorem oldest_three_after_five (h : History) (p₁ p₂ p₃ p₄ p₅ : Word × Word) :
    let t := historyOf (run (stateOf h) [p₁, p₂, p₃, p₄, p₅])
    (t.x5, t.x6, t.x7) = (h.x0, h.x1, h.x2) := by
  simp only [run, round_nextA, historyOf_stateOf, push]

/-- The five newest final coordinates recover all five inputs at fixed coefficients. -/
theorem recover_five_inputs (h : History) (k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ w₄ w₅ : Word) :
    let inputs := [(k₁,w₁), (k₂,w₂), (k₃,w₃), (k₄,w₄), (k₅,w₅)]
    let t := historyOf (run (stateOf h) inputs)
    impliedInputs h [(k₁,t.x4), (k₂,t.x3), (k₃,t.x2), (k₄,t.x1), (k₅,t.x0)] = inputs := by
  dsimp only
  apply Eq.trans _ (impliedInputs_observedSteps h _)
  apply congrArg (impliedInputs h)
  simp only [run, observedSteps, round_nextA, historyOf_stateOf, stateOf_push_a, push]
  rfl

/-- The image of five unrestricted input words is exactly one slice of history space. -/
theorem reachable_five_iff (h t : History) (k₁ k₂ k₃ k₄ k₅ : Word) :
    (∃ w₁ w₂ w₃ w₄ w₅ : Word, historyOf (run (stateOf h)
      [(k₁,w₁), (k₂,w₂), (k₃,w₃), (k₄,w₄), (k₅,w₅)]) = t) ↔
      (t.x5, t.x6, t.x7) = (h.x0, h.x1, h.x2) := by
  constructor
  · rintro ⟨w₁, w₂, w₃, w₄, w₅, rfl⟩
    exact oldest_three_after_five h _ _ _ _ _
  · intro hs
    have hr := congrArg historyOf (run_impliedInputs h
      [(k₁,t.x4), (k₂,t.x3), (k₃,t.x2), (k₄,t.x1), (k₅,t.x0)])
    rw [historyOf_stateOf, runHistory_five] at hr
    obtain ⟨h₅, h₆, h₇⟩ := Prod.mk.inj hs |>.imp_right Prod.mk.inj
    refine ⟨_, _, _, _, _, hr.trans ?_⟩
    cases t
    simp_all

-- History fields correspond to the pairs in reverse chronological order.
def suffix (constants target : History) : List (Word × Word) :=
  [(constants.x7, target.x7), (constants.x6, target.x6),
   (constants.x5, target.x5), (constants.x4, target.x4),
   (constants.x3, target.x3), (constants.x2, target.x2),
   (constants.x1, target.x1), (constants.x0, target.x0)]

theorem runHistory_suffix (x constants target : History) (initial : List (Word × Word)) :
    runHistory x (initial ++ suffix constants target) = target := by
  induction initial generalizing x with
  | nil => rfl
  | cons step steps ih =>
    simp only [List.cons_append, runHistory, ih]

theorem run_to_target (start target : State) (initial : List (Word × Word)) (constants : History) :
    run start (impliedInputs (historyOf start) (initial ++ suffix constants (historyOf target))) =
      target := by
  simpa only [runHistory_suffix, stateOf_historyOf] using
    run_impliedInputs (historyOf start) (initial ++ suffix constants (historyOf target))

def smallSigma0 (x : Word) : Word :=
  x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)

def smallSigma1 (x : Word) : Word :=
  x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)

def scheduleWord (w2 w7 w15 w16 : Word) : Word :=
  w16 + (smallSigma1 w2 + w7 + smallSigma0 w15)

theorem scheduleWord_eq_iff (w2 w7 w15 w16 want : Word) :
    scheduleWord w2 w7 w15 w16 = want ↔
      w16 = want - (smallSigma1 w2 + w7 + smallSigma0 w15) := by
  rw [scheduleWord, BitVec.eq_sub_iff_add_eq]

theorem scheduleWord_eq_iff_oldest (k : Word) (x : History) (next oldest w2 w7 w15 want : Word) :
    scheduleWord w2 w7 w15 (impliedWord k { x with x7 := oldest } next) = want ↔
      oldest = impliedWord k { x with x7 := 0#32 } next -
        (want - (smallSigma1 w2 + w7 + smallSigma0 w15)) := by
  rw [scheduleWord_eq_iff, impliedWord_oldest, BitVec.sub_eq_iff_eq_add, BitVec.eq_sub_iff_add_eq]
  rw [BitVec.add_comm _ oldest, eq_comm]

-- In round 16, a₂ is the next coordinate for W₁ and the oldest for W₉.
def sigma0Difference (x : Word) : Word := smallSigma0 x - x

theorem schedule16_isolate (a2 b c w0 w14 w16 : Word) :
    scheduleWord w14 (c - a2) (a2 + b) w0 = w16 ↔
      sigma0Difference (a2 + b) = w16 - (w0 + smallSigma1 w14 + (c + b)) := by
  rw [BitVec.eq_sub_iff_add_eq, scheduleWord, sigma0Difference]
  suffices heq :
      w0 + (smallSigma1 w14 + (c - a2) + smallSigma0 (a2 + b)) =
        smallSigma0 (a2 + b) - (a2 + b) + (w0 + smallSigma1 w14 + (c + b)) by
    rw [heq]
  simp only [BitVec.neg_add, BitVec.sub_eq_add_neg, ← BitVec.add_assoc]
  rw [← BitVec.add_zero (w0 + smallSigma1 w14 + c + -a2 + smallSigma0 (a2 + b)),
    ← BitVec.add_left_neg b]
  ac_rfl

theorem sigma0Difference_collision :
    (0x76cf0c30 : Word) ≠ 0x1cddeb95 ∧
    sigma0Difference 0x76cf0c30 = 0x366955fd ∧
    sigma0Difference 0x1cddeb95 = 0x366955fd := by
  decide

def translateState (state offset : State) : State :=
  ⟨state.a + offset.a, state.b + offset.b, state.c + offset.c, state.d + offset.d,
    state.e + offset.e, state.f + offset.f, state.g + offset.g, state.h + offset.h⟩

def untranslateState (target offset : State) : State :=
  ⟨target.a - offset.a, target.b - offset.b, target.c - offset.c, target.d - offset.d,
    target.e - offset.e, target.f - offset.f, target.g - offset.g, target.h - offset.h⟩

theorem translateState_remove (target offset : State) :
    translateState (untranslateState target offset) offset = target := by
  simp only [translateState, untranslateState, BitVec.sub_add_cancel]

private theorem impliedWord_setOldest (k x0 x1 x2 x3 x4 x5 x6 next want : Word) :
    impliedWord k ⟨x0, x1, x2, x3, x4, x5, x6,
      impliedWord k ⟨x0, x1, x2, x3, x4, x5, x6, 0#32⟩ next - want⟩ next = want := by
  let x : History := ⟨x0, x1, x2, x3, x4, x5, x6, 0#32⟩
  rw [impliedWord_oldest k x next]
  rw [BitVec.sub_eq_iff_eq_add, BitVec.add_comm want, BitVec.sub_add_cancel]

private def lastEightCoefficients (coefficients : Nat → Word) : History :=
  ⟨coefficients 15, coefficients 14, coefficients 13, coefficients 12,
    coefficients 11, coefficients 10, coefficients 9, coefficients 8⟩

/-- Realize a target state in 16 steps with the last three input words prescribed. -/
def make16Inputs (coefficients : Nat → Word) (start target : State)
    (w13 w14 w15 : Word) : List (Word × Word) :=
  let history := historyOf target
  let a8 := impliedWord (coefficients 15)
    ⟨history.x1, history.x2, history.x3, history.x4, history.x5, history.x6, history.x7, 0#32⟩ history.x0 - w15
  let a7 := impliedWord (coefficients 14)
    ⟨history.x2, history.x3, history.x4, history.x5, history.x6, history.x7, a8, 0#32⟩ history.x1 - w14
  let a6 := impliedWord (coefficients 13)
    ⟨history.x3, history.x4, history.x5, history.x6, history.x7, a8, a7, 0#32⟩ history.x2 - w13
  let initial : List (Word × Word) :=
    [(coefficients 0, 0), (coefficients 1, 0), (coefficients 2, 0), (coefficients 3, 0),
     (coefficients 4, 0), (coefficients 5, a6), (coefficients 6, a7), (coefficients 7, a8)]
  impliedInputs (historyOf start) (initial ++ suffix (lastEightCoefficients coefficients) history)

theorem make16Inputs_hits_target (coefficients : Nat → Word) (start target : State)
    (w13 w14 w15 : Word) :
    run start (make16Inputs coefficients start target w13 w14 w15) = target := by
  simp only [make16Inputs, run_to_target]

theorem make16Inputs_lastWords (coefficients : Nat → Word) (start target : State)
    (w13 w14 w15 : Word) :
    let inputs := make16Inputs coefficients start target w13 w14 w15
    (inputs[13]?.map Prod.snd = some w13) ∧
    (inputs[14]?.map Prod.snd = some w14) ∧
    (inputs[15]?.map Prod.snd = some w15) := by
  simp only [make16Inputs, suffix, lastEightCoefficients, List.cons_append, List.nil_append,
    impliedInputs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  simp only [push, impliedWord_setOldest, and_true]

theorem make16Inputs_coefficients (coefficients : Nat → Word) (start target : State)
    (w13 w14 w15 : Word) :
    (make16Inputs coefficients start target w13 w14 w15).map Prod.fst =
      (List.range 16).map coefficients := rfl

-- Upper-half reconstruction following Wain, arXiv:2611.00512, §6.1.
def q0High (v : Word) : Word :=
  let b0 := ((v <<< 15) ^^^ (v <<< 11) ^^^ v) &&& 0x00010000
  let b12 := ((v <<< 14) ^^^ (v <<< 3)) &&& 0x00060000
  let t := b0 ||| b12 ||| ((v <<< 18) &&& 0xfff80000)
  t ^^^ (t <<< 11) ^^^ (t <<< 15)

theorem q0High_correct (u v : Word) (hu : u &&& 0xffff = 0)
    (hv : (smallSigma0 u ^^^ u) &&& 0x1ffff = v &&& 0x1ffff) :
    q0High v = u := by
  unfold q0High smallSigma0 at *
  bv_decide

def reconstructQ0 (lo y : Word) : Word :=
  let l := lo &&& 0xffff
  l ||| q0High (((l + y) ^^^ smallSigma0 l))

private theorem q0Low17 (x y : Word) (hy : smallSigma0 x = x + y) :
    (smallSigma0 (x &&& 0xffff0000) ^^^ (x &&& 0xffff0000)) &&& 0x1ffff =
      (((x &&& 0xffff) + y) ^^^ smallSigma0 (x &&& 0xffff)) &&& 0x1ffff := by
  unfold smallSigma0 at *
  bv_decide

theorem reconstructQ0_covers (x : Word) :
    reconstructQ0 x (sigma0Difference x) = x := by
  have hσ : smallSigma0 x = x + sigma0Difference x := by
    rw [sigma0Difference, BitVec.add_comm x, BitVec.sub_add_cancel]
  have hhi : (x &&& 0xffff0000) &&& 0xffff = 0 := by bv_decide
  rw [reconstructQ0, q0High_correct _ _ hhi (q0Low17 _ _ hσ)]
  bv_decide

def q0Solutions (y : Word) : List Word :=
  (List.range 65536).filterMap fun n =>
    let x := reconstructQ0 (BitVec.ofNat 32 n) y
    if sigma0Difference x = y then some x else none

theorem mem_q0Solutions (x y : Word) : x ∈ q0Solutions y ↔ sigma0Difference x = y := by
  simp only [q0Solutions, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨n, _, hn⟩
    split at hn <;> simp_all
  · rintro rfl
    refine ⟨(x.setWidth 16).toNat, (x.setWidth 16).isLt, ?_⟩
    have hlo : (x.setWidth 16).setWidth 32 &&& 0xffff = x &&& 0xffff := by bv_decide
    have hrecon : reconstructQ0 ((x.setWidth 16).setWidth 32) (sigma0Difference x) = x := by
      simpa only [reconstructQ0, hlo] using reconstructQ0_covers x
    have hcast : BitVec.ofNat 32 (x.setWidth 16).toNat = (x.setWidth 16).setWidth 32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth_of_le (by decide : 16 ≤ 32)]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (x.setWidth 16).isLt (by decide))
    rw [hcast, hrecon]
    simp

private theorem choose_allOnes (y z : Word) : choose 0xffffffff y z = y := by
  unfold choose
  bv_decide

private theorem majority_repeat (x z : Word) : majority x x z = x := by
  unfold majority
  bv_decide

private theorem w9_selector (k a9 a8 a7 a6 next a2 a3 : Word) :
    let a5 := 0xffffffff - (a9 - temp2 a8 a7 a6)
    impliedWord k ⟨a9, a8, a7, a6, a5, a5, a3, a2⟩ next =
      impliedWord k ⟨a9, a8, a7, a6, a5, a5, 0#32, a2⟩ next := by
  simp only [impliedWord, temp1Base, stateOf, BitVec.sub_add_cancel, choose_allOnes, temp2, majority_repeat]

-- Pinning e₉ and a₄ = a₅ leaves W₉ affine in a₂ and independent of a₃.
theorem w9_affine18 (k a9 a8 a7 a6 next a2 a3 : Word) :
    let a5 := 0xffffffff - (a9 - temp2 a8 a7 a6)
    impliedWord k ⟨a9, a8, a7, a6, a5, a5, a3, a2⟩ next =
      impliedWord k ⟨a9, a8, a7, a6, a5, a5, 0#32, 0#32⟩ next - a2 := by
  dsimp only
  rw [w9_selector k a9 a8 a7 a6 next a2 a3]
  let a5 : Word := 0xffffffff - (a9 - temp2 a8 a7 a6)
  exact impliedWord_oldest k ⟨a9, a8, a7, a6, a5, a5, 0#32, 0#32⟩ next a2

-- Once W₁ is known, the second offset may be computed from a₂.
theorem earlySchedule_iff_q0Solutions (a2 a3 b1 b2 c9 c10 w0 w14 w15 w16 w17 : Word) :
    (scheduleWord w14 (c9 - a2) (a2 + b1) w0 = w16 ∧
     scheduleWord w15 (c10 - a3) (a3 + b2) (a2 + b1) = w17) ↔
    ((a2 + b1) ∈ q0Solutions (w16 - (w0 + smallSigma1 w14 + (c9 + b1))) ∧
     (a3 + b2) ∈ q0Solutions (w17 - ((a2 + b1) + smallSigma1 w15 + (c10 + b2)))) := by
  simp only [mem_q0Solutions, schedule16_isolate]

end WordRecurrences
