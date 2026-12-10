import StepLeanFirstR20Joint

/-!
# Complete Fixed-IV Round-20 Audit of All 9 Cross-Word Cancellation Laws

Directly audits all 9 cross-word cancellation laws from `StepLeanFirstFullEq` on the exact
Fixed-IV Round-20 4-equation system `Unfrozen20` (`E16, E17, E18, E19`), extending
`StepLeanFirstR20Joint` (which closed `crossword_q0_via_a_im6` at `i = 17`).

Zero `sorry`, zero `bv_decide`, zero `Lean.ofReduceBool`, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

namespace WordRecurrences.StepLeanFirstR20CrosswordAudit

open StepLeanFirstFullEq
open StepLeanFirstCompKillKnot
open StepLeanFirstR20Joint
open StepSatCarryElim (smallSigma0_xor smallSigma1_xor smallSigma0Inv smallSigma1Inv
  smallSigma0_inv inv_smallSigma0 smallSigma1_inv inv_smallSigma1)

/-! ## Section 1: Fixed-IV Round-20 Window Boundaries & the 5 Out-of-Window Laws -/

/-- Any two `Unfrozen20` trajectories with the same `initial` state agree on `obs 0..7`. -/
theorem obs_eq_of_initial_eq {u u' : Unfrozen20} (hinit : u'.initial = u.initial)
    {k : Nat} (hk : k < 8) : u'.obs k = u.obs k := by
  simp only [Unfrozen20.obs, hk, ite_true, hinit]

/-- Any two `Unfrozen20` trajectories with the same `target` state agree on `obs 20..27`. -/
theorem obs_eq_of_target_eq {u u' : Unfrozen20} (htgt : u'.target = u.target)
    {k : Nat} (hk : 20 ≤ k) : u'.obs k = u.obs k := by
  have hge8 : ¬ (k < 8) := by omega
  simp only [Unfrozen20.obs, hge8, ite_false]
  obtain ⟨m, hm⟩ : ∃ m, k - 7 = m + 13 := ⟨k - 20, by omega⟩
  rw [hm]; simp only [Unfrozen20.aSeq, htgt]

theorem upd2_right_frozen_of_fixed_boundaries {u u' : Unfrozen20}
    (hinit : u'.initial = u.initial) (htgt : u'.target = u.target)
    {p q : Nat} {x y : Word} (hobs : upd2 u.obs p q x y = u'.obs)
    (hout : q < 8 ∨ 20 ≤ q) : y = u.obs q := by
  have hq : upd2 u.obs p q x y q = u'.obs q := congrFun hobs q
  simp only [upd2, upd_self] at hq
  rcases hout with hlt | hge
  · exact hq.trans (obs_eq_of_initial_eq hinit hlt)
  · exact hq.trans (obs_eq_of_target_eq htgt hge)

theorem upd2_left_frozen_of_fixed_boundaries {u u' : Unfrozen20}
    (hinit : u'.initial = u.initial) (htgt : u'.target = u.target)
    {p q : Nat} {x y : Word} (hpq : p ≠ q) (hobs : upd2 u.obs p q x y = u'.obs)
    (hout : p < 8 ∨ 20 ≤ p) : x = u.obs p := by
  have hp : upd2 u.obs p q x y p = u'.obs p := congrFun hobs p
  simp only [upd2, upd_ne _ hpq, upd_self] at hp
  rcases hout with hlt | hge
  · exact hp.trans (obs_eq_of_initial_eq hinit hlt)
  · exact hp.trans (obs_eq_of_target_eq htgt hge)

/-- Law 1 (`d4_d4_complement`: `(i-4, i-13)`): hits `initial` (`R ≥ 22` or Free-Start). -/
theorem out_of_window_d4_d4_complement {u u' : Unfrozen20}
    (hi : u'.initial = u.initial) (ht : u'.target = u.target) {i : Nat} (h1 : 16 ≤ i) (h2 : i ≤ 19)
    {x y : Word} (ho : upd2 u.obs (i - 4) (i - 13) x y = u'.obs) : y = u.obs (i - 13) :=
  upd2_right_frozen_of_fixed_boundaries hi ht ho (Or.inl (by omega))

/-- Law 2 (`d0_d07_diagonal`: `(i, i+7)`): hits `target` (`R ≥ 24`). -/
theorem out_of_window_d0_d07_diagonal {u u' : Unfrozen20}
    (hi : u'.initial = u.initial) (ht : u'.target = u.target) {i : Nat} (h1 : 16 ≤ i) (h2 : i ≤ 19)
    {x y : Word} (ho : upd2 u.obs i (i + 7) x y = u'.obs) : y = u.obs (i + 7) :=
  upd2_right_frozen_of_fixed_boundaries hi ht ho (Or.inr (by omega))

/-- Law 3 (`d4_via_a_im14`: `(i-4, i-14)`): hits `initial` (`R ≥ 23` or Free-Start). -/
theorem out_of_window_d4_via_a_im14 {u u' : Unfrozen20}
    (hi : u'.initial = u.initial) (ht : u'.target = u.target) {i : Nat} (h1 : 16 ≤ i) (h2 : i ≤ 19)
    {x y : Word} (ho : upd2 u.obs (i - 4) (i - 14) x y = u'.obs) : y = u.obs (i - 14) :=
  upd2_right_frozen_of_fixed_boundaries hi ht ho (Or.inl (by omega))

/-- Law 4 (`a_im8_via_s0inv_a_im15`: `(i-8, i-15)`): hits `initial` (`R ≥ 24` or Free-Start). -/
theorem out_of_window_a_im8_via_s0inv_a_im15 {u u' : Unfrozen20}
    (hi : u'.initial = u.initial) (ht : u'.target = u.target) {i : Nat} (h1 : 16 ≤ i) (h2 : i ≤ 19)
    {x y : Word} (ho : upd2 u.obs (i - 8) (i - 15) x y = u'.obs) : y = u.obs (i - 15) :=
  upd2_right_frozen_of_fixed_boundaries hi ht ho (Or.inl (by omega))

/-- Law 5 (`4of5_a_ip1_via_s0inv_a_im15`: `(i+1, i-15)`): hits `initial` (`R ≥ 25` or Free-Start). -/
theorem out_of_window_4of5_a_ip1_via_s0inv_a_im15 {u u' : Unfrozen20}
    (hi : u'.initial = u.initial) (ht : u'.target = u.target) {i : Nat} (h1 : 16 ≤ i) (h2 : i ≤ 19)
    {x y : Word} (ho : upd2 u.obs (i + 1) (i - 15) x y = u'.obs) : y = u.obs (i - 15) :=
  upd2_right_frozen_of_fixed_boundaries hi ht ho (Or.inl (by omega))

/-- Families A & B upper shifts (`(i-4, i+2)` at `i ∈ {18, 19}`): hits `target`. -/
theorem out_of_window_d4_ip2_ge18 {u u' : Unfrozen20}
    (hi : u'.initial = u.initial) (ht : u'.target = u.target) {i : Nat} (h1 : 18 ≤ i) (h2 : i ≤ 19)
    {x y : Word} (ho : upd2 u.obs (i - 4) (i + 2) x y = u'.obs) : y = u.obs (i + 2) :=
  upd2_right_frozen_of_fixed_boundaries hi ht ho (Or.inr (by omega))

/-- Family C upper shift (`(i+1, i-6)` at `i = 19`): hits `target`. -/
theorem out_of_window_triple_i19 {u u' : Unfrozen20}
    (hi : u'.initial = u.initial) (ht : u'.target = u.target) {x y : Word}
    (ho : upd2 u.obs 20 13 x y = u'.obs) : x = u.obs 20 :=
  upd2_left_frozen_of_fixed_boundaries hi ht (by omega) ho (Or.inr (by omega))

/-! ## Section 2: Target-Register Selectors & Families A–B (`(i - 4, i + 2)` at `i ∈ {16, 17}`) -/

theorem e18_selector_is_target_g (u : Unfrozen20) :
    (stateOf (streamHistory u.obs 18)).e = u.target.g := by
  change (stateOf (historyOf u.target)).g = u.target.g; rw [stateOf_historyOf]

theorem e19_selector_is_target_f (u : Unfrozen20) :
    (stateOf (streamHistory u.obs 19)).e = u.target.f := by
  change (stateOf (historyOf u.target)).f = u.target.f; rw [stateOf_historyOf]

def targetE16Pinned (t : State) : Word := let h := historyOf t; h.x7 + (h.x4 - temp2 h.x5 h.x6 h.x7)
def targetE14PinnedA (t : State) : Word := let h := historyOf t; ~~~h.x7 + (h.x6 - (bigSigma0 h.x7 + h.x7))
def targetE14PinnedB (t : State) : Word := let h := historyOf t; h.x7 + (h.x6 - (bigSigma0 h.x7 + h.x7))
def targetE15PinnedA (t : State) : Word := let h := historyOf t; ~~~h.x7 + (h.x5 - (bigSigma0 h.x6 + h.x6))
def targetE15PinnedB (t : State) : Word := let h := historyOf t; h.x7 + (h.x5 - (bigSigma0 h.x6 + h.x6))

/-- **Family A at `i = 16` (`(a5, a11)`) — 64-bit Target-Pin Obstruction**. -/
theorem familyA_16_pins_target_64 (u : Unfrozen20)
    (h12 : u.a12 = (historyOf u.target).x7) (h10 : u.a10 = ~~~u.a12)
    (he16 : (stateOf (streamHistory u.obs 16)).e = 0#32)
    (he14 : u.a10 + ((historyOf u.target).x6 - (bigSigma0 (historyOf u.target).x7 + (historyOf u.target).x7)) = 0xffffffff#32) :
    targetE16Pinned u.target = 0#32 ∧ targetE14PinnedA u.target = 0xffffffff#32 := by
  refine ⟨?_, by simpa only [targetE14PinnedA, h10, h12] using he14⟩
  change u.a12 + ((historyOf u.target).x4 - temp2 (historyOf u.target).x5 (historyOf u.target).x6 (historyOf u.target).x7) = 0#32 at he16
  simpa only [targetE16Pinned, h12] using he16

/-- **Family A at `i = 17` (`(a6, a12)`) — 96-bit Target-Pin Obstruction**. -/
theorem familyA_17_pins_target_96 (u : Unfrozen20)
    (h67 : (historyOf u.target).x6 = (historyOf u.target).x7) (h11 : u.a11 = ~~~(historyOf u.target).x7)
    (he17 : (stateOf (streamHistory u.obs 17)).e = 0#32)
    (he15 : u.a11 + ((historyOf u.target).x5 - (bigSigma0 (historyOf u.target).x6 + (historyOf u.target).x6)) = 0xffffffff#32) :
    u.target.h = 0#32 ∧ (historyOf u.target).x6 = (historyOf u.target).x7 ∧ targetE15PinnedA u.target = 0xffffffff#32 :=
  ⟨by rwa [e17_selector_is_target_h] at he17, h67, by simpa only [targetE15PinnedA, h11] using he15⟩

/-- **Family B at `i = 16` (`(a5, a11)`) — 64-bit Target-Pin Obstruction**. -/
theorem familyB_16_pins_target_64 (u : Unfrozen20)
    (h12 : u.a12 = (historyOf u.target).x7) (h10 : u.a10 = u.a12)
    (he16 : (stateOf (streamHistory u.obs 16)).e = 0#32)
    (he14 : u.a10 + ((historyOf u.target).x6 - (bigSigma0 (historyOf u.target).x7 + (historyOf u.target).x7)) = 0xffffffff#32) :
    targetE16Pinned u.target = 0#32 ∧ targetE14PinnedB u.target = 0xffffffff#32 := by
  refine ⟨?_, by simpa only [targetE14PinnedB, h10, h12] using he14⟩
  change u.a12 + ((historyOf u.target).x4 - temp2 (historyOf u.target).x5 (historyOf u.target).x6 (historyOf u.target).x7) = 0#32 at he16
  simpa only [targetE16Pinned, h12] using he16

/-- **Family B at `i = 17` (`(a6, a12)`) — 96-bit Target-Pin Obstruction**. -/
theorem familyB_17_pins_target_96 (u : Unfrozen20)
    (h67 : (historyOf u.target).x6 = (historyOf u.target).x7) (h11 : u.a11 = (historyOf u.target).x7)
    (he17 : (stateOf (streamHistory u.obs 17)).e = 0#32)
    (he15 : u.a11 + ((historyOf u.target).x5 - (bigSigma0 (historyOf u.target).x6 + (historyOf u.target).x6)) = 0xffffffff#32) :
    u.target.h = 0#32 ∧ (historyOf u.target).x6 = (historyOf u.target).x7 ∧ targetE15PinnedB u.target = 0xffffffff#32 :=
  ⟨by rwa [e17_selector_is_target_h] at he17, h67, by simpa only [targetE15PinnedB, h11] using he15⟩

def edit5_11 (u : Unfrozen20) (x y : Word) : Unfrozen20 := { u with a5 := x, a11 := y }
def edit6_12 (u : Unfrozen20) (x y : Word) : Unfrozen20 := { u with a6 := x, a12 := y }
def familyA16 (u : Unfrozen20) (v x : Word) : Unfrozen20 := edit5_11 u x ((edit5_11 u x 0#32).w 9 + v)
def familyA17 (u : Unfrozen20) (v x : Word) : Unfrozen20 := edit6_12 u x ((edit6_12 u x 0#32).w 10 + v)
def familyB16 (u : Unfrozen20) (v x : Word) : Unfrozen20 :=
  edit5_11 u x ((edit5_11 u 0#32 0#32).w 14 - smallSigma1Inv (v - (edit5_11 u x 0#32).w 9))
def familyB17 (u : Unfrozen20) (v x : Word) : Unfrozen20 :=
  edit6_12 u x ((edit6_12 u 0#32 0#32).w 15 - smallSigma1Inv (v - (edit6_12 u x 0#32).w 10))

private theorem sub_sub_cancel_d (A B : Word) : A - (A - B) = B := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc A + (-A + B) = (A + -A) + B := by ac_rfl
    _ = B := by rw [BitVec.add_right_neg, BitVec.zero_add]

private theorem famA_cancel_alg (W1 W9 V S1 D E : Word) :
    (W1 + (W9 + V)) - (S1 + W9 + D + E) = W1 + V - (S1 + D + E) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc W1 + (W9 + V) + (-S1 + -W9 + -D + -E)
      = (W9 + -W9) + (W1 + V + (-S1 + -D + -E)) := by ac_rfl
    _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]

theorem familyA_16_e16_constant (u : Unfrozen20) (v x : Word)
    (h12 : u.a12 = (historyOf u.target).x7) (h10 : u.a10 = ~~~u.a12)
    (he16 : (stateOf (streamHistory u.obs 16)).e = 0#32)
    (he14 : u.a10 + ((historyOf u.target).x6 -
      (bigSigma0 (historyOf u.target).x7 + (historyOf u.target).x7)) = 0xffffffff#32) :
    (familyA16 u v x).localRes 16 =
      (edit5_11 u 0#32 0#32).w 16 + v -
        (smallSigma1 ((edit5_11 u 0#32 0#32).w 14) + smallSigma0 (u.w 1) + u.w 0) := by
  have he : (familyA16 u v x).localRes 16 =
      (familyA16 u v x).w 16 - (smallSigma1 ((familyA16 u v x).w 14) +
        (edit5_11 u x 0#32).w 9 + smallSigma0 (u.w 1) + u.w 0) := rfl
  have hw16 : (familyA16 u v x).w 16 = (edit5_11 u 0#32 0#32).w 16 + ((edit5_11 u x 0#32).w 9 + v) :=
    impliedWord_linear_d5_pos (u.coeff 16) (streamHistory (edit5_11 u 0#32 0#32).obs 16)
      (historyOf u.target).x3 _ he16 h12.symm h10
  have hw14 : (familyA16 u v x).w 14 = (edit5_11 u 0#32 0#32).w 14 :=
    impliedWord_kill_d3 (u.coeff 14) (streamHistory (edit5_11 u 0#32 0#32).obs 14)
      (historyOf u.target).x5 _ h12.symm h10 he14
  rw [he, hw16, hw14, famA_cancel_alg]

theorem familyB_16_e16_constant (u : Unfrozen20) (v x : Word)
    (h12 : u.a12 = (historyOf u.target).x7) (h10 : u.a10 = u.a12)
    (he16 : (stateOf (streamHistory u.obs 16)).e = 0#32)
    (he14 : u.a10 + ((historyOf u.target).x6 -
      (bigSigma0 (historyOf u.target).x7 + (historyOf u.target).x7)) = 0xffffffff#32) :
    (familyB16 u v x).localRes 16 =
      (edit5_11 u 0#32 0#32).w 16 - (v + smallSigma0 (u.w 1) + u.w 0) := by
  have he : (familyB16 u v x).localRes 16 =
      (familyB16 u v x).w 16 - (smallSigma1 ((familyB16 u v x).w 14) +
        (edit5_11 u x 0#32).w 9 + smallSigma0 (u.w 1) + u.w 0) := rfl
  have hw16 : (familyB16 u v x).w 16 = (edit5_11 u 0#32 0#32).w 16 :=
    impliedWord_kill_d5_zero (u.coeff 16) (streamHistory (edit5_11 u 0#32 0#32).obs 16) (historyOf u.target).x3 _ he16 h12.symm h10.symm
  have hw14 : (familyB16 u v x).w 14 =
      (edit5_11 u 0#32 0#32).w 14 - ((edit5_11 u 0#32 0#32).w 14 - smallSigma1Inv (v - (edit5_11 u x 0#32).w 9)) :=
    impliedWord_linear_d3_neg (u.coeff 14) (streamHistory (edit5_11 u 0#32 0#32).obs 14) (historyOf u.target).x5 _ h12.symm h10.symm he14
  rw [he, hw16, hw14, sub_sub_cancel_d, smallSigma1_inv, BitVec.sub_add_cancel]

/-- Along Family B at `i = 16`, `W[16]` is killed so `E18` collapses to a two-word residual. -/
theorem familyB_16_e18_two_word_collapse (u : Unfrozen20) (v x : Word)
    (h12 : u.a12 = (historyOf u.target).x7) (h10 : u.a10 = u.a12) (he16 : (stateOf (streamHistory u.obs 16)).e = 0#32) :
    let y := (edit5_11 u 0#32 0#32).w 14 - smallSigma1Inv (v - (edit5_11 u x 0#32).w 9)
    (familyB16 u v x).localRes 18 = ((edit5_11 u 0#32 0#32).w 18 - y) -
      (smallSigma1 ((edit5_11 u 0#32 0#32).w 16) + (edit5_11 u x y).w 11 + smallSigma0 (u.w 3) + u.w 2) := by
  intro y
  have he : (familyB16 u v x).localRes 18 = (edit5_11 u x y).w 18 -
      (smallSigma1 ((edit5_11 u x y).w 16) + (edit5_11 u x y).w 11 + smallSigma0 (u.w 3) + u.w 2) := rfl
  have hw18 : (edit5_11 u x y).w 18 = (edit5_11 u 0#32 0#32).w 18 - y :=
    impliedWord_oldest (u.coeff 18) (streamHistory (edit5_11 u 0#32 0#32).obs 18) (historyOf u.target).x1 y
  have hw16 : (edit5_11 u x y).w 16 = (edit5_11 u 0#32 0#32).w 16 :=
    impliedWord_kill_d5_zero (u.coeff 16) (streamHistory (edit5_11 u 0#32 0#32).obs 16) (historyOf u.target).x3 y he16 h12.symm h10.symm
  rw [he, hw18, hw16]

theorem familyA_17_e17_constant (u : Unfrozen20) (v x : Word)
    (h67 : (historyOf u.target).x6 = (historyOf u.target).x7) (h11 : u.a11 = ~~~(historyOf u.target).x7) (htgth : u.target.h = 0#32)
    (he15 : u.a11 + ((historyOf u.target).x5 - (bigSigma0 (historyOf u.target).x6 + (historyOf u.target).x6)) = 0xffffffff#32) :
    (familyA17 u v x).localRes 17 = (edit6_12 u 0#32 0#32).w 17 + v -
      (smallSigma1 ((edit6_12 u 0#32 0#32).w 15) + smallSigma0 (u.w 2) + u.w 1) := by
  have he17 : (stateOf (streamHistory u.obs 17)).e = 0#32 := by rwa [e17_selector_is_target_h]
  have he : (familyA17 u v x).localRes 17 = (familyA17 u v x).w 17 -
      (smallSigma1 ((familyA17 u v x).w 15) + (edit6_12 u x 0#32).w 10 + smallSigma0 (u.w 2) + u.w 1) := rfl
  have hw17 : (familyA17 u v x).w 17 = (edit6_12 u 0#32 0#32).w 17 + ((edit6_12 u x 0#32).w 10 + v) :=
    impliedWord_linear_d5_pos (u.coeff 17) (streamHistory (edit6_12 u 0#32 0#32).obs 17) (historyOf u.target).x2 _ he17 h67 h11
  have hw15 : (familyA17 u v x).w 15 = (edit6_12 u 0#32 0#32).w 15 :=
    impliedWord_kill_d3 (u.coeff 15) (streamHistory (edit6_12 u 0#32 0#32).obs 15) (historyOf u.target).x4 _ h67 h11 he15
  rw [he, hw17, hw15, famA_cancel_alg]

theorem familyB_17_e17_constant (u : Unfrozen20) (v x : Word)
    (h67 : (historyOf u.target).x6 = (historyOf u.target).x7) (h11 : u.a11 = (historyOf u.target).x7) (htgth : u.target.h = 0#32)
    (he15 : u.a11 + ((historyOf u.target).x5 - (bigSigma0 (historyOf u.target).x6 + (historyOf u.target).x6)) = 0xffffffff#32) :
    (familyB17 u v x).localRes 17 = (edit6_12 u 0#32 0#32).w 17 - (v + smallSigma0 (u.w 2) + u.w 1) := by
  have he17 : (stateOf (streamHistory u.obs 17)).e = 0#32 := by rwa [e17_selector_is_target_h]
  have he : (familyB17 u v x).localRes 17 = (familyB17 u v x).w 17 -
      (smallSigma1 ((familyB17 u v x).w 15) + (edit6_12 u x 0#32).w 10 + smallSigma0 (u.w 2) + u.w 1) := rfl
  have hw17 : (familyB17 u v x).w 17 = (edit6_12 u 0#32 0#32).w 17 :=
    impliedWord_kill_d5_zero (u.coeff 17) (streamHistory (edit6_12 u 0#32 0#32).obs 17) (historyOf u.target).x2 _ he17 h67 h11.symm
  have hw15 : (familyB17 u v x).w 15 =
      (edit6_12 u 0#32 0#32).w 15 - ((edit6_12 u 0#32 0#32).w 15 - smallSigma1Inv (v - (edit6_12 u x 0#32).w 10)) :=
    impliedWord_linear_d3_neg (u.coeff 15) (streamHistory (edit6_12 u 0#32 0#32).obs 15) (historyOf u.target).x4 _ h67 h11.symm he15
  rw [he, hw17, hw15, sub_sub_cancel_d, smallSigma1_inv, BitVec.sub_add_cancel]

/-- Along Family B at `i = 17`, `W[17]` is killed so `E19` collapses to a two-word residual. -/
theorem familyB_17_e19_two_word_collapse (u : Unfrozen20) (v x : Word)
    (h67 : (historyOf u.target).x6 = (historyOf u.target).x7) (h11 : u.a11 = (historyOf u.target).x7) (htgth : u.target.h = 0#32) :
    let y := (edit6_12 u 0#32 0#32).w 15 - smallSigma1Inv (v - (edit6_12 u x 0#32).w 10)
    (familyB17 u v x).localRes 19 = ((edit6_12 u 0#32 0#32).w 19 - y) -
      (smallSigma1 ((edit6_12 u 0#32 0#32).w 17) + (edit6_12 u x y).w 12 + smallSigma0 (u.w 4) + u.w 3) := by
  intro y
  have he17 : (stateOf (streamHistory u.obs 17)).e = 0#32 := by rwa [e17_selector_is_target_h]
  have he : (familyB17 u v x).localRes 19 = (edit6_12 u x y).w 19 -
      (smallSigma1 ((edit6_12 u x y).w 17) + (edit6_12 u x y).w 12 + smallSigma0 (u.w 4) + u.w 3) := rfl
  have hw19 : (edit6_12 u x y).w 19 = (edit6_12 u 0#32 0#32).w 19 - y :=
    impliedWord_oldest (u.coeff 19) (streamHistory (edit6_12 u 0#32 0#32).obs 19) (historyOf u.target).x0 y
  have hw17 : (edit6_12 u x y).w 17 = (edit6_12 u 0#32 0#32).w 17 :=
    impliedWord_kill_d5_zero (u.coeff 17) (streamHistory (edit6_12 u 0#32 0#32).obs 17) (historyOf u.target).x2 y he17 h67 h11.symm
  rw [he, hw19, hw17]

/-! ## Section 3: Family C (`crossword_triple_a_ip1_via_a_im6`, `(i + 1, i - 6)` at `i ∈ {16, 17, 18}`) -/

private theorem majority_comp_left (c y : Word) : majority c (~~~c) y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hj, decide_true, Bool.true_and]
  cases c.getLsbD j <;> cases y.getLsbD j <;> rfl

/-- When `h.x2 = ~~~h.x1`, flipping `h.x3` by `msb` flips `e` by `msb`, so `impliedWord`
agrees on low 6 bits and flips bit 6 unconditionally. -/
private theorem impliedWord_msb_d3_comp_flip6 (k : Word) (h : History) (nxt : Word)
    (h12 : h.x2 = ~~~h.x1) :
    (impliedWord k { h with x3 := h.x3 ^^^ msb } nxt).setWidth 6 =
      (impliedWord k h nxt).setWidth 6 ∧
    (impliedWord k { h with x3 := h.x3 ^^^ msb } nxt).getLsbD 6 =
      !(impliedWord k h nxt).getLsbD 6 := by
  have hx3 := setWidth_xor_msb h.x3 7 (by omega)
  have hS0 := setWidth_le_of_setWidth (by omega : 7 ≤ 9) (bigSigma0_xor_msb_setWidth9 h.x3)
  have he_eq : h.x4 + (h.x0 - temp2 h.x1 h.x2 (h.x3 ^^^ msb)) =
      (h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3)) ^^^ msb := by
    simp only [temp2, h12, majority_comp_left]
    rw [← add_msb_eq_xor h.x3, ← add_msb_eq_xor]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, neg_msb]; ac_rfl
  have he7 : (h.x4 + (h.x0 - temp2 h.x1 h.x2 (h.x3 ^^^ msb))).setWidth 7 =
      (h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3)).setWidth 7 := by
    rw [he_eq]; exact setWidth_xor_msb _ 7 (by omega)
  have hS1 := bigSigma1_xor_msb_flip6 (h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3))
  rw [← he_eq] at hS1
  have hch7 : (choose (h.x4 + (h.x0 - temp2 h.x1 h.x2 (h.x3 ^^^ msb)))
      (h.x5 + (h.x1 - temp2 h.x2 (h.x3 ^^^ msb) h.x4))
      (h.x6 + (h.x2 - temp2 (h.x3 ^^^ msb) h.x4 h.x5))).setWidth 7 =
      (choose (h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3))
      (h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4))
      (h.x6 + (h.x2 - temp2 h.x3 h.x4 h.x5))).setWidth 7 :=
    setWidth_choose_congr (by omega) he7
      (setWidth_add_congr (by omega) rfl (setWidth_sub_congr (by omega) rfl
        (setWidth_add_congr (by omega) rfl (setWidth_majority_congr rfl hx3 rfl))))
      (setWidth_add_congr (by omega) rfl (setWidth_sub_congr (by omega) rfl
        (setWidth_add_congr (by omega) hS0 (setWidth_majority_congr hx3 rfl rfl))))
  have hh7 := setWidth_add_congr (by omega : 7 ≤ 32) (rfl : h.x7.setWidth 7 = _)
    (setWidth_sub_congr (by omega) hx3 (rfl : (temp2 h.x4 h.x5 h.x6).setWidth 7 = _))
  have h1 := add_flip_preserve (k := 6) (by omega) hS1.1 hS1.2 hch7
  have h2 := add_flip_preserve (k := 6) (by omega) h1.1 h1.2 (rfl : k.setWidth 7 = _)
  have ht1 : (temp1Base k (stateOf { h with x3 := h.x3 ^^^ msb })).setWidth 6 =
        (temp1Base k (stateOf h)).setWidth 6 ∧
      (temp1Base k (stateOf { h with x3 := h.x3 ^^^ msb })).getLsbD 6 =
        !(temp1Base k (stateOf h)).getLsbD 6 := by
    simp only [temp1Base, stateOf]
    simpa only [BitVec.add_comm] using add_flip_preserve (k := 6) (by omega) h2.1 h2.2 hh7
  simp only [impliedWord]
  exact sub_flip_preserve_right (k := 6) (by omega) rfl ht1.1 ht1.2

private theorem w_d5_minus_s1_flip6_ne {wHi wHi' wLo wLo' : Word}
    (h31 : wHi'.setWidth 31 = wHi.setWidth 31)
    (hlo : wLo'.setWidth 6 = wLo.setWidth 6) (hfl : wLo'.getLsbD 6 = !wLo.getLsbD 6) :
    wHi' - smallSigma1 wLo' ≠ wHi - smallSigma1 wLo := by
  intro heq
  have hs1 : smallSigma1 wLo' - smallSigma1 wLo = wHi' - wHi := by
    have h0 := congrArg (fun z => (wHi' - wHi) - (z - (wHi - smallSigma1 wLo))) heq
    have hL : (wHi' - wHi) - ((wHi' - smallSigma1 wLo') - (wHi - smallSigma1 wLo)) =
        smallSigma1 wLo' - smallSigma1 wLo := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc wHi' + -wHi + ((-wHi' + smallSigma1 wLo') + (wHi + -smallSigma1 wLo))
          = (wHi' + -wHi') + (wHi + -wHi) + (smallSigma1 wLo' + -smallSigma1 wLo) := by ac_rfl
        _ = _ := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
    have hR : (wHi' - wHi) - ((wHi - smallSigma1 wLo) - (wHi - smallSigma1 wLo)) = wHi' - wHi := by
      rw [BitVec.sub_self, BitVec.sub_zero]
    rwa [hL, hR] at h0
  rcases sub_eq_zero_or_msb_of_setWidth31 h31 with h0 | hm
  · rw [h0] at hs1
    have hs := congrArg smallSigma1Inv (by simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp hs1)
    rw [inv_smallSigma1, inv_smallSigma1] at hs
    exact ne_of_flip_at hfl hs
  · rw [hm] at hs1
    have heq_s1 : smallSigma1 wLo' = smallSigma1 wLo ^^^ msb := by
      have := BitVec.sub_eq_iff_eq_add.mp hs1; rwa [BitVec.add_comm, add_msb_eq_xor] at this
    have hxor : smallSigma1 (wLo' ^^^ wLo) = msb := by
      rw [smallSigma1_xor, heq_s1]
      calc smallSigma1 wLo ^^^ msb ^^^ smallSigma1 wLo
          = (smallSigma1 wLo ^^^ smallSigma1 wLo) ^^^ msb := by ac_rfl
        _ = msb := by rw [BitVec.xor_self, BitVec.zero_xor]
    have hdiff : wLo' ^^^ wLo = 0xc6eeaad6#32 := by
      have := congrArg smallSigma1Inv hxor; rwa [inv_smallSigma1, smallSigma1Inv_msb] at this
    have hb1 : (wLo' ^^^ wLo).getLsbD 1 = false := by
      rw [BitVec.getLsbD_xor, getLsbD_eq_of_setWidth (by omega : 1 < 6) hlo, Bool.xor_self]
    rw [hdiff, show (0xc6eeaad6#32 : Word).getLsbD 1 = true by decide] at hb1
    exact Bool.noConfusion hb1

private theorem impliedWord_linear_d6_pos (k : Word) (h : History) (nxt x : Word)
    (he : h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3) = 0xffffffff#32) (h54 : h.x5 = ~~~h.x4) :
    impliedWord k { h with x6 := x } nxt = impliedWord k { h with x6 := 0#32 } nxt + x := by
  have heval (z : Word) : impliedWord k { h with x6 := z } nxt =
      nxt - temp2 h.x0 h.x1 h.x2 - (h.x7 + (h.x3 - (bigSigma0 h.x4 + z)) +
        (bigSigma1 0xffffffff#32 + (h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4)) + k)) := by
    simp only [impliedWord, temp1Base, stateOf]; rw [he]
    have hch : choose 0xffffffff#32 (h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4))
        (z + (h.x2 - temp2 h.x3 h.x4 h.x5)) = h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4) := by
      change choose (BitVec.allOnes 32) _ _ = _
      simp only [choose, BitVec.allOnes_and, BitVec.not_allOnes, BitVec.zero_and, BitVec.xor_zero]
    rw [hch]; simp only [temp2, h54, majority_comp_left]
  rw [heval x, heval 0#32]
  simp only [BitVec.add_zero, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

private theorem triple_cancel_alg (W1 X S1 W9 V D E : Word) :
    (W1 + X) - (S1 + ((W9 + X) - (S1 + V)) + D + E) = (W1 - W9) + V - (D + E) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc W1 + X + (-S1 + (-W9 + -X + (S1 + V)) + -D + -E)
      = (X + -X) + (S1 + -S1) + ((W1 + -W9) + V + (-D + -E)) := by ac_rfl
    _ = _ := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]

private theorem impliedWord_next_add_d (k : Word) (h : History) (nxt : Word) :
    impliedWord k h nxt = impliedWord k h 0#32 + nxt := by
  simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add]; ac_rfl

private theorem sub_add_tail_cancel (A B C : Word) : A - (B + C) + C = A - B := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc A + (-B + -C) + C = (C + -C) + (A + -B) := by ac_rfl
    _ = A + -B := by rw [BitVec.add_right_neg, BitVec.zero_add]

def edit10_3 (u : Unfrozen20) (x y : Word) : Unfrozen20 := { u with a10 := x, a3 := y }
def edit11_4 (u : Unfrozen20) (x y : Word) : Unfrozen20 := { u with a11 := x, a4 := y }
def edit12_5 (u : Unfrozen20) (x y : Word) : Unfrozen20 := { u with a12 := x, a5 := y }
def familyC16 (u : Unfrozen20) (v x : Word) : Unfrozen20 := edit10_3 u x (smallSigma1 ((edit10_3 u x 0#32).w 14) + v)
def familyC17 (u : Unfrozen20) (v x : Word) : Unfrozen20 := edit11_4 u x (smallSigma1 ((edit11_4 u x 0#32).w 15) + v)
def familyC18 (u : Unfrozen20) (v x : Word) : Unfrozen20 := edit12_5 u x (smallSigma1 ((edit12_5 u x 0#32).w 16) + v)

/-- **Family C at `i = 17` (`(a11, a4)`) — 32-bit Target-Pin Obstruction**. -/
theorem familyC_17_pins_target_h (u : Unfrozen20) (he17 : (stateOf (streamHistory u.obs 17)).e = 0xffffffff#32) :
    u.target.h = 0xffffffff#32 := by rwa [e17_selector_is_target_h] at he17

/-- **Family C at `i = 18` (`(a12, a5)`) — 64-bit Target-Pin Obstruction**. -/
theorem familyC_18_pins_target_64 (u : Unfrozen20) (he18 : (stateOf (streamHistory u.obs 18)).e = 0xffffffff#32)
    (hcomp : (historyOf u.target).x7 = ~~~(historyOf u.target).x6) :
    u.target.g = 0xffffffff#32 ∧ (historyOf u.target).x7 = ~~~(historyOf u.target).x6 :=
  ⟨by rwa [e18_selector_is_target_g] at he18, hcomp⟩

theorem familyC_17_e17_constant (u : Unfrozen20) (v x : Word)
    (htgth : u.target.h = 0xffffffff#32) (h12 : u.a12 = ~~~(historyOf u.target).x7)
    (h56 : u.a5 = u.a6) (he10 : u.a6 + (u.a10 - temp2 u.a9 u.a8 u.a7) = 0#32) :
    (familyC17 u v x).localRes 17 =
      ((edit11_4 u 0#32 0#32).w 17 - (edit11_4 u 0#32 0#32).w 10) + v - (smallSigma0 (u.w 2) + u.w 1) := by
  have he17 : (stateOf (streamHistory u.obs 17)).e = 0xffffffff#32 := by rwa [e17_selector_is_target_h]
  have he : (familyC17 u v x).localRes 17 = (familyC17 u v x).w 17 -
      (smallSigma1 ((edit11_4 u x 0#32).w 15) + (familyC17 u v x).w 10 + smallSigma0 (u.w 2) + u.w 1) := rfl
  have hw17 : (familyC17 u v x).w 17 = (edit11_4 u 0#32 0#32).w 17 + x :=
    impliedWord_linear_d6_pos (u.coeff 17) (streamHistory (edit11_4 u 0#32 0#32).obs 17) (historyOf u.target).x2 x he17 h12
  have hw10 : (familyC17 u v x).w 10 = ((edit11_4 u 0#32 0#32).w 10 + x) - (smallSigma1 ((edit11_4 u x 0#32).w 15) + v) := by
    rw [show (familyC17 u v x).w 10 = impliedWord (u.coeff 10) { streamHistory (edit11_4 u 0#32 0#32).obs 10 with
          x6 := smallSigma1 ((edit11_4 u x 0#32).w 15) + v } x from rfl,
      impliedWord_linear_d6_neg (u.coeff 10) (streamHistory (edit11_4 u 0#32 0#32).obs 10) x _ he10 h56.symm]
    exact congrArg (· - _) (impliedWord_next_add_d _ _ x)
  rw [he, hw17, hw10, triple_cancel_alg]

/-- On `familyC17`, whenever `W[9]` kills `a4`, `E16` unconditionally breaks under `x ↦ x ^^^ msb`. -/
theorem familyC_17_e16_breaks_when_w9_killed (u : Unfrozen20) (v x : Word)
    (h12 : u.a12 = ~~~(historyOf u.target).x7) (h56 : u.a5 = u.a6) (h35 : u.a3 = u.a5)
    (he9 : u.a5 + (u.a9 - temp2 u.a8 u.a7 u.a6) = 0#32) :
    (familyC17 u v (x ^^^ msb)).localRes 16 ≠ (familyC17 u v x).localRes 16 := by
  have he (z : Word) : (familyC17 u v z).localRes 16 = (edit11_4 u z 0#32).w 16 -
      (smallSigma1 ((edit11_4 u z 0#32).w 14) + (familyC17 u v z).w 9 + smallSigma0 (u.w 1) + u.w 0) := rfl
  have hw9 (z : Word) : (familyC17 u v z).w 9 = (edit11_4 u 0#32 0#32).w 9 :=
    impliedWord_kill_d5_zero (u.coeff 9) (streamHistory (edit11_4 u 0#32 0#32).obs 9) u.a10 _ he9 h56.symm h35.symm
  have hw16_31 : ((edit11_4 u (x ^^^ msb) 0#32).w 16).setWidth 31 = ((edit11_4 u x 0#32).w 16).setWidth 31 :=
    impliedWord_msb_d5 (u.coeff 16) (streamHistory (edit11_4 u x 0#32).obs 16) (historyOf u.target).x3
  have hw14_fl : ((edit11_4 u (x ^^^ msb) 0#32).w 14).setWidth 6 = ((edit11_4 u x 0#32).w 14).setWidth 6 ∧
      ((edit11_4 u (x ^^^ msb) 0#32).w 14).getLsbD 6 = !((edit11_4 u x 0#32).w 14).getLsbD 6 :=
    impliedWord_msb_d3_comp_flip6 (u.coeff 14) (streamHistory (edit11_4 u x 0#32).obs 14) (historyOf u.target).x5 h12
  intro hEq; rw [he (x ^^^ msb), he x, hw9 (x ^^^ msb), hw9 x] at hEq
  have h1 := congrArg (· + ((edit11_4 u 0#32 0#32).w 9 + smallSigma0 (u.w 1) + u.w 0)) hEq
  exact w_d5_minus_s1_flip6_ne hw16_31 hw14_fl.1 hw14_fl.2 (by simpa only [BitVec.add_assoc, sub_add_tail_cancel] using h1)

theorem familyC_18_e18_constant (u : Unfrozen20) (v x : Word)
    (htgtg : u.target.g = 0xffffffff#32) (h67 : (historyOf u.target).x7 = ~~~(historyOf u.target).x6)
    (h67a : u.a6 = u.a7) (he11 : u.a7 + (u.a11 - temp2 u.a10 u.a9 u.a8) = 0#32) :
    (familyC18 u v x).localRes 18 =
      ((edit12_5 u 0#32 0#32).w 18 - (edit12_5 u 0#32 0#32).w 11) + v - (smallSigma0 (u.w 3) + u.w 2) := by
  have he18 : (stateOf (streamHistory u.obs 18)).e = 0xffffffff#32 := by rwa [e18_selector_is_target_g]
  have he : (familyC18 u v x).localRes 18 = (familyC18 u v x).w 18 -
      (smallSigma1 ((edit12_5 u x 0#32).w 16) + (familyC18 u v x).w 11 + smallSigma0 (u.w 3) + u.w 2) := rfl
  have hw18 : (familyC18 u v x).w 18 = (edit12_5 u 0#32 0#32).w 18 + x :=
    impliedWord_linear_d6_pos (u.coeff 18) (streamHistory (edit12_5 u 0#32 0#32).obs 18) (historyOf u.target).x1 x he18 h67
  have hw11 : (familyC18 u v x).w 11 = ((edit12_5 u 0#32 0#32).w 11 + x) - (smallSigma1 ((edit12_5 u x 0#32).w 16) + v) := by
    rw [show (familyC18 u v x).w 11 = impliedWord (u.coeff 11) { streamHistory (edit12_5 u 0#32 0#32).obs 11 with
          x6 := smallSigma1 ((edit12_5 u x 0#32).w 16) + v } x from rfl,
      impliedWord_linear_d6_neg (u.coeff 11) (streamHistory (edit12_5 u 0#32 0#32).obs 11) x _ he11 h67a.symm]
    exact congrArg (· - _) (impliedWord_next_add_d _ _ x)
  rw [he, hw18, hw11, triple_cancel_alg]

/-- On `familyC18`, whenever `W[10]` kills `a5`, `E17` unconditionally breaks under `x ↦ x ^^^ msb`. -/
theorem familyC_18_e17_breaks_when_w10_killed (u : Unfrozen20) (v x : Word)
    (h67 : (historyOf u.target).x7 = ~~~(historyOf u.target).x6) (h67a : u.a6 = u.a7) (h46 : u.a4 = u.a6)
    (he10 : u.a6 + (u.a10 - temp2 u.a9 u.a8 u.a7) = 0#32) :
    (familyC18 u v (x ^^^ msb)).localRes 17 ≠ (familyC18 u v x).localRes 17 := by
  have he (z : Word) : (familyC18 u v z).localRes 17 = (edit12_5 u z 0#32).w 17 -
      (smallSigma1 ((edit12_5 u z 0#32).w 15) + (familyC18 u v z).w 10 + smallSigma0 (u.w 2) + u.w 1) := rfl
  have hw10 (z : Word) : (familyC18 u v z).w 10 = (edit12_5 u 0#32 0#32).w 10 :=
    impliedWord_kill_d5_zero (u.coeff 10) (streamHistory (edit12_5 u 0#32 0#32).obs 10) u.a11 _ he10 h67a.symm h46.symm
  have hw17_31 : ((edit12_5 u (x ^^^ msb) 0#32).w 17).setWidth 31 = ((edit12_5 u x 0#32).w 17).setWidth 31 :=
    impliedWord_msb_d5 (u.coeff 17) (streamHistory (edit12_5 u x 0#32).obs 17) (historyOf u.target).x2
  have hw15_fl : ((edit12_5 u (x ^^^ msb) 0#32).w 15).setWidth 6 = ((edit12_5 u x 0#32).w 15).setWidth 6 ∧
      ((edit12_5 u (x ^^^ msb) 0#32).w 15).getLsbD 6 = !((edit12_5 u x 0#32).w 15).getLsbD 6 :=
    impliedWord_msb_d3_comp_flip6 (u.coeff 15) (streamHistory (edit12_5 u x 0#32).obs 15) (historyOf u.target).x4 h67
  intro hEq; rw [he (x ^^^ msb), he x, hw10 (x ^^^ msb), hw10 x] at hEq
  have h1 := congrArg (· + ((edit12_5 u 0#32 0#32).w 10 + smallSigma0 (u.w 2) + u.w 1)) hEq
  exact w_d5_minus_s1_flip6_ne hw17_31 hw15_fl.1 hw15_fl.2 (by simpa only [BitVec.add_assoc, sub_add_tail_cancel] using h1)

/-- **Family C at `i = 16` (`(a10, a3)`)**: exact `E16` constancy on `Unfrozen20`. -/
theorem familyC_16_e16_constant (u : Unfrozen20) (v x : Word)
    (he16 : (stateOf (streamHistory u.obs 16)).e = 0xffffffff#32) (h11 : u.a11 = ~~~u.a12) (h45 : u.a4 = u.a5)
    (he9 : u.a5 + (u.a9 - temp2 u.a8 u.a7 u.a6) = 0#32) :
    (familyC16 u v x).localRes 16 =
      ((edit10_3 u 0#32 0#32).w 16 - (edit10_3 u 0#32 0#32).w 9) + v - (smallSigma0 (u.w 1) + u.w 0) := by
  have he : (familyC16 u v x).localRes 16 = (familyC16 u v x).w 16 -
      (smallSigma1 ((edit10_3 u x 0#32).w 14) + (familyC16 u v x).w 9 + smallSigma0 (u.w 1) + u.w 0) := rfl
  have hw16 : (familyC16 u v x).w 16 = (edit10_3 u 0#32 0#32).w 16 + x :=
    impliedWord_linear_d6_pos (u.coeff 16) (streamHistory (edit10_3 u 0#32 0#32).obs 16) (historyOf u.target).x3 x he16 h11
  have hw9 : (familyC16 u v x).w 9 = ((edit10_3 u 0#32 0#32).w 9 + x) - (smallSigma1 ((edit10_3 u x 0#32).w 14) + v) := by
    rw [show (familyC16 u v x).w 9 = impliedWord (u.coeff 9) { streamHistory (edit10_3 u 0#32 0#32).obs 9 with
          x6 := smallSigma1 ((edit10_3 u x 0#32).w 14) + v } x from rfl,
      impliedWord_linear_d6_neg (u.coeff 9) (streamHistory (edit10_3 u 0#32 0#32).obs 9) x _ he9 h45.symm]
    exact congrArg (· - _) (impliedWord_next_add_d _ _ x)
  rw [he, hw16, hw9, triple_cancel_alg]

/-- **Family C at `i = 16` (`(a10, a3)`) — ZERO Target Pins**:
The ONLY non-`q0` cross-word law solving a Fixed-IV Round-20 equation (`E16`) identically across
ALL $2^{256}$ `initial` and `target` states! -/
theorem familyC_16_zero_target_pins_solves_e16 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a4 a6 a7 a8 : Word) :
    ∃ (u : Unfrozen20) (v : Word),
      u.coeff = coeff ∧ u.initial = initial ∧ u.target = target ∧
      ∀ x : Word, (familyC16 u v x).localRes 16 = 0#32 := by
  let h := historyOf target
  let a12 := 0xffffffff#32 - (h.x4 - temp2 h.x5 h.x6 h.x7)
  let u : Unfrozen20 := ⟨coeff, initial, target, a1, a2, 0#32, a4, a4, a6, a7, a8,
    temp2 a8 a7 a6 - a4, 0#32, ~~~a12, a12⟩
  have he16 : (stateOf (streamHistory u.obs 16)).e = 0xffffffff#32 := BitVec.sub_add_cancel _ _
  have he9 : u.a5 + (u.a9 - temp2 u.a8 u.a7 u.a6) = 0#32 := by
    change a4 + ((temp2 a8 a7 a6 - a4) - temp2 a8 a7 a6) = 0#32
    simp only [BitVec.sub_eq_add_neg]
    calc a4 + (temp2 a8 a7 a6 + -a4 + -temp2 a8 a7 a6)
        = (a4 + -a4) + (temp2 a8 a7 a6 + -temp2 a8 a7 a6) := by ac_rfl
      _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero]
  let v := (smallSigma0 (u.w 1) + u.w 0) - ((edit10_3 u 0#32 0#32).w 16 - (edit10_3 u 0#32 0#32).w 9)
  refine ⟨u, v, rfl, rfl, rfl, fun x => ?_⟩
  rw [familyC_16_e16_constant u v x he16 rfl rfl he9]
  simp only [v, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc (edit10_3 u 0#32 0#32).w 16 + -(edit10_3 u 0#32 0#32).w 9 +
        (smallSigma0 (u.w 1) + u.w 0 + (-(edit10_3 u 0#32 0#32).w 16 + (edit10_3 u 0#32 0#32).w 9)) +
        (-smallSigma0 (u.w 1) + -u.w 0)
      = ((edit10_3 u 0#32 0#32).w 16 + -(edit10_3 u 0#32 0#32).w 16) +
        ((edit10_3 u 0#32 0#32).w 9 + -(edit10_3 u 0#32 0#32).w 9) +
        (smallSigma0 (u.w 1) + -smallSigma0 (u.w 1)) + (u.w 0 + -u.w 0) := by ac_rfl
    _ = 0#32 := by simp only [BitVec.add_right_neg, BitVec.add_zero]

def c16DirectE17 (u : Unfrozen20) (x : Word) : Word :=
  x + smallSigma1 ((edit10_3 u x 0#32).w 15) + (edit10_3 u x 0#32).w 10

/-- Universal bit-6 flip of the direct `x`-residual in `E17` along `familyC16` across ALL `u, x`. -/
theorem familyC_16_e17_direct_bit6_flip (u : Unfrozen20) (x : Word) :
    (c16DirectE17 u (x ^^^ msb)).setWidth 6 = (c16DirectE17 u x).setWidth 6 ∧
    (c16DirectE17 u (x ^^^ msb)).getLsbD 6 = !(c16DirectE17 u x).getLsbD 6 := by
  have hs1_7 : (smallSigma1 ((edit10_3 u (x ^^^ msb) 0#32).w 15)).setWidth 7 =
      (smallSigma1 ((edit10_3 u x 0#32).w 15)).setWidth 7 :=
    setWidth_le_of_setWidth (by omega : 7 ≤ 12) (smallSigma1_of_setWidth31
      (impliedWord_msb_d5 (u.coeff 15) (streamHistory (edit10_3 u x 0#32).obs 15) (historyOf u.target).x4))
  have hw10_fl : ((edit10_3 u (x ^^^ msb) 0#32).w 10).setWidth 6 = ((edit10_3 u x 0#32).w 10).setWidth 6 ∧
      ((edit10_3 u (x ^^^ msb) 0#32).w 10).getLsbD 6 = !((edit10_3 u x 0#32).w 10).getLsbD 6 :=
    impliedWord_msb_d0_flip6 (u.coeff 10) (streamHistory (edit10_3 u x 0#32).obs 10) u.a11
  have hpref := setWidth_add_congr (by omega : 7 ≤ 32) (setWidth_xor_msb x 7 (by omega)) hs1_7
  simpa only [c16DirectE17, BitVec.add_comm] using add_flip_preserve (k := 6) (by omega) hw10_fl.1 hw10_fl.2 hpref

theorem familyC_16_e17_decomp (u : Unfrozen20) (v x : Word) :
    let y := smallSigma1 ((edit10_3 u x 0#32).w 14) + v
    let b2 := (edit10_3 u 0#32 0#32).w 2
    (familyC16 u v x).localRes 17 =
      ((edit10_3 u 0#32 0#32).w 17 - u.w 1 - b2) - (c16DirectE17 u x + sigma0Difference (y + b2)) := by
  intro y b2
  have he : (familyC16 u v x).localRes 17 = (edit10_3 u x y).w 17 -
      (smallSigma1 ((edit10_3 u x 0#32).w 15) + (edit10_3 u x y).w 10 + smallSigma0 ((edit10_3 u x y).w 2) + u.w 1) := rfl
  have hw17 : (edit10_3 u x y).w 17 = (edit10_3 u 0#32 0#32).w 17 - x :=
    impliedWord_oldest (u.coeff 17) (streamHistory (edit10_3 u 0#32 0#32).obs 17) (historyOf u.target).x2 x
  have hw10 : (edit10_3 u x y).w 10 = (edit10_3 u x 0#32).w 10 - y :=
    impliedWord_oldest (u.coeff 10) (streamHistory (edit10_3 u x 0#32).obs 10) u.a11 y
  have hw2 : (edit10_3 u x y).w 2 = y + b2 := by
    rw [show (edit10_3 u x y).w 2 = impliedWord (u.coeff 2) (streamHistory u.obs 2) y from rfl, impliedWord_next_add_d, BitVec.add_comm]; rfl
  rw [he, hw17, hw10, hw2]
  simp only [c16DirectE17, sigma0Difference, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc (edit10_3 u 0#32 0#32).w 17 + -x + (-smallSigma1 ((edit10_3 u x 0#32).w 15) + (-(edit10_3 u x 0#32).w 10 + y) + -smallSigma0 (y + b2) + -u.w 1)
      = (b2 + -b2) + ((edit10_3 u 0#32 0#32).w 17 + -x + (-smallSigma1 ((edit10_3 u x 0#32).w 15) + (-(edit10_3 u x 0#32).w 10 + y) + -smallSigma0 (y + b2) + -u.w 1)) := by
          rw [BitVec.add_right_neg, BitVec.zero_add]
    _ = _ := by ac_rfl

/-- **Universal Bit-6 Lock on `E17` for `familyC16`**: `E17` can only remain invariant under
`x ↦ x ^^^ msb` if `sigma0Difference (smallSigma1 (W[14](x)) + v + b2)` agrees on bits `0..5`
and flips bit 6. -/
theorem familyC_16_e17_const_requires_q0_bit6_lock (u : Unfrozen20) (v x : Word)
    (heq : (familyC16 u v (x ^^^ msb)).localRes 17 = (familyC16 u v x).localRes 17) :
    let y0 := smallSigma1 ((edit10_3 u x 0#32).w 14) + v
    let y1 := smallSigma1 ((edit10_3 u (x ^^^ msb) 0#32).w 14) + v
    let b2 := (edit10_3 u 0#32 0#32).w 2
    (sigma0Difference (y1 + b2)).setWidth 6 = (sigma0Difference (y0 + b2)).setWidth 6 ∧
    (sigma0Difference (y1 + b2)).getLsbD 6 = !(sigma0Difference (y0 + b2)).getLsbD 6 := by
  intro y0 y1 b2
  rw [familyC_16_e17_decomp u v (x ^^^ msb), familyC_16_e17_decomp u v x] at heq
  have hsum : c16DirectE17 u (x ^^^ msb) + sigma0Difference (y1 + b2) =
      c16DirectE17 u x + sigma0Difference (y0 + b2) := by
    simpa only [BitVec.sub_right_inj] using heq
  have hq : sigma0Difference (y1 + b2) =
      (c16DirectE17 u x - c16DirectE17 u (x ^^^ msb)) + sigma0Difference (y0 + b2) := by
    have h1 := congrArg (· - c16DirectE17 u (x ^^^ msb)) hsum
    simp only [BitVec.add_comm (c16DirectE17 u (x ^^^ msb)), BitVec.add_sub_cancel] at h1
    rw [h1]; simp only [BitVec.sub_eq_add_neg]; ac_rfl
  have hfl := familyC_16_e17_direct_bit6_flip u x
  have hsub := sub_flip_at (k := 6) (by omega) hfl.1.symm (by rw [hfl.2, Bool.not_not])
  have hq' := add_flip_preserve (k := 6) (by omega)
    (a := c16DirectE17 u x - c16DirectE17 u (x ^^^ msb)) (a' := 0#32)
    hsub.1 (by simp [hsub.2]) (rfl : (sigma0Difference (y0 + b2)).setWidth 7 = _)
  simpa only [← hq, BitVec.zero_add] using hq'

/-! ## Section 4: Family D (`crossword_q0_via_a_im6`) — All Remaining Shifts `i ∈ {16, 18, 19}` -/

private theorem majority_left_d (x y : Word) : majority x x y = x := by
  simp only [majority, BitVec.and_self, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem majority_right_d (x y : Word) : majority x y y = y := by
  simp only [majority, BitVec.and_self, BitVec.xor_self, BitVec.zero_xor]

private theorem xor_msb_add_d (x b : Word) : (x ^^^ msb) + b = (x + b) ^^^ msb := by
  rw [← add_msb_eq_xor, ← add_msb_eq_xor]; ac_rfl

private theorem q0_cancel_alg (WHi S1 WMid WLo B V X : Word) :
    WHi - (S1 + (WMid - X - qCurve B V X) + smallSigma0 (X + B) + WLo) =
      (WHi - (S1 + WMid + smallSigma0 B + WLo)) + smallSigma0 B + V := by
  simp only [qCurve, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc WHi + (-S1 + (-WMid + X + (smallSigma0 (X + B) + -X + V)) + -smallSigma0 (X + B) + -WLo)
      = (X + -X) + (smallSigma0 (X + B) + -smallSigma0 (X + B)) +
          (WHi + -S1 + -WMid + -WLo + V) := by ac_rfl
    _ = (smallSigma0 B + -smallSigma0 B) + (WHi + -S1 + -WMid + -WLo + V) := by
          simp only [BitVec.add_right_neg, BitVec.zero_add]
    _ = _ := by ac_rfl

private theorem add_one_xor_smallSigma0_msb (S : Word) (h12 : S.getLsbD 12 = false) :
    1#32 + (S ^^^ smallSigma0 msb) = (1#32 + S) ^^^ smallSigma0 msb := by
  apply BitVec.eq_of_toNat_eq
  have hSlt : S.toNat < 2 ^ 32 := S.isLt
  have hM : (smallSigma0 msb).toNat = 0x11002000 := by decide
  have hdiv12 : (S.toNat / 4096) % 2 = 0 := by
    have hb : S.toNat.testBit 12 = false := h12
    rw [Nat.testBit_eq_decide_div_mod_eq, show 2 ^ 12 = 4096 by decide] at hb
    have hne : (S.toNat / 4096) % 2 ≠ 1 := fun h1 => by simp [h1] at hb
    omega
  have hlo_lt : S.toNat % 8192 < 4096 := by
    have h1 := Nat.mod_mul_right_div_self S.toNat 4096 2
    rw [show 4096 * 2 = 8192 by decide] at h1; omega
  have hx_mod : (S.toNat ^^^ 0x11002000) % 8192 = S.toNat % 8192 := by
    rw [show (8192 : Nat) = 2 ^ 13 by decide, Nat.xor_mod_two_pow,
      show 0x11002000 % 2 ^ 13 = 0 by decide, Nat.xor_zero]
  have hx_div : (S.toNat ^^^ 0x11002000) / 8192 = S.toNat / 8192 ^^^ 34817 := by
    rw [show (8192 : Nat) = 2 ^ 13 by decide, Nat.xor_div_two_pow]
  have hx_lt : (S.toNat ^^^ 0x11002000) < 2 ^ 32 := by
    have := (S ^^^ smallSigma0 msb).isLt; rwa [BitVec.toNat_xor, hM] at this
  have hL_lt : 1 + (S.toNat ^^^ 0x11002000) < 2 ^ 32 := by
    have := (Nat.mod_add_div (S.toNat ^^^ 0x11002000) 8192).symm; omega
  have hR_lt : 1 + S.toNat < 2 ^ 32 := by
    have := (Nat.mod_add_div S.toNat 8192).symm; omega
  rw [BitVec.toNat_add, BitVec.toNat_xor, BitVec.toNat_xor, BitVec.toNat_add, hM,
    show (1#32 : Word).toNat = 1 by decide, Nat.mod_eq_of_lt hL_lt, Nat.mod_eq_of_lt hR_lt]
  have h2_mod : ((1 + S.toNat) ^^^ 0x11002000) % 8192 = 1 + S.toNat % 8192 := by
    rw [show (8192 : Nat) = 2 ^ 13 by decide, Nat.xor_mod_two_pow,
      show 0x11002000 % 2 ^ 13 = 0 by decide, Nat.xor_zero]; omega
  have h2_div : ((1 + S.toNat) ^^^ 0x11002000) / 8192 = S.toNat / 8192 ^^^ 34817 := by
    rw [show (8192 : Nat) = 2 ^ 13 by decide, Nat.xor_div_two_pow,
      show (1 + S.toNat) / 2 ^ 13 = S.toNat / 8192 by omega]
  have hA := (Nat.mod_add_div (1 + (S.toNat ^^^ 0x11002000)) 8192).symm
  have hB := (Nat.mod_add_div ((1 + S.toNat) ^^^ 0x11002000) 8192).symm
  omega

private theorem add_smallSigma0_msb_eq_xor (r S : Word)
    (hr : r = 0#32 ∨ r = 1#32 ∨ r = msb ∨ r = 1#32 + msb)
    (h12 : S.getLsbD 12 = false) :
    r + (S ^^^ smallSigma0 msb) = (r + S) ^^^ smallSigma0 msb := by
  rcases hr with rfl | rfl | rfl | rfl
  · simp only [BitVec.zero_add]
  · exact add_one_xor_smallSigma0_msb S h12
  · rw [BitVec.add_comm, add_msb_eq_xor, BitVec.add_comm msb S, add_msb_eq_xor]; ac_rfl
  · have h1 : (1#32 + msb) + (S ^^^ smallSigma0 msb) = (1#32 + (S ^^^ smallSigma0 msb)) ^^^ msb := by
      rw [← add_msb_eq_xor]; ac_rfl
    have h2 : (1#32 + msb) + S = (1#32 + S) ^^^ msb := by rw [← add_msb_eq_xor]; ac_rfl
    rw [h1, h2, add_one_xor_smallSigma0_msb S h12]; ac_rfl

private theorem double_xor_bit30 (u : Word) :
    (u ^^^ 0x40000000#32) + (u ^^^ 0x40000000#32) = (u + u) ^^^ msb := by
  apply BitVec.eq_of_toNat_eq
  have hult : u.toNat < 2 ^ 32 := u.isLt
  rw [← add_msb_eq_xor, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_xor,
    show (0x40000000#32 : Word).toNat = 2 ^ 30 by decide, show msb.toNat = 2 ^ 31 by decide]
  have hx_mod : (u.toNat ^^^ 2 ^ 30) % 2 ^ 30 = u.toNat % 2 ^ 30 := by
    rw [Nat.xor_mod_two_pow]; simp
  have hx_div : (u.toNat ^^^ 2 ^ 30) / 2 ^ 30 = (u.toNat / 2 ^ 30) ^^^ 1 := by
    rw [Nat.xor_div_two_pow, Nat.div_self (by decide)]
  have hq : u.toNat / 2 ^ 30 = 0 ∨ u.toNat / 2 ^ 30 = 1 ∨
      u.toNat / 2 ^ 30 = 2 ∨ u.toNat / 2 ^ 30 = 3 := by omega
  have hs1 := (Nat.mod_add_div u.toNat (2 ^ 30)).symm
  have hs2 := (Nat.mod_add_div (u.toNat ^^^ 2 ^ 30) (2 ^ 30)).symm
  rw [hx_mod, hx_div] at hs2
  rcases hq with h | h | h | h
  · rw [h] at hs1 hs2; rw [show (0 : Nat) ^^^ 1 = 1 by decide] at hs2; omega
  · rw [h] at hs1 hs2; rw [show (1 : Nat) ^^^ 1 = 0 by decide] at hs2; omega
  · rw [h] at hs1 hs2; rw [show (2 : Nat) ^^^ 1 = 3 by decide] at hs2; omega
  · rw [h] at hs1 hs2; rw [show (3 : Nat) ^^^ 1 = 2 by decide] at hs2; omega

private theorem sub_double_ushr1 (C : Word) :
    C - ((C >>> 1) + (C >>> 1)) = 0#32 ∨ C - ((C >>> 1) + (C >>> 1)) = 1#32 := by
  have hC : C.toNat < 2 ^ 32 := C.isLt
  have h2 : ((C >>> 1) + (C >>> 1)).toNat = 2 * (C.toNat / 2) := by
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  by_cases hmod : C.toNat % 2 = 0
  · left; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, h2]; simp; omega
  · right; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, h2]; simp; omega

private theorem d16_exact_xor_witness (C : Word) :
    ∃ u : Word, C - (u + u) + smallSigma0 (u ^^^ msb) =
      (C - (u + u) + smallSigma0 u) ^^^ smallSigma0 msb := by
  let u0 := C >>> 1
  by_cases h12 : (smallSigma0 u0).getLsbD 12 = false
  · refine ⟨u0, ?_⟩; rw [smallSigma0_xor]
    rcases sub_double_ushr1 C with h0 | h1
    · exact add_smallSigma0_msb_eq_xor _ _ (Or.inl h0) h12
    · exact add_smallSigma0_msb_eq_xor _ _ (Or.inr (Or.inl h1)) h12
  · let u1 := u0 ^^^ 0x40000000#32
    have h12' : (smallSigma0 u1).getLsbD 12 = false := by
      rw [show smallSigma0 u1 = smallSigma0 u0 ^^^ smallSigma0 0x40000000#32 from smallSigma0_xor _ _,
        BitVec.getLsbD_xor, show (smallSigma0 0x40000000#32).getLsbD 12 = true by decide]
      cases hb : (smallSigma0 u0).getLsbD 12
      · exact absurd hb h12
      · rfl
    have hsub : C - (u1 + u1) = (C - (u0 + u0)) + msb := by
      rw [double_xor_bit30 u0, ← add_msb_eq_xor]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, neg_msb]; ac_rfl
    refine ⟨u1, ?_⟩; rw [smallSigma0_xor]
    rcases sub_double_ushr1 C with h0 | h1
    · rw [h0, BitVec.zero_add] at hsub
      exact add_smallSigma0_msb_eq_xor _ _ (Or.inr (Or.inr (Or.inl hsub))) h12'
    · rw [h1] at hsub
      exact add_smallSigma0_msb_eq_xor _ _ (Or.inr (Or.inr (Or.inr hsub))) h12'

private theorem double_xor_msb (u : Word) : (u ^^^ msb) + (u ^^^ msb) = u + u := by
  rw [← add_msb_eq_xor]
  calc (u + msb) + (u + msb) = (u + u) + (msb + msb) := by ac_rfl
    _ = u + u := by rw [show msb + msb = 0#32 by decide, BitVec.add_zero]

/-! ### Family D, `i = 16` (`(a2, a3)`): Solves `E16`, Universally Breaks `E17` (Zero Pins!) -/

def edit23 (u : Unfrozen20) (x y : Word) : Unfrozen20 := { u with a2 := x, a3 := y }

def qFamily16 (u : Unfrozen20) (v x : Word) : Unfrozen20 :=
  edit23 u x (qCurve ((edit23 u 0#32 0#32).w 1) v x)

theorem q0_16_e16_constant (u : Unfrozen20) (v x : Word) (h45 : u.a4 = u.a5)
    (he : u.a5 + (u.a9 - temp2 u.a8 u.a7 u.a6) = 0#32) :
    (qFamily16 u v x).localRes 16 =
      (edit23 u 0#32 0#32).localRes 16 + smallSigma0 ((edit23 u 0#32 0#32).w 1) + v := by
  have he16 : (qFamily16 u v x).localRes 16 =
      u.w 16 - (smallSigma1 (u.w 14) + (qFamily16 u v x).w 9 + smallSigma0 ((qFamily16 u v x).w 1) + u.w 0) := rfl
  have he16_0 : (edit23 u 0#32 0#32).localRes 16 =
      u.w 16 - (smallSigma1 (u.w 14) + (edit23 u 0#32 0#32).w 9 + smallSigma0 ((edit23 u 0#32 0#32).w 1) + u.w 0) := rfl
  have hw1 : (qFamily16 u v x).w 1 = x + (edit23 u 0#32 0#32).w 1 := by
    rw [show (qFamily16 u v x).w 1 = impliedWord (u.coeff 1) (streamHistory u.obs 1) x from rfl,
      impliedWord_next_add_d, BitVec.add_comm]; rfl
  have hw9 : (qFamily16 u v x).w 9 = (edit23 u 0#32 0#32).w 9 - x - qCurve ((edit23 u 0#32 0#32).w 1) v x := by
    rw [show (qFamily16 u v x).w 9 = impliedWord (u.coeff 9)
        ⟨u.a9, u.a8, u.a7, u.a6, u.a5, u.a4, qCurve ((edit23 u 0#32 0#32).w 1) v x, x⟩ u.a10 from rfl,
      impliedWord_linear_d6_neg (u.coeff 9) ⟨u.a9, u.a8, u.a7, u.a6, u.a5, u.a4, 0#32, x⟩ u.a10 _ he h45.symm]
    exact congrArg (· - _) (impliedWord_oldest (u.coeff 9)
      ⟨u.a9, u.a8, u.a7, u.a6, u.a5, u.a4, 0#32, 0#32⟩ u.a10 x)
  rw [he16, he16_0, hw9, hw1, q0_cancel_alg]

/-- **Family D at `i = 16` (`(a2, a3)`) — Universal `E17` Non-Constancy (Zero Pins!)**. -/
theorem q0_16_e17_not_constant (u : Unfrozen20) (v : Word) :
    ∃ x, (qFamily16 u v x).localRes 17 ≠ (qFamily16 u v 0#32).localRes 17 := by
  apply Classical.byContradiction; intro hall
  have hconst : ∀ x, (qFamily16 u v x).localRes 17 = (qFamily16 u v 0#32).localRes 17 :=
    fun x => Classical.not_not.mp (fun hne => hall ⟨x, hne⟩)
  let b1 := (edit23 u 0#32 0#32).w 1
  let C := u.w 17 - smallSigma1 (u.w 15) - (edit23 u 0#32 0#32).w 10 + v + b1 -
    (qFamily16 u v 0#32).localRes 17
  have hs0_eq (x : Word) :
      smallSigma0 ((qFamily16 u v x).w 2) = C - ((x + b1) + (x + b1)) + smallSigma0 (x + b1) := by
    have he := hconst x
    have hf : (qFamily16 u v x).localRes 17 =
        u.w 17 - (smallSigma1 (u.w 15) + (qFamily16 u v x).w 10 +
          smallSigma0 ((qFamily16 u v x).w 2) + (qFamily16 u v x).w 1) := rfl
    have hw10 : (qFamily16 u v x).w 10 = (edit23 u 0#32 0#32).w 10 - qCurve b1 v x :=
      impliedWord_oldest (u.coeff 10) (streamHistory (edit23 u 0#32 0#32).obs 10) u.a11 (qCurve b1 v x)
    have hw1 : (qFamily16 u v x).w 1 = x + b1 := by
      rw [show (qFamily16 u v x).w 1 = impliedWord (u.coeff 1) (streamHistory u.obs 1) x from rfl,
        impliedWord_next_add_d, BitVec.add_comm]; rfl
    rw [hf, hw10, hw1] at he
    have h1 := congrArg (fun z => u.w 17 - z - smallSigma1 (u.w 15) -
      ((edit23 u 0#32 0#32).w 10 - qCurve b1 v x) - (x + b1)) he
    have hL (A B C1 D E : Word) : A - (A - (B + C1 + D + E)) - B - C1 - E = D := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc A + (-A + (B + C1 + D + E)) + -B + -C1 + -E = (A + -A) + (B + -B) + (C1 + -C1) + (E + -E) + D := by ac_rfl
        _ = D := by simp only [BitVec.add_right_neg, BitVec.zero_add]
    rw [hL] at h1; rw [h1]
    simp only [C, qCurve, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc u.w 17 + -(qFamily16 u v 0#32).localRes 17 + -smallSigma1 (u.w 15) + (-(edit23 u 0#32 0#32).w 10 + (smallSigma0 (x + b1) + -x + v)) + (-x + -b1)
        = (b1 + -b1) + (u.w 17 + -(qFamily16 u v 0#32).localRes 17 + -smallSigma1 (u.w 15) + (-(edit23 u 0#32 0#32).w 10 + (smallSigma0 (x + b1) + -x + v)) + (-x + -b1)) := by
            rw [BitVec.add_right_neg, BitVec.zero_add]
      _ = _ := by ac_rfl
  obtain ⟨w, hw⟩ := d16_exact_xor_witness C
  let x := w - b1
  have hxb : x + b1 = w := BitVec.sub_add_cancel w b1
  have hxbm : (x ^^^ msb) + b1 = w ^^^ msb := by rw [xor_msb_add_d, hxb]
  have hs0_1 := hs0_eq x; have hs0_2 := hs0_eq (x ^^^ msb)
  rw [hxb] at hs0_1; rw [hxbm, double_xor_msb, hw, ← hs0_1, ← smallSigma0_xor] at hs0_2
  have hw2_eq : (qFamily16 u v (x ^^^ msb)).w 2 = (qFamily16 u v x).w 2 ^^^ msb := by
    have := congrArg smallSigma0Inv hs0_2; rwa [inv_smallSigma0, inv_smallSigma0] at this
  have hbit6_eq : ((qFamily16 u v (x ^^^ msb)).w 2).getLsbD 6 = ((qFamily16 u v x).w 2).getLsbD 6 := by
    rw [hw2_eq, BitVec.getLsbD_xor, msb_getLsbD 6 (by omega), Bool.xor_false]
  have hq7 : (qCurve b1 v (x ^^^ msb)).setWidth 7 = (qCurve b1 v x).setWidth 7 := by
    have hsub := sub_flip_preserve_left (k := 13) (by decide) (smallSigma0_xor_msb_flip13 (x + b1)).1
      (smallSigma0_xor_msb_flip13 (x + b1)).2 (setWidth_xor_msb x 14 (by decide))
    exact setWidth_le_of_setWidth (by omega : 7 ≤ 13) (by
      simpa only [qCurve, xor_msb_add_d] using (add_flip_preserve (k := 13) (by decide) hsub.1 hsub.2 (rfl : v.setWidth 14 = _)).1)
  have hd0 := impliedWord_msb_d0_flip6 (u.coeff 2) (streamHistory (edit23 u x 0#32).obs 2) 0#32
  have hw2_decomp (z : Word) : (qFamily16 u v z).w 2 =
      qCurve b1 v z + impliedWord (u.coeff 2) (streamHistory (edit23 u z 0#32).obs 2) 0#32 := by
    rw [show (qFamily16 u v z).w 2 = impliedWord (u.coeff 2) (streamHistory (edit23 u z 0#32).obs 2) (qCurve b1 v z) from rfl,
      impliedWord_next_add_d, BitVec.add_comm]
  have hhist : streamHistory (edit23 u (x ^^^ msb) 0#32).obs 2 =
      { streamHistory (edit23 u x 0#32).obs 2 with x0 := (streamHistory (edit23 u x 0#32).obs 2).x0 ^^^ msb } := rfl
  have hbit6_fl : ((qFamily16 u v (x ^^^ msb)).w 2).getLsbD 6 = !((qFamily16 u v x).w 2).getLsbD 6 := by
    rw [hw2_decomp (x ^^^ msb), hw2_decomp x, hhist]
    simpa only [BitVec.add_comm] using (add_flip_preserve (k := 6) (by omega) hd0.1 hd0.2 hq7).2
  rw [hbit6_eq] at hbit6_fl; cases ((qFamily16 u v x).w 2).getLsbD 6 <;> simp at hbit6_fl

theorem q0_16_cannot_solve_all_four (u : Unfrozen20) (v : Word) :
    ¬∀ x, (qFamily16 u v x).localRes 16 = 0#32 ∧ (qFamily16 u v x).localRes 17 = 0#32 ∧
      (qFamily16 u v x).localRes 18 = 0#32 ∧ (qFamily16 u v x).localRes 19 = 0#32 :=
  fun h => (q0_16_e17_not_constant u v).elim fun x hx => hx ((h x).2.1.trans (h 0#32).2.1.symm)

/-! ### Family D, `i = 18` (`(a4, a5)`) and `i = 19` (`(a5, a6)`): Universal Previous-Equation Breaks -/

private theorem impliedWord_prev_form (k x0 x1 x2 x3 x4 y x x7 nxt : Word) (h34 : x4 = x3) :
    impliedWord k ⟨x0, x1, x2, x3, x4, y, x, x7⟩ nxt =
      (nxt - temp2 x0 x1 x2 - x7 - x3 + bigSigma0 x3 - bigSigma1 (x3 + (x0 - temp2 x1 x2 x3)) - k) +
      majority x3 y x - choose (x3 + (x0 - temp2 x1 x2 x3))
        (y + (x1 - (bigSigma0 x2 + x3))) (x + (x2 - (bigSigma0 x3 + x3))) := by
  simp only [impliedWord, temp1Base, stateOf, h34, temp2, majority_left_d, majority_right_d]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

def edit45 (u : Unfrozen20) (x y : Word) : Unfrozen20 := { u with a4 := x, a5 := y }
def edit56 (u : Unfrozen20) (x y : Word) : Unfrozen20 := { u with a5 := x, a6 := y }
def qFamily18 (u : Unfrozen20) (v x : Word) : Unfrozen20 := edit45 u x (qCurve ((edit45 u 0#32 0#32).w 3) v x)
def qFamily19 (u : Unfrozen20) (v x : Word) : Unfrozen20 := edit56 u x (qCurve ((edit56 u 0#32 0#32).w 4) v x)

theorem q0_18_e18_constant (u : Unfrozen20) (v x : Word) (h67 : u.a6 = u.a7)
    (he : u.a7 + (u.a11 - temp2 u.a10 u.a9 u.a8) = 0#32) :
    (qFamily18 u v x).localRes 18 = (edit45 u 0#32 0#32).localRes 18 + smallSigma0 ((edit45 u 0#32 0#32).w 3) + v := by
  have he18 : (qFamily18 u v x).localRes 18 = u.w 18 - (smallSigma1 (u.w 16) + (qFamily18 u v x).w 11 + smallSigma0 ((qFamily18 u v x).w 3) + u.w 2) := rfl
  have he18_0 : (edit45 u 0#32 0#32).localRes 18 = u.w 18 - (smallSigma1 (u.w 16) + (edit45 u 0#32 0#32).w 11 + smallSigma0 ((edit45 u 0#32 0#32).w 3) + u.w 2) := rfl
  have hw3 : (qFamily18 u v x).w 3 = x + (edit45 u 0#32 0#32).w 3 := by
    rw [show (qFamily18 u v x).w 3 = impliedWord (u.coeff 3) (streamHistory u.obs 3) x from rfl, impliedWord_next_add_d, BitVec.add_comm]; rfl
  have hw11 : (qFamily18 u v x).w 11 = (edit45 u 0#32 0#32).w 11 - x - qCurve ((edit45 u 0#32 0#32).w 3) v x := by
    rw [show (qFamily18 u v x).w 11 = impliedWord (u.coeff 11) ⟨u.a11, u.a10, u.a9, u.a8, u.a7, u.a6, qCurve ((edit45 u 0#32 0#32).w 3) v x, x⟩ u.a12 from rfl,
      impliedWord_linear_d6_neg (u.coeff 11) ⟨u.a11, u.a10, u.a9, u.a8, u.a7, u.a6, 0#32, x⟩ u.a12 _ he h67.symm]
    exact congrArg (· - _) (impliedWord_oldest (u.coeff 11) ⟨u.a11, u.a10, u.a9, u.a8, u.a7, u.a6, 0#32, 0#32⟩ u.a12 x)
  rw [he18, he18_0, hw11, hw3, q0_cancel_alg]

theorem q0_18_e17_not_constant (u : Unfrozen20) (v : Word) (h67 : u.a6 = u.a7) :
    ∃ x, (qFamily18 u v (x ^^^ msb)).localRes 17 ≠ (qFamily18 u v x).localRes 17 := by
  have hw10 (a b : Word) : (edit45 u a b).w 10 =
      (u.a11 - temp2 u.a10 u.a9 u.a8 - u.a3 - u.a7 + bigSigma0 u.a7 - bigSigma1 (u.a7 + (u.a10 - temp2 u.a9 u.a8 u.a7)) - u.coeff 10) +
      majority u.a7 b a - choose (u.a7 + (u.a10 - temp2 u.a9 u.a8 u.a7)) (b + (u.a9 - (bigSigma0 u.a8 + u.a7))) (a + (u.a8 - (bigSigma0 u.a7 + u.a7))) :=
    impliedWord_prev_form (u.coeff 10) u.a10 u.a9 u.a8 u.a7 u.a6 b a u.a3 u.a11 h67
  have h10 : ∃ x, (qFamily18 u v (x ^^^ msb)).w 10 ≠ (qFamily18 u v x).w 10 := by
    simpa only [qFamily18, hw10, previousWord] using q0_curve_breaks_previousWord _ u.a7 _ _ _ ((edit45 u 0#32 0#32).w 3) v
  have he17 (a b : Word) : (edit45 u a b).localRes 17 = u.w 17 - (smallSigma1 (u.w 15) + (edit45 u a b).w 10 + smallSigma0 (u.w 2) + u.w 1) := rfl
  refine h10.imp fun x hx heq => hx ?_
  simpa only [qFamily18, he17, BitVec.sub_right_inj, BitVec.add_left_inj, BitVec.add_right_inj] using heq

theorem q0_18_cannot_solve_all_four (u : Unfrozen20) (v : Word) (h67 : u.a6 = u.a7) :
    ¬∀ x, (qFamily18 u v x).localRes 16 = 0#32 ∧ (qFamily18 u v x).localRes 17 = 0#32 ∧
      (qFamily18 u v x).localRes 18 = 0#32 ∧ (qFamily18 u v x).localRes 19 = 0#32 :=
  fun h => (q0_18_e17_not_constant u v h67).elim fun _ hx => hx ((h _).2.1.trans (h _).2.1.symm)

theorem q0_19_e19_constant (u : Unfrozen20) (v x : Word) (h78 : u.a7 = u.a8)
    (he : u.a8 + (u.a12 - temp2 u.a11 u.a10 u.a9) = 0#32) :
    (qFamily19 u v x).localRes 19 = (edit56 u 0#32 0#32).localRes 19 + smallSigma0 ((edit56 u 0#32 0#32).w 4) + v := by
  have he19 : (qFamily19 u v x).localRes 19 = u.w 19 - (smallSigma1 (u.w 17) + (qFamily19 u v x).w 12 + smallSigma0 ((qFamily19 u v x).w 4) + u.w 3) := rfl
  have he19_0 : (edit56 u 0#32 0#32).localRes 19 = u.w 19 - (smallSigma1 (u.w 17) + (edit56 u 0#32 0#32).w 12 + smallSigma0 ((edit56 u 0#32 0#32).w 4) + u.w 3) := rfl
  have hw4 : (qFamily19 u v x).w 4 = x + (edit56 u 0#32 0#32).w 4 := by
    rw [show (qFamily19 u v x).w 4 = impliedWord (u.coeff 4) (streamHistory u.obs 4) x from rfl, impliedWord_next_add_d, BitVec.add_comm]; rfl
  have hw12 : (qFamily19 u v x).w 12 = (edit56 u 0#32 0#32).w 12 - x - qCurve ((edit56 u 0#32 0#32).w 4) v x := by
    rw [show (qFamily19 u v x).w 12 = impliedWord (u.coeff 12) ⟨u.a12, u.a11, u.a10, u.a9, u.a8, u.a7, qCurve ((edit56 u 0#32 0#32).w 4) v x, x⟩ (historyOf u.target).x7 from rfl,
      impliedWord_linear_d6_neg (u.coeff 12) ⟨u.a12, u.a11, u.a10, u.a9, u.a8, u.a7, 0#32, x⟩ (historyOf u.target).x7 _ he h78.symm]
    exact congrArg (· - _) (impliedWord_oldest (u.coeff 12) ⟨u.a12, u.a11, u.a10, u.a9, u.a8, u.a7, 0#32, 0#32⟩ (historyOf u.target).x7 x)
  rw [he19, he19_0, hw12, hw4, q0_cancel_alg]

theorem q0_19_e18_not_constant (u : Unfrozen20) (v : Word) (h78 : u.a7 = u.a8) :
    ∃ x, (qFamily19 u v (x ^^^ msb)).localRes 18 ≠ (qFamily19 u v x).localRes 18 := by
  have hw11 (a b : Word) : (edit56 u a b).w 11 =
      (u.a12 - temp2 u.a11 u.a10 u.a9 - u.a4 - u.a8 + bigSigma0 u.a8 - bigSigma1 (u.a8 + (u.a11 - temp2 u.a10 u.a9 u.a8)) - u.coeff 11) +
      majority u.a8 b a - choose (u.a8 + (u.a11 - temp2 u.a10 u.a9 u.a8)) (b + (u.a10 - (bigSigma0 u.a9 + u.a8))) (a + (u.a9 - (bigSigma0 u.a8 + u.a8))) :=
    impliedWord_prev_form (u.coeff 11) u.a11 u.a10 u.a9 u.a8 u.a7 b a u.a4 u.a12 h78
  have h11 : ∃ x, (qFamily19 u v (x ^^^ msb)).w 11 ≠ (qFamily19 u v x).w 11 := by
    simpa only [qFamily19, hw11, previousWord] using q0_curve_breaks_previousWord _ u.a8 _ _ _ ((edit56 u 0#32 0#32).w 4) v
  have he18 (a b : Word) : (edit56 u a b).localRes 18 = u.w 18 - (smallSigma1 (u.w 16) + (edit56 u a b).w 11 + smallSigma0 (u.w 3) + u.w 2) := rfl
  refine h11.imp fun x hx heq => hx ?_
  simpa only [qFamily19, he18, BitVec.sub_right_inj, BitVec.add_left_inj, BitVec.add_right_inj] using heq

theorem q0_19_cannot_solve_all_four (u : Unfrozen20) (v : Word) (h78 : u.a7 = u.a8) :
    ¬∀ x, (qFamily19 u v x).localRes 16 = 0#32 ∧ (qFamily19 u v x).localRes 17 = 0#32 ∧
      (qFamily19 u v x).localRes 18 = 0#32 ∧ (qFamily19 u v x).localRes 19 = 0#32 :=
  fun h => (q0_19_e18_not_constant u v h78).elim fun _ hx => hx ((h _).2.2.1.trans (h _).2.2.1.symm)

/-- **Complete Closure of ALL 4 Shifts of `crossword_q0_via_a_im6` on Fixed-IV Round 20**. -/
theorem q0_all_four_shifts_cannot_solve_all_four (u : Unfrozen20) (v : Word) :
    (¬∀ x, (qFamily16 u v x).localRes 16 = 0#32 ∧ (qFamily16 u v x).localRes 17 = 0#32 ∧
        (qFamily16 u v x).localRes 18 = 0#32 ∧ (qFamily16 u v x).localRes 19 = 0#32) ∧
    (u.a5 = u.a6 → ¬∀ x, (qFamily u v x).localRes 16 = 0#32 ∧ (qFamily u v x).localRes 17 = 0#32 ∧
        (qFamily u v x).localRes 18 = 0#32 ∧ (qFamily u v x).localRes 19 = 0#32) ∧
    (u.a6 = u.a7 → ¬∀ x, (qFamily18 u v x).localRes 16 = 0#32 ∧ (qFamily18 u v x).localRes 17 = 0#32 ∧
        (qFamily18 u v x).localRes 18 = 0#32 ∧ (qFamily18 u v x).localRes 19 = 0#32) ∧
    (u.a7 = u.a8 → ¬∀ x, (qFamily19 u v x).localRes 16 = 0#32 ∧ (qFamily19 u v x).localRes 17 = 0#32 ∧
        (qFamily19 u v x).localRes 18 = 0#32 ∧ (qFamily19 u v x).localRes 19 = 0#32) :=
  ⟨q0_16_cannot_solve_all_four u v, q0_curve_cannot_solve_all_four u v,
   q0_18_cannot_solve_all_four u v, q0_19_cannot_solve_all_four u v⟩

end WordRecurrences.StepLeanFirstR20CrosswordAudit
