import StepLeanFirstR20HigherCurves

/-!
# Fixed-IV Round-20 Sub-Word `E17` Decoupling Audit & 23-Edge Universal Coupling Barrier (`k=3 ⇒ ≥3`, `k=4 ⇒ ≥6`)

Pure `BitVec 32` Lean-First proofs on exact `LinearA6_20` and `Unfrozen20` definitions
(zero Python/C scans, zero surrogate tables, zero `sorry`, zero `bv_decide`, zero `Lean.ofReduceBool`,
strictly `[propext, Classical.choice, Quot.sound]`):

1. **Section 1 (Angle 1 — Complete Sub-Word `lowEq k` / `hiEq k` Audit of `E17` in `LinearA6_20`)**:
   - **Positive (`linearA6_e17_lowEq_sep_of_e10_allOnes_a4_lowEq`)**: On the full `e10 = 0xffffffff`
     slice (`a6 = a6Kill c a10`), pinning ONLY the low `k` bits of `a4 = c` (`lowEq k a4 c`)
     DOES achieve exact `k`-bit additive separation of `E17` (for any `k ≤ 32`). However, for fixed
     `c`, `|L| = 2^(96 - k) ≥ 2^64` and `|R| = 2^32`, so this slice cannot beat `2^32`.
   - **Negative (`linearA6_e17_partial_e10_not_lowEq_sep`, `linearA6_e17_partial_e10_no_subword_sep_fn`)**:
     Trying to save DOF by pinning only `lowEq k e10 0xffffffff#32` (`1 ≤ k ≤ 31`) DOES kill `g10`
     inside `e10 ||| g10` on bits `0..k-1` (`lowEq_or_allOnes`), YET even with `a4 = c` fully pinned,
     `bigSigma1 e10` leaks unpinned upper bits into `{0, 7}` so `E17` STILL fails `lowEq k`-additive
     separation between `a6` and `a10` for EVERY `1 ≤ k ≤ 31` across ALL `LinearA6_20` instances.
   - **Independent Obstructions**: `bigSigma0 (L - R)` also fails `lowEq k`-additive separation for
     EVERY `1 ≤ k ≤ 31` (`bigSigma0_sub_not_lowEq_sep`), and `hiEq k e10 0xffffffff#32` leaks
     unpinned low bits `{0, 5}` directly into top bits `{26, 31}` of `bigSigma1 e10`
     (`bigSigma1_not_hiEq_determined`).

2. **Section 2 (Angle 2 — Proof-Driven Refutation of `K_5` + 23-Edge Universal Coupling Graph `G23`)**:
   - **Proof-Driven Refutation (`r20_a1_a5_not_universally_coupled`)**: Proves that `{a1..a5}` is
     NOT a universal `K_5` — for EVERY `coeff`, `initial`, and `target` (zero boundary pins),
     setting `a3 = a2 = ~~~initial.a` and `e4 = 0xffffffff` kills `a1` (`d = 3`) in `W[4]`,
     achieving exact `AddSep4 u ⟨0,_⟩ ⟨4,_⟩` across all 4 equations `{E16..E19}`.
   - **Four New Universal `BitVec 32` Engines (Zero Pins)**:
     - `(d=6, d=0)` exact-1 coupling (`impliedWord_mixedDiff2_d6_d0_ne_zero`) → 4 new edges
       `(a3,a9), (a4,a10), (a5,a11), (a6,a12)`.
     - `(d=5, d=0)` exact-{1,2} coupling (`impliedWord_mixedDiff2_d5_d0_ne_zero`) → 4 new edges
       `(a4,a9), (a5,a10), (a6,a11), (a7,a12)`.
     - `(d=5, d=6)` unconditional bit-0 coupling (`impliedWord_mixedDiff2_d5_d6_bit0_ne_zero`) →
       2 new edges `(a5,a6), (a6,a7)`.
     - `(d=4, d=3)` bit-7/bit-9 coupling (`impliedWord_mixedDiff2_d4_d3_ne_zero`) → 2 new edges
       `(a7,a8), (a8,a9)`.
   - Combined with the 11 Hamiltonian edges from `StepLeanFirstR20HigherCurves`, these form a
     certified **23-edge universal coupling graph `G23`** on `{a1..a12}` (zero pins, ALL `2^256`
     IVs & targets).

3. **Section 3 (Sharp Vertex-Connectivity & Pinned Wagner 3-Way / 4-Way Cut Barriers)**:
   - **`r20_core9_3connected`**: The 9-word core `{a4..a12}` is universally **3-vertex-connected**
     (any 2 active words in `{a4..a12}` placed in distinct additive groups force `≥ 3` pinned words).
   - **`r20_wagner_3way_needs_3_pins`**: Any 3-way active additive split of `{E16..E19}` requires
     pinning at least **`3` interior words** (sharpening `HigherCurves`'s `≥ 2`).
   - **`r20_wagner_4way_needs_6_pins`**: Any 4-way active additive split of `{E16..E19}`
     (`wagner_4list_r20_sub32` gate) requires pinning at least **`6` of the 12 interior words**
     (doubling `HigherCurves`'s `≥ 3`, leaving `≤ 6` free words total across all 4 lists).
-/

namespace WordRecurrences.StepLeanFirstR20SubwordAnd3Way

open StepLeanFirstFullEq
open StepLeanFirstCompKillKnot
open StepLeanFirstR20Joint
open StepLeanFirstR20CrosswordAudit
open StepLeanFirstR20HigherCurves
open WordRecurrences.Step20CrossSigmaAndLinearA6 (LinearA6_20 a9Free)
open WordRecurrences.Step25ZeroPinFold
  (lowEq lowEq_refl lowEq_iff_mod lowEq_add lowEq_sub lowEq_majority)

/-! ## Section 1: Sub-Word (`lowEq k` / `hiEq k`) Audit of `E17` in `LinearA6_20` -/

private theorem lowEq_symm_s {k : Nat} {x y : Word} (h : lowEq k x y) : lowEq k y x :=
  fun i hi => (h i hi).symm

private theorem lowEq_trans_s {k : Nat} {x y z : Word}
    (hxy : lowEq k x y) (hyz : lowEq k y z) : lowEq k x z :=
  fun i hi => (hxy i hi).trans (hyz i hi)

private theorem lowEq_mono_s {k m : Nat} (hkm : k ≤ m) {x y : Word} (h : lowEq m x y) :
    lowEq k x y :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi hkm)

private theorem lowEq_neg_s {k : Nat} (hk : k ≤ 32) {x y : Word} (h : lowEq k x y) :
    lowEq k (-x) (-y) := by
  simpa only [BitVec.zero_sub] using lowEq_sub hk (lowEq_refl k 0#32) h

/-- Positive partial-bit OR kill: if the low `k` bits of `e` are all `1`, then `e ||| g` is
identically `0xffffffff` on bits `0..k-1` (killing `g` on those `k` bits). -/
theorem lowEq_or_allOnes {k : Nat} (hk : k ≤ 32) {e g : Word} (he : lowEq k e 0xffffffff#32) :
    lowEq k (e ||| g) 0xffffffff#32 := by
  intro i hi
  have hi32 : i < 32 := Nat.lt_of_lt_of_le hi hk
  have hall : ∀ j : Fin 32, (0xffffffff#32 : Word).getLsbD j.val = true := by decide
  simp only [BitVec.getLsbD_or, he i hi, hall ⟨i, hi32⟩, Bool.true_or]

private theorem a6Kill_e10_allOnes (s : LinearA6_20) :
    a6Kill s.c s.a10 + (s.a10 - temp2 s.a9 s.c s.c) = 0xffffffff#32 := by
  change (0xffffffff#32 + temp2 (a9Free s.c) s.c s.c - s.a10) +
    (s.a10 - temp2 (a9Free s.c) s.c s.c) = 0xffffffff#32
  simp only [BitVec.sub_eq_add_neg]
  calc
    0xffffffff#32 + temp2 (a9Free s.c) s.c s.c + -s.a10 +
        (s.a10 + -temp2 (a9Free s.c) s.c s.c)
        = 0xffffffff#32 + (-s.a10 + s.a10) +
            (temp2 (a9Free s.c) s.c s.c + -temp2 (a9Free s.c) s.c s.c) := by ac_rfl
    _ = 0xffffffff#32 := by
        rw [BitVec.add_left_neg, BitVec.add_right_neg, BitVec.add_zero, BitVec.add_zero]

/-- **Positive Sub-Word Separation on the Full `e10 = 0xffffffff` Slice**:
When `a6 = a6Kill s.c s.a10` (`e10 = 0xffffffff#32`), pinning ONLY the low `k` bits of `a4 = s.c`
(`lowEq k a4 s.c`, for any `k ≤ 32`) already separates `E17` additively on bits `0..k-1`.
(Note: for fixed `c`, `|L| = 2^(96 - k) ≥ 2^64` and `|R| = 2^32`, so this alone does not beat `2^32`.) -/
theorem linearA6_e17_lowEq_sep_of_e10_allOnes_a4_lowEq (s : LinearA6_20) (a1 a2 a4 : Word)
    {k : Nat} (hk : k ≤ 32) (ha4 : lowEq k a4 s.c) :
    lowEq k (s.localRes a1 a2 a4 (a6Kill s.c s.a10) 17)
      (g17Slice s.coeff s.target s.c s.a10 - l17Slice s.coeff s.initial s.c a1 a2) := by
  have he10 := a6Kill_e10_allOnes s
  have hor : ∀ z : Word, (0xffffffff#32 : Word) ||| z = 0xffffffff#32 := fun z => by
    change BitVec.allOnes 32 ||| z = BitVec.allOnes 32
    exact BitVec.allOnes_or
  have hw10 : lowEq k (s.w a1 a2 a4 (a6Kill s.c s.a10) 10)
      (s.w a1 a2 s.c (a6Kill s.c s.a10) 10) := by
    rw [linearA6_w10_exact_e10_coupling, linearA6_w10_exact_e10_coupling, he10, hor, hor]
    have hmaj : lowEq k (majority (a6Kill s.c s.a10) (~~~s.c) a4)
        (majority (a6Kill s.c s.a10) (~~~s.c) s.c) :=
      lowEq_majority (lowEq_refl k _) (lowEq_refl k _) ha4
    have ht2 : lowEq k (temp2 (a6Kill s.c s.a10) (~~~s.c) a4)
        (temp2 (a6Kill s.c s.a10) (~~~s.c) s.c) :=
      lowEq_add hk (lowEq_refl k _) hmaj
    exact lowEq_sub hk (lowEq_refl k _)
      (lowEq_add hk
        (lowEq_add hk (lowEq_refl k _) (lowEq_sub hk (lowEq_refl k _) ht2))
        (lowEq_refl k _))
  rw [← linearA6_e17_4eq_full_sep_on_slice s a1 a2]
  change lowEq k
    (s.w a1 a2 a4 (a6Kill s.c s.a10) 17 -
      (smallSigma1 (s.w a1 a2 a4 (a6Kill s.c s.a10) 15) +
        s.w a1 a2 a4 (a6Kill s.c s.a10) 10 +
        smallSigma0 (s.w a1 a2 a4 (a6Kill s.c s.a10) 2) +
        s.w a1 a2 a4 (a6Kill s.c s.a10) 1))
    (s.w a1 a2 s.c (a6Kill s.c s.a10) 17 -
      (smallSigma1 (s.w a1 a2 s.c (a6Kill s.c s.a10) 15) +
        s.w a1 a2 s.c (a6Kill s.c s.a10) 10 +
        smallSigma0 (s.w a1 a2 s.c (a6Kill s.c s.a10) 2) +
        s.w a1 a2 s.c (a6Kill s.c s.a10) 1))
  have hw17 : s.w a1 a2 a4 (a6Kill s.c s.a10) 17 = s.w a1 a2 s.c (a6Kill s.c s.a10) 17 := rfl
  have hw15 : s.w a1 a2 a4 (a6Kill s.c s.a10) 15 = s.w a1 a2 s.c (a6Kill s.c s.a10) 15 := rfl
  have hw2 : s.w a1 a2 a4 (a6Kill s.c s.a10) 2 = s.w a1 a2 s.c (a6Kill s.c s.a10) 2 := rfl
  have hw1 : s.w a1 a2 a4 (a6Kill s.c s.a10) 1 = s.w a1 a2 s.c (a6Kill s.c s.a10) 1 := rfl
  rw [hw17, hw15, hw2, hw1]
  exact lowEq_sub hk (lowEq_refl k _)
    (lowEq_add hk
      (lowEq_add hk
        (lowEq_add hk (lowEq_refl k _) hw10)
        (lowEq_refl k _))
      (lowEq_refl k _))

/-- Any function `lowEq k`-additively separable on a 4-corner rectangle has `lowEq k (mixedDiff2 F) 0`. -/
theorem lowEq_mixedDiff2_eq_zero_of_lowEq_add_sep {k : Nat} (hk : k ≤ 32)
    {F : Word → Word → Word} {f g : Word → Word} {u0 u1 v0 v1 : Word}
    (h11 : lowEq k (F u1 v1) (f u1 + g v1))
    (h10 : lowEq k (F u1 v0) (f u1 + g v0))
    (h01 : lowEq k (F u0 v1) (f u0 + g v1))
    (h00 : lowEq k (F u0 v0) (f u0 + g v0)) :
    lowEq k (mixedDiff2 F u0 u1 v0 v1) 0#32 := by
  have hmd : lowEq k (mixedDiff2 F u0 u1 v0 v1)
      (mixedDiff2 (fun u v => f u + g v) u0 u1 v0 v1) :=
    lowEq_add hk (lowEq_sub hk (lowEq_sub hk h11 h10) h01) h00
  have hzero : mixedDiff2 (fun u v => f u + g v) u0 u1 v0 v1 = 0#32 :=
    mixedDiff2_eq_zero_of_add_sep ⟨f, g, fun _ _ => rfl⟩ u0 u1 v0 v1
  rwa [hzero] at hmd

private theorem bigSigma1_delta24_bit0 :
    (bigSigma1 (0xffffffff#32 + 0x01000000#32 + 0x01000000#32) -
      bigSigma1 (0xffffffff#32 + 0x01000000#32) -
      bigSigma1 (0xffffffff#32 + 0x01000000#32) +
      bigSigma1 0xffffffff#32).getLsbD 0 = true := by
  decide

private theorem bigSigma1_delta31_bit7 :
    (bigSigma1 (0xffffffff#32 + 0x80000000#32 + 0x80000000#32) -
      bigSigma1 (0xffffffff#32 + 0x80000000#32) -
      bigSigma1 (0xffffffff#32 + 0x80000000#32) +
      bigSigma1 0xffffffff#32).getLsbD 7 = true := by
  decide

private theorem lowEq_delta24 (k : Nat) (hk : k ≤ 24) : lowEq k 0x01000000#32 0#32 := by
  apply lowEq_mono_s hk
  rw [lowEq_iff_mod]; decide

private theorem lowEq_delta31 (k : Nat) (hk : k ≤ 31) : lowEq k 0x80000000#32 0#32 := by
  apply lowEq_mono_s hk
  rw [lowEq_iff_mod]; decide

/-- For EVERY `1 ≤ k ≤ 31`, `bigSigma1 (x + y)` fails `lowEq k`-additive separation even when all
4 corners satisfy `lowEq k (x + y) 0xffffffff#32`. -/
theorem bigSigma1_partial_e10_mixedDiff2_not_lowEq (k : Nat) (hk1 : 1 ≤ k) (hk31 : k ≤ 31) :
    ∃ Δ : Word, lowEq k Δ 0#32 ∧
      ¬ lowEq k
        (bigSigma1 (0xffffffff#32 + Δ + Δ) - bigSigma1 (0xffffffff#32 + Δ) -
          bigSigma1 (0xffffffff#32 + Δ) + bigSigma1 0xffffffff#32) 0#32 := by
  by_cases hk24 : k ≤ 24
  · refine ⟨0x01000000#32, lowEq_delta24 k hk24, fun h => ?_⟩
    have h0 := h 0 (by omega)
    rw [bigSigma1_delta24_bit0] at h0
    exact Bool.noConfusion h0
  · refine ⟨0x80000000#32, lowEq_delta31 k hk31, fun h => ?_⟩
    have h7 := h 7 (by omega)
    rw [bigSigma1_delta31_bit7] at h7
    exact Bool.noConfusion h7

private theorem mixedDiff2_add_s (F G : Word → Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u v => F u v + G u v) u0 u1 v0 v1 =
      mixedDiff2 F u0 u1 v0 v1 + mixedDiff2 G u0 u1 v0 v1 := by
  simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

private theorem mixedDiff2_sub_s (F G : Word → Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u v => F u v - G u v) u0 u1 v0 v1 =
      mixedDiff2 F u0 u1 v0 v1 - mixedDiff2 G u0 u1 v0 v1 := by
  simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

private theorem mixedDiff2_left_only_s (f : Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u _ => f u) u0 u1 v0 v1 = 0#32 :=
  mixedDiff2_eq_zero_of_add_sep ⟨f, fun _ => 0#32, fun u _ => (BitVec.add_zero (f u)).symm⟩ ..

private theorem mixedDiff2_right_only_s (g : Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun _ v => g v) u0 u1 v0 v1 = 0#32 :=
  mixedDiff2_eq_zero_of_add_sep ⟨fun _ => 0#32, g, fun _ v => (BitVec.zero_add (g v)).symm⟩ ..

private theorem mixedDiff2_const_s (c u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun _ _ => c) u0 u1 v0 v1 = 0#32 :=
  mixedDiff2_left_only_s (fun _ => c) ..

/-- **Universal Sub-Word Obstruction on `LinearA6_20` (`E17`, Partial `e10`)**:
For EVERY `s : LinearA6_20`, ALL `a1, a2 : Word`, and EVERY `1 ≤ k ≤ 31`, EVEN WITH `a4 = s.c`
fully pinned (32 bits) AND `lowEq k e10 0xffffffff#32` holding on ALL 4 corners (killing `g10` on
bits `0..k-1`), the `E17` residual still has nonzero low-`k` mixed second difference between `a6`
and `a10`. -/
theorem linearA6_e17_partial_e10_not_lowEq_sep (s : LinearA6_20) (a1 a2 : Word)
    (k : Nat) (hk1 : 1 ≤ k) (hk31 : k ≤ 31) :
    let evalE17 (a6 a10 : Word) : Word := ({ s with a10 := a10 } : LinearA6_20).localRes a1 a2 s.c a6 17
    let e10Fn (a6 a10 : Word) : Word := a6 + (a10 - temp2 s.a9 s.c s.c)
    ∃ a6_0 a6_1 a10_0 a10_1 : Word,
      lowEq k (e10Fn a6_0 a10_0) 0xffffffff#32 ∧
      lowEq k (e10Fn a6_1 a10_0) 0xffffffff#32 ∧
      lowEq k (e10Fn a6_0 a10_1) 0xffffffff#32 ∧
      lowEq k (e10Fn a6_1 a10_1) 0xffffffff#32 ∧
      ¬ lowEq k (mixedDiff2 evalE17 a6_0 a6_1 a10_0 a10_1) 0#32 := by
  intro evalE17 e10Fn
  rcases bigSigma1_partial_e10_mixedDiff2_not_lowEq k hk1 hk31 with ⟨Δ, hΔ, hne⟩
  let a6_0 : Word := 0#32
  let a6_1 : Word := Δ
  let a10_0 : Word := 0xffffffff#32 + temp2 s.a9 s.c s.c
  let a10_1 : Word := a10_0 + Δ
  have he00 : e10Fn a6_0 a10_0 = 0xffffffff#32 := by
    simp only [e10Fn, a6_0, a10_0, BitVec.zero_add, BitVec.add_sub_cancel]
  have he10 : e10Fn a6_1 a10_0 = 0xffffffff#32 + Δ := by
    simp only [e10Fn, a6_1, a10_0, BitVec.add_sub_cancel, BitVec.add_comm]
  have he01 : e10Fn a6_0 a10_1 = 0xffffffff#32 + Δ := by
    simp only [e10Fn, a6_0, a10_1, a10_0, BitVec.zero_add, BitVec.sub_eq_add_neg]
    calc 0xffffffff#32 + temp2 s.a9 s.c s.c + Δ + -temp2 s.a9 s.c s.c
        = (temp2 s.a9 s.c s.c + -temp2 s.a9 s.c s.c) + (0xffffffff#32 + Δ) := by ac_rfl
      _ = 0xffffffff#32 + Δ := by rw [BitVec.add_right_neg, BitVec.zero_add]
  have he11 : e10Fn a6_1 a10_1 = 0xffffffff#32 + Δ + Δ := by
    simp only [e10Fn, a6_1, a10_1, a10_0, BitVec.sub_eq_add_neg]
    calc Δ + (0xffffffff#32 + temp2 s.a9 s.c s.c + Δ + -temp2 s.a9 s.c s.c)
        = (temp2 s.a9 s.c s.c + -temp2 s.a9 s.c s.c) + (0xffffffff#32 + Δ + Δ) := by ac_rfl
      _ = 0xffffffff#32 + Δ + Δ := by rw [BitVec.add_right_neg, BitVec.zero_add]
  have hk32 : k ≤ 32 := by omega
  have hlow00 : lowEq k (e10Fn a6_0 a10_0) 0xffffffff#32 := by rw [he00]; exact lowEq_refl k _
  have hlow10 : lowEq k (e10Fn a6_1 a10_0) 0xffffffff#32 := by
    rw [he10]; simpa only [BitVec.add_zero] using lowEq_add hk32 (lowEq_refl k 0xffffffff#32) hΔ
  have hlow01 : lowEq k (e10Fn a6_0 a10_1) 0xffffffff#32 := by
    rw [he01]; simpa only [BitVec.add_zero] using lowEq_add hk32 (lowEq_refl k 0xffffffff#32) hΔ
  have hlow11 : lowEq k (e10Fn a6_1 a10_1) 0xffffffff#32 := by
    rw [he11]; simpa only [BitVec.add_zero] using
      lowEq_add hk32 (lowEq_add hk32 (lowEq_refl k 0xffffffff#32) hΔ) hΔ
  refine ⟨a6_0, a6_1, a10_0, a10_1, hlow00, hlow10, hlow01, hlow11, ?_⟩
  let g10Fn (a6 : Word) : Word := s.c + (s.c - (bigSigma0 s.c + a6))
  have hfun : evalE17 = fun a6 a10 =>
      ((({ s with a10 := a10 } : LinearA6_20).w a1 a2 s.c 0#32 17 -
          smallSigma1 (({ s with a10 := a10 } : LinearA6_20).w a1 a2 s.c 0#32 15) -
          smallSigma0 (s.w a1 a2 s.c 0#32 2) - s.w a1 a2 s.c 0#32 1) +
        (-(0xffffffff#32 - s.c) + (s.c + (s.c - temp2 a6 (~~~s.c) s.c)) + s.coeff 10)) +
      (bigSigma1 (e10Fn a6 a10) + (e10Fn a6 a10 ||| g10Fn a6)) := by
    funext a6 a10
    have he : evalE17 a6 a10 =
        ({ s with a10 := a10 } : LinearA6_20).w a1 a2 s.c 0#32 17 -
          (smallSigma1 (({ s with a10 := a10 } : LinearA6_20).w a1 a2 s.c 0#32 15) +
            ({ s with a10 := a10 } : LinearA6_20).w a1 a2 s.c a6 10 +
            smallSigma0 (s.w a1 a2 s.c 0#32 2) + s.w a1 a2 s.c 0#32 1) := rfl
    have hw10 := linearA6_w10_exact_e10_coupling ({ s with a10 := a10 } : LinearA6_20) a1 a2 s.c a6
    have ha9eq : ({ s with a10 := a10 } : LinearA6_20).a9 = s.a9 := rfl
    rw [he, hw10, ha9eq]
    simp only [e10Fn, g10Fn, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    ac_rfl
  have hmd : mixedDiff2 evalE17 a6_0 a6_1 a10_0 a10_1 =
      mixedDiff2 (fun a6 a10 => bigSigma1 (e10Fn a6 a10)) a6_0 a6_1 a10_0 a10_1 +
      mixedDiff2 (fun a6 a10 => e10Fn a6 a10 ||| g10Fn a6) a6_0 a6_1 a10_0 a10_1 := by
    rw [hfun, mixedDiff2_add_s, mixedDiff2_add_s, mixedDiff2_right_only_s, mixedDiff2_left_only_s,
      BitVec.add_zero, BitVec.zero_add, mixedDiff2_add_s]
  have horZero : lowEq k (mixedDiff2 (fun a6 a10 => e10Fn a6 a10 ||| g10Fn a6) a6_0 a6_1 a10_0 a10_1) 0#32 := by
    have h0 : lowEq k (mixedDiff2 (fun a6 a10 => e10Fn a6 a10 ||| g10Fn a6) a6_0 a6_1 a10_0 a10_1)
        (mixedDiff2 (fun _ _ => (0xffffffff#32 : Word)) a6_0 a6_1 a10_0 a10_1) :=
      lowEq_add hk32
        (lowEq_sub hk32
          (lowEq_sub hk32 (lowEq_or_allOnes hk32 hlow11) (lowEq_or_allOnes hk32 hlow10))
          (lowEq_or_allOnes hk32 hlow01))
        (lowEq_or_allOnes hk32 hlow00)
    rwa [mixedDiff2_const_s] at h0
  intro hzero
  rw [hmd] at hzero
  have hS1zero : lowEq k (mixedDiff2 (fun a6 a10 => bigSigma1 (e10Fn a6 a10)) a6_0 a6_1 a10_0 a10_1) 0#32 := by
    have hsub := lowEq_sub hk32 hzero horZero
    simpa only [BitVec.add_sub_cancel, BitVec.sub_zero] using hsub
  simp only [mixedDiff2, he11, he10, he01, he00] at hS1zero
  exact hne hS1zero

/-- Corollary: NO additive functions `f, g : Word → Word` can separate `E17` modulo `2^k`
(`1 ≤ k ≤ 31`) on the partial-`e10` slice `lowEq k e10 0xffffffff#32` (even with `a4 = c`). -/
theorem linearA6_e17_partial_e10_no_subword_sep_fn (s : LinearA6_20) (a1 a2 : Word)
    (k : Nat) (hk1 : 1 ≤ k) (hk31 : k ≤ 31) :
    ¬ ∃ f g : Word → Word, ∀ a6 a10 : Word,
        lowEq k (a6 + (a10 - temp2 s.a9 s.c s.c)) 0xffffffff#32 →
        lowEq k (({ s with a10 := a10 } : LinearA6_20).localRes a1 a2 s.c a6 17) (f a6 + g a10) := by
  intro ⟨f, g, hfg⟩
  rcases linearA6_e17_partial_e10_not_lowEq_sep s a1 a2 k hk1 hk31 with
    ⟨a6_0, a6_1, a10_0, a10_1, h00, h10, h01, h11, hne⟩
  exact hne (lowEq_mixedDiff2_eq_zero_of_lowEq_add_sep (by omega)
    (hfg a6_1 a10_1 h11) (hfg a6_1 a10_0 h10) (hfg a6_0 a10_1 h01) (hfg a6_0 a10_0 h00))

private theorem bigSigma0_sub_delta21_bit0 :
    (mixedDiff2 (fun L R => bigSigma0 (L - R)) 0#32 0x00200000#32 0#32 0x00200000#32).getLsbD 0 = true := by
  decide

private theorem bigSigma0_sub_delta31_bit10 :
    (mixedDiff2 (fun L R => bigSigma0 (L - R)) 0#32 0x80000000#32 0#32 0x80000000#32).getLsbD 10 = true := by
  decide

/-- Independently, `bigSigma0 (L - R)` (from `a6 = l19 - g19` inside `temp2 a6 (~~~c) a4`) fails
`lowEq k`-additive separation for EVERY `1 ≤ k ≤ 31`. -/
theorem bigSigma0_sub_not_lowEq_sep (k : Nat) (hk1 : 1 ≤ k) (hk31 : k ≤ 31) :
    ∃ Δ : Word, lowEq k Δ 0#32 ∧
      ¬ lowEq k (mixedDiff2 (fun L R => bigSigma0 (L - R)) 0#32 Δ 0#32 Δ) 0#32 := by
  by_cases hk21 : k ≤ 21
  · refine ⟨0x00200000#32, ?_, fun h => ?_⟩
    · apply lowEq_mono_s hk21; rw [lowEq_iff_mod]; decide
    · have h0 := h 0 (by omega)
      rw [bigSigma0_sub_delta21_bit0] at h0
      exact Bool.noConfusion h0
  · refine ⟨0x80000000#32, lowEq_delta31 k hk31, fun h => ?_⟩
    have h10 := h 10 (by omega)
    rw [bigSigma0_sub_delta31_bit10] at h10
    exact Bool.noConfusion h10

/-- Top-`k`-bit agreement predicate (`bits (32 - k) .. 31`). -/
def hiEq (k : Nat) (x y : Word) : Prop :=
  ∀ i : Nat, 32 - k ≤ i → i < 32 → x.getLsbD i = y.getLsbD i

/-- Pinning the top `k` bits of `e` to `1` kills `g` inside `e ||| g` on those top `k` bits. -/
theorem hiEq_or_allOnes {k : Nat} {e g : Word} (he : hiEq k e 0xffffffff#32) :
    hiEq k (e ||| g) 0xffffffff#32 := by
  intro i hlo hhi
  have hall : ∀ j : Fin 32, (0xffffffff#32 : Word).getLsbD j.val = true := by decide
  simp only [BitVec.getLsbD_or, he i hlo hhi, hall ⟨i, hhi⟩, Bool.true_or]

/-- **Top-Bit (`hiEq k`) Leakage Obstruction**: for EVERY `1 ≤ k ≤ 31`, pinning the top `k` bits
of `e10` to `0xffffffff` still leaks unpinned low bits (`bit 5` or `bit 0`) directly into the top
`k` bits (`bit 31` or `bit 26`) of `bigSigma1 e10`. -/
theorem bigSigma1_not_hiEq_determined (k : Nat) (hk1 : 1 ≤ k) (hk31 : k ≤ 31) :
    ∃ e : Word, hiEq k e 0xffffffff#32 ∧ ¬ hiEq k (bigSigma1 e) (bigSigma1 0xffffffff#32) := by
  by_cases hk26 : k ≤ 26
  · refine ⟨0xffffffdf#32, ?_, fun h => ?_⟩
    · intro i hlo hhi
      have hge6 : 6 ≤ i := by omega
      have hall : ∀ j : Fin 32, 6 ≤ j.val → (0xffffffdf#32 : Word).getLsbD j.val = (0xffffffff#32 : Word).getLsbD j.val := by
        decide
      exact hall ⟨i, hhi⟩ hge6
    · have h31 := h 31 (by omega) (by omega)
      exact absurd h31 (by decide)
  · refine ⟨0xfffffffe#32, ?_, fun h => ?_⟩
    · intro i hlo hhi
      have hge1 : 1 ≤ i := by omega
      have hall : ∀ j : Fin 32, 1 ≤ j.val → (0xfffffffe#32 : Word).getLsbD j.val = (0xffffffff#32 : Word).getLsbD j.val := by
        decide
      exact hall ⟨i, hhi⟩ hge1
    · have h26 := h 26 (by omega) (by omega)
      exact absurd h26 (by decide)

/-! ## Section 2: Proof-Driven Refutation of `K_5` & 23-Edge Universal Coupling Graph `G23` -/

/-! ### 2A. Proof-Driven Discovery: `{a1..a5}` Is NOT a Universal `K_5` (`(a1, a5)` Decouples!) -/

private theorem majority_left_s (x y : Word) : majority x x y = x := by
  simp only [majority, BitVec.and_self, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem majority_comp_outer_s (c y : Word) : majority c y (~~~c) = y := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hj, decide_true, Bool.true_and]
  cases c.getLsbD j <;> cases y.getLsbD j <;> rfl

private theorem choose_allOnes_s (y z : Word) : choose 0xffffffff#32 y z = y := by
  change choose (BitVec.allOnes 32) y z = y
  simp only [choose, BitVec.allOnes_and, BitVec.not_allOnes, BitVec.zero_and, BitVec.xor_zero]

private theorem choose_zero_s (y z : Word) : choose 0#32 y z = z := by
  simp only [choose, BitVec.zero_and, BitVec.zero_xor, BitVec.not_zero, BitVec.allOnes_and]

/-- Exact `d = 3` (`x3`) kill in `impliedWord` without requiring any pin on `x5` or `x6`:
only `x1 = x2`, `x4 = ~~~x2`, and `e = 0xffffffff#32`. -/
theorem impliedWord_kill_d3 (k : Word) (h : History) (nxt x3' : Word)
    (h12 : h.x1 = h.x2) (h42 : h.x4 = ~~~h.x2)
    (he : h.x4 + (h.x0 - (bigSigma0 h.x1 + h.x1)) = 0xffffffff#32) :
    impliedWord k { h with x3 := x3' } nxt = impliedWord k { h with x3 := 0#32 } nxt := by
  have he_z (z : Word) : h.x4 + (h.x0 - temp2 h.x1 h.x2 z) = 0xffffffff#32 := by
    simp only [temp2, ← h12, majority_left_s]; exact he
  have heval (z : Word) :
      impliedWord k { h with x3 := z } nxt =
        nxt - temp2 h.x0 h.x1 h.x2 -
          ((h.x7 - temp2 h.x4 h.x5 h.x6) +
            (bigSigma1 0xffffffff#32 + (h.x5 + (h.x1 - bigSigma0 h.x2)) + k)) := by
    simp only [impliedWord, temp1Base, stateOf, he_z, choose_allOnes_s]
    have hm1 : majority h.x2 z h.x4 = z := by rw [h42]; exact majority_comp_outer_s h.x2 z
    have ht1 : temp2 h.x2 z h.x4 = bigSigma0 h.x2 + z := by simp only [temp2, hm1]
    rw [ht1]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc nxt + -temp2 h.x0 h.x1 h.x2 +
          ((-h.x7 + (-z + temp2 h.x4 h.x5 h.x6)) +
            (-bigSigma1 0xffffffff#32 + (-h.x5 + (-h.x1 + (bigSigma0 h.x2 + z))) + -k))
        = (z + -z) + (nxt + -temp2 h.x0 h.x1 h.x2 +
            ((-h.x7 + temp2 h.x4 h.x5 h.x6) +
              (-bigSigma1 0xffffffff#32 + (-h.x5 + (-h.x1 + bigSigma0 h.x2)) + -k))) := by ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
  rw [heval x3', heval 0#32]

/-- **Proof-Driven Refutation of Universal `K_5` on `{a1..a5}`**:
For EVERY `coeff`, EVERY `initial`, and EVERY `target` (ZERO boundary pins), there exists
`u : Unfrozen20` where `(a1, a5)` is **100% additively separated across ALL 4 equations `{E16..E19}`**
(by killing `a1` at `d = 3` inside `W[4]`). -/
theorem r20_a1_a5_not_universally_coupled (coeff : Nat → Word) (initial target : State) :
    ∃ u : Unfrozen20, u.coeff = coeff ∧ u.initial = initial ∧ u.target = target ∧
      AddSep4 u ⟨0, by decide⟩ ⟨4, by decide⟩ := by
  let a0 := (historyOf initial).x0
  let a2 := ~~~a0
  let a4 := 0xffffffff#32 - a0 + (bigSigma0 a2 + a2)
  let u : Unfrozen20 := ⟨coeff, initial, target,
    0#32, a2, a2, a4, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩
  refine ⟨u, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro x0 x1 y0 y1
    have hfun : (fun x y => (setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ x y).localRes 16) =
        fun x y =>
          (u.w 16 - smallSigma1 (u.w 14) - (setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ 0#32 y).w 9) +
          (-(smallSigma0 ((setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ x 0#32).w 1) +
            (setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ x 0#32).w 0)) := by
      funext x y
      have he : (setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ x y).localRes 16 =
          u.w 16 - (smallSigma1 (u.w 14) + (setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ 0#32 y).w 9 +
            smallSigma0 ((setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ x 0#32).w 1) +
            (setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ x 0#32).w 0) := rfl
      rw [he]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rw [hfun, mixedDiff2_add_s, mixedDiff2_right_only_s, mixedDiff2_left_only_s, BitVec.add_zero]
  · intro x0 x1 y0 y1
    have hfun : (fun x y => (setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ x y).localRes 17) =
        fun x y =>
          (u.w 17 - smallSigma1 (u.w 15) - (setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ 0#32 y).w 10) +
          (-(smallSigma0 ((setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ x 0#32).w 2) +
            (setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ x 0#32).w 1)) := by
      funext x y
      have he : (setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ x y).localRes 17 =
          u.w 17 - (smallSigma1 (u.w 15) + (setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ 0#32 y).w 10 +
            smallSigma0 ((setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ x 0#32).w 2) +
            (setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ x 0#32).w 1) := rfl
      rw [he]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rw [hfun, mixedDiff2_add_s, mixedDiff2_right_only_s, mixedDiff2_left_only_s, BitVec.add_zero]
  · intro x0 x1 y0 y1
    have hfun : (fun x y => (setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ x y).localRes 18) =
        fun x y =>
          (u.w 18 - smallSigma1 (u.w 16) - (setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ 0#32 y).w 11) +
          (-(smallSigma0 ((setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ x 0#32).w 3) +
            (setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ x 0#32).w 2)) := by
      funext x y
      have he : (setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ x y).localRes 18 =
          u.w 18 - (smallSigma1 (u.w 16) + (setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ 0#32 y).w 11 +
            smallSigma0 ((setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ x 0#32).w 3) +
            (setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ x 0#32).w 2) := rfl
      rw [he]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rw [hfun, mixedDiff2_add_s, mixedDiff2_right_only_s, mixedDiff2_left_only_s, BitVec.add_zero]
  · intro x0 x1 y0 y1
    have h42 : a0 = ~~~a2 := by change a0 = ~~~(~~~a0); exact BitVec.not_not.symm
    have he4 : a0 + (a4 - (bigSigma0 a2 + a2)) = 0xffffffff#32 := by
      simp only [a4, BitVec.add_sub_cancel]
      rw [BitVec.add_comm, BitVec.sub_add_cancel]
    have hfun : (fun x y => (setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ x y).localRes 19) =
        fun x y =>
          (u.w 19 - smallSigma1 (u.w 17) - (setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ 0#32 y).w 12 -
            smallSigma0 ((setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ 0#32 y).w 4)) +
          (-(setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ x 0#32).w 3) := by
      funext x y
      have he : (setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ x y).localRes 19 =
          u.w 19 - (smallSigma1 (u.w 17) + (setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ 0#32 y).w 12 +
            smallSigma0 ((setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ x y).w 4) +
            (setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ x 0#32).w 3) := rfl
      have hw4 : (setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ x y).w 4 =
          (setVar2 u ⟨0, by decide⟩ ⟨4, by decide⟩ 0#32 y).w 4 :=
        impliedWord_kill_d3 (u.coeff 4) (streamHistory u.obs 4) y x rfl h42 he4
      have halg (A B C D E : Word) : A - (B + C + D + E) = (A - B - C - D) + (-E) := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]
      rw [he, hw4]
      exact halg _ _ _ _ _
    rw [hfun, mixedDiff2_add_s, mixedDiff2_right_only_s, mixedDiff2_left_only_s, BitVec.add_zero]

/-! ### 2B. Four New Universal `BitVec 32` Coupling Engines (Zero Pins) -/

/-- **Engine A (`(d = 6, d = 0)` Universal Coupling, Zero Pins)**:
For EVERY `(k, h, nxt)`, `(x6, x0)` has `mixedDiff2 = 1#32 ≠ 0#32` when `e` toggles `0` vs `0xffffffff`. -/
theorem impliedWord_mixedDiff2_d6_d0_ne_zero (k : Word) (h : History) (nxt : Word) :
    let y0 := temp2 h.x1 h.x2 h.x3 - h.x4
    let y1 := 0xffffffff#32 + y0
    mixedDiff2 (fun x y => impliedWord k { h with x6 := x, x0 := y } nxt) 0#32 1#32 y0 y1 ≠ 0#32 := by
  intro y0 y1
  let eFn (y : Word) := h.x4 + (y - temp2 h.x1 h.x2 h.x3)
  let fC := h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4)
  let gFn (x : Word) := x + (h.x2 - temp2 h.x3 h.x4 h.x5)
  have hdecomp : (fun x y => impliedWord k { h with x6 := x, x0 := y } nxt) =
      fun x y =>
        ((nxt - h.x7 - h.x3 + temp2 h.x4 h.x5 x - k) +
          (-temp2 y h.x1 h.x2 - bigSigma1 (eFn y))) -
        choose (eFn y) fC (gFn x) := by
    funext x y
    have hlc : ∀ a b c : Word, a + (b + c) = b + (a + c) := fun a b c => by ac_rfl
    simp only [impliedWord, temp1Base, stateOf, eFn, fC, gFn,
      BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.add_comm, hlc, BitVec.add_assoc]
  rw [hdecomp, mixedDiff2_sub_s, mixedDiff2_add_s, mixedDiff2_left_only_s, mixedDiff2_right_only_s,
    BitVec.add_zero, BitVec.zero_sub]
  have he0 : eFn y0 = 0#32 := by
    simp only [eFn, y0, BitVec.sub_eq_add_neg]
    calc h.x4 + (temp2 h.x1 h.x2 h.x3 + -h.x4 + -temp2 h.x1 h.x2 h.x3)
        = (h.x4 + -h.x4) + (temp2 h.x1 h.x2 h.x3 + -temp2 h.x1 h.x2 h.x3) := by ac_rfl
      _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero]
  have he1 : eFn y1 = 0xffffffff#32 := by
    simp only [eFn, y1, y0, BitVec.sub_eq_add_neg]
    calc h.x4 + (0xffffffff#32 + (temp2 h.x1 h.x2 h.x3 + -h.x4) + -temp2 h.x1 h.x2 h.x3)
        = (h.x4 + -h.x4) + (temp2 h.x1 h.x2 h.x3 + -temp2 h.x1 h.x2 h.x3) + 0xffffffff#32 := by ac_rfl
      _ = 0xffffffff#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero, BitVec.zero_add]
  have hval : -mixedDiff2 (fun x y => choose (eFn y) fC (gFn x)) 0#32 1#32 y0 y1 = 1#32 := by
    simp only [mixedDiff2, he0, he1, choose_allOnes_s, choose_zero_s, gFn, BitVec.zero_add]
    have halg (A B : Word) : -(A - (1#32 + B) - A + B) = 1#32 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc -A + (1#32 + B) + A + -B = (A + -A) + (B + -B) + 1#32 := by ac_rfl
        _ = 1#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero, BitVec.zero_add]
    exact halg fC (h.x2 - temp2 h.x3 h.x4 h.x5)
  rw [hval]; decide

private theorem bit0_flip_add_one {x y : Word}
    (hx0 : x.getLsbD 0 = false) (hy0 : y.getLsbD 0 = true)
    (hhi : ∀ i : Nat, 1 ≤ i → i < 32 → y.getLsbD i = x.getLsbD i) :
    y = x + 1#32 := by
  have hdiv : y.toNat / 2 = x.toNat / 2 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_div_two, Nat.testBit_div_two]
    by_cases hj : j + 1 < 32
    · exact hhi (j + 1) (by omega) hj
    · have h1 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by omega) (by omega : 32 ≤ j + 1)))
      have h2 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega : 32 ≤ j + 1)))
      rw [h1, h2]
  have hxmod : x.toNat % 2 = 0 := by
    have ht : x.toNat.testBit 0 = false := hx0
    rw [Nat.testBit_eq_decide_div_mod_eq] at ht; simp at ht; omega
  have hymod : y.toNat % 2 = 1 := by
    have ht : y.toNat.testBit 0 = true := hy0
    rw [Nat.testBit_eq_decide_div_mod_eq] at ht
    simp only [Nat.pow_zero, Nat.div_one] at ht
    exact of_decide_eq_true ht
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hxLt := x.isLt; have hyLt := y.isLt
  omega

private theorem majority_one_sub_zero_cases (a b : Word) :
    majority a b 1#32 - majority a b 0#32 = 0#32 ∨ majority a b 1#32 - majority a b 0#32 = 1#32 := by
  have hhi : ∀ i : Nat, 1 ≤ i → i < 32 → (majority a b 1#32).getLsbD i = (majority a b 0#32).getLsbD i := by
    intro i hi hlt
    have hall : ∀ j : Fin 32, 1 ≤ j.val → (1#32 : Word).getLsbD j.val = (0#32 : Word).getLsbD j.val := by
      decide
    have h10 : (1#32 : Word).getLsbD i = (0#32 : Word).getLsbD i := hall ⟨i, hlt⟩ hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, h10]
  have hm0 : (majority a b 0#32).getLsbD 0 = (a.getLsbD 0 && b.getLsbD 0) := by
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases a.getLsbD 0 <;> cases b.getLsbD 0 <;> decide
  have hm1 : (majority a b 1#32).getLsbD 0 = (a.getLsbD 0 || b.getLsbD 0) := by
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases a.getLsbD 0 <;> cases b.getLsbD 0 <;> decide
  cases ha : a.getLsbD 0 <;> cases hb : b.getLsbD 0
  · left
    have heq : majority a b 1#32 = majority a b 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h0 : i = 0
      · subst h0; rw [hm1, hm0, ha, hb]; rfl
      · exact hhi i (by omega) hi
    rw [heq, BitVec.sub_self]
  · right
    have heq := bit0_flip_add_one (by rw [hm0, ha, hb]; rfl) (by rw [hm1, ha, hb]; rfl) hhi
    rw [heq, BitVec.add_comm, BitVec.add_sub_cancel]
  · right
    have heq := bit0_flip_add_one (by rw [hm0, ha, hb]; rfl) (by rw [hm1, ha, hb]; rfl) hhi
    rw [heq, BitVec.add_comm, BitVec.add_sub_cancel]
  · left
    have heq : majority a b 1#32 = majority a b 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h0 : i = 0
      · subst h0; rw [hm1, hm0, ha, hb]; rfl
      · exact hhi i (by omega) hi
    rw [heq, BitVec.sub_self]

/-- **Engine B (`(d = 5, d = 0)` Universal Coupling, Zero Pins)**:
For EVERY `(k, h, nxt)`, `(x5, x0)` has `mixedDiff2 ∈ {-1#32, -2#32} ≠ 0#32`. -/
theorem impliedWord_mixedDiff2_d5_d0_ne_zero (k : Word) (h : History) (nxt : Word) :
    let y0 := temp2 h.x1 h.x2 h.x3 - h.x4
    let y1 := 0xffffffff#32 + y0
    mixedDiff2 (fun x y => impliedWord k { h with x5 := x, x0 := y } nxt) 0#32 1#32 y0 y1 ≠ 0#32 := by
  intro y0 y1
  let eFn (y : Word) := h.x4 + (y - temp2 h.x1 h.x2 h.x3)
  let fFn (x : Word) := x + (h.x1 - temp2 h.x2 h.x3 h.x4)
  let gFn (x : Word) := h.x6 + (h.x2 - temp2 h.x3 h.x4 x)
  have hdecomp : (fun x y => impliedWord k { h with x5 := x, x0 := y } nxt) =
      fun x y =>
        ((nxt - h.x7 - h.x3 + temp2 h.x4 x h.x6 - k) +
          (-temp2 y h.x1 h.x2 - bigSigma1 (eFn y))) -
        choose (eFn y) (fFn x) (gFn x) := by
    funext x y
    have hlc : ∀ a b c : Word, a + (b + c) = b + (a + c) := fun a b c => by ac_rfl
    simp only [impliedWord, temp1Base, stateOf, eFn, fFn, gFn,
      BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.add_comm, hlc, BitVec.add_assoc]
  rw [hdecomp, mixedDiff2_sub_s, mixedDiff2_add_s, mixedDiff2_left_only_s, mixedDiff2_right_only_s,
    BitVec.add_zero, BitVec.zero_sub]
  have he0 : eFn y0 = 0#32 := by
    simp only [eFn, y0, BitVec.sub_eq_add_neg]
    calc h.x4 + (temp2 h.x1 h.x2 h.x3 + -h.x4 + -temp2 h.x1 h.x2 h.x3)
        = (h.x4 + -h.x4) + (temp2 h.x1 h.x2 h.x3 + -temp2 h.x1 h.x2 h.x3) := by ac_rfl
      _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero]
  have he1 : eFn y1 = 0xffffffff#32 := by
    simp only [eFn, y1, y0, BitVec.sub_eq_add_neg]
    calc h.x4 + (0xffffffff#32 + (temp2 h.x1 h.x2 h.x3 + -h.x4) + -temp2 h.x1 h.x2 h.x3)
        = (h.x4 + -h.x4) + (temp2 h.x1 h.x2 h.x3 + -temp2 h.x1 h.x2 h.x3) + 0xffffffff#32 := by ac_rfl
      _ = 0xffffffff#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero, BitVec.zero_add]
  have hval : mixedDiff2 (fun x y => choose (eFn y) (fFn x) (gFn x)) 0#32 1#32 y0 y1 =
      1#32 + (majority h.x3 h.x4 1#32 - majority h.x3 h.x4 0#32) := by
    simp only [mixedDiff2, he0, he1, choose_allOnes_s, choose_zero_s, fFn, gFn, temp2, BitVec.zero_add]
    have halg (A B C D E F : Word) :
        (1#32 + A) - (B + (C - (D + E))) - A + (B + (C - (D + F))) = 1#32 + (E - F) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc 1#32 + A + (-B + (-C + (D + E))) + -A + (B + (C + (-D + -F)))
          = (A + -A) + (B + -B) + (C + -C) + (D + -D) + (1#32 + (E + -F)) := by ac_rfl
        _ = 1#32 + (E + -F) := by simp only [BitVec.add_right_neg, BitVec.zero_add]
    exact halg (h.x1 - (bigSigma0 h.x2 + majority h.x2 h.x3 h.x4)) h.x6 h.x2 (bigSigma0 h.x3)
      (majority h.x3 h.x4 1#32) (majority h.x3 h.x4 0#32)
  rw [hval]
  rcases majority_one_sub_zero_cases h.x3 h.x4 with hm | hm <;> rw [hm] <;> decide

private theorem bit0_add_xor (a b : Word) : (a + b).getLsbD 0 = (a.getLsbD 0 ^^ b.getLsbD 0) := by
  have ha := a.isLt; have hb := b.isLt
  have h1 : (a + b).toNat % 2 = (a.toNat + b.toNat) % 2 := by
    rw [BitVec.toNat_add]; omega
  change ((a + b).toNat).testBit 0 = (a.toNat.testBit 0 ^^ b.toNat.testBit 0)
  simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one, h1]
  have hma : a.toNat % 2 = 0 ∨ a.toNat % 2 = 1 := by omega
  have hmb : b.toNat % 2 = 0 ∨ b.toNat % 2 = 1 := by omega
  rcases hma with h | h <;> rcases hmb with h' | h' <;> simp [Nat.add_mod, h, h']

private theorem bit0_sub_xor (a b : Word) : (a - b).getLsbD 0 = (a.getLsbD 0 ^^ b.getLsbD 0) := by
  have h := bit0_add_xor (a - b) b
  rw [BitVec.sub_add_cancel] at h
  cases h1 : (a - b).getLsbD 0 <;> cases h2 : b.getLsbD 0 <;> simp_all

private theorem bit0_mixedDiff2_xor (F : Word → Word → Word) (u0 u1 v0 v1 : Word) :
    (mixedDiff2 F u0 u1 v0 v1).getLsbD 0 =
      ((F u1 v1).getLsbD 0 ^^ (F u1 v0).getLsbD 0 ^^ (F u0 v1).getLsbD 0 ^^ (F u0 v0).getLsbD 0) := by
  simp only [mixedDiff2, bit0_add_xor, bit0_sub_xor]

/-- **Engine C (`(d = 5, d = 6)` Unconditional Bit-0 Coupling, ZERO Pins on `e`!)**:
For EVERY `(k, h, nxt)` (arbitrary `e`!), `(x5, x6)` has bit 0 of `mixedDiff2` equal to `true` at
`(h.x4, ~~~h.x4, h.x4, ~~~h.x4)`, because `choose e f g` is bitwise-additive in `(x5, x6)` at bit 0
while `majority h.x4 x5 x6` contributes `(~~~h.x4 - h.x4).getLsbD 0 = true`. -/
theorem impliedWord_mixedDiff2_d5_d6_bit0_ne_zero (k : Word) (h : History) (nxt : Word) :
    mixedDiff2 (fun x5 x6 => impliedWord k { h with x5 := x5, x6 := x6 } nxt)
      h.x4 (~~~h.x4) h.x4 (~~~h.x4) ≠ 0#32 := by
  let eC := h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3)
  let fFn (x5 : Word) := x5 + (h.x1 - temp2 h.x2 h.x3 h.x4)
  let g0Fn (x5 : Word) := h.x2 - temp2 h.x3 h.x4 x5
  have halg (A B C D E F G H K : Word) :
      A - B - ((C + (D - (E + F))) + (G + H + K)) =
        (A - B - C - D + E - G - K) + (F - H) := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have hdecomp : (fun x5 x6 => impliedWord k { h with x5 := x5, x6 := x6 } nxt) =
      fun x5 x6 =>
        (nxt - temp2 h.x0 h.x1 h.x2 - h.x7 - h.x3 + bigSigma0 h.x4 - bigSigma1 eC - k) +
        (majority h.x4 x5 x6 - choose eC (fFn x5) (x6 + g0Fn x5)) := by
    funext x5 x6
    change nxt - temp2 h.x0 h.x1 h.x2 -
      ((h.x7 + (h.x3 - (bigSigma0 h.x4 + majority h.x4 x5 x6))) +
        (bigSigma1 eC + choose eC (fFn x5) (x6 + g0Fn x5) + k)) = _
    exact halg nxt (temp2 h.x0 h.x1 h.x2) h.x7 h.x3 (bigSigma0 h.x4) (majority h.x4 x5 x6)
      (bigSigma1 eC) (choose eC (fFn x5) (x6 + g0Fn x5)) k
  rw [hdecomp, mixedDiff2_add_s, mixedDiff2_const_s, BitVec.zero_add, mixedDiff2_sub_s]
  have hmaj_bit0 : (mixedDiff2 (fun x5 x6 => majority h.x4 x5 x6)
      h.x4 (~~~h.x4) h.x4 (~~~h.x4)).getLsbD 0 = true := by
    rw [bit0_mixedDiff2_xor]
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      show (0 : Nat) < 32 by decide, decide_true, Bool.true_and]
    cases h.x4.getLsbD 0 <;> rfl
  have hch_bit0 : (mixedDiff2 (fun x5 x6 => choose eC (fFn x5) (x6 + g0Fn x5))
      h.x4 (~~~h.x4) h.x4 (~~~h.x4)).getLsbD 0 = false := by
    rw [bit0_mixedDiff2_xor]
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      show (0 : Nat) < 32 by decide, decide_true, Bool.true_and, bit0_add_xor]
    cases eC.getLsbD 0 <;> cases h.x4.getLsbD 0 <;>
      cases (fFn h.x4).getLsbD 0 <;> cases (fFn (~~~h.x4)).getLsbD 0 <;>
      cases (g0Fn h.x4).getLsbD 0 <;> cases (g0Fn (~~~h.x4)).getLsbD 0 <;> rfl
  intro hzero
  have h0 := congrArg (fun w : Word => w.getLsbD 0) hzero
  rw [bit0_sub_xor, hmaj_bit0, hch_bit0] at h0
  exact Bool.noConfusion h0

private theorem bigSigma0_msb_flip9 :
    (bigSigma0 msb).setWidth 9 = 0#9 ∧ (bigSigma0 msb).getLsbD 9 = true := by
  decide

private theorem sub_flip9_ne_zero {a b c d : Word}
    (h10 : (a - b).setWidth 10 = 0#10)
    (h9 : (c - d).setWidth 9 = 0#9) (hfl : (c - d).getLsbD 9 = true) :
    -(a - b - c + d) ≠ 0#32 := by
  have hab : (a - b).toNat % 1024 = 0 := by
    have h := congrArg BitVec.toNat h10; simpa only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] using h
  have hcd_mod : (c - d).toNat % 512 = 0 := by
    have h := congrArg BitVec.toNat h9; simpa only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] using h
  have hcd_bit9 : ((c - d).toNat / 512) % 2 = 1 := by
    have ht : (c - d).toNat.testBit 9 = true := hfl
    rw [Nat.testBit_eq_decide_div_mod_eq] at ht; exact of_decide_eq_true ht
  have heq : a - b - c + d = (a - b) - (c - d) := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  intro hneg
  have h0 : (a - b) - (c - d) = 0#32 := by
    have := congrArg Neg.neg hneg
    rw [BitVec.neg_neg, BitVec.neg_zero, heq] at this; exact this
  have hcd_eq : c - d = a - b := (BitVec.sub_eq_iff_eq_add.mp h0).trans (BitVec.zero_add _) |>.symm
  rw [hcd_eq] at hcd_bit9
  omega

private theorem double_sub_bit7_s {a b : Word}
    (h6 : a.setWidth 6 = b.setWidth 6) (hf : a.getLsbD 6 = !b.getLsbD 6) :
    (((a - b) + (a - b)).toNat / 128) % 2 = 1 := by
  have hmod6 : a.toNat % 64 = b.toNat % 64 := by
    have h := congrArg BitVec.toNat h6; simpa only [BitVec.toNat_setWidth] using h
  have hbit6 : (a.toNat / 64) % 2 ≠ (b.toNat / 64) % 2 := by
    have ha : a.getLsbD 6 = decide ((a.toNat / 64) % 2 = 1) := by
      simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    have hb : b.getLsbD 6 = decide ((b.toNat / 64) % 2 = 1) := by
      simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    rw [ha, hb] at hf
    intro heq; rw [heq] at hf; cases decide ((b.toNat / 64) % 2 = 1) <;> simp at hf
  have haLt := a.isLt; have hbLt := b.isLt
  have hsub : (a - b).toNat = (a.toNat + (2 ^ 32 - b.toNat)) % 2 ^ 32 := by
    rw [BitVec.toNat_sub]; omega
  have hadd : ((a - b) + (a - b)).toNat = ((a - b).toNat + (a - b).toNat) % 2 ^ 32 :=
    BitVec.toNat_add (a - b) (a - b)
  omega

private theorem mixedDiff2_mod256_zero_s {A1 B1 C0 D0 : Word}
    (hAB : A1.setWidth 8 = B1.setWidth 8) (hCD : C0.setWidth 8 = D0.setWidth 8) :
    (A1 - B1 - C0 + D0).toNat % 256 = 0 := by
  have h1 : A1.toNat % 256 = B1.toNat % 256 := by
    have h := congrArg BitVec.toNat hAB; simpa only [BitVec.toNat_setWidth] using h
  have h2 : C0.toNat % 256 = D0.toNat % 256 := by
    have h := congrArg BitVec.toNat hCD; simpa only [BitVec.toNat_setWidth] using h
  have hA := A1.isLt; have hB := B1.isLt; have hC := C0.isLt; have hD := D0.isLt
  have hs1 : (A1 - B1).toNat = (A1.toNat + (2 ^ 32 - B1.toNat)) % 2 ^ 32 := by
    rw [BitVec.toNat_sub]; omega
  have hs2 : (A1 - B1 - C0).toNat = ((A1 - B1).toNat + (2 ^ 32 - C0.toNat)) % 2 ^ 32 := by
    rw [BitVec.toNat_sub]; omega
  have hs3 : (A1 - B1 - C0 + D0).toNat = ((A1 - B1 - C0).toNat + D0.toNat) % 2 ^ 32 :=
    BitVec.toNat_add (A1 - B1 - C0) D0
  omega

/-- **Engine D (`(d = 4, d = 3)` Universal Coupling, Zero Pins)**:
For EVERY `(k, h, nxt)`, there exist `x4_0, x4_1 : Word` such that `(x4, x3)` has nonzero
`mixedDiff2` at `(x4_0, x4_1, 0#32, msb)` (via bit 7 of `bigSigma1 e` when `h.x1[31] ≠ h.x2[31]`,
or bit 9 of `bigSigma0 x3` inside `g` when `h.x1[31] = h.x2[31]`). -/
theorem impliedWord_mixedDiff2_d4_d3_ne_zero (k : Word) (h : History) (nxt : Word) :
    ∃ x4_0 x4_1 : Word,
      mixedDiff2 (fun x4 x3 => impliedWord k { h with x4 := x4, x3 := x3 } nxt)
        x4_0 x4_1 0#32 msb ≠ 0#32 := by
  let eFn (x4 x3 : Word) := x4 + (h.x0 - temp2 h.x1 h.x2 x3)
  let fFn (x4 x3 : Word) := h.x5 + (h.x1 - temp2 h.x2 x3 x4)
  let gFn (x4 x3 : Word) := h.x6 + (h.x2 - temp2 x3 x4 h.x5)
  have hdecomp : (fun x4 x3 => impliedWord k { h with x4 := x4, x3 := x3 } nxt) =
      fun x4 x3 =>
        ((nxt - temp2 h.x0 h.x1 h.x2 - h.x7 + temp2 x4 h.x5 h.x6 - k) + (-x3)) -
        (bigSigma1 (eFn x4 x3) + choose (eFn x4 x3) (fFn x4 x3) (gFn x4 x3)) := by
    funext x4 x3
    have hlc : ∀ a b c : Word, a + (b + c) = b + (a + c) := fun a b c => by ac_rfl
    simp only [impliedWord, temp1Base, stateOf, eFn, fFn, gFn,
      BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.add_comm, hlc, BitVec.add_assoc]
  have hf31 (x4 : Word) : (fFn x4 msb).setWidth 31 = (fFn x4 0#32).setWidth 31 :=
    setWidth_add_congr (by omega) rfl (setWidth_sub_congr (by omega) rfl
      (setWidth_add_congr (by omega) rfl
        (setWidth_majority_congr rfl (by decide : msb.setWidth 31 = (0#32 : Word).setWidth 31) rfl)))
  have hg9 (x4 : Word) : (gFn x4 msb).setWidth 9 = (gFn x4 0#32).setWidth 9 ∧
      (gFn x4 msb).getLsbD 9 = !(gFn x4 0#32).getLsbD 9 := by
    have hS0_eq : (bigSigma0 msb).setWidth 9 = (bigSigma0 0#32).setWidth 9 := by decide
    have hS0_fl : (bigSigma0 msb).getLsbD 9 = !(bigSigma0 0#32).getLsbD 9 := by decide
    have hmaj10 : (majority msb x4 h.x5).setWidth 10 = (majority 0#32 x4 h.x5).setWidth 10 :=
      setWidth_majority_congr (by decide : msb.setWidth 10 = (0#32 : Word).setWidth 10) rfl rfl
    have ht2 := add_flip_preserve (k := 9) (by omega) hS0_eq hS0_fl hmaj10
    have hsub := sub_flip_preserve_right (k := 9) (by omega) (rfl : h.x2.setWidth 10 = _) ht2.1 ht2.2
    simpa only [gFn, temp2, BitVec.add_comm] using
      add_flip_preserve (k := 9) (by omega) hsub.1 hsub.2 (rfl : h.x6.setWidth 10 = _)
  by_cases h12 : h.x1.getLsbD 31 = h.x2.getLsbD 31
  · let x4_0 : Word := -(h.x0 - temp2 h.x1 h.x2 0#32)
    let x4_1 : Word := 0xffffffff#32 + x4_0
    refine ⟨x4_0, x4_1, ?_⟩
    have hmaj_eq : majority h.x1 h.x2 msb = majority h.x1 h.x2 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h31 : i = 31
      · subst h31; simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, h12]
        cases h.x2.getLsbD 31 <;> rfl
      · have hm : msb.getLsbD i = (0#32 : Word).getLsbD i := by
          have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = (0#32 : Word).getLsbD j.val := by decide
          have hi31 : i < 31 := by omega
          exact hall ⟨i, hi⟩ hi31
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, hm]
    have he_eq (x4 : Word) : eFn x4 msb = eFn x4 0#32 := by
      simp only [eFn, temp2, hmaj_eq]
    have he0 : eFn x4_0 0#32 = 0#32 := by
      simp only [eFn, x4_0, BitVec.add_left_neg]
    have he1 : eFn x4_1 0#32 = 0xffffffff#32 := by
      simp only [eFn, x4_1, x4_0]
      rw [BitVec.add_assoc, BitVec.add_left_neg, BitVec.add_zero]
    rw [hdecomp, mixedDiff2_sub_s, mixedDiff2_add_s, mixedDiff2_left_only_s, mixedDiff2_right_only_s,
      BitVec.add_zero, BitVec.zero_sub, mixedDiff2_add_s]
    have hS1zero : mixedDiff2 (fun x4 x3 => bigSigma1 (eFn x4 x3)) x4_0 x4_1 0#32 msb = 0#32 := by
      simp only [mixedDiff2, he_eq, BitVec.sub_self, BitVec.zero_sub, BitVec.add_left_neg]
    rw [hS1zero, BitVec.zero_add]
    simp only [mixedDiff2, he_eq, he0, he1, choose_allOnes_s, choose_zero_s]
    have h10 : (fFn x4_1 msb - fFn x4_1 0#32).setWidth 10 = 0#10 := by
      have hf10 := setWidth_le_of_setWidth (by omega : 10 ≤ 31) (hf31 x4_1)
      have hsub := setWidth_sub_congr (by omega) hf10 (rfl : (fFn x4_1 0#32).setWidth 10 = _)
      rw [BitVec.sub_self] at hsub
      exact hsub
    have hg_sub9 : (gFn x4_0 msb - gFn x4_0 0#32).setWidth 9 = 0#9 ∧
        (gFn x4_0 msb - gFn x4_0 0#32).getLsbD 9 = true := by
      have h := sub_flip_preserve_left (k := 9) (by omega) (hg9 x4_0).1 (hg9 x4_0).2 (rfl : (gFn x4_0 0#32).setWidth 10 = _)
      rw [BitVec.sub_self] at h
      exact ⟨h.1, h.2⟩
    exact sub_flip9_ne_zero h10 hg_sub9.1 hg_sub9.2
  · refine ⟨h.x4, h.x4 ^^^ msb, ?_⟩
    have hmaj_xor : majority h.x1 h.x2 msb = majority h.x1 h.x2 0#32 ^^^ msb := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h31 : i = 31
      · subst h31; simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
        cases h1 : h.x1.getLsbD 31 <;> cases h2 : h.x2.getLsbD 31
        · exact absurd (h1.trans h2.symm) h12
        · decide
        · decide
        · exact absurd (h1.trans h2.symm) h12
      · have hm : msb.getLsbD i = false := by
          have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
          have hi31 : i < 31 := by omega
          exact hall ⟨i, hi⟩ hi31
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, hm, BitVec.getLsbD_zero, Bool.xor_false]
    let e0 := eFn h.x4 0#32
    have he10 : eFn (h.x4 ^^^ msb) 0#32 = e0 ^^^ msb := by
      simp only [eFn, e0]; rw [← add_msb_eq_xor h.x4, ← add_msb_eq_xor]; ac_rfl
    have he01 : eFn h.x4 msb = e0 ^^^ msb := by
      simp only [eFn, e0, temp2, hmaj_xor]
      rw [← add_msb_eq_xor (majority h.x1 h.x2 0#32), ← add_msb_eq_xor]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, neg_msb]; ac_rfl
    have he11 : eFn (h.x4 ^^^ msb) msb = e0 := by
      simp only [eFn, e0, temp2, hmaj_xor]
      rw [← add_msb_eq_xor h.x4, ← add_msb_eq_xor (majority h.x1 h.x2 0#32)]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, neg_msb]
      have hm2 : msb + msb = 0#32 := by decide
      calc h.x4 + msb + (h.x0 + (-bigSigma0 h.x1 + (-majority h.x1 h.x2 0#32 + msb)))
          = (msb + msb) + (h.x4 + (h.x0 + (-bigSigma0 h.x1 + -majority h.x1 h.x2 0#32))) := by ac_rfl
        _ = _ := by rw [hm2, BitVec.zero_add]
    rw [hdecomp, mixedDiff2_sub_s, mixedDiff2_add_s, mixedDiff2_left_only_s, mixedDiff2_right_only_s,
      BitVec.add_zero, BitVec.zero_sub, mixedDiff2_add_s]
    intro hneg
    have hsum :
        mixedDiff2 (fun x4 x3 => bigSigma1 (eFn x4 x3)) h.x4 (h.x4 ^^^ msb) 0#32 msb +
        mixedDiff2 (fun x4 x3 => choose (eFn x4 x3) (fFn x4 x3) (gFn x4 x3)) h.x4 (h.x4 ^^^ msb) 0#32 msb = 0#32 := by
      have := congrArg Neg.neg hneg; simpa only [BitVec.neg_neg, BitVec.neg_zero] using this
    have hS1_eq :
        mixedDiff2 (fun x4 x3 => bigSigma1 (eFn x4 x3)) h.x4 (h.x4 ^^^ msb) 0#32 msb =
          (bigSigma1 e0 - bigSigma1 (e0 ^^^ msb)) + (bigSigma1 e0 - bigSigma1 (e0 ^^^ msb)) := by
      simp only [mixedDiff2, he11, he10, he01, BitVec.sub_eq_add_neg]; ac_rfl
    have hU_bit7 :
        ((mixedDiff2 (fun x4 x3 => bigSigma1 (eFn x4 x3)) h.x4 (h.x4 ^^^ msb) 0#32 msb).toNat / 128) % 2 = 1 := by
      rw [hS1_eq]
      have hfl := bigSigma1_xor_msb_flip6 e0
      exact double_sub_bit7_s hfl.1.symm (by rw [hfl.2, Bool.not_not])
    have hV_mod :
        (mixedDiff2 (fun x4 x3 => choose (eFn x4 x3) (fFn x4 x3) (gFn x4 x3)) h.x4 (h.x4 ^^^ msb) 0#32 msb).toNat % 256 = 0 := by
      simp only [mixedDiff2, he11, he10, he01]
      have he8 : (e0 ^^^ msb).setWidth 8 = e0.setWidth 8 := setWidth_xor_msb e0 8 (by omega)
      exact mixedDiff2_mod256_zero_s
        (setWidth_choose_congr (by omega) he8.symm
          (setWidth_le_of_setWidth (by omega : 8 ≤ 31) (hf31 (h.x4 ^^^ msb)))
          (setWidth_le_of_setWidth (by omega : 8 ≤ 9) (hg9 (h.x4 ^^^ msb)).1))
        (setWidth_choose_congr (by omega) he8
          (setWidth_le_of_setWidth (by omega : 8 ≤ 31) (hf31 h.x4))
          (setWidth_le_of_setWidth (by omega : 8 ≤ 9) (hg9 h.x4).1))
    have hsum_nat := congrArg BitVec.toNat hsum
    rw [BitVec.toNat_add] at hsum_nat
    simp only [BitVec.toNat_ofNat] at hsum_nat
    omega

/-! ### 2C. All 12 New Universal Coupling Edges on `Unfrozen20` (Extending to 23-Edge `G23`) -/

private theorem mixedDiff2_five_only_C_s {A B C D E : Word → Word → Word} {x0 x1 y0 y1 : Word}
    (hA : mixedDiff2 A x0 x1 y0 y1 = 0#32) (hB : mixedDiff2 B x0 x1 y0 y1 = 0#32)
    (hD : mixedDiff2 D x0 x1 y0 y1 = 0#32) (hE : mixedDiff2 E x0 x1 y0 y1 = 0#32) :
    mixedDiff2 (fun x y => A x y - (B x y + C x y + D x y + E x y)) x0 x1 y0 y1 =
      -mixedDiff2 C x0 x1 y0 y1 := by
  rw [mixedDiff2_sub_s, mixedDiff2_add_s, mixedDiff2_add_s, mixedDiff2_add_s, hA, hB, hD, hE]
  simp only [BitVec.zero_add, BitVec.add_zero, BitVec.zero_sub]

private theorem neg_ne_zero_s {w : Word} (h : w ≠ 0#32) : -w ≠ 0#32 := by
  intro hn; apply h
  have := congrArg Neg.neg hn; simpa only [BitVec.neg_neg, BitVec.neg_zero] using this

/-- New Edge 12 (`2-8`): `(a3, a9)` universally coupled in `E16` (`W[9]` `d=6, d=0`). -/
theorem coupled_a3_a9 (u : Unfrozen20) : ¬ AddSep4 u ⟨2, by decide⟩ ⟨8, by decide⟩ := by
  intro hsep
  let h9 := streamHistory u.obs 9
  let y0 := temp2 h9.x1 h9.x2 h9.x3 - h9.x4
  let y1 := 0xffffffff#32 + y0
  have h0 := hsep.1 0#32 1#32 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨2, by decide⟩ ⟨8, by decide⟩ x y).localRes 16) 0#32 1#32 y0 y1 =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 9) { h9 with x6 := x, x0 := y } u.a10) 0#32 1#32 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨2, by decide⟩ ⟨8, by decide⟩ x y).localRes 16) =
        fun x y => (setVar2 u ⟨2, by decide⟩ ⟨8, by decide⟩ 0#32 y).w 16 -
          (smallSigma1 ((setVar2 u ⟨2, by decide⟩ ⟨8, by decide⟩ 0#32 y).w 14) +
            impliedWord (u.coeff 9) { h9 with x6 := x, x0 := y } u.a10 +
            smallSigma0 (u.w 1) + u.w 0) := by funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C_s (mixedDiff2_right_only_s ..) (mixedDiff2_right_only_s ..)
      (mixedDiff2_const_s ..) (mixedDiff2_const_s ..)
  rw [hmd] at h0
  exact neg_ne_zero_s (impliedWord_mixedDiff2_d6_d0_ne_zero (u.coeff 9) h9 u.a10) h0

/-- New Edge 13 (`3-9`): `(a4, a10)` universally coupled in `E17` (`W[10]` `d=6, d=0`). -/
theorem coupled_a4_a10 (u : Unfrozen20) : ¬ AddSep4 u ⟨3, by decide⟩ ⟨9, by decide⟩ := by
  intro hsep
  let h10 := streamHistory u.obs 10
  let y0 := temp2 h10.x1 h10.x2 h10.x3 - h10.x4
  let y1 := 0xffffffff#32 + y0
  have h0 := hsep.2.1 0#32 1#32 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨3, by decide⟩ ⟨9, by decide⟩ x y).localRes 17) 0#32 1#32 y0 y1 =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 10) { h10 with x6 := x, x0 := y } u.a11) 0#32 1#32 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨3, by decide⟩ ⟨9, by decide⟩ x y).localRes 17) =
        fun x y => (setVar2 u ⟨3, by decide⟩ ⟨9, by decide⟩ 0#32 y).w 17 -
          (smallSigma1 ((setVar2 u ⟨3, by decide⟩ ⟨9, by decide⟩ 0#32 y).w 15) +
            impliedWord (u.coeff 10) { h10 with x6 := x, x0 := y } u.a11 +
            smallSigma0 (u.w 2) + u.w 1) := by funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C_s (mixedDiff2_right_only_s ..) (mixedDiff2_right_only_s ..)
      (mixedDiff2_const_s ..) (mixedDiff2_const_s ..)
  rw [hmd] at h0
  exact neg_ne_zero_s (impliedWord_mixedDiff2_d6_d0_ne_zero (u.coeff 10) h10 u.a11) h0

/-- New Edge 14 (`4-10`): `(a5, a11)` universally coupled in `E18` (`W[11]` `d=6, d=0`). -/
theorem coupled_a5_a11 (u : Unfrozen20) : ¬ AddSep4 u ⟨4, by decide⟩ ⟨10, by decide⟩ := by
  intro hsep
  let h11 := streamHistory u.obs 11
  let y0 := temp2 h11.x1 h11.x2 h11.x3 - h11.x4
  let y1 := 0xffffffff#32 + y0
  have h0 := hsep.2.2.1 0#32 1#32 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨4, by decide⟩ ⟨10, by decide⟩ x y).localRes 18) 0#32 1#32 y0 y1 =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 11) { h11 with x6 := x, x0 := y } u.a12) 0#32 1#32 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨4, by decide⟩ ⟨10, by decide⟩ x y).localRes 18) =
        fun x y => (setVar2 u ⟨4, by decide⟩ ⟨10, by decide⟩ 0#32 y).w 18 -
          (smallSigma1 ((setVar2 u ⟨4, by decide⟩ ⟨10, by decide⟩ 0#32 y).w 16) +
            impliedWord (u.coeff 11) { h11 with x6 := x, x0 := y } u.a12 +
            smallSigma0 (u.w 3) + u.w 2) := by funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C_s (mixedDiff2_right_only_s ..) (mixedDiff2_right_only_s ..)
      (mixedDiff2_const_s ..) (mixedDiff2_const_s ..)
  rw [hmd] at h0
  exact neg_ne_zero_s (impliedWord_mixedDiff2_d6_d0_ne_zero (u.coeff 11) h11 u.a12) h0

/-- New Edge 15 (`5-11`): `(a6, a12)` universally coupled in `E19` (`W[12]` `d=6, d=0`). -/
theorem coupled_a6_a12 (u : Unfrozen20) : ¬ AddSep4 u ⟨5, by decide⟩ ⟨11, by decide⟩ := by
  intro hsep
  let h12 := streamHistory u.obs 12
  let y0 := temp2 h12.x1 h12.x2 h12.x3 - h12.x4
  let y1 := 0xffffffff#32 + y0
  have h0 := hsep.2.2.2 0#32 1#32 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨5, by decide⟩ ⟨11, by decide⟩ x y).localRes 19) 0#32 1#32 y0 y1 =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 12) { h12 with x6 := x, x0 := y } (historyOf u.target).x7) 0#32 1#32 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨5, by decide⟩ ⟨11, by decide⟩ x y).localRes 19) =
        fun x y => (setVar2 u ⟨5, by decide⟩ ⟨11, by decide⟩ 0#32 y).w 19 -
          (smallSigma1 ((setVar2 u ⟨5, by decide⟩ ⟨11, by decide⟩ 0#32 y).w 17) +
            impliedWord (u.coeff 12) { h12 with x6 := x, x0 := y } (historyOf u.target).x7 +
            smallSigma0 (u.w 4) + u.w 3) := by funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C_s (mixedDiff2_right_only_s ..) (mixedDiff2_right_only_s ..)
      (mixedDiff2_const_s ..) (mixedDiff2_const_s ..)
  rw [hmd] at h0
  exact neg_ne_zero_s (impliedWord_mixedDiff2_d6_d0_ne_zero (u.coeff 12) h12 (historyOf u.target).x7) h0

/-- New Edge 16 (`3-8`): `(a4, a9)` universally coupled in `E16` (`W[9]` `d=5, d=0`). -/
theorem coupled_a4_a9 (u : Unfrozen20) : ¬ AddSep4 u ⟨3, by decide⟩ ⟨8, by decide⟩ := by
  intro hsep
  let h9 := streamHistory u.obs 9
  let y0 := temp2 h9.x1 h9.x2 h9.x3 - h9.x4
  let y1 := 0xffffffff#32 + y0
  have h0 := hsep.1 0#32 1#32 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨3, by decide⟩ ⟨8, by decide⟩ x y).localRes 16) 0#32 1#32 y0 y1 =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 9) { h9 with x5 := x, x0 := y } u.a10) 0#32 1#32 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨3, by decide⟩ ⟨8, by decide⟩ x y).localRes 16) =
        fun x y => (setVar2 u ⟨3, by decide⟩ ⟨8, by decide⟩ 0#32 y).w 16 -
          (smallSigma1 ((setVar2 u ⟨3, by decide⟩ ⟨8, by decide⟩ 0#32 y).w 14) +
            impliedWord (u.coeff 9) { h9 with x5 := x, x0 := y } u.a10 +
            smallSigma0 (u.w 1) + u.w 0) := by funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C_s (mixedDiff2_right_only_s ..) (mixedDiff2_right_only_s ..)
      (mixedDiff2_const_s ..) (mixedDiff2_const_s ..)
  rw [hmd] at h0
  exact neg_ne_zero_s (impliedWord_mixedDiff2_d5_d0_ne_zero (u.coeff 9) h9 u.a10) h0

/-- New Edge 17 (`4-9`): `(a5, a10)` universally coupled in `E17` (`W[10]` `d=5, d=0`). -/
theorem coupled_a5_a10 (u : Unfrozen20) : ¬ AddSep4 u ⟨4, by decide⟩ ⟨9, by decide⟩ := by
  intro hsep
  let h10 := streamHistory u.obs 10
  let y0 := temp2 h10.x1 h10.x2 h10.x3 - h10.x4
  let y1 := 0xffffffff#32 + y0
  have h0 := hsep.2.1 0#32 1#32 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨4, by decide⟩ ⟨9, by decide⟩ x y).localRes 17) 0#32 1#32 y0 y1 =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 10) { h10 with x5 := x, x0 := y } u.a11) 0#32 1#32 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨4, by decide⟩ ⟨9, by decide⟩ x y).localRes 17) =
        fun x y => (setVar2 u ⟨4, by decide⟩ ⟨9, by decide⟩ 0#32 y).w 17 -
          (smallSigma1 ((setVar2 u ⟨4, by decide⟩ ⟨9, by decide⟩ 0#32 y).w 15) +
            impliedWord (u.coeff 10) { h10 with x5 := x, x0 := y } u.a11 +
            smallSigma0 (u.w 2) + u.w 1) := by funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C_s (mixedDiff2_right_only_s ..) (mixedDiff2_right_only_s ..)
      (mixedDiff2_const_s ..) (mixedDiff2_const_s ..)
  rw [hmd] at h0
  exact neg_ne_zero_s (impliedWord_mixedDiff2_d5_d0_ne_zero (u.coeff 10) h10 u.a11) h0

/-- New Edge 18 (`5-10`): `(a6, a11)` universally coupled in `E18` (`W[11]` `d=5, d=0`). -/
theorem coupled_a6_a11 (u : Unfrozen20) : ¬ AddSep4 u ⟨5, by decide⟩ ⟨10, by decide⟩ := by
  intro hsep
  let h11 := streamHistory u.obs 11
  let y0 := temp2 h11.x1 h11.x2 h11.x3 - h11.x4
  let y1 := 0xffffffff#32 + y0
  have h0 := hsep.2.2.1 0#32 1#32 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨5, by decide⟩ ⟨10, by decide⟩ x y).localRes 18) 0#32 1#32 y0 y1 =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 11) { h11 with x5 := x, x0 := y } u.a12) 0#32 1#32 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨5, by decide⟩ ⟨10, by decide⟩ x y).localRes 18) =
        fun x y => (setVar2 u ⟨5, by decide⟩ ⟨10, by decide⟩ 0#32 y).w 18 -
          (smallSigma1 ((setVar2 u ⟨5, by decide⟩ ⟨10, by decide⟩ 0#32 y).w 16) +
            impliedWord (u.coeff 11) { h11 with x5 := x, x0 := y } u.a12 +
            smallSigma0 (u.w 3) + u.w 2) := by funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C_s (mixedDiff2_right_only_s ..) (mixedDiff2_right_only_s ..)
      (mixedDiff2_const_s ..) (mixedDiff2_const_s ..)
  rw [hmd] at h0
  exact neg_ne_zero_s (impliedWord_mixedDiff2_d5_d0_ne_zero (u.coeff 11) h11 u.a12) h0

/-- New Edge 19 (`6-11`): `(a7, a12)` universally coupled in `E19` (`W[12]` `d=5, d=0`). -/
theorem coupled_a7_a12 (u : Unfrozen20) : ¬ AddSep4 u ⟨6, by decide⟩ ⟨11, by decide⟩ := by
  intro hsep
  let h12 := streamHistory u.obs 12
  let y0 := temp2 h12.x1 h12.x2 h12.x3 - h12.x4
  let y1 := 0xffffffff#32 + y0
  have h0 := hsep.2.2.2 0#32 1#32 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨6, by decide⟩ ⟨11, by decide⟩ x y).localRes 19) 0#32 1#32 y0 y1 =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 12) { h12 with x5 := x, x0 := y } (historyOf u.target).x7) 0#32 1#32 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨6, by decide⟩ ⟨11, by decide⟩ x y).localRes 19) =
        fun x y => (setVar2 u ⟨6, by decide⟩ ⟨11, by decide⟩ 0#32 y).w 19 -
          (smallSigma1 ((setVar2 u ⟨6, by decide⟩ ⟨11, by decide⟩ 0#32 y).w 17) +
            impliedWord (u.coeff 12) { h12 with x5 := x, x0 := y } (historyOf u.target).x7 +
            smallSigma0 (u.w 4) + u.w 3) := by funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C_s (mixedDiff2_right_only_s ..) (mixedDiff2_right_only_s ..)
      (mixedDiff2_const_s ..) (mixedDiff2_const_s ..)
  rw [hmd] at h0
  exact neg_ne_zero_s (impliedWord_mixedDiff2_d5_d0_ne_zero (u.coeff 12) h12 (historyOf u.target).x7) h0

/-- New Edge 20 (`4-5`): `(a5, a6)` universally coupled in `E18` (`W[11]` `d=6, d=5`, ZERO pins on `e`). -/
theorem coupled_a5_a6 (u : Unfrozen20) : ¬ AddSep4 u ⟨4, by decide⟩ ⟨5, by decide⟩ := by
  intro hsep
  let h11 := streamHistory u.obs 11
  have h0 := hsep.2.2.1 h11.x4 (~~~h11.x4) h11.x4 (~~~h11.x4)
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨4, by decide⟩ ⟨5, by decide⟩ x y).localRes 18)
      h11.x4 (~~~h11.x4) h11.x4 (~~~h11.x4) =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 11) { h11 with x5 := y, x6 := x } u.a12)
        h11.x4 (~~~h11.x4) h11.x4 (~~~h11.x4) := by
    have hfun : (fun x y => (setVar2 u ⟨4, by decide⟩ ⟨5, by decide⟩ x y).localRes 18) =
        fun x y => u.w 18 - (smallSigma1 (u.w 16) +
          impliedWord (u.coeff 11) { h11 with x5 := y, x6 := x } u.a12 +
          smallSigma0 (u.w 3) + u.w 2) := by funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C_s (mixedDiff2_const_s ..) (mixedDiff2_const_s ..)
      (mixedDiff2_const_s ..) (mixedDiff2_const_s ..)
  have hswap : mixedDiff2 (fun x y => impliedWord (u.coeff 11) { h11 with x5 := y, x6 := x } u.a12)
      h11.x4 (~~~h11.x4) h11.x4 (~~~h11.x4) =
      mixedDiff2 (fun y x => impliedWord (u.coeff 11) { h11 with x5 := y, x6 := x } u.a12)
        h11.x4 (~~~h11.x4) h11.x4 (~~~h11.x4) := by
    simp only [mixedDiff2, BitVec.sub_eq_add_neg]; ac_rfl
  rw [hmd, hswap] at h0
  exact neg_ne_zero_s (impliedWord_mixedDiff2_d5_d6_bit0_ne_zero (u.coeff 11) h11 u.a12) h0

/-- New Edge 21 (`5-6`): `(a6, a7)` universally coupled in `E19` (`W[12]` `d=6, d=5`, ZERO pins on `e`). -/
theorem coupled_a6_a7 (u : Unfrozen20) : ¬ AddSep4 u ⟨5, by decide⟩ ⟨6, by decide⟩ := by
  intro hsep
  let h12 := streamHistory u.obs 12
  have h0 := hsep.2.2.2 h12.x4 (~~~h12.x4) h12.x4 (~~~h12.x4)
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨5, by decide⟩ ⟨6, by decide⟩ x y).localRes 19)
      h12.x4 (~~~h12.x4) h12.x4 (~~~h12.x4) =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 12) { h12 with x5 := y, x6 := x } (historyOf u.target).x7)
        h12.x4 (~~~h12.x4) h12.x4 (~~~h12.x4) := by
    have hfun : (fun x y => (setVar2 u ⟨5, by decide⟩ ⟨6, by decide⟩ x y).localRes 19) =
        fun x y => u.w 19 - (smallSigma1 (u.w 17) +
          impliedWord (u.coeff 12) { h12 with x5 := y, x6 := x } (historyOf u.target).x7 +
          smallSigma0 (u.w 4) + u.w 3) := by funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C_s (mixedDiff2_const_s ..) (mixedDiff2_const_s ..)
      (mixedDiff2_const_s ..) (mixedDiff2_const_s ..)
  have hswap : mixedDiff2 (fun x y => impliedWord (u.coeff 12) { h12 with x5 := y, x6 := x } (historyOf u.target).x7)
      h12.x4 (~~~h12.x4) h12.x4 (~~~h12.x4) =
      mixedDiff2 (fun y x => impliedWord (u.coeff 12) { h12 with x5 := y, x6 := x } (historyOf u.target).x7)
        h12.x4 (~~~h12.x4) h12.x4 (~~~h12.x4) := by
    simp only [mixedDiff2, BitVec.sub_eq_add_neg]; ac_rfl
  rw [hmd, hswap] at h0
  exact neg_ne_zero_s (impliedWord_mixedDiff2_d5_d6_bit0_ne_zero (u.coeff 12) h12 (historyOf u.target).x7) h0

/-- New Edge 22 (`6-7`): `(a7, a8)` universally coupled in `E18` (`W[11]` `d=4, d=3`, ZERO pins). -/
theorem coupled_a7_a8 (u : Unfrozen20) : ¬ AddSep4 u ⟨6, by decide⟩ ⟨7, by decide⟩ := by
  intro hsep
  let h11 := streamHistory u.obs 11
  rcases impliedWord_mixedDiff2_d4_d3_ne_zero (u.coeff 11) h11 u.a12 with ⟨x0, x1, hne⟩
  have h0 := hsep.2.2.1 x0 x1 0#32 msb
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨6, by decide⟩ ⟨7, by decide⟩ x y).localRes 18) x0 x1 0#32 msb =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 11) { h11 with x4 := x, x3 := y } u.a12) x0 x1 0#32 msb := by
    have hfun : (fun x y => (setVar2 u ⟨6, by decide⟩ ⟨7, by decide⟩ x y).localRes 18) =
        fun x y => u.w 18 - (smallSigma1 (u.w 16) +
          impliedWord (u.coeff 11) { h11 with x4 := x, x3 := y } u.a12 +
          smallSigma0 (u.w 3) + u.w 2) := by funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C_s (mixedDiff2_const_s ..) (mixedDiff2_const_s ..)
      (mixedDiff2_const_s ..) (mixedDiff2_const_s ..)
  rw [hmd] at h0
  exact neg_ne_zero_s hne h0

/-- New Edge 23 (`7-8`): `(a8, a9)` universally coupled in `E19` (`W[12]` `d=4, d=3`, ZERO pins). -/
theorem coupled_a8_a9 (u : Unfrozen20) : ¬ AddSep4 u ⟨7, by decide⟩ ⟨8, by decide⟩ := by
  intro hsep
  let h12 := streamHistory u.obs 12
  rcases impliedWord_mixedDiff2_d4_d3_ne_zero (u.coeff 12) h12 (historyOf u.target).x7 with ⟨x0, x1, hne⟩
  have h0 := hsep.2.2.2 x0 x1 0#32 msb
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨7, by decide⟩ ⟨8, by decide⟩ x y).localRes 19) x0 x1 0#32 msb =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 12) { h12 with x4 := x, x3 := y } (historyOf u.target).x7) x0 x1 0#32 msb := by
    have hfun : (fun x y => (setVar2 u ⟨7, by decide⟩ ⟨8, by decide⟩ x y).localRes 19) =
        fun x y => u.w 19 - (smallSigma1 (u.w 17) +
          impliedWord (u.coeff 12) { h12 with x4 := x, x3 := y } (historyOf u.target).x7 +
          smallSigma0 (u.w 4) + u.w 3) := by funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C_s (mixedDiff2_const_s ..) (mixedDiff2_const_s ..)
      (mixedDiff2_const_s ..) (mixedDiff2_const_s ..)
  rw [hmd] at h0
  exact neg_ne_zero_s hne h0

/-! ## Section 3: Certified 23-Edge Graph `G23`, 3-Connected Core `{a4..a12}`, & Pinned Wagner Cut Barriers -/

/-- Exact Boolean adjacency matrix of the 23 Lean-proved universal coupling edges on `Unfrozen20`. -/
def adj23 (p q : Fin 12) : Bool :=
  let a := Nat.min p.val q.val
  let b := Nat.max p.val q.val
  (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 2 && b == 3) || (a == 3 && b == 4) ||
  (a == 4 && b == 5) || (a == 5 && b == 6) || (a == 6 && b == 7) || (a == 7 && b == 8) ||
  (a == 2 && b == 8) || (a == 3 && b == 8) || (a == 4 && b == 8) ||
  (a == 3 && b == 9) || (a == 4 && b == 9) || (a == 5 && b == 9) || (a == 6 && b == 9) ||
  (a == 4 && b == 10) || (a == 5 && b == 10) || (a == 6 && b == 10) || (a == 7 && b == 10) ||
  (a == 5 && b == 11) || (a == 6 && b == 11) || (a == 7 && b == 11) || (a == 8 && b == 11)

private theorem addSep4_symm_comm {u : Unfrozen20} {p q : Fin 12}
    (hcomm : ∀ x y, setVar2 u p q x y = setVar2 u q p y x) (h : AddSep4 u p q) :
    AddSep4 u q p := by
  have swap (F : Word → Word → Word) (x0 x1 y0 y1 : Word) :
      mixedDiff2 (fun y x => F x y) y0 y1 x0 x1 = mixedDiff2 F x0 x1 y0 y1 := by
    simp only [mixedDiff2, BitVec.sub_eq_add_neg]; ac_rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x0 x1 y0 y1; have h1 := h.1 y0 y1 x0 x1
    rwa [← swap, show (fun y x => (setVar2 u p q x y).localRes 16) =
      (fun y x => (setVar2 u q p y x).localRes 16) from funext fun _ => funext fun _ => by rw [hcomm]] at h1
  · intro x0 x1 y0 y1; have h1 := h.2.1 y0 y1 x0 x1
    rwa [← swap, show (fun y x => (setVar2 u p q x y).localRes 17) =
      (fun y x => (setVar2 u q p y x).localRes 17) from funext fun _ => funext fun _ => by rw [hcomm]] at h1
  · intro x0 x1 y0 y1; have h1 := h.2.2.1 y0 y1 x0 x1
    rwa [← swap, show (fun y x => (setVar2 u p q x y).localRes 18) =
      (fun y x => (setVar2 u q p y x).localRes 18) from funext fun _ => funext fun _ => by rw [hcomm]] at h1
  · intro x0 x1 y0 y1; have h1 := h.2.2.2 y0 y1 x0 x1
    rwa [← swap, show (fun y x => (setVar2 u p q x y).localRes 19) =
      (fun y x => (setVar2 u q p y x).localRes 19) from funext fun _ => funext fun _ => by rw [hcomm]] at h1

private theorem adj23_symm (p q : Fin 12) : adj23 p q = adj23 q p := by
  have h : ∀ a b : Fin 12, adj23 a b = adj23 b a := by decide
  exact h p q

/-- **Soundness of the 23-Edge Universal Coupling Graph `G23`**:
Every edge of `adj23` is universally coupled (`¬ AddSep4 u p q`) across ALL `u : Unfrozen20`. -/
theorem adj23_sound (u : Unfrozen20) (p q : Fin 12) (h : adj23 p q = true) :
    ¬ AddSep4 u p q := by
  rcases p with ⟨pv, hpv⟩; rcases q with ⟨qv, hqv⟩
  match pv, qv with
  | 0, 1 => exact coupled_a1_a2 u
  | 1, 0 => exact fun hs => coupled_a1_a2 u (addSep4_symm_comm (fun _ _ => rfl) hs)
  | 1, 2 => exact coupled_a2_a3 u
  | 2, 1 => exact fun hs => coupled_a2_a3 u (addSep4_symm_comm (fun _ _ => rfl) hs)
  | 2, 3 => exact coupled_a3_a4 u
  | 3, 2 => exact fun hs => coupled_a3_a4 u (addSep4_symm_comm (fun _ _ => rfl) hs)
  | 3, 4 => exact coupled_a4_a5 u
  | 4, 3 => exact fun hs => coupled_a4_a5 u (addSep4_symm_comm (fun _ _ => rfl) hs)
  | 4, 5 => exact coupled_a5_a6 u
  | 5, 4 => exact fun hs => coupled_a5_a6 u (addSep4_symm_comm (fun _ _ => rfl) hs)
  | 5, 6 => exact coupled_a6_a7 u
  | 6, 5 => exact fun hs => coupled_a6_a7 u (addSep4_symm_comm (fun _ _ => rfl) hs)
  | 6, 7 => exact coupled_a7_a8 u
  | 7, 6 => exact fun hs => coupled_a7_a8 u (addSep4_symm_comm (fun _ _ => rfl) hs)
  | 7, 8 => exact coupled_a8_a9 u
  | 8, 7 => exact fun hs => coupled_a8_a9 u (addSep4_symm_comm (fun _ _ => rfl) hs)
  | 2, 8 => exact coupled_a3_a9 u
  | 8, 2 => exact fun hs => coupled_a3_a9 u (addSep4_symm_comm (fun _ _ => rfl) hs)
  | 3, 8 => exact coupled_a4_a9 u
  | 8, 3 => exact fun hs => coupled_a4_a9 u (addSep4_symm_comm (fun _ _ => rfl) hs)
  | 4, 8 => exact coupled_a5_a9 u
  | 8, 4 => exact fun hs => coupled_a5_a9 u (addSep4_symm_comm (fun _ _ => rfl) hs)
  | 3, 9 => exact coupled_a4_a10 u
  | 9, 3 => exact fun hs => coupled_a4_a10 u (addSep4_symm_comm (fun _ _ => rfl) hs)
  | 4, 9 => exact coupled_a5_a10 u
  | 9, 4 => exact fun hs => coupled_a5_a10 u (addSep4_symm_comm (fun _ _ => rfl) hs)
  | 5, 9 => exact coupled_a6_a10 u
  | 9, 5 => exact fun hs => coupled_a6_a10 u (addSep4_symm_comm (fun _ _ => rfl) hs)
  | 6, 9 => exact coupled_a7_a10 u
  | 9, 6 => exact fun hs => coupled_a7_a10 u (addSep4_symm_comm (fun _ _ => rfl) hs)
  | 4, 10 => exact coupled_a5_a11 u
  | 10, 4 => exact fun hs => coupled_a5_a11 u (addSep4_symm_comm (fun _ _ => rfl) hs)
  | 5, 10 => exact coupled_a6_a11 u
  | 10, 5 => exact fun hs => coupled_a6_a11 u (addSep4_symm_comm (fun _ _ => rfl) hs)
  | 6, 10 => exact coupled_a7_a11 u
  | 10, 6 => exact fun hs => coupled_a7_a11 u (addSep4_symm_comm (fun _ _ => rfl) hs)
  | 7, 10 => exact coupled_a8_a11 u
  | 10, 7 => exact fun hs => coupled_a8_a11 u (addSep4_symm_comm (fun _ _ => rfl) hs)
  | 5, 11 => exact coupled_a6_a12 u
  | 11, 5 => exact fun hs => coupled_a6_a12 u (addSep4_symm_comm (fun _ _ => rfl) hs)
  | 6, 11 => exact coupled_a7_a12 u
  | 11, 6 => exact fun hs => coupled_a7_a12 u (addSep4_symm_comm (fun _ _ => rfl) hs)
  | 7, 11 => exact coupled_a8_a12 u
  | 11, 7 => exact fun hs => coupled_a8_a12 u (addSep4_symm_comm (fun _ _ => rfl) hs)
  | 8, 11 => exact coupled_a9_a12 u
  | 11, 8 => exact fun hs => coupled_a9_a12 u (addSep4_symm_comm (fun _ _ => rfl) hs)
  | 0, 0 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7 | 0, 8 | 0, 9 | 0, 10 | 0, 11
  | 1, 1 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7 | 1, 8 | 1, 9 | 1, 10 | 1, 11
  | 2, 0 | 2, 2 | 2, 4 | 2, 5 | 2, 6 | 2, 7 | 2, 9 | 2, 10 | 2, 11
  | 3, 0 | 3, 1 | 3, 3 | 3, 5 | 3, 6 | 3, 7 | 3, 10 | 3, 11
  | 4, 0 | 4, 1 | 4, 2 | 4, 4 | 4, 6 | 4, 7 | 4, 11
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 5 | 5, 7 | 5, 8
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 6 | 6, 8
  | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 7 | 7, 9
  | 8, 0 | 8, 1 | 8, 5 | 8, 6 | 8, 8 | 8, 9 | 8, 10
  | 9, 0 | 9, 1 | 9, 2 | 9, 7 | 9, 8 | 9, 9 | 9, 10 | 9, 11
  | 10, 0 | 10, 1 | 10, 2 | 10, 3 | 10, 8 | 10, 9 | 10, 10 | 10, 11
  | 11, 0 | 11, 1 | 11, 2 | 11, 3 | 11, 4 | 11, 9 | 11, 10 | 11, 11 =>
    simp [adj23] at h
  | _ + 12, _ => omega
  | _, _ + 12 => omega

private def f0 : Fin 12 := ⟨0, by decide⟩
private def f1 : Fin 12 := ⟨1, by decide⟩
private def f2 : Fin 12 := ⟨2, by decide⟩
private def f3 : Fin 12 := ⟨3, by decide⟩
private def f4 : Fin 12 := ⟨4, by decide⟩
private def f5 : Fin 12 := ⟨5, by decide⟩
private def f6 : Fin 12 := ⟨6, by decide⟩
private def f7 : Fin 12 := ⟨7, by decide⟩
private def f8 : Fin 12 := ⟨8, by decide⟩
private def f9 : Fin 12 := ⟨9, by decide⟩
private def f10 : Fin 12 := ⟨10, by decide⟩
private def f11 : Fin 12 := ⟨11, by decide⟩

private def pinInd (active : Fin 12 → Bool) (i : Fin 12) : Nat :=
  if !active i then 1 else 0

private theorem pinCount_eq_sum (active : Fin 12 → Bool) :
    (List.finRange 12).countP (fun p => !active p) =
      pinInd active f0 + pinInd active f1 + pinInd active f2 + pinInd active f3 +
      pinInd active f4 + pinInd active f5 + pinInd active f6 + pinInd active f7 +
      pinInd active f8 + pinInd active f9 + pinInd active f10 + pinInd active f11 := by
  have hfr : List.finRange 12 = [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11] := by decide
  rw [hfr]
  simp only [List.countP_cons, List.countP_nil, pinInd]
  omega

private theorem adj_same_group {u : Unfrozen20} {α : Type}
    {active : Fin 12 → Bool} {group : Fin 12 → α}
    (hsep : ∀ p q : Fin 12, active p = true → active q = true →
      group p ≠ group q → AddSep4 u p q)
    {p q : Fin 12} (hadj : adj23 p q = true)
    (hp : active p = true) (hq : active q = true) :
    group p = group q :=
  Classical.byContradiction fun hne => adj23_sound u p q hadj (hsep p q hp hq hne)

private theorem path2_cut {u : Unfrozen20} {α : Type}
    {active : Fin 12 → Bool} {group : Fin 12 → α}
    (hsep : ∀ p q : Fin 12, active p = true → active q = true →
      group p ≠ group q → AddSep4 u p q)
    {a b c : Fin 12} (h1 : adj23 a b = true) (h2 : adj23 b c = true)
    (ha : active a = true) (hc : active c = true) (hne : group a ≠ group c) :
    pinInd active b = 1 := by
  cases hb : active b
  · simp [pinInd, hb]
  · exfalso
    exact hne ((adj_same_group hsep h1 ha hb).trans (adj_same_group hsep h2 hb hc))

private theorem path3_cut {u : Unfrozen20} {α : Type}
    {active : Fin 12 → Bool} {group : Fin 12 → α}
    (hsep : ∀ p q : Fin 12, active p = true → active q = true →
      group p ≠ group q → AddSep4 u p q)
    {a b c d : Fin 12} (h1 : adj23 a b = true) (h2 : adj23 b c = true) (h3 : adj23 c d = true)
    (ha : active a = true) (hd : active d = true) (hne : group a ≠ group d) :
    1 ≤ pinInd active b + pinInd active c := by
  by_cases hb : active b = true
  · by_cases hc : active c = true
    · exfalso
      exact hne ((adj_same_group hsep h1 ha hb).trans
        ((adj_same_group hsep h2 hb hc).trans (adj_same_group hsep h3 hc hd)))
    · have hcf : active c = false := by cases h : active c; rfl; exact absurd h hc
      simp only [pinInd, hcf, Bool.not_false, ↓reduceIte]; omega
  · have hbf : active b = false := by cases h : active b; rfl; exact absurd h hb
    simp only [pinInd, hbf, Bool.not_false, ↓reduceIte]; omega

private theorem path4_cut {u : Unfrozen20} {α : Type}
    {active : Fin 12 → Bool} {group : Fin 12 → α}
    (hsep : ∀ p q : Fin 12, active p = true → active q = true →
      group p ≠ group q → AddSep4 u p q)
    {a b c d e : Fin 12}
    (h1 : adj23 a b = true) (h2 : adj23 b c = true) (h3 : adj23 c d = true) (h4 : adj23 d e = true)
    (ha : active a = true) (he : active e = true) (hne : group a ≠ group e) :
    1 ≤ pinInd active b + pinInd active c + pinInd active d := by
  by_cases hb : active b = true
  · by_cases hc : active c = true
    · by_cases hd : active d = true
      · exfalso
        exact hne ((adj_same_group hsep h1 ha hb).trans
          ((adj_same_group hsep h2 hb hc).trans
            ((adj_same_group hsep h3 hc hd).trans (adj_same_group hsep h4 hd he))))
      · have hdf : active d = false := by cases h : active d; rfl; exact absurd h hd
        simp only [pinInd, hdf, Bool.not_false, ↓reduceIte]; omega
    · have hcf : active c = false := by cases h : active c; rfl; exact absurd h hc
      simp only [pinInd, hcf, Bool.not_false, ↓reduceIte]; omega
  · have hbf : active b = false := by cases h : active b; rfl; exact absurd h hb
    simp only [pinInd, hbf, Bool.not_false, ↓reduceIte]; omega

private theorem core9_ordered_sep {u : Unfrozen20} {α : Type}
    {active : Fin 12 → Bool} {group : Fin 12 → α}
    (hsep : ∀ p q : Fin 12, active p = true → active q = true →
      group p ≠ group q → AddSep4 u p q)
    {p q : Fin 12} (hp3 : 3 ≤ p.val) (hpq : p.val < q.val)
    (hp : active p = true) (hq : active q = true) (hne : group p ≠ group q) :
    3 ≤ (List.finRange 12).countP (fun x => !active x) := by
  rw [pinCount_eq_sum]
  rcases p with ⟨pv, hpv⟩; rcases q with ⟨qv, hqv⟩
  dsimp only at hp3 hpq
  match pv, qv with
  | 3, 4 | 3, 8 | 3, 9 | 4, 5 | 4, 8 | 4, 9 | 4, 10 | 5, 6 | 5, 9 | 5, 10 | 5, 11
  | 6, 7 | 6, 9 | 6, 10 | 6, 11 | 7, 8 | 7, 10 | 7, 11 | 8, 11 =>
    exact absurd (adj_same_group hsep (by simp [adj23]) hp hq) hne
  | 3, 5 =>
    have h1 := path2_cut hsep (a := f3) (b := f4) (c := f5) (by decide) (by decide) hp hq hne
    have h2 := path2_cut hsep (a := f3) (b := f9) (c := f5) (by decide) (by decide) hp hq hne
    have h3 := path3_cut hsep (a := f3) (b := f8) (c := f11) (d := f5) (by decide) (by decide) (by decide) hp hq hne
    omega
  | 3, 6 =>
    have h1 := path2_cut hsep (a := f3) (b := f9) (c := f6) (by decide) (by decide) hp hq hne
    have h2 := path3_cut hsep (a := f3) (b := f4) (c := f5) (d := f6) (by decide) (by decide) (by decide) hp hq hne
    have h3 := path3_cut hsep (a := f3) (b := f8) (c := f7) (d := f6) (by decide) (by decide) (by decide) hp hq hne
    omega
  | 3, 7 =>
    have h1 := path2_cut hsep (a := f3) (b := f8) (c := f7) (by decide) (by decide) hp hq hne
    have h2 := path3_cut hsep (a := f3) (b := f4) (c := f10) (d := f7) (by decide) (by decide) (by decide) hp hq hne
    have h3 := path3_cut hsep (a := f3) (b := f9) (c := f6) (d := f7) (by decide) (by decide) (by decide) hp hq hne
    omega
  | 3, 10 =>
    have h1 := path2_cut hsep (a := f3) (b := f4) (c := f10) (by decide) (by decide) hp hq hne
    have h2 := path3_cut hsep (a := f3) (b := f9) (c := f5) (d := f10) (by decide) (by decide) (by decide) hp hq hne
    have h3 := path3_cut hsep (a := f3) (b := f8) (c := f7) (d := f10) (by decide) (by decide) (by decide) hp hq hne
    omega
  | 3, 11 =>
    have h1 := path2_cut hsep (a := f3) (b := f8) (c := f11) (by decide) (by decide) hp hq hne
    have h2 := path3_cut hsep (a := f3) (b := f4) (c := f5) (d := f11) (by decide) (by decide) (by decide) hp hq hne
    have h3 := path3_cut hsep (a := f3) (b := f9) (c := f6) (d := f11) (by decide) (by decide) (by decide) hp hq hne
    omega
  | 4, 6 =>
    have h1 := path2_cut hsep (a := f4) (b := f5) (c := f6) (by decide) (by decide) hp hq hne
    have h2 := path2_cut hsep (a := f4) (b := f9) (c := f6) (by decide) (by decide) hp hq hne
    have h3 := path2_cut hsep (a := f4) (b := f10) (c := f6) (by decide) (by decide) hp hq hne
    omega
  | 4, 7 =>
    have h1 := path2_cut hsep (a := f4) (b := f8) (c := f7) (by decide) (by decide) hp hq hne
    have h2 := path2_cut hsep (a := f4) (b := f10) (c := f7) (by decide) (by decide) hp hq hne
    have h3 := path3_cut hsep (a := f4) (b := f5) (c := f6) (d := f7) (by decide) (by decide) (by decide) hp hq hne
    omega
  | 4, 11 =>
    have h1 := path2_cut hsep (a := f4) (b := f5) (c := f11) (by decide) (by decide) hp hq hne
    have h2 := path2_cut hsep (a := f4) (b := f8) (c := f11) (by decide) (by decide) hp hq hne
    have h3 := path3_cut hsep (a := f4) (b := f10) (c := f7) (d := f11) (by decide) (by decide) (by decide) hp hq hne
    omega
  | 5, 7 =>
    have h1 := path2_cut hsep (a := f5) (b := f6) (c := f7) (by decide) (by decide) hp hq hne
    have h2 := path2_cut hsep (a := f5) (b := f10) (c := f7) (by decide) (by decide) hp hq hne
    have h3 := path2_cut hsep (a := f5) (b := f11) (c := f7) (by decide) (by decide) hp hq hne
    omega
  | 5, 8 =>
    have h1 := path2_cut hsep (a := f5) (b := f4) (c := f8) (by decide) (by decide) hp hq hne
    have h2 := path2_cut hsep (a := f5) (b := f11) (c := f8) (by decide) (by decide) hp hq hne
    have h3 := path3_cut hsep (a := f5) (b := f6) (c := f7) (d := f8) (by decide) (by decide) (by decide) hp hq hne
    omega
  | 6, 8 =>
    have h1 := path2_cut hsep (a := f6) (b := f7) (c := f8) (by decide) (by decide) hp hq hne
    have h2 := path2_cut hsep (a := f6) (b := f11) (c := f8) (by decide) (by decide) hp hq hne
    have h3 := path3_cut hsep (a := f6) (b := f5) (c := f4) (d := f8) (by decide) (by decide) (by decide) hp hq hne
    omega
  | 7, 9 =>
    have h1 := path2_cut hsep (a := f7) (b := f6) (c := f9) (by decide) (by decide) hp hq hne
    have h2 := path3_cut hsep (a := f7) (b := f10) (c := f4) (d := f9) (by decide) (by decide) (by decide) hp hq hne
    have h3 := path3_cut hsep (a := f7) (b := f11) (c := f5) (d := f9) (by decide) (by decide) (by decide) hp hq hne
    omega
  | 8, 9 =>
    have h1 := path2_cut hsep (a := f8) (b := f3) (c := f9) (by decide) (by decide) hp hq hne
    have h2 := path2_cut hsep (a := f8) (b := f4) (c := f9) (by decide) (by decide) hp hq hne
    have h3 := path3_cut hsep (a := f8) (b := f11) (c := f5) (d := f9) (by decide) (by decide) (by decide) hp hq hne
    omega
  | 8, 10 =>
    have h1 := path2_cut hsep (a := f8) (b := f4) (c := f10) (by decide) (by decide) hp hq hne
    have h2 := path2_cut hsep (a := f8) (b := f7) (c := f10) (by decide) (by decide) hp hq hne
    have h3 := path3_cut hsep (a := f8) (b := f11) (c := f5) (d := f10) (by decide) (by decide) (by decide) hp hq hne
    omega
  | 9, 10 =>
    have h1 := path2_cut hsep (a := f9) (b := f4) (c := f10) (by decide) (by decide) hp hq hne
    have h2 := path2_cut hsep (a := f9) (b := f5) (c := f10) (by decide) (by decide) hp hq hne
    have h3 := path2_cut hsep (a := f9) (b := f6) (c := f10) (by decide) (by decide) hp hq hne
    omega
  | 9, 11 =>
    have h1 := path2_cut hsep (a := f9) (b := f5) (c := f11) (by decide) (by decide) hp hq hne
    have h2 := path2_cut hsep (a := f9) (b := f6) (c := f11) (by decide) (by decide) hp hq hne
    have h3 := path3_cut hsep (a := f9) (b := f3) (c := f8) (d := f11) (by decide) (by decide) (by decide) hp hq hne
    omega
  | 10, 11 =>
    have h1 := path2_cut hsep (a := f10) (b := f5) (c := f11) (by decide) (by decide) hp hq hne
    have h2 := path2_cut hsep (a := f10) (b := f6) (c := f11) (by decide) (by decide) hp hq hne
    have h3 := path2_cut hsep (a := f10) (b := f7) (c := f11) (by decide) (by decide) hp hq hne
    omega
  | 0, _ | 1, _ | 2, _ | _, 0 | _, 1 | _, 2 | _, 3
  | 4, 4 | 5, 4 | 5, 5 | 6, 4 | 6, 5 | 6, 6 | 7, 4 | 7, 5 | 7, 6 | 7, 7
  | 8, 4 | 8, 5 | 8, 6 | 8, 7 | 8, 8 | 9, 4 | 9, 5 | 9, 6 | 9, 7 | 9, 8 | 9, 9
  | 10, 4 | 10, 5 | 10, 6 | 10, 7 | 10, 8 | 10, 9 | 10, 10
  | 11, 4 | 11, 5 | 11, 6 | 11, 7 | 11, 8 | 11, 9 | 11, 10 | 11, 11
  | _ + 12, _ | _, _ + 12 => omega

/-- **3-Vertex-Connectivity of the 9-Word Core `{a4..a12}` on `Unfrozen20`**:
For EVERY `u : Unfrozen20` (all `2^256` IVs & targets), putting ANY two active words from
`{a4..a12}` (`3 ≤ p.val, 3 ≤ q.val`) into distinct additive groups across `{E16..E19}` ALREADY
forces at least **`3` pinned interior words**. -/
theorem r20_core9_3connected {α : Type} (u : Unfrozen20)
    (active : Fin 12 → Bool) (group : Fin 12 → α)
    (hsep : ∀ p q : Fin 12, active p = true → active q = true →
      group p ≠ group q → AddSep4 u p q)
    {p q : Fin 12} (hp3 : 3 ≤ p.val) (hq3 : 3 ≤ q.val)
    (hp : active p = true) (hq : active q = true) (hne : group p ≠ group q) :
    3 ≤ (List.finRange 12).countP (fun x => !active x) := by
  by_cases hlt : p.val < q.val
  · exact core9_ordered_sep hsep hp3 hlt hp hq hne
  · have hgt : q.val < p.val := by
      have hne_pq : p ≠ q := fun heq => hne (congrArg group heq)
      have : p.val ≠ q.val := fun hv => hne_pq (Fin.ext hv)
      omega
    exact core9_ordered_sep hsep hq3 hgt hq hp (Ne.symm hne)

private theorem triple_02z_needs_3_pins {u : Unfrozen20} {α : Type}
    {active : Fin 12 → Bool} {group : Fin 12 → α}
    (hsep : ∀ p q : Fin 12, active p = true → active q = true →
      group p ≠ group q → AddSep4 u p q)
    {z : Fin 12} (hz3 : 3 ≤ z.val)
    (h0 : active f0 = true) (h2 : active f2 = true) (hz : active z = true)
    (h02 : group f0 ≠ group f2) (h2z : group f2 ≠ group z) :
    3 ≤ (List.finRange 12).countP (fun x => !active x) := by
  rw [pinCount_eq_sum]
  have hp1 := path2_cut hsep (b := f1) (by decide) (by decide) h0 h2 h02
  rcases z with ⟨zv, hzv⟩
  dsimp only at hz3
  match zv with
  | 3 => exact absurd (adj_same_group hsep (p := f2) (q := f3) (by decide) h2 hz) h2z
  | 8 => exact absurd (adj_same_group hsep (p := f2) (q := f8) (by decide) h2 hz) h2z
  | 4 =>
    have hA := path2_cut hsep (a := f2) (b := f3) (c := f4) (by decide) (by decide) h2 hz h2z
    have hB := path2_cut hsep (a := f2) (b := f8) (c := f4) (by decide) (by decide) h2 hz h2z
    omega
  | 5 =>
    have hA := path3_cut hsep (a := f2) (b := f3) (c := f4) (d := f5) (by decide) (by decide) (by decide) h2 hz h2z
    have hB := path3_cut hsep (a := f2) (b := f8) (c := f11) (d := f5) (by decide) (by decide) (by decide) h2 hz h2z
    omega
  | 6 =>
    have hA := path3_cut hsep (a := f2) (b := f3) (c := f9) (d := f6) (by decide) (by decide) (by decide) h2 hz h2z
    have hB := path3_cut hsep (a := f2) (b := f8) (c := f7) (d := f6) (by decide) (by decide) (by decide) h2 hz h2z
    omega
  | 7 =>
    have hA := path2_cut hsep (a := f2) (b := f8) (c := f7) (by decide) (by decide) h2 hz h2z
    have hB := path4_cut hsep (a := f2) (b := f3) (c := f4) (d := f10) (e := f7) (by decide) (by decide) (by decide) (by decide) h2 hz h2z
    omega
  | 9 =>
    have hA := path2_cut hsep (a := f2) (b := f3) (c := f9) (by decide) (by decide) h2 hz h2z
    have hB := path3_cut hsep (a := f2) (b := f8) (c := f4) (d := f9) (by decide) (by decide) (by decide) h2 hz h2z
    omega
  | 10 =>
    have hA := path3_cut hsep (a := f2) (b := f3) (c := f4) (d := f10) (by decide) (by decide) (by decide) h2 hz h2z
    have hB := path3_cut hsep (a := f2) (b := f8) (c := f7) (d := f10) (by decide) (by decide) (by decide) h2 hz h2z
    omega
  | 11 =>
    have hA := path2_cut hsep (a := f2) (b := f8) (c := f11) (by decide) (by decide) h2 hz h2z
    have hB := path4_cut hsep (a := f2) (b := f3) (c := f4) (d := f5) (e := f11) (by decide) (by decide) (by decide) (by decide) h2 hz h2z
    omega
  | 0 | 1 | 2 | _ + 12 => omega

private theorem ordered3_needs_3_pins {u : Unfrozen20} {α : Type}
    {active : Fin 12 → Bool} {group : Fin 12 → α}
    (hsep : ∀ p q : Fin 12, active p = true → active q = true →
      group p ≠ group q → AddSep4 u p q)
    {a b c : Fin 12} (hab : a.val < b.val) (hbc : b.val < c.val)
    (ha : active a = true) (hb : active b = true) (hc : active c = true)
    (hgab : group a ≠ group b) (hgbc : group b ≠ group c) :
    3 ≤ (List.finRange 12).countP (fun x => !active x) := by
  by_cases hb3 : 3 ≤ b.val
  · exact r20_core9_3connected u active group hsep hb3 (by omega) hb hc hgbc
  · have ha0 : a = f0 := by
      have : a.val = 0 ∨ a.val = 1 := by omega
      rcases this with h0 | h1
      · exact Fin.ext h0
      · have hb2 : b = f2 := Fin.ext (by change b.val = 2; omega)
        have ha1 : a = f1 := Fin.ext h1
        rw [ha1] at ha hgab; rw [hb2] at hb hgab
        exact absurd (adj_same_group hsep (by decide) ha hb) hgab
    have hb2 : b = f2 := by
      have : b.val = 1 ∨ b.val = 2 := by omega
      rcases this with h1 | h2
      · have hb1 : b = f1 := Fin.ext h1
        rw [ha0] at ha hgab; rw [hb1] at hb hgab
        exact absurd (adj_same_group hsep (by decide) ha hb) hgab
      · exact Fin.ext h2
    have hc3 : 3 ≤ c.val := by
      have : b.val = 2 := by rw [hb2]; rfl
      omega
    rw [ha0] at ha hgab; rw [hb2] at hb hgab hgbc
    exact triple_02z_needs_3_pins hsep hc3 ha hb hc hgab hgbc

/-- **SHARP 3-Way Wagner Pin Lower Bound on Fixed-IV Round 20**:
For EVERY `u : Unfrozen20` (all `2^256` IVs & targets), ANY 3-way active additive split across
`{E16, E17, E18, E19}` requires pinning at least **`3` interior words** (sharpening `HigherCurves`'s
`≥ 2`). -/
theorem r20_wagner_3way_needs_3_pins (u : Unfrozen20)
    (active : Fin 12 → Bool) (group : Fin 12 → Fin 3)
    (hreal : ∀ g : Fin 3, ∃ p : Fin 12, active p = true ∧ group p = g)
    (hsep : ∀ p q : Fin 12, active p = true → active q = true →
      group p ≠ group q → AddSep4 u p q) :
    3 ≤ (List.finRange 12).countP (fun p => !active p) := by
  rcases hreal ⟨0, by decide⟩ with ⟨p0, hp0, hg0⟩
  rcases hreal ⟨1, by decide⟩ with ⟨p1, hp1, hg1⟩
  rcases hreal ⟨2, by decide⟩ with ⟨p2, hp2, hg2⟩
  have h01 : group p0 ≠ group p1 := by rw [hg0, hg1]; decide
  have h02 : group p0 ≠ group p2 := by rw [hg0, hg2]; decide
  have h12 : group p1 ≠ group p2 := by rw [hg1, hg2]; decide
  have hv01 : p0.val ≠ p1.val := fun h => h01 (congrArg group (Fin.ext h))
  have hv02 : p0.val ≠ p2.val := fun h => h02 (congrArg group (Fin.ext h))
  have hv12 : p1.val ≠ p2.val := fun h => h12 (congrArg group (Fin.ext h))
  by_cases hlt01 : p0.val < p1.val
  · by_cases hlt12 : p1.val < p2.val
    · exact ordered3_needs_3_pins hsep hlt01 hlt12 hp0 hp1 hp2 h01 h12
    · by_cases hlt02 : p0.val < p2.val
      · exact ordered3_needs_3_pins hsep hlt02 (by omega) hp0 hp2 hp1 h02 h12.symm
      · exact ordered3_needs_3_pins hsep (by omega) hlt01 hp2 hp0 hp1 h02.symm h01
  · by_cases hlt02 : p0.val < p2.val
    · exact ordered3_needs_3_pins hsep (by omega) hlt02 hp1 hp0 hp2 h01.symm h02
    · by_cases hlt12 : p1.val < p2.val
      · exact ordered3_needs_3_pins hsep hlt12 (by omega) hp1 hp2 hp0 h12 h02.symm
      · exact ordered3_needs_3_pins hsep (by omega) (by omega) hp2 hp1 hp0 h12.symm h01.symm

private def isOneOf17 (p q r s : Fin 12) : Bool :=
  (p == f0 && q == f2 && r == f9 && s == f10) ||
  (p == f0 && q == f2 && r == f10 && s == f11) ||
  (p == f0 && q == f9 && r == f10 && s == f11) ||
  (p == f1 && q == f9 && r == f10 && s == f11) ||
  (p == f2 && q == f9 && r == f10 && s == f11) ||
  (p == f0 && q == f3 && r == f10 && s == f11) ||
  (p == f1 && q == f3 && r == f10 && s == f11) ||
  (p == f0 && q == f8 && r == f9 && s == f10) ||
  (p == f1 && q == f8 && r == f9 && s == f10) ||
  (p == f0 && q == f2 && r == f4 && s == f6) ||
  (p == f0 && q == f2 && r == f4 && s == f7) ||
  (p == f0 && q == f2 && r == f4 && s == f11) ||
  (p == f0 && q == f2 && r == f5 && s == f7) ||
  (p == f0 && q == f3 && r == f5 && s == f7) ||
  (p == f1 && q == f3 && r == f5 && s == f7) ||
  (p == f0 && q == f2 && r == f7 && s == f9) ||
  (p == f0 && q == f2 && r == f9 && s == f11)

private theorem indep4_all_in_17 :
    (List.finRange 12).all (fun p =>
      (List.finRange 12).all (fun q =>
        if p.val < q.val && !adj23 p q then
          (List.finRange 12).all (fun r =>
            if q.val < r.val && !adj23 p r && !adj23 q r then
              (List.finRange 12).all (fun s =>
                if r.val < s.val && !adj23 p s && !adj23 q s && !adj23 r s then
                  isOneOf17 p q r s
                else true)
            else true)
        else true)) = true := by
  decide

private theorem indep4_ordered_needs_6_pins {u : Unfrozen20} {α : Type}
    {active : Fin 12 → Bool} {group : Fin 12 → α}
    (hsep : ∀ p q : Fin 12, active p = true → active q = true →
      group p ≠ group q → AddSep4 u p q)
    {a b c d : Fin 12} (hab : a.val < b.val) (hbc : b.val < c.val) (hcd : c.val < d.val)
    (ha : active a = true) (hb : active b = true) (hc : active c = true) (hd : active d = true)
    (hgab : group a ≠ group b) (hgac : group a ≠ group c) (hgad : group a ≠ group d)
    (hgbc : group b ≠ group c) (hgbd : group b ≠ group d) (hgcd : group c ≠ group d) :
    6 ≤ (List.finRange 12).countP (fun x => !active x) := by
  have hne_ab : adj23 a b = false := by
    cases h : adj23 a b
    · rfl
    · exact absurd (adj_same_group hsep h ha hb) hgab
  have hne_ac : adj23 a c = false := by
    cases h : adj23 a c
    · rfl
    · exact absurd (adj_same_group hsep h ha hc) hgac
  have hne_ad : adj23 a d = false := by
    cases h : adj23 a d
    · rfl
    · exact absurd (adj_same_group hsep h ha hd) hgad
  have hne_bc : adj23 b c = false := by
    cases h : adj23 b c
    · rfl
    · exact absurd (adj_same_group hsep h hb hc) hgbc
  have hne_bd : adj23 b d = false := by
    cases h : adj23 b d
    · rfl
    · exact absurd (adj_same_group hsep h hb hd) hgbd
  have hne_cd : adj23 c d = false := by
    cases h : adj23 c d
    · rfl
    · exact absurd (adj_same_group hsep h hc hd) hgcd
  have h17b : isOneOf17 a b c d = true := by
    have h1 := List.all_eq_true.mp indep4_all_in_17 a (List.mem_finRange a)
    have h2 := List.all_eq_true.mp h1 b (List.mem_finRange b)
    simp only [hab, decide_true, hne_ab, Bool.not_false, Bool.and_self, ↓reduceIte] at h2
    have h3 := List.all_eq_true.mp h2 c (List.mem_finRange c)
    simp only [hbc, decide_true, hne_ac, hne_bc, Bool.not_false, Bool.and_self, ↓reduceIte] at h3
    have h4 := List.all_eq_true.mp h3 d (List.mem_finRange d)
    simpa only [hcd, decide_true, hne_ad, hne_bd, hne_cd, Bool.not_false, Bool.and_self, ↓reduceIte] using h4
  rw [pinCount_eq_sum]
  simp only [isOneOf17, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h17b
  rcases h17b with ((((((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
  all_goals rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  · -- (0, 2, 9, 10)
    have h1 := path2_cut hsep (b := f1) (by decide) (by decide) ha hb hgab
    have h2 := path2_cut hsep (b := f3) (by decide) (by decide) hb hc hgbc
    have h3 := path2_cut hsep (b := f4) (by decide) (by decide) hc hd hgcd
    have h4 := path2_cut hsep (b := f5) (by decide) (by decide) hc hd hgcd
    have h5 := path2_cut hsep (b := f6) (by decide) (by decide) hc hd hgcd
    have h6 := path3_cut hsep (b := f8) (c := f7) (by decide) (by decide) (by decide) hb hd hgbd
    omega
  · -- (0, 2, 10, 11)
    have h1 := path2_cut hsep (b := f1) (by decide) (by decide) ha hb hgab
    have h2 := path2_cut hsep (b := f5) (by decide) (by decide) hc hd hgcd
    have h3 := path2_cut hsep (b := f6) (by decide) (by decide) hc hd hgcd
    have h4 := path2_cut hsep (b := f7) (by decide) (by decide) hc hd hgcd
    have h5 := path2_cut hsep (b := f8) (by decide) (by decide) hb hd hgbd
    have h6 := path3_cut hsep (b := f3) (c := f4) (by decide) (by decide) (by decide) hb hc hgbc
    omega
  · -- (0, 9, 10, 11)
    have h1 := path2_cut hsep (b := f4) (by decide) (by decide) hb hc hgbc
    have h2 := path2_cut hsep (b := f5) (by decide) (by decide) hb hc hgbc
    have h3 := path2_cut hsep (b := f6) (by decide) (by decide) hb hc hgbc
    have h4 := path2_cut hsep (b := f7) (by decide) (by decide) hc hd hgcd
    have h5 := path4_cut hsep (b := f1) (c := f2) (d := f3) (by decide) (by decide) (by decide) (by decide) ha hb hgab
    have h6 := path4_cut hsep (b := f1) (c := f2) (d := f8) (by decide) (by decide) (by decide) (by decide) ha hd hgad
    have h7 := path3_cut hsep (b := f3) (c := f8) (by decide) (by decide) (by decide) hb hd hgbd
    omega
  · -- (1, 9, 10, 11)
    have h1 := path2_cut hsep (b := f4) (by decide) (by decide) hb hc hgbc
    have h2 := path2_cut hsep (b := f5) (by decide) (by decide) hb hc hgbc
    have h3 := path2_cut hsep (b := f6) (by decide) (by decide) hb hc hgbc
    have h4 := path2_cut hsep (b := f7) (by decide) (by decide) hc hd hgcd
    have h5 := path3_cut hsep (b := f2) (c := f3) (by decide) (by decide) (by decide) ha hb hgab
    have h6 := path3_cut hsep (b := f2) (c := f8) (by decide) (by decide) (by decide) ha hd hgad
    have h7 := path3_cut hsep (b := f3) (c := f8) (by decide) (by decide) (by decide) hb hd hgbd
    omega
  · -- (2, 9, 10, 11)
    have h1 := path2_cut hsep (b := f3) (by decide) (by decide) ha hb hgab
    have h2 := path2_cut hsep (b := f8) (by decide) (by decide) ha hd hgad
    have h3 := path2_cut hsep (b := f4) (by decide) (by decide) hb hc hgbc
    have h4 := path2_cut hsep (b := f5) (by decide) (by decide) hb hc hgbc
    have h5 := path2_cut hsep (b := f6) (by decide) (by decide) hb hc hgbc
    have h6 := path2_cut hsep (b := f7) (by decide) (by decide) hc hd hgcd
    omega
  · -- (0, 3, 10, 11)
    have h1 := path2_cut hsep (b := f4) (by decide) (by decide) hb hc hgbc
    have h2 := path2_cut hsep (b := f5) (by decide) (by decide) hc hd hgcd
    have h3 := path2_cut hsep (b := f6) (by decide) (by decide) hc hd hgcd
    have h4 := path2_cut hsep (b := f7) (by decide) (by decide) hc hd hgcd
    have h5 := path2_cut hsep (b := f8) (by decide) (by decide) hb hd hgbd
    have h6 := path3_cut hsep (b := f1) (c := f2) (by decide) (by decide) (by decide) ha hb hgab
    omega
  · -- (1, 3, 10, 11)
    have h1 := path2_cut hsep (b := f2) (by decide) (by decide) ha hb hgab
    have h2 := path2_cut hsep (b := f4) (by decide) (by decide) hb hc hgbc
    have h3 := path2_cut hsep (b := f5) (by decide) (by decide) hc hd hgcd
    have h4 := path2_cut hsep (b := f6) (by decide) (by decide) hc hd hgcd
    have h5 := path2_cut hsep (b := f7) (by decide) (by decide) hc hd hgcd
    have h6 := path2_cut hsep (b := f8) (by decide) (by decide) hb hd hgbd
    omega
  · -- (0, 8, 9, 10)
    have h1 := path2_cut hsep (b := f3) (by decide) (by decide) hb hc hgbc
    have h2 := path2_cut hsep (b := f4) (by decide) (by decide) hb hc hgbc
    have h3 := path2_cut hsep (b := f5) (by decide) (by decide) hc hd hgcd
    have h4 := path2_cut hsep (b := f6) (by decide) (by decide) hc hd hgcd
    have h5 := path2_cut hsep (b := f7) (by decide) (by decide) hb hd hgbd
    have h6 := path3_cut hsep (b := f1) (c := f2) (by decide) (by decide) (by decide) ha hb hgab
    omega
  · -- (1, 8, 9, 10)
    have h1 := path2_cut hsep (b := f2) (by decide) (by decide) ha hb hgab
    have h2 := path2_cut hsep (b := f3) (by decide) (by decide) hb hc hgbc
    have h3 := path2_cut hsep (b := f4) (by decide) (by decide) hb hc hgbc
    have h4 := path2_cut hsep (b := f5) (by decide) (by decide) hc hd hgcd
    have h5 := path2_cut hsep (b := f6) (by decide) (by decide) hc hd hgcd
    have h6 := path2_cut hsep (b := f7) (by decide) (by decide) hb hd hgbd
    omega
  · -- (0, 2, 4, 6)
    have h1 := path2_cut hsep (b := f1) (by decide) (by decide) ha hb hgab
    have h2 := path2_cut hsep (b := f3) (by decide) (by decide) hb hc hgbc
    have h3 := path2_cut hsep (b := f5) (by decide) (by decide) hc hd hgcd
    have h4 := path2_cut hsep (b := f9) (by decide) (by decide) hc hd hgcd
    have h5 := path2_cut hsep (b := f10) (by decide) (by decide) hc hd hgcd
    have h6 := path3_cut hsep (b := f8) (c := f7) (by decide) (by decide) (by decide) hb hd hgbd
    omega
  · -- (0, 2, 4, 7)
    have h1 := path2_cut hsep (b := f1) (by decide) (by decide) ha hb hgab
    have h2 := path2_cut hsep (b := f3) (by decide) (by decide) hb hc hgbc
    have h3 := path2_cut hsep (b := f8) (by decide) (by decide) hc hd hgcd
    have h4 := path2_cut hsep (b := f10) (by decide) (by decide) hc hd hgcd
    have h5 := path3_cut hsep (b := f5) (c := f6) (by decide) (by decide) (by decide) hc hd hgcd
    have h6 := path3_cut hsep (b := f5) (c := f11) (by decide) (by decide) (by decide) hc hd hgcd
    have h7 := path3_cut hsep (b := f9) (c := f6) (by decide) (by decide) (by decide) hc hd hgcd
    omega
  · -- (0, 2, 4, 11)
    have h1 := path2_cut hsep (b := f1) (by decide) (by decide) ha hb hgab
    have h2 := path2_cut hsep (b := f3) (by decide) (by decide) hb hc hgbc
    have h3 := path2_cut hsep (b := f5) (by decide) (by decide) hc hd hgcd
    have h4 := path2_cut hsep (b := f8) (by decide) (by decide) hc hd hgcd
    have h5 := path3_cut hsep (b := f9) (c := f6) (by decide) (by decide) (by decide) hc hd hgcd
    have h6 := path3_cut hsep (b := f10) (c := f7) (by decide) (by decide) (by decide) hc hd hgcd
    omega
  · -- (0, 2, 5, 7)
    have h1 := path2_cut hsep (b := f1) (by decide) (by decide) ha hb hgab
    have h2 := path2_cut hsep (b := f6) (by decide) (by decide) hc hd hgcd
    have h3 := path2_cut hsep (b := f10) (by decide) (by decide) hc hd hgcd
    have h4 := path2_cut hsep (b := f11) (by decide) (by decide) hc hd hgcd
    have h5 := path2_cut hsep (b := f8) (by decide) (by decide) hb hd hgbd
    have h6 := path3_cut hsep (b := f3) (c := f4) (by decide) (by decide) (by decide) hb hc hgbc
    omega
  · -- (0, 3, 5, 7)
    have h1 := path2_cut hsep (b := f4) (by decide) (by decide) hb hc hgbc
    have h2 := path2_cut hsep (b := f9) (by decide) (by decide) hb hc hgbc
    have h3 := path2_cut hsep (b := f6) (by decide) (by decide) hc hd hgcd
    have h4 := path2_cut hsep (b := f10) (by decide) (by decide) hc hd hgcd
    have h5 := path2_cut hsep (b := f11) (by decide) (by decide) hc hd hgcd
    have h6 := path2_cut hsep (b := f8) (by decide) (by decide) hb hd hgbd
    omega
  · -- (1, 3, 5, 7)
    have h1 := path2_cut hsep (b := f2) (by decide) (by decide) ha hb hgab
    have h2 := path2_cut hsep (b := f4) (by decide) (by decide) hb hc hgbc
    have h3 := path2_cut hsep (b := f9) (by decide) (by decide) hb hc hgbc
    have h4 := path2_cut hsep (b := f6) (by decide) (by decide) hc hd hgcd
    have h5 := path2_cut hsep (b := f10) (by decide) (by decide) hc hd hgcd
    have h6 := path2_cut hsep (b := f11) (by decide) (by decide) hc hd hgcd
    omega
  · -- (0, 2, 7, 9)
    have h1 := path2_cut hsep (b := f1) (by decide) (by decide) ha hb hgab
    have h2 := path2_cut hsep (b := f3) (by decide) (by decide) hb hd hgbd
    have h3 := path2_cut hsep (b := f8) (by decide) (by decide) hb hc hgbc
    have h4 := path2_cut hsep (b := f6) (by decide) (by decide) hc hd hgcd
    have h5 := path3_cut hsep (b := f10) (c := f4) (by decide) (by decide) (by decide) hc hd hgcd
    have h6 := path3_cut hsep (b := f11) (c := f5) (by decide) (by decide) (by decide) hc hd hgcd
    omega
  · -- (0, 2, 9, 11)
    have h1 := path2_cut hsep (b := f1) (by decide) (by decide) ha hb hgab
    have h2 := path2_cut hsep (b := f3) (by decide) (by decide) hb hc hgbc
    have h3 := path2_cut hsep (b := f8) (by decide) (by decide) hb hd hgbd
    have h4 := path2_cut hsep (b := f5) (by decide) (by decide) hc hd hgcd
    have h5 := path2_cut hsep (b := f6) (by decide) (by decide) hc hd hgcd
    have h6 := path4_cut hsep (b := f4) (c := f10) (d := f7) (by decide) (by decide) (by decide) (by decide) hc hd hgcd
    omega

private theorem sort3_fin12 {x y z : Fin 12} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ a b c : Fin 12,
      a.val < b.val ∧ b.val < c.val ∧
      (a = x ∨ a = y ∨ a = z) ∧ (b = x ∨ b = y ∨ b = z) ∧ (c = x ∨ c = y ∨ c = z) := by
  have hvx : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have hvxz : x.val ≠ z.val := fun h => hxz (Fin.ext h)
  have hvyz : y.val ≠ z.val := fun h => hyz (Fin.ext h)
  by_cases h1 : x.val < y.val
  · by_cases h2 : y.val < z.val
    · exact ⟨x, y, z, h1, h2, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
    · by_cases h3 : x.val < z.val
      · exact ⟨x, z, y, h3, by omega, Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
      · exact ⟨z, x, y, by omega, h1, Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl)⟩
  · by_cases h2 : x.val < z.val
    · exact ⟨y, x, z, by omega, h2, Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr rfl)⟩
    · by_cases h3 : y.val < z.val
      · exact ⟨y, z, x, h3, by omega, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl⟩
      · exact ⟨z, y, x, by omega, by omega, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl rfl⟩

private theorem sort4_fin12 {p0 p1 p2 p3 : Fin 12}
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) :
    ∃ a b c d : Fin 12,
      a.val < b.val ∧ b.val < c.val ∧ c.val < d.val ∧
      (a = p0 ∨ a = p1 ∨ a = p2 ∨ a = p3) ∧
      (b = p0 ∨ b = p1 ∨ b = p2 ∨ b = p3) ∧
      (c = p0 ∨ c = p1 ∨ c = p2 ∨ c = p3) ∧
      (d = p0 ∨ d = p1 ∨ d = p2 ∨ d = p3) := by
  rcases sort3_fin12 h12 h13 h23 with ⟨x, y, z, hxy, hyz, hx, hy, hz⟩
  have h0x : p0.val ≠ x.val := fun h => by
    have heq : p0 = x := Fin.ext h
    rcases hx with rfl | rfl | rfl; exact h01 heq; exact h02 heq; exact h03 heq
  have h0y : p0.val ≠ y.val := fun h => by
    have heq : p0 = y := Fin.ext h
    rcases hy with rfl | rfl | rfl; exact h01 heq; exact h02 heq; exact h03 heq
  have h0z : p0.val ≠ z.val := fun h => by
    have heq : p0 = z := Fin.ext h
    rcases hz with rfl | rfl | rfl; exact h01 heq; exact h02 heq; exact h03 heq
  by_cases hlt1 : p0.val < x.val
  · exact ⟨p0, x, y, z, hlt1, hxy, hyz, Or.inl rfl, Or.inr hx, Or.inr hy, Or.inr hz⟩
  · by_cases hlt2 : p0.val < y.val
    · exact ⟨x, p0, y, z, by omega, hlt2, hyz, Or.inr hx, Or.inl rfl, Or.inr hy, Or.inr hz⟩
    · by_cases hlt3 : p0.val < z.val
      · exact ⟨x, y, p0, z, hxy, by omega, hlt3, Or.inr hx, Or.inr hy, Or.inl rfl, Or.inr hz⟩
      · exact ⟨x, y, z, p0, hxy, hyz, by omega, Or.inr hx, Or.inr hy, Or.inr hz, Or.inl rfl⟩

/-- **BREAKTHROUGH — Sharp 6-Pin Wagner 4-List Gate on Fixed-IV Round 20**:
For EVERY `u : Unfrozen20` (all `2^256` IVs & targets), ANY 4-way active additive split across
`{E16, E17, E18, E19}` (required by `wagner_4list_r20_sub32`) requires pinning at least
**`6` of the 12 interior words** (`6 ≤ #pinned`), doubling `HigherCurves`'s `≥ 3` bound and leaving
at most `6` active interior words (`≤ 192` bits total across all 4 lists). -/
theorem r20_wagner_4way_needs_6_pins (u : Unfrozen20)
    (active : Fin 12 → Bool) (group : Fin 12 → Fin 4)
    (hreal : ∀ g : Fin 4, ∃ p : Fin 12, active p = true ∧ group p = g)
    (hsep : ∀ p q : Fin 12, active p = true → active q = true →
      group p ≠ group q → AddSep4 u p q) :
    6 ≤ (List.finRange 12).countP (fun p => !active p) := by
  rcases hreal ⟨0, by decide⟩ with ⟨p0, hp0, hg0⟩
  rcases hreal ⟨1, by decide⟩ with ⟨p1, hp1, hg1⟩
  rcases hreal ⟨2, by decide⟩ with ⟨p2, hp2, hg2⟩
  rcases hreal ⟨3, by decide⟩ with ⟨p3, hp3, hg3⟩
  have h01 : p0 ≠ p1 := fun h => by rw [h, hg1] at hg0; exact absurd hg0 (by decide)
  have h02 : p0 ≠ p2 := fun h => by rw [h, hg2] at hg0; exact absurd hg0 (by decide)
  have h03 : p0 ≠ p3 := fun h => by rw [h, hg3] at hg0; exact absurd hg0 (by decide)
  have h12 : p1 ≠ p2 := fun h => by rw [h, hg2] at hg1; exact absurd hg1 (by decide)
  have h13 : p1 ≠ p3 := fun h => by rw [h, hg3] at hg1; exact absurd hg1 (by decide)
  have h23 : p2 ≠ p3 := fun h => by rw [h, hg3] at hg2; exact absurd hg2 (by decide)
  rcases sort4_fin12 h01 h02 h03 h12 h13 h23 with ⟨a, b, c, d, hab, hbc, hcd, haM, hbM, hcM, hdM⟩
  have hin : ∀ x, (x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3) →
      active x = true ∧ ∀ y, (y = p0 ∨ y = p1 ∨ y = p2 ∨ y = p3) → x ≠ y → group x ≠ group y := by
    intro x hx'
    constructor
    · rcases hx' with rfl | rfl | rfl | rfl <;> assumption
    · intro y hy' hxy
      rcases hx' with rfl | rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl hxy
      all_goals simp only [hg0, hg1, hg2, hg3]; decide
  have hne_ab : a ≠ b := fun h => by rw [h] at hab; omega
  have hne_ac : a ≠ c := fun h => by rw [h] at hab; omega
  have hne_ad : a ≠ d := fun h => by rw [h] at hab; omega
  have hne_bc : b ≠ c := fun h => by rw [h] at hbc; omega
  have hne_bd : b ≠ d := fun h => by rw [h] at hbc; omega
  have hne_cd : c ≠ d := fun h => by rw [h] at hcd; omega
  exact indep4_ordered_needs_6_pins hsep hab hbc hcd
    (hin a haM).1 (hin b hbM).1 (hin c hcM).1 (hin d hdM).1
    ((hin a haM).2 b hbM hne_ab) ((hin a haM).2 c hcM hne_ac) ((hin a haM).2 d hdM hne_ad)
    ((hin b hbM).2 c hcM hne_bc) ((hin b hbM).2 d hdM hne_bd) ((hin c hcM).2 d hdM hne_cd)

/-- **Sharp 5-Pin 3-Way Core Obstruction on `{a4..a12}`**:
For EVERY `u : Unfrozen20` (all `2^256` IVs & targets), placing ANY three active words from the
9-word core `{a4..a12}` into 3 distinct additive groups across `{E16..E19}` requires pinning at
least **`5` interior words** (leaving `≤ 4` active words in the core). -/
theorem r20_core9_3way_needs_5_pins {α : Type} (u : Unfrozen20)
    (active : Fin 12 → Bool) (group : Fin 12 → α)
    (hsep : ∀ p q : Fin 12, active p = true → active q = true →
      group p ≠ group q → AddSep4 u p q)
    {p0 p1 p2 : Fin 12} (h30 : 3 ≤ p0.val) (h31 : 3 ≤ p1.val) (h32 : 3 ≤ p2.val)
    (hp0 : active p0 = true) (hp1 : active p1 = true) (hp2 : active p2 = true)
    (hg01 : group p0 ≠ group p1) (hg02 : group p0 ≠ group p2) (hg12 : group p1 ≠ group p2) :
    5 ≤ (List.finRange 12).countP (fun p => !active p) := by
  have hne01 : p0 ≠ p1 := fun h => hg01 (congrArg group h)
  have hne02 : p0 ≠ p2 := fun h => hg02 (congrArg group h)
  have hne12 : p1 ≠ p2 := fun h => hg12 (congrArg group h)
  rcases sort3_fin12 hne01 hne02 hne12 with ⟨a, b, c, hab, hbc, haM, hbM, hcM⟩
  have hin : ∀ x, (x = p0 ∨ x = p1 ∨ x = p2) →
      3 ≤ x.val ∧ active x = true ∧ ∀ y, (y = p0 ∨ y = p1 ∨ y = p2) → x ≠ y → group x ≠ group y := by
    intro x hx'
    refine ⟨?_, ?_, ?_⟩
    · rcases hx' with rfl | rfl | rfl <;> assumption
    · rcases hx' with rfl | rfl | rfl <;> assumption
    · intro y hy' hxy
      rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
      all_goals try exact absurd rfl hxy
      · exact hg01
      · exact hg02
      · exact hg01.symm
      · exact hg12
      · exact hg02.symm
      · exact hg12.symm
  have ha3 := (hin a haM).1; have ha := (hin a haM).2.1
  have hb := (hin b hbM).2.1; have hc := (hin c hcM).2.1
  have hgab := (hin a haM).2.2 b hbM (fun h => by rw [h] at hab; omega)
  have hgac := (hin a haM).2.2 c hcM (fun h => by rw [h] at hab; omega)
  have hgbc := (hin b hbM).2.2 c hcM (fun h => by rw [h] at hbc; omega)
  have hne_ab : adj23 a b = false := by
    cases h : adj23 a b; rfl; exact absurd (adj_same_group hsep h ha hb) hgab
  have hne_ac : adj23 a c = false := by
    cases h : adj23 a c; rfl; exact absurd (adj_same_group hsep h ha hc) hgac
  have hne_bc : adj23 b c = false := by
    cases h : adj23 b c; rfl; exact absurd (adj_same_group hsep h hb hc) hgbc
  have hcore4 :
      ((a == f3 && b == f5 && c == f7) ||
      (a == f3 && b == f10 && c == f11) ||
      (a == f8 && b == f9 && c == f10) ||
      (a == f9 && b == f10 && c == f11)) = true := by
    have hall :
        (List.finRange 12).all (fun p =>
          if 3 ≤ p.val then
            (List.finRange 12).all (fun q =>
              if p.val < q.val && !adj23 p q then
                (List.finRange 12).all (fun r =>
                  if q.val < r.val && !adj23 p r && !adj23 q r then
                    (p == f3 && q == f5 && r == f7) ||
                    (p == f3 && q == f10 && r == f11) ||
                    (p == f8 && q == f9 && r == f10) ||
                    (p == f9 && q == f10 && r == f11)
                  else true)
              else true)
          else true) = true := by decide
    have h1 := List.all_eq_true.mp hall a (List.mem_finRange a)
    simp only [ha3, ↓reduceIte] at h1
    have h2 := List.all_eq_true.mp h1 b (List.mem_finRange b)
    simp only [hab, decide_true, hne_ab, Bool.not_false, Bool.and_self, ↓reduceIte] at h2
    have h3 := List.all_eq_true.mp h2 c (List.mem_finRange c)
    simpa only [hbc, decide_true, hne_ac, hne_bc, Bool.not_false, Bool.and_self, ↓reduceIte] using h3
  rw [pinCount_eq_sum]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcore4
  rcases hcore4 with (((h | h) | h) | h)
  all_goals rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
  · -- (3, 5, 7)
    have h1 := path2_cut hsep (b := f4) (by decide) (by decide) ha hb hgab
    have h2 := path2_cut hsep (b := f9) (by decide) (by decide) ha hb hgab
    have h3 := path2_cut hsep (b := f6) (by decide) (by decide) hb hc hgbc
    have h4 := path2_cut hsep (b := f10) (by decide) (by decide) hb hc hgbc
    have h5 := path2_cut hsep (b := f11) (by decide) (by decide) hb hc hgbc
    omega
  · -- (3, 10, 11)
    have h1 := path2_cut hsep (b := f4) (by decide) (by decide) ha hb hgab
    have h2 := path2_cut hsep (b := f5) (by decide) (by decide) hb hc hgbc
    have h3 := path2_cut hsep (b := f6) (by decide) (by decide) hb hc hgbc
    have h4 := path2_cut hsep (b := f7) (by decide) (by decide) hb hc hgbc
    have h5 := path2_cut hsep (b := f8) (by decide) (by decide) ha hc hgac
    omega
  · -- (8, 9, 10)
    have h1 := path2_cut hsep (b := f3) (by decide) (by decide) ha hb hgab
    have h2 := path2_cut hsep (b := f4) (by decide) (by decide) ha hb hgab
    have h3 := path2_cut hsep (b := f5) (by decide) (by decide) hb hc hgbc
    have h4 := path2_cut hsep (b := f6) (by decide) (by decide) hb hc hgbc
    have h5 := path2_cut hsep (b := f7) (by decide) (by decide) ha hc hgac
    omega
  · -- (9, 10, 11)
    have h1 := path2_cut hsep (b := f4) (by decide) (by decide) ha hb hgab
    have h2 := path2_cut hsep (b := f5) (by decide) (by decide) ha hb hgab
    have h3 := path2_cut hsep (b := f6) (by decide) (by decide) ha hb hgab
    have h4 := path2_cut hsep (b := f7) (by decide) (by decide) hb hc hgbc
    have h5 := path3_cut hsep (b := f3) (c := f8) (by decide) (by decide) (by decide) ha hc hgac
    omega

end WordRecurrences.StepLeanFirstR20SubwordAnd3Way
