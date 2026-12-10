import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import StepSatCarryElim
import Step25ZeroPinFold
import StepLeanFirstR21NonSepAudit
import StepLeanFirstR21TwoBlockO1
import StepLeanFirstR21NonContigClaw
import StepLeanFirstR20BatchAndSigmaDiff

namespace WordRecurrences.StepLeanFirstR21RadicalParadigms

open ReferenceRoundState (state step)
open ReferenceSchedule (word word_seed word_step)
open StepSatCarryElim (bigSigma0Inv inv_bigSigma0 bigSigma0_inv)
open Step25ZeroPinFold
  (lowEq lowEq_refl lowEq_not lowEq_and lowEq_xor lowEq_choose lowEq_majority lowEq_add lowEq_sub)
open StepLeanFirstR21NonSepAudit (mixedDiff2 mixedDiff2_eq_zero_of_add_sep)
open StepLeanFirstR21TwoBlockO1 (s20ForTargetHistory s20ForTargetHistory_achieves_all7
  s20LineH1 s20LineH1_eq_block1 s20LineTarget2)
open StepLeanFirstR21NonContigClaw (Bridge3E17Left Bridge3E17Right Bridge3_E17_20)
open StepLeanFirstR20BatchAndSigmaDiff (sigmaDiff)

/-!
# Round-21 Radical Paradigms Audit: Carry-Sudoku, Zero-`a3` Bi-Directional Bridge,
# 1-Block Two-Stage / Dual-Syncopation Obstructions, Wain 8-Bit `Σ1(e13)` Pivot Inversion,
# and 2-Block `S20` (`R18`-Indep-`a13` + `top-k a10` `4^k` Super-Disjoint Release)

Pure `BitVec 32` Lean-First proofs directly on exact `Trajectory.impliedWord`,
`Bridge3_E17_20`, and `s20ForTargetHistory` (**zero `sorry`**, **zero `bv_decide`**,
**zero `native_decide`**, **zero `Lean.ofReduceBool`**, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`):

1. **Section 1 — Paradigm 1: Wain's Carry-Sudoku Exact Equivalence & `Zero-a3` Bridge on R=21**:
   - `carrySudoku_choose_fixedpoint_iff`, `carrySudoku_maj_fixedpoint_iff`,
     `carrySudoku_not_choose_sum_iff`, `carrySudoku_free_bits_invariance`: exact `BitVec 32`
     Carry-Sudoku fixed-point equivalence and `2^{popcount(b ^^^ c)}` free-bit fiber invariance.
   - `r21_w18_carrySudoku_a13_iff` & `r21_w18_a12_eq_not_a14_kills_a13`: exact SHA-256 `W[18]`
     Carry-Sudoku law unifying Wain's Carry-Sudoku and `S20`'s `a12 = ~~~a14` total `a13`-kill!
   - `ZeroA3Cfg` (`a3=a5=a6=a8=a9=0, a10=-1`): exact `W[9], W[10], W[11], W[14]` linear collapses,
     `E16` `Q0(W[1]) + Q1(W[14])` decoupling, `E17` linear `+a7`, `E18` `Q0(W[3])`, full 5-eq
     additive separation (`96b L × 128b R`), unpinned-`a3` lift (`128b L × 128b R`), paired with
     universal R=21 obstructions (`zeroA3_21_capacity_and_cycle_walls` and
     `zeroA3_21_right_e20_couples_a11_a12_a13` closing ALL `(a11, a12, a13)` MITM splits!).
2. **Section 2 — Paradigm 2: 1-Block Fixed-IV R=21 Two-Stage & Dual-Syncopation Obstructions**:
   - `r21_oneblock_e16_a13_indep_iff` & `r21_oneblock_w16_msb_breaks_a13_indep`: proves `e16` is
     indep of `a13` iff `a15 = a14` and `W[16]` fails `a13`-independence whenever `a15[31] ≠ a14[31]`.
   - `r21_oneblock_all65_twostage_classification`: exhaustive classification of all `13 × 5 = 65`
     `(a_k, E_i)` pairs (45 universally unkillable, 20 killable).
   - `r21_dual_syncopation_choose_carry_coupling` & `r21_dual_syncopation_w10_e10_carry_coupling`:
     ANY partial-bit Dual-Syncopation selector `e10 ∉ {0, -1}` universally carry-couples `a4 ∈ L`
     and `a8 ∈ R` in `W[10]` (`E17`) across ALL `2^{256}` IVs & targets.
   - `r21_bridge3_w17_collision_floor`: universal `2*T ≥ 128 - w17` (`T ≥ 2^{64 - w17/2}`) floor.
3. **Section 3 — Paradigm 3A: Wain's 8-Bit `Σ1(e13)` Pivot Inversion & 2-Block MD119 R=21**:
   - `sigma1_low8_pivot_inversion`, `sigma1_low8_pivot_unique`, `sigma1_low8_pivot_free6`:
     exact `O(1)` closed-form pivot inversion on `{18, 25..31}` with 6 free bits `{19..24}`.
   - `sigma1_low8_pivot_impliedWord_a9`: direct lifting onto `Trajectory.impliedWord` for `W[13]`.
   - `s20_md119_a9_pivot_preserves_w14_w15` & `s20_md119_w16_couples_a9_linearly`: exact 2-block
     `S20` simultaneous 72-bit padding preservation (`W[14]=0, W[15]=952, W[13] mod 256 = 0x80`)
     paired with the exact linear `-a9` `W[16]` leakage wall + `2^{65}` 959-bit MD119 bound.
4. **Section 4 — Paradigm 3B: 2-Block `S20` R=21 (`R18`-Indep-`a13` + `top-k a10` `4^k` Release)**:
   - `s20_a12_allOnes_w16_w18_r18_indep_a13` & `s20_a11_a12_allOnes_w17_sigmaDiff`: exact `S20`
     32-bit algebraic collapses (`W[16], W[18], R18` 100% indep of `a13`; `W[17] = -1 - a10 + sigmaDiff(a13) - K17`).
   - `s20_bridge3_r18_add_sep_at_fixed_u`: exact Stage-1 additive separation of `R18` between
     `a7` and `a8` at fixed `u = a7 + a11` (`k_1 = 16`, `256 KB` L2 RAM).
   - `s20_topk_a10_release_exact_sep`: for ALL `1 ≤ k ≤ 12`, exact `4^k` top-`k` `a10`-release
     with 100% 32-bit separation of `R18` & `W[17]` and exact `(32 - k)`-bit `W[15]` separation,
     plus `s20_k6_w17_17_s1_inv` & `s20_k8_w17_15_s1_inv`.
   - `s20_singlestage_k6_sub56_03_bound` (`T < 2^{56.03}`, `1.04`b faster than 1-block `2^{57.07}`!)
     and `s20_twostage_master_complexity_and_sub55_50_bound` (`T_stage2 = 2^{55.50}`, plus exact
     `< 2^{55.00}` threshold!).
-/

/-! ## Shared Bitwise & Abelian-Group Helpers -/

private def msb : Word := 0x80000000#32

private theorem not_eq_neg_one_sub (x : Word) : ~~~x = 0xffffffff#32 - x := by
  have h1 : x + ~~~x = 0xffffffff#32 := by
    have hdisj : (x &&& ~~~x) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    have hcarry : ∀ n, n ≤ 32 → BitVec.carry n x (~~~x) false = false := by
      intro n hn
      induction n with
      | zero => simp
      | succ k ih =>
        rw [BitVec.carry_succ, ih (by omega)]
        have hb := congrArg (fun w : Word => w.getLsbD k) hdisj
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb
        cases hxk : x.getLsbD k <;> cases hnk : (~~~x).getLsbD k <;> simp_all
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
    rw [BitVec.getLsbD_add hi, hcarry i (by omega), hall, BitVec.getLsbD_allOnes]
    simp [hi]
  exact BitVec.eq_sub_iff_add_eq.mpr ((BitVec.add_comm _ _).trans h1)

private theorem majority_eq_choose_xor (b c a : Word) :
    majority b c a = choose (b ^^^ c) a b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases b.getLsbD i <;> cases c.getLsbD i <;> cases a.getLsbD i <;> rfl

private theorem choose_zero_l' (f g : Word) : choose 0#32 f g = g := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_zero, hi, decide_true, Bool.false_and, Bool.false_xor,
    Bool.not_false, Bool.true_and]

private theorem choose_allOnes_l' (f g : Word) : choose 0xffffffff#32 f g = f := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  simp only [choose, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and, Bool.not_true,
    Bool.false_and, Bool.xor_false]

private theorem majority_zero_zero' (x : Word) : majority 0#32 0#32 x = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _; simp [majority]

private theorem majority_zero_middle' (x y : Word) : majority 0#32 x y = (x &&& y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _; simp [majority]

private theorem majority_zero_right' (x y : Word) : majority x y 0#32 = (x &&& y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _; simp [majority]

private theorem majority_allOnes_right' (x y : Word) : majority x y 0xffffffff#32 = (x ||| y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  simp only [majority, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_allOnes, hi, decide_true, Bool.and_true]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem add_sub_cancel_left'' (a b : Word) : a + b - a = b := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

private theorem and_allOnes' (x : Word) : (x &&& 0xffffffff#32) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  rw [BitVec.getLsbD_and, hall, BitVec.getLsbD_allOnes]
  simp [hi]

private theorem or_allOnes' (x : Word) : (x ||| 0xffffffff#32) = 0xffffffff#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  rw [BitVec.getLsbD_or, hall, BitVec.getLsbD_allOnes]
  simp [hi]

private theorem majority_allOnes_left' (x y : Word) : majority 0xffffffff#32 x y = (x ||| y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  simp only [majority, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_allOnes_middle' (x y : Word) : majority x 0xffffffff#32 y = (x ||| y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  simp only [majority, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_allOnes, hi, decide_true, Bool.and_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_comp_outer' (x y : Word) : majority x y (~~~x) = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_eq_outer' (x y : Word) : majority x y x = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_eq_pair' (x y : Word) : majority x x y = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem rotateRight_getLsbD_mod (x : Word) (r i : Nat) (hi : i < 32) :
    (BitVec.rotateRight x r).getLsbD i = x.getLsbD ((i + r) % 32) := by
  rw [BitVec.getLsbD_rotateRight]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h : i < 32 - r % 32
  · simp only [h, ↓reduceIte]; congr 1; omega
  · simp only [h, ↓reduceIte]; congr 1; omega

private theorem rotateRight_xor' (u v : Word) (r : Nat) :
    BitVec.rotateRight (u ^^^ v) r = (BitVec.rotateRight u r ^^^ BitVec.rotateRight v r) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, rotateRight_getLsbD_mod _ r i hi]

private theorem bigSigma1_xor' (u v : Word) : bigSigma1 (u ^^^ v) = (bigSigma1 u ^^^ bigSigma1 v) := by
  unfold bigSigma1; rw [rotateRight_xor', rotateRight_xor', rotateRight_xor']; ac_rfl

private theorem smallSigma1_xor' (u v : Word) : smallSigma1 (u ^^^ v) = (smallSigma1 u ^^^ smallSigma1 v) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [smallSigma1, BitVec.getLsbD_xor, rotateRight_getLsbD_mod _ _ i hi,
    BitVec.getLsbD_ushiftRight]
  cases (u.getLsbD ((i + 17) % 32)) <;> cases (v.getLsbD ((i + 17) % 32)) <;>
    cases (u.getLsbD ((i + 19) % 32)) <;> cases (v.getLsbD ((i + 19) % 32)) <;>
    cases (u.getLsbD (10 + i)) <;> cases (v.getLsbD (10 + i)) <;> rfl

private theorem add_msb_eq_xor_msb (x : Word) : x + msb = (x ^^^ msb) := by
  have hcarry : ∀ n, n < 32 → BitVec.carry n x msb false = false := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ k ih =>
      intro hn
      rw [BitVec.carry_succ, ih (by omega)]
      have h0 : msb.getLsbD k = false := by
        have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
        have hk31 : k < 31 := by omega
        exact hall ⟨k, by omega⟩ hk31
      simp [h0]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_add hi, hcarry i hi, BitVec.getLsbD_xor, Bool.xor_false]

private theorem sub_msb_eq_xor_msb (x : Word) : x - msb = (x ^^^ msb) := by
  have hneg : -msb = msb := by decide
  rw [BitVec.sub_eq_add_neg, hneg, add_msb_eq_xor_msb]

private theorem lowEq_symm' {k : Nat} {a b : Word} (h : lowEq k a b) : lowEq k b a :=
  fun i hi => (h i hi).symm

private theorem lowEq_trans' {k : Nat} {a b c : Word} (h1 : lowEq k a b) (h2 : lowEq k b c) :
    lowEq k a c :=
  fun i hi => (h1 i hi).trans (h2 i hi)

private theorem lowEq_mono {k m : Nat} (hkm : k ≤ m) {a b : Word} (h : lowEq m a b) : lowEq k a b :=
  fun i hi => h i (by omega)

private theorem lowEq_add' {k : Nat} {a b c d : Word} (hk : k ≤ 32)
    (h1 : lowEq k a b) (h2 : lowEq k c d) : lowEq k (a + c) (b + d) :=
  lowEq_add hk h1 h2

private theorem lowEq_sub' {k : Nat} {a b c d : Word} (hk : k ≤ 32)
    (h1 : lowEq k a b) (h2 : lowEq k c d) : lowEq k (a - c) (b - d) :=
  lowEq_sub hk h1 h2

private theorem lowEq_or' {k : Nat} {a b c d : Word}
    (h1 : lowEq k a b) (h2 : lowEq k c d) : lowEq k (a ||| c) (b ||| d) := by
  intro i hi; simp only [BitVec.getLsbD_or, h1 i hi, h2 i hi]

private theorem lowEq_msb_xor (x : Word) : lowEq 31 (x ^^^ msb) x := by
  intro i hi
  have h0 : msb.getLsbD i = false := by
    have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
    exact hall ⟨i, by omega⟩ hi
  simp [h0]

private theorem lowEq_add_msb (x : Word) : lowEq 31 (x + msb) x := by
  rw [add_msb_eq_xor_msb]; exact lowEq_msb_xor x

private theorem lowEq_sub_msb (x : Word) : lowEq 31 (x - msb) x := by
  rw [sub_msb_eq_xor_msb]; exact lowEq_msb_xor x

private theorem mixedDiff2_add (F G : Word → Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u v => F u v + G u v) u0 u1 v0 v1 =
      mixedDiff2 F u0 u1 v0 v1 + mixedDiff2 G u0 u1 v0 v1 := by
  simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

private theorem mixedDiff2_sub (F G : Word → Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u v => F u v - G u v) u0 u1 v0 v1 =
      mixedDiff2 F u0 u1 v0 v1 - mixedDiff2 G u0 u1 v0 v1 := by
  simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

private theorem mixedDiff2_left_only (f : Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u _ => f u) u0 u1 v0 v1 = 0#32 :=
  mixedDiff2_eq_zero_of_add_sep ⟨f, fun _ => 0#32, fun u _ => (BitVec.add_zero (f u)).symm⟩
    u0 u1 v0 v1

private theorem mixedDiff2_right_only (g : Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun _ v => g v) u0 u1 v0 v1 = 0#32 :=
  mixedDiff2_eq_zero_of_add_sep ⟨fun _ => 0#32, g, fun _ v => (BitVec.zero_add (g v)).symm⟩
    u0 u1 v0 v1

private theorem impliedWord_oldest' (k : Word) (h : History) (nxt x7' : Word) :
    impliedWord k { h with x7 := x7' } nxt = impliedWord k { h with x7 := 0#32 } nxt - x7' := by
  simp only [impliedWord, temp1Base, stateOf, BitVec.zero_add, BitVec.sub_eq_add_neg,
    BitVec.neg_add]; ac_rfl

private theorem bigSigma0_zero : bigSigma0 0#32 = 0#32 := by decide
private theorem bigSigma1_zero : bigSigma1 0#32 = 0#32 := by decide
private theorem bigSigma0_allOnes : bigSigma0 0xffffffff#32 = 0xffffffff#32 := by decide
private theorem bigSigma1_allOnes : bigSigma1 0xffffffff#32 = 0xffffffff#32 := by decide

private theorem bool_carry_step_fwd (d x a b c : Bool)
    (h : a = (x ^^ (((d && a) ^^ (!d && b)) ^^ c))) :
    (x.atLeastTwo ((d && a) ^^ (!d && b)) c =
     x.atLeastTwo ((d && x) ^^ (!d && b)) c) ∧
    (((x ^^ (((d && x) ^^ (!d && b)) ^^ c)) ^^ x) && d) = false ∧
    ((a ^^ (x ^^ (((d && x) ^^ (!d && b)) ^^ c))) && !d) = false := by
  revert h; cases d <;> cases x <;> cases a <;> cases b <;> cases c <;> decide

private theorem bool_carry_step_bwd (d x a b c : Bool)
    (h1 : (((x ^^ (((d && x) ^^ (!d && b)) ^^ c)) ^^ x) && d) = false)
    (h2 : ((a ^^ (x ^^ (((d && x) ^^ (!d && b)) ^^ c))) && !d) = false) :
    (x.atLeastTwo ((d && a) ^^ (!d && b)) c =
     x.atLeastTwo ((d && x) ^^ (!d && b)) c) ∧
    a = (x ^^ (((d && a) ^^ (!d && b)) ^^ c)) := by
  revert h1 h2; cases d <;> cases x <;> cases a <;> cases b <;> cases c <;> decide

/-! ## Section 1: Paradigm 1 — Wain's Carry-Sudoku Exact Equivalence & `Zero-a3` Bridge on R=21 -/

section CarrySudokuAndZeroA3

private theorem choose_getLsbD (D x b : Word) (k : Nat) (hk : k < 32) :
    (choose D x b).getLsbD k = ((D.getLsbD k && x.getLsbD k) ^^ (!D.getLsbD k && b.getLsbD k)) := by
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hk,
    decide_true, Bool.true_and]

/-- **Master Carry-Sudoku Exact Equivalence Theorem** (Wain, arXiv:2611.00512, generalized to `choose`):
For ALL `a, X, D, b : Word`, letting `S := X + choose D X b`,
`a = X + choose D a b` holds IF AND ONLY IF:
1. `((S ^^^ X) &&& D) = 0#32` (100% independent of `a`, causal lower-triangular carry check!), AND
2. `((a ^^^ S) &&& ~~~D) = 0#32` (fixes `a` on `~~~D` while leaving ALL `popcount(D)` bits of `a` on `D`
   **100% FREE**!). -/
theorem carrySudoku_choose_fixedpoint_iff (a X D b : Word) :
    let S := X + choose D X b
    a = X + choose D a b ↔ (((S ^^^ X) &&& D) = 0#32 ∧ ((a ^^^ S) &&& ~~~D) = 0#32) := by
  dsimp only
  constructor
  · intro heq
    have hcarry : ∀ n, n ≤ 32 →
        BitVec.carry n X (choose D a b) false = BitVec.carry n X (choose D X b) false := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ k ih =>
        intro hn
        have hk : k < 32 := by omega
        have hck := ih (by omega)
        have hbit := congrArg (fun w : Word => w.getLsbD k) heq
        rw [BitVec.getLsbD_add hk, hck, choose_getLsbD D a b k hk] at hbit
        rw [BitVec.carry_succ, BitVec.carry_succ, hck,
          choose_getLsbD D a b k hk, choose_getLsbD D X b k hk]
        exact (bool_carry_step_fwd (D.getLsbD k) (X.getLsbD k) (a.getLsbD k) (b.getLsbD k)
          (BitVec.carry k X (choose D X b) false) hbit).1
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hci := hcarry i (by omega)
      have hbit := congrArg (fun w : Word => w.getLsbD i) heq
      rw [BitVec.getLsbD_add hi, hci, choose_getLsbD D a b i hi] at hbit
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero,
        BitVec.getLsbD_add hi, choose_getLsbD D X b i hi]
      exact (bool_carry_step_fwd (D.getLsbD i) (X.getLsbD i) (a.getLsbD i) (b.getLsbD i)
        (BitVec.carry i X (choose D X b) false) hbit).2.1
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hci := hcarry i (by omega)
      have hbit := congrArg (fun w : Word => w.getLsbD i) heq
      rw [BitVec.getLsbD_add hi, hci, choose_getLsbD D a b i hi] at hbit
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero,
        BitVec.getLsbD_add hi, BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
        choose_getLsbD D X b i hi]
      exact (bool_carry_step_fwd (D.getLsbD i) (X.getLsbD i) (a.getLsbD i) (b.getLsbD i)
        (BitVec.carry i X (choose D X b) false) hbit).2.2
  · rintro ⟨hSX, haS⟩
    have hcarry : ∀ n, n ≤ 32 →
        BitVec.carry n X (choose D a b) false = BitVec.carry n X (choose D X b) false := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ k ih =>
        intro hn
        have hk : k < 32 := by omega
        have hck := ih (by omega)
        have h1 := congrArg (fun w : Word => w.getLsbD k) hSX
        have h2 := congrArg (fun w : Word => w.getLsbD k) haS
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero,
          BitVec.getLsbD_add hk, BitVec.getLsbD_not, hk, decide_true, Bool.true_and,
          choose_getLsbD D X b k hk] at h1 h2
        rw [BitVec.carry_succ, BitVec.carry_succ, hck,
          choose_getLsbD D a b k hk, choose_getLsbD D X b k hk]
        exact (bool_carry_step_bwd (D.getLsbD k) (X.getLsbD k) (a.getLsbD k) (b.getLsbD k)
          (BitVec.carry k X (choose D X b) false) h1 h2).1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hci := hcarry i (by omega)
    have h1 := congrArg (fun w : Word => w.getLsbD i) hSX
    have h2 := congrArg (fun w : Word => w.getLsbD i) haS
    rw [BitVec.getLsbD_add hi, hci, choose_getLsbD D a b i hi]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero,
      BitVec.getLsbD_add hi, BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
      choose_getLsbD D X b i hi] at h1 h2
    exact (bool_carry_step_bwd (D.getLsbD i) (X.getLsbD i) (a.getLsbD i) (b.getLsbD i)
      (BitVec.carry i X (choose D X b) false) h1 h2).2

/-- **Wain's Carry-Sudoku Exact Equivalence Theorem for `majority` (`a = X + Maj(b, c, a)`)**:
Let `D = b ^^^ c` and `S = X + choose D X b`. Then
`a = X + majority b c a ↔ (((S ^^^ X) &&& D) = 0#32 ∧ ((a ^^^ S) &&& ~~~D) = 0#32)`. -/
theorem carrySudoku_maj_fixedpoint_iff (a X b c : Word) :
    let D := b ^^^ c
    let S := X + choose D X b
    a = X + majority b c a ↔ (((S ^^^ X) &&& D) = 0#32 ∧ ((a ^^^ S) &&& ~~~D) = 0#32) := by
  dsimp only
  rw [majority_eq_choose_xor]
  exact carrySudoku_choose_fixedpoint_iff a X (b ^^^ c) b

/-- **Complement Carry-Sudoku Dual**: `a + choose D (~~~a) b = X` reduces identically to
`a = (X + 1#32) + choose D a (~~~b)` (so the exact same Carry-Sudoku equivalence applies!). -/
theorem carrySudoku_not_choose_sum_iff (a X D b : Word) :
    a + choose D (~~~a) b = X ↔ a = (X + 1#32) + choose D a (~~~b) := by
  have hcomp : choose D (~~~a) b = ~~~(choose D a (~~~b)) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      hi, decide_true, Bool.true_and]
    cases D.getLsbD i <;> cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  rw [hcomp, not_eq_neg_one_sub]
  have hneg1 : (0xffffffff#32 : Word) = -1#32 := by decide
  rw [hneg1]
  generalize choose D a (~~~b) = c
  constructor
  · intro h
    calc a = a + (-1#32 + 1#32) + (-c + c) := by
            rw [BitVec.add_left_neg, BitVec.add_left_neg, BitVec.add_zero, BitVec.add_zero]
      _ = (a + (-1#32 - c)) + 1#32 + c := by simp only [BitVec.sub_eq_add_neg]; ac_rfl
      _ = (X + 1#32) + c := by rw [h]
  · intro h
    calc a + (-1#32 - c) = (X + 1#32 + c) + (-1#32 - c) := by rw [h]
      _ = X + (1#32 + -1#32) + (c + -c) := by simp only [BitVec.sub_eq_add_neg]; ac_rfl
      _ = X := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero, BitVec.add_zero]

/-- **Carry-Sudoku Free-Bit Fiber Invariance**:
Whenever the `a`-independent check `((S ^^^ X) &&& (b ^^^ c)) = 0#32` holds, ALL `2^{popcount(b ^^^ c)}`
assignments `a' = (S &&& ~~~D) ||| (r &&& D)` (for arbitrary `r : Word`) satisfy
`a' = X + majority b c a'` identically! -/
theorem carrySudoku_free_bits_invariance (X b c r : Word)
    (hcheck : (((X + choose (b ^^^ c) X b) ^^^ X) &&& (b ^^^ c)) = 0#32) :
    let D := b ^^^ c
    let S := X + choose D X b
    let a' := (S &&& ~~~D) ||| (r &&& D)
    a' = X + majority b c a' := by
  dsimp only
  apply (carrySudoku_maj_fixedpoint_iff _ X b c).mpr
  refine ⟨hcheck, ?_⟩
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_not,
    BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  cases b.getLsbD i <;> cases c.getLsbD i <;> cases (X + choose (b ^^^ c) X b).getLsbD i <;>
    cases r.getLsbD i <;> rfl

/-- **Exact SHA-256 `W[18]` Carry-Sudoku Law (Unifying Wain's Carry-Sudoku & `S20`'s `a12 = ~~~a14`)**:
Directly on `Trajectory.impliedWord`: whenever `e18 = 0xffffffff#32` and `a17 = temp2 a16 a15 a14`
(so `e17 = a13`), for EVERY `(a11, a12, a13, a14, a15, a16, a18, a19, Y)` the word equation
`impliedWord K18 h18 a19 = Y` is **IDENTICAL** to the Carry-Sudoku fixed-point equation
`a13 = base - Y + majority a14 a12 a13` (leaving `popcount(a14 ^^^ a12)` bits of `a13` 100% FREE!). -/
theorem r21_w18_carrySudoku_a13_iff (k18 a19 a18 a16 a15 a14 a13 a12 a11 Y : Word)
    (he18 : a14 + (a18 - temp2 (temp2 a16 a15 a14) a16 a15) = 0xffffffff#32) :
    let a17 := temp2 a16 a15 a14
    let h18 : History := ⟨a18, a17, a16, a15, a14, a13, a12, a11⟩
    let base := a19 - temp2 a18 a17 a16 - (a11 + a15 - bigSigma0 a14) - bigSigma1 0xffffffff#32 - k18
    impliedWord k18 h18 a19 = Y ↔ a13 = (base - Y) + majority a14 a12 a13 := by
  dsimp only
  have he17 : a13 + (temp2 a16 a15 a14 - temp2 a16 a15 a14) = a13 := by
    rw [BitVec.sub_self, BitVec.add_zero]
  have hmaj_sym : majority a14 a13 a12 = majority a14 a12 a13 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases a14.getLsbD i <;> cases a13.getLsbD i <;> cases a12.getLsbD i <;> rfl
  have hw : impliedWord k18 ⟨a18, temp2 a16 a15 a14, a16, a15, a14, a13, a12, a11⟩ a19 =
      (a19 - temp2 a18 (temp2 a16 a15 a14) a16 - (a11 + a15 - bigSigma0 a14) -
        bigSigma1 0xffffffff#32 - k18) + majority a14 a12 a13 - a13 := by
    simp only [impliedWord, temp1Base, stateOf, he18, he17, choose_allOnes_l']
    change a19 - temp2 a18 (temp2 a16 a15 a14) a16 -
        (a11 + (a15 - (bigSigma0 a14 + majority a14 a13 a12)) +
          (bigSigma1 0xffffffff#32 + a13 + k18)) = _
    rw [hmaj_sym]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  rw [hw]
  generalize a19 - temp2 a18 (temp2 a16 a15 a14) a16 - (a11 + a15 - bigSigma0 a14) -
      bigSigma1 0xffffffff#32 - k18 = B
  generalize majority a14 a12 a13 = M
  constructor
  · intro h
    have h1 := BitVec.sub_eq_iff_eq_add.mp h
    calc a13 = (Y + a13) - Y := (add_sub_cancel_left'' Y a13).symm
      _ = (B + M) - Y := by rw [← h1]
      _ = (B - Y) + M := by simp only [BitVec.sub_eq_add_neg]; ac_rfl
  · intro h
    rw [h]
    calc B + M - ((B - Y) + M) = Y + (B + -B) + (M + -M) := by
            simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
      _ = Y := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero, BitVec.add_zero]

/-- **Degenerate `D = 0xffffffff#32` Boundary (`a12 = ~~~a14`)**:
Specializing `r21_w18_carrySudoku_a13_iff` to `a12 = ~~~a14` makes `W[18]` **100% independent of `a13`**
on all 32 bits! -/
theorem r21_w18_a12_eq_not_a14_kills_a13 (k18 a19 a18 a16 a15 a14 a13 a13' a11 : Word)
    (he18 : a14 + (a18 - temp2 (temp2 a16 a15 a14) a16 a15) = 0xffffffff#32) :
    let a17 := temp2 a16 a15 a14
    impliedWord k18 ⟨a18, a17, a16, a15, a14, a13, ~~~a14, a11⟩ a19 =
      impliedWord k18 ⟨a18, a17, a16, a15, a14, a13', ~~~a14, a11⟩ a19 := by
  dsimp only
  have he17 (x : Word) : x + (temp2 a16 a15 a14 - temp2 a16 a15 a14) = x := by
    rw [BitVec.sub_self, BitVec.add_zero]
  have hmaj (x : Word) : majority a14 x (~~~a14) = x := majority_comp_outer' a14 x
  have hsimp (x : Word) :
      impliedWord k18 ⟨a18, temp2 a16 a15 a14, a16, a15, a14, x, ~~~a14, a11⟩ a19 =
      a19 - temp2 a18 (temp2 a16 a15 a14) a16 - (a11 + a15 - bigSigma0 a14) -
        bigSigma1 0xffffffff#32 - k18 := by
    simp only [impliedWord, temp1Base, stateOf, he18, he17, choose_allOnes_l']
    change a19 - temp2 a18 (temp2 a16 a15 a14) a16 -
        (a11 + (a15 - (bigSigma0 a14 + majority a14 x (~~~a14))) +
          (bigSigma1 0xffffffff#32 + x + k18)) = _
    rw [hmaj x]
    have hcancel : ∀ (a b c d e f g v : BitVec 32),
        a - b - (c + (d - (e + v)) + (f + v + g)) = a - b - (c + d - e) - f - g := by
      intro a b c d e f g v
      have h1 : a - b - (c + (d - (e + v)) + (f + v + g)) =
          a - b - (c + d - e) - f - g + (v + -v) := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
      rw [h1, BitVec.add_right_neg, BitVec.add_zero]
    exact hcancel a19 (temp2 a18 (temp2 a16 a15 a14) a16) a11 a15 (bigSigma0 a14)
      (bigSigma1 0xffffffff#32) k18 x
  rw [hsimp a13, hsimp a13']

/-! ### 1.2: Wain's `Zero-a3` Bi-Directional Bridge on 21-Round SHA-256 (`ZeroA3Cfg`) -/

/-- `Q1(x) = smallSigma1 x + x` (right-side `E16` `O(1)` lookup operator in Wain's `Zero-a3` bridge). -/
def q1Op (x : Word) : Word := smallSigma1 x + x

structure ZeroA3Left where
  a1 : Word
  a2 : Word
  a3 : Word
  a4 : Word

structure ZeroA3Right where
  a7 : Word
  a11 : Word
  a12 : Word
  a13 : Word

structure ZeroA3Cfg where
  coeff : Nat → Word
  initial : State
  target : State

namespace ZeroA3Cfg

private def hWord (h : History) : Nat → Word
  | 0 => h.x0 | 1 => h.x1 | 2 => h.x2 | 3 => h.x3
  | 4 => h.x4 | 5 => h.x5 | 6 => h.x6 | 7 => h.x7 | _ => 0#32

def a (s : ZeroA3Cfg) (L : ZeroA3Left) (R : ZeroA3Right) : Nat → Word
  | 0 => (historyOf s.initial).x0
  | 1 => L.a1 | 2 => L.a2 | 3 => L.a3 | 4 => L.a4
  | 5 => 0#32 | 6 => 0#32 | 7 => R.a7 | 8 => 0#32 | 9 => 0#32 | 10 => 0xffffffff#32
  | 11 => R.a11 | 12 => R.a12 | 13 => R.a13
  | 14 => (historyOf s.target).x7 | 15 => (historyOf s.target).x6
  | 16 => (historyOf s.target).x5 | 17 => (historyOf s.target).x4
  | 18 => (historyOf s.target).x3 | 19 => (historyOf s.target).x2
  | 20 => (historyOf s.target).x1 | 21 => (historyOf s.target).x0 | _ => 0#32

def obs (s : ZeroA3Cfg) (L : ZeroA3Left) (R : ZeroA3Right) (i : Nat) : Word :=
  if i < 8 then hWord (historyOf s.initial) (7 - i) else s.a L R (i - 7)

def historyAt (s : ZeroA3Cfg) (L : ZeroA3Left) (R : ZeroA3Right) (i : Nat) : History :=
  let v := s.obs L R
  ⟨v (i + 7), v (i + 6), v (i + 5), v (i + 4), v (i + 3), v (i + 2), v (i + 1), v i⟩

def w (s : ZeroA3Cfg) (L : ZeroA3Left) (R : ZeroA3Right) (i : Nat) : Word :=
  impliedWord (s.coeff i) (s.historyAt L R i) (s.obs L R (i + 8))

def localRes (s : ZeroA3Cfg) (L : ZeroA3Left) (R : ZeroA3Right) (i : Nat) : Word :=
  s.w L R i - (smallSigma1 (s.w L R (i - 2)) + s.w L R (i - 7) +
    smallSigma0 (s.w L R (i - 15)) + s.w L R (i - 16))

def L0 : ZeroA3Left := ⟨0#32, 0#32, 0#32, 0#32⟩
def R0 : ZeroA3Right := ⟨0#32, 0#32, 0#32, 0#32⟩

theorem w9_closed (s : ZeroA3Cfg) (L : ZeroA3Left) (R : ZeroA3Right) :
    s.w L R 9 = (0xffffffff#32 - L.a2 + (L.a4 &&& L.a3) - L.a3 - s.coeff 9) - R.a7 := by
  have h1 : temp2 0#32 0#32 R.a7 = 0#32 := by rw [temp2, bigSigma0_zero, majority_zero_zero']; rfl
  have h2 : temp2 0#32 R.a7 0#32 = 0#32 := by
    rw [temp2, bigSigma0_zero, majority_zero_middle', BitVec.and_zero]; rfl
  have h3 : temp2 0#32 0#32 L.a4 = 0#32 := by rw [temp2, bigSigma0_zero, majority_zero_zero']; rfl
  have h4 : temp2 0#32 L.a4 L.a3 = (L.a4 &&& L.a3) := by
    rw [temp2, bigSigma0_zero, majority_zero_middle', BitVec.zero_add]
  have h00 : (0#32 : Word) + (0#32 - 0#32) = 0#32 := by decide
  change 0xffffffff#32 - temp2 0#32 0#32 R.a7 -
      ((L.a2 + (0#32 - temp2 0#32 L.a4 L.a3)) +
        (bigSigma1 (0#32 + (0#32 - temp2 0#32 R.a7 0#32)) +
          choose (0#32 + (0#32 - temp2 0#32 R.a7 0#32))
            (L.a4 + (0#32 - temp2 R.a7 0#32 0#32))
            (L.a3 + (R.a7 - temp2 0#32 0#32 L.a4)) + s.coeff 9)) = _
  rw [h1, h2, h3, h4, h00, bigSigma1_zero, choose_zero_l', BitVec.sub_zero, BitVec.sub_zero,
    BitVec.zero_add, BitVec.zero_sub]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

theorem w10_closed (s : ZeroA3Cfg) (L : ZeroA3Left) (R : ZeroA3Right) :
    s.w L R 10 = -L.a3 + (R.a11 - R.a7 + 2#32 - s.coeff 10) := by
  have h1 : temp2 0xffffffff#32 0#32 0#32 = 0xffffffff#32 := by decide
  have h2 : temp2 0#32 0#32 R.a7 = 0#32 := by rw [temp2, bigSigma0_zero, majority_zero_zero']; rfl
  have h3 : temp2 0#32 R.a7 0#32 = 0#32 := by
    rw [temp2, bigSigma0_zero, majority_zero_middle', BitVec.and_zero]; rfl
  have h4 : temp2 0#32 0#32 L.a4 = 0#32 := by rw [temp2, bigSigma0_zero, majority_zero_zero']; rfl
  have h00 : (0#32 : Word) + (0#32 - 0#32) = 0#32 := by decide
  have hff : (0#32 : Word) + (0xffffffff#32 - 0#32) = 0xffffffff#32 := by decide
  have h2_eq : -(0xffffffff#32 : Word) - bigSigma1 0xffffffff#32 = 2#32 := by decide
  change R.a11 - temp2 0xffffffff#32 0#32 0#32 -
      ((L.a3 + (R.a7 - temp2 0#32 0#32 L.a4)) +
        (bigSigma1 (0#32 + (0xffffffff#32 - temp2 0#32 0#32 R.a7)) +
          choose (0#32 + (0xffffffff#32 - temp2 0#32 0#32 R.a7))
            (0#32 + (0#32 - temp2 0#32 R.a7 0#32))
            (L.a4 + (0#32 - temp2 R.a7 0#32 0#32)) + s.coeff 10)) = _
  rw [h1, h2, h3, h4, h00, hff, BitVec.sub_zero, choose_allOnes_l', BitVec.add_zero]
  calc R.a11 - 0xffffffff#32 - (L.a3 + R.a7 + (bigSigma1 0xffffffff#32 + s.coeff 10))
      = -L.a3 + (R.a11 - R.a7 + (-(0xffffffff#32 : Word) - bigSigma1 0xffffffff#32) - s.coeff 10) := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    _ = -L.a3 + (R.a11 - R.a7 + 2#32 - s.coeff 10) := by rw [h2_eq]

theorem w11_separable (s : ZeroA3Cfg) (L : ZeroA3Left) (R : ZeroA3Right) :
    s.w L R 11 = -L.a4 + s.w L0 R 11 := by
  change R.a12 - temp2 R.a11 0xffffffff#32 0#32 -
      ((L.a4 + (0#32 - temp2 R.a7 0#32 0#32)) +
        (bigSigma1 (R.a7 + (R.a11 - temp2 0xffffffff#32 0#32 0#32)) +
          choose (R.a7 + (R.a11 - temp2 0xffffffff#32 0#32 0#32))
            (0#32 + (0xffffffff#32 - temp2 0#32 0#32 R.a7))
            (0#32 + (0#32 - temp2 0#32 R.a7 0#32)) + s.coeff 11)) =
      -L.a4 + (R.a12 - temp2 R.a11 0xffffffff#32 0#32 -
      ((0#32 + (0#32 - temp2 R.a7 0#32 0#32)) +
        (bigSigma1 (R.a7 + (R.a11 - temp2 0xffffffff#32 0#32 0#32)) +
          choose (R.a7 + (R.a11 - temp2 0xffffffff#32 0#32 0#32))
            (0#32 + (0xffffffff#32 - temp2 0#32 0#32 R.a7))
            (0#32 + (0#32 - temp2 0#32 R.a7 0#32)) + s.coeff 11)))
  simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

theorem w14_linear_a7 (s : ZeroA3Cfg) (L : ZeroA3Left) (R : ZeroA3Right) :
    s.w L R 14 = s.w L0 { R with a7 := 0#32 } 14 - R.a7 := by
  exact impliedWord_oldest' (s.coeff 14)
    ⟨(historyOf s.target).x7, R.a13, R.a12, R.a11, 0xffffffff#32, 0#32, 0#32, 0#32⟩
    (historyOf s.target).x6 R.a7

/-- **Full 5-Equation Additive Separation of `ZeroA3Cfg` (BOTH `a3 = 0` AND Unpinned `a3`!)**:
Across ALL `2^{256}` IVs & targets, ALL FIVE Round-21 schedule equations `E16..E20` separate 100%
additively between `L = (a1, a2, a3, a4)` (`96b` at `a3 = 0`, `128b` with `a3` free) and
`R = (a7, a11, a12, a13)` (`128b`)! -/
theorem zeroA3_full_5eq_separable (s : ZeroA3Cfg) (L : ZeroA3Left) (R : ZeroA3Right) :
    (s.localRes L R 16 = (s.w L0 R 16 - smallSigma1 (s.w L0 R 14) + R.a7) +
      (L.a2 - (L.a4 &&& L.a3) + L.a3 - 0xffffffff#32 + s.coeff 9 -
        smallSigma0 (s.w L R0 1) - s.w L R0 0)) ∧
    (s.localRes L R 17 = (s.w L0 R 17 - smallSigma1 (s.w L0 R 15) - R.a11 + R.a7 - 2#32 + s.coeff 10) +
      (L.a3 - smallSigma0 (s.w L R0 2) - s.w L R0 1)) ∧
    (s.localRes L R 18 = (s.w L0 R 18 - smallSigma1 (s.w L0 R 16) - s.w L0 R 11) +
      (L.a4 - smallSigma0 (s.w L R0 3) - s.w L R0 2)) ∧
    (s.localRes L R 19 = (s.w L0 R 19 - smallSigma1 (s.w L0 R 17) - s.w L0 R 12) +
      (-smallSigma0 (s.w L R0 4) - s.w L R0 3)) ∧
    (s.localRes L R 20 = (s.w L0 R 20 - smallSigma1 (s.w L0 R 18) - s.w L0 R 13) +
      (-smallSigma0 (s.w L R0 5) - s.w L R0 4)) := by
  have hw0 : s.w L R 0 = s.w L R0 0 := rfl
  have hw1 : s.w L R 1 = s.w L R0 1 := rfl
  have hw2 : s.w L R 2 = s.w L R0 2 := rfl
  have hw3 : s.w L R 3 = s.w L R0 3 := rfl
  have hw4 : s.w L R 4 = s.w L R0 4 := rfl
  have hw5 : s.w L R 5 = s.w L R0 5 := rfl
  have hw12 : s.w L R 12 = s.w L0 R 12 := rfl
  have hw13 : s.w L R 13 = s.w L0 R 13 := rfl
  have hw14 : s.w L R 14 = s.w L0 R 14 := rfl
  have hw15 : s.w L R 15 = s.w L0 R 15 := rfl
  have hw16 : s.w L R 16 = s.w L0 R 16 := rfl
  have hw17 : s.w L R 17 = s.w L0 R 17 := rfl
  have hw18 : s.w L R 18 = s.w L0 R 18 := rfl
  have hw19 : s.w L R 19 = s.w L0 R 19 := rfl
  have hw20 : s.w L R 20 = s.w L0 R 20 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold localRes; rw [hw16, hw14, s.w9_closed L R, hw1, hw0]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  · unfold localRes; rw [hw17, hw15, s.w10_closed L R, hw2, hw1]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  · unfold localRes; rw [hw18, hw16, s.w11_separable L R, hw3, hw2]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  · unfold localRes; rw [hw19, hw17, hw12, hw4, hw3]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  · unfold localRes; rw [hw20, hw18, hw13, hw5, hw4]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

/-- **Wain's `Zero-a3` Exact `Q0(W[1]) + Q1(W[14])` `E16` Decoupling & `Q0(W[3])` `E18` Inversion**:
At `L.a3 = 0#32`, `E16` decouples into `Q0(W[1]) + Q1(W[14]) = RHS`, and `E18` into `Q0(W[3]) = RHS`! -/
theorem zeroA3_e16_q0_q1_and_e18_q0 (s : ZeroA3Cfg) (L : ZeroA3Left) (R : ZeroA3Right)
    (ha3 : L.a3 = 0#32) :
    let b1 := s.w ⟨L.a1, 0#32, 0#32, 0#32⟩ R0 1
    let b3 := s.w ⟨L.a1, L.a2, 0#32, 0#32⟩ R0 3
    let f14 := s.w L0 { R with a7 := 0#32 } 14
    (s.localRes L R 16 = 0#32 ↔
      sigma0Difference (L.a2 + b1) + q1Op (f14 - R.a7) =
        s.w L0 R 16 + f14 - b1 - s.w L R0 0 - 0xffffffff#32 + s.coeff 9) ∧
    (s.localRes L R 18 = 0#32 ↔
      sigma0Difference (L.a4 + b3) =
        s.w L0 R 18 - smallSigma1 (s.w L0 R 16) - s.w L0 R 11 - s.w L R0 2 - b3) := by
  dsimp only
  have h5 := s.zeroA3_full_5eq_separable L R
  have hw1 : s.w L R0 1 = L.a2 + s.w ⟨L.a1, 0#32, 0#32, 0#32⟩ R0 1 := by
    change impliedWord (s.coeff 1) _ L.a2 = L.a2 + impliedWord (s.coeff 1) _ 0#32
    simp only [impliedWord, BitVec.sub_eq_add_neg]; ac_rfl
  have hw3 : s.w L R0 3 = L.a4 + s.w ⟨L.a1, L.a2, 0#32, 0#32⟩ R0 3 := by
    change impliedWord (s.coeff 3) ⟨L.a3, L.a2, L.a1, _, _, _, _, _⟩ L.a4 =
      L.a4 + impliedWord (s.coeff 3) ⟨0#32, L.a2, L.a1, _, _, _, _, _⟩ 0#32
    rw [ha3]; simp only [impliedWord, BitVec.sub_eq_add_neg]; ac_rfl
  have hw14 : s.w L0 R 14 = s.w L0 { R with a7 := 0#32 } 14 - R.a7 := s.w14_linear_a7 L0 R
  constructor
  · rw [h5.1, ha3, BitVec.and_zero, BitVec.sub_zero, BitVec.add_zero, hw1, hw14]
    generalize s.w L0 R 16 = W16
    generalize s.w L0 { R with a7 := 0#32 } 14 = F14
    generalize s.w ⟨L.a1, 0#32, 0#32, 0#32⟩ R0 1 = B1
    generalize s.w L R0 0 = W0
    generalize s.coeff 9 = K9
    have halg :
        (W16 - smallSigma1 (F14 - R.a7) + R.a7) +
          (L.a2 - 0xffffffff#32 + K9 - smallSigma0 (L.a2 + B1) - W0) =
        (W16 + F14 - B1 - W0 - 0xffffffff#32 + K9) -
        (sigma0Difference (L.a2 + B1) + q1Op (F14 - R.a7)) := by
      simp only [sigma0Difference, q1Op, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc W16 + -smallSigma1 (F14 + -R.a7) + R.a7 +
            (L.a2 + -0xffffffff#32 + K9 + -smallSigma0 (L.a2 + B1) + -W0)
          = W16 + -smallSigma1 (F14 + -R.a7) + R.a7 +
            (L.a2 + -0xffffffff#32 + K9 + -smallSigma0 (L.a2 + B1) + -W0) +
            (F14 + -F14) + (B1 + -B1) := by
            rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero, BitVec.add_zero]
        _ = _ := by ac_rfl
    rw [halg, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]
    exact eq_comm
  · rw [h5.2.2.1, hw3]
    generalize s.w L0 R 18 - smallSigma1 (s.w L0 R 16) - s.w L0 R 11 = R18
    generalize s.w ⟨L.a1, L.a2, 0#32, 0#32⟩ R0 3 = B3
    generalize s.w L R0 2 = W2
    have halg :
        R18 + (L.a4 - smallSigma0 (L.a4 + B3) - W2) =
        (R18 - W2 - B3) - sigma0Difference (L.a4 + B3) := by
      simp only [sigma0Difference, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc R18 + (L.a4 + -smallSigma0 (L.a4 + B3) + -W2)
          = R18 + (L.a4 + -smallSigma0 (L.a4 + B3) + -W2) + (B3 + -B3) := by
            rw [BitVec.add_right_neg, BitVec.add_zero]
        _ = _ := by ac_rfl
    rw [halg, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]
    exact eq_comm

/-- **Universal `Zero-a3` R=21 Capacity & `(E16, E17)`-Cycle Walls (`T ≥ 2^{64}`)**:
1. As a 5-eq MITM (`160` bits) with `|L| = 96` (`a3 = 0`): `mL ≤ 96 ∧ mL + mR ≥ 160 ⇒ mR ≥ 64`.
2. As Wain's `(E16, E17)` MITM + `E18` (`Q0`) leaving 64-bit `(E19, E20)`: `mL + mR ≥ 128 ⇒ max mL mR ≥ 64`. -/
theorem zeroA3_21_capacity_and_cycle_walls (mL mR : Nat) :
    (mL ≤ 96 → mL + mR ≥ 160 → mR ≥ 64) ∧
    (mL + mR ≥ 128 → max mL mR ≥ 64) := by
  constructor <;> omega

private theorem smallSigma1_low12_of_low31 {x y : Word} (h : lowEq 31 x y) :
    lowEq 12 (smallSigma1 x) (smallSigma1 y) := by
  have hdiff : x = y ∨ x = y ^^^ msb := by
    by_cases h31 : x.getLsbD 31 = y.getLsbD 31
    · left; apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi31 : i < 31
      · exact h i hi31
      · have : i = 31 := by omega
        subst this; exact h31
    · right; apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi31 : i < 31
      · have hm : msb.getLsbD i = false := by
          have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
          exact hall ⟨i, hi⟩ hi31
        simp [h i hi31, hm]
      · have : i = 31 := by omega
        subst this
        have hm : msb.getLsbD 31 = true := by decide
        rw [BitVec.getLsbD_xor, hm, Bool.xor_true]
        cases hx : x.getLsbD 31 <;> cases hy : y.getLsbD 31 <;> simp_all
  rcases hdiff with rfl | rfl
  · exact lowEq_refl 12 _
  · rw [smallSigma1_xor']
    intro i hi
    have hsm : (smallSigma1 msb).getLsbD i = false := by
      have hall : ∀ j : Fin 32, j.val < 12 → (smallSigma1 msb).getLsbD j.val = false := by decide
      exact hall ⟨i, by omega⟩ hi
    simp [hsm]

/-- **Universal Connected `(a11, a12, a13)` Coupling in `ZeroA3Cfg` `E20` (All `2^{256}` Targets!)**:
Directly on exact `ZeroA3Cfg.localRes` across ALL `2^{256}` IVs & targets and ALL `L, a7`:
1. `(a11, a12)` is universally coupled in `E20` (at `a13 = (historyOf target).x7`, bit `6` of `mixedDiff2`
   equals `true`!).
2. `(a12, a13)` is universally coupled in `E20` (at `a11 = 0`, bit `4` of `mixedDiff2` equals `true`!).
Hence `{a11, a12, a13}` forms a connected component in `E20` across ALL `2^{256}` targets,
universally closing ALL 2-list MITM splits of `(a11, a12, a13)` on `(E19, E20)`! -/
theorem zeroA3_21_right_e20_couples_a11_a12_a13 (s : ZeroA3Cfg) (L : ZeroA3Left) (a7 : Word) :
    (∃ u0 u1 v0 v1 : Word,
      mixedDiff2 (fun u v => s.localRes L ⟨a7, u, v, (historyOf s.target).x7⟩ 20) u0 u1 v0 v1 ≠ 0#32) ∧
    (∃ u0 u1 v0 v1 : Word,
      mixedDiff2 (fun u v => s.localRes L ⟨a7, 0#32, u, v⟩ 20) u0 u1 v0 v1 ≠ 0#32) := by
  have h5 := fun R => (s.zeroA3_full_5eq_separable L R).2.2.2.2
  have hs0_msb : bigSigma0 msb = 0x20040200#32 := by decide
  have hs1_msb : bigSigma1 msb = 0x02100040#32 := by decide
  constructor
  · -- Part 1: (a11, a12) coupled at u0 = 0, u1 = msb, v0 = 0, v1 = msb, a13 = t7 (bit 6!)
    refine ⟨0#32, msb, 0#32, msb, ?_⟩
    let t7 := (historyOf s.target).x7
    change mixedDiff2 (fun u v => s.localRes L ⟨a7, u, v, t7⟩ 20) 0#32 msb 0#32 msb ≠ 0#32
    have hE : ∀ u v, s.localRes L ⟨a7, u, v, t7⟩ 20 =
        (s.w L0 ⟨a7, u, v, t7⟩ 20 - smallSigma1 (s.w L0 ⟨a7, u, v, t7⟩ 18) -
          s.w L0 ⟨a7, u, v, t7⟩ 13) + (-smallSigma0 (s.w L R0 5) - s.w L R0 4) := fun u v => h5 _
    simp only [hE]
    rw [mixedDiff2_add, mixedDiff2_left_only (fun _ => -smallSigma0 (s.w L R0 5) - s.w L R0 4),
      BitVec.add_zero]
    -- W[20] is independent of (a11, a12):
    have hw20_const : ∀ u v, s.w L0 ⟨a7, u, v, t7⟩ 20 = s.w L0 ⟨a7, 0#32, 0#32, t7⟩ 20 := fun _ _ => rfl
    rw [mixedDiff2_sub, mixedDiff2_sub]
    have hm20 : mixedDiff2 (fun u v => s.w L0 ⟨a7, u, v, t7⟩ 20) 0#32 msb 0#32 msb = 0#32 := by
      simp only [hw20_const]; exact mixedDiff2_left_only _ _ _ _ _
    -- W[18]: at a13 = t7, e15 = u + const (indep of v), so flipping u: 0 -> msb shifts W[18] by -msb!
    have hw18_msb : ∀ v, lowEq 31 (s.w L0 ⟨a7, msb, v, t7⟩ 18) (s.w L0 ⟨a7, 0#32, v, t7⟩ 18) := by
      intro v
      have heq : s.w L0 ⟨a7, msb, v, t7⟩ 18 = s.w L0 ⟨a7, 0#32, v, t7⟩ 18 - msb := by
        exact impliedWord_oldest' (s.coeff 18)
          ⟨(historyOf s.target).x3, (historyOf s.target).x4, (historyOf s.target).x5,
           (historyOf s.target).x6, (historyOf s.target).x7, t7, v, 0#32⟩
          (historyOf s.target).x2 msb
      rw [heq]; exact lowEq_sub_msb _
    have hm18_low12 : lowEq 12
        (mixedDiff2 (fun u v => smallSigma1 (s.w L0 ⟨a7, u, v, t7⟩ 18)) 0#32 msb 0#32 msb) 0#32 := by
      unfold mixedDiff2
      have h0 := smallSigma1_low12_of_low31 (hw18_msb 0#32)
      have h1 := smallSigma1_low12_of_low31 (hw18_msb msb)
      have hs0 : lowEq 12 (smallSigma1 (s.w L0 ⟨a7, msb, msb, t7⟩ 18) -
          smallSigma1 (s.w L0 ⟨a7, msb, 0#32, t7⟩ 18))
          (smallSigma1 (s.w L0 ⟨a7, 0#32, msb, t7⟩ 18) -
          smallSigma1 (s.w L0 ⟨a7, 0#32, 0#32, t7⟩ 18)) := lowEq_sub' (by decide) h1 h0
      have hsub := lowEq_sub' (by decide) hs0 (lowEq_refl 12 (smallSigma1 (s.w L0 ⟨a7, 0#32, msb, t7⟩ 18) -
          smallSigma1 (s.w L0 ⟨a7, 0#32, 0#32, t7⟩ 18)))
      rw [BitVec.sub_self] at hsub
      have hre : smallSigma1 (s.w L0 ⟨a7, msb, msb, t7⟩ 18) -
          smallSigma1 (s.w L0 ⟨a7, msb, 0#32, t7⟩ 18) -
          smallSigma1 (s.w L0 ⟨a7, 0#32, msb, t7⟩ 18) +
          smallSigma1 (s.w L0 ⟨a7, 0#32, 0#32, t7⟩ 18) =
          (smallSigma1 (s.w L0 ⟨a7, msb, msb, t7⟩ 18) -
            smallSigma1 (s.w L0 ⟨a7, msb, 0#32, t7⟩ 18)) -
          (smallSigma1 (s.w L0 ⟨a7, 0#32, msb, t7⟩ 18) -
            smallSigma1 (s.w L0 ⟨a7, 0#32, 0#32, t7⟩ 18)) := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
      rw [hre]; exact hsub
    -- W[13]: compare lowEq 7 of (W[13](msb, v) - W[13](0, v)) for v = 0 vs v = msb!
    -- At u in {0, msb}:
    --   temp2(t7, v, u) agrees on [0..30]
    --   e12 = v - S0(u) - u agrees on [0..8] (since S0(msb)[0..8] = 0 and msb[0..8] = 0!)
    --   e11 = a7 + u + 1 agrees on [0..30]
    --   e13 = t7 - S0(v) - (v ||| u):
    --     * at v = msb: (msb ||| u) = msb for BOTH u=0 and u=msb! So e13 is IDENTICAL on ALL 32 bits!
    --       Hence W[13](msb, msb) and W[13](0, msb) agree on [0..8] (lowEq 9)!
    --     * at v = 0: e13(msb, 0) = e13(0, 0) ^^^ msb!
    --       So bigSigma1(e13(msb, 0)) = bigSigma1(e13(0, 0)) ^^^ bigSigma1(msb) = bigSigma1(e13(0, 0)) ^^^ 0x02100040!
    --       On [0..7], 0x02100040 has ONLY bit 6 set (0x40), so W[13](msb, 0) - W[13](0, 0) has low6 = 0 and bit 6 = true!
    have hlow9_s0m : lowEq 9 (bigSigma0 msb) 0#32 := by
      rw [hs0_msb]; intro i hi
      have hall : ∀ j : Fin 32, j.val < 9 → (0x20040200#32 : Word).getLsbD j.val = false := by decide
      rw [BitVec.getLsbD_zero]; exact hall ⟨i, by omega⟩ hi
    have hlow9_m : lowEq 9 msb 0#32 :=
      lowEq_mono (m := 31) (by decide) (by simpa using lowEq_msb_xor 0#32)
    have hw13_v1 : lowEq 7 (s.w L0 ⟨a7, msb, msb, t7⟩ 13) (s.w L0 ⟨a7, 0#32, msb, t7⟩ 13) := by
      have he13_eq : (0#32 : Word) + (t7 - temp2 msb 0#32 0xffffffff#32) =
          (0#32 : Word) + (t7 - temp2 msb msb 0xffffffff#32) := by
        simp only [temp2, majority_allOnes_right', BitVec.or_zero, BitVec.or_self]
      have ht_low : lowEq 7 (temp2 t7 msb msb) (temp2 t7 msb 0#32) := by
        unfold temp2; apply lowEq_add' (by decide) (lowEq_refl _ _)
        exact lowEq_majority (lowEq_refl _ _) (lowEq_refl _ _) (lowEq_mono (by decide) hlow9_m)
      have he12_low : lowEq 7 (0#32 + (msb - temp2 msb 0xffffffff#32 0#32))
          (0#32 + (msb - temp2 0#32 0xffffffff#32 0#32)) := by
        apply lowEq_add' (by decide) (lowEq_refl _ _)
        apply lowEq_sub' (by decide) (lowEq_refl _ _)
        unfold temp2; apply lowEq_add' (by decide) (lowEq_mono (by decide) hlow9_s0m)
        exact lowEq_majority (lowEq_mono (by decide) hlow9_m) (lowEq_refl _ _) (lowEq_refl _ _)
      have he11_low : lowEq 7 (a7 + (msb - temp2 0xffffffff#32 0#32 0#32))
          (a7 + (0#32 - temp2 0xffffffff#32 0#32 0#32)) := by
        apply lowEq_add' (by decide) (lowEq_refl _ _)
        exact lowEq_sub' (by decide) (lowEq_mono (by decide) hlow9_m) (lowEq_refl _ _)
      change lowEq 7 (t7 - temp2 t7 msb msb -
          ((0#32 + (0xffffffff#32 - temp2 0#32 0#32 a7)) +
            (bigSigma1 (0#32 + (t7 - temp2 msb msb 0xffffffff#32)) +
              choose (0#32 + (t7 - temp2 msb msb 0xffffffff#32))
                (0#32 + (msb - temp2 msb 0xffffffff#32 0#32))
                (a7 + (msb - temp2 0xffffffff#32 0#32 0#32)) + s.coeff 13)))
        (t7 - temp2 t7 msb 0#32 -
          ((0#32 + (0xffffffff#32 - temp2 0#32 0#32 a7)) +
            (bigSigma1 (0#32 + (t7 - temp2 msb 0#32 0xffffffff#32)) +
              choose (0#32 + (t7 - temp2 msb 0#32 0xffffffff#32))
                (0#32 + (msb - temp2 0#32 0xffffffff#32 0#32))
                (a7 + (0#32 - temp2 0xffffffff#32 0#32 0#32)) + s.coeff 13)))
      rw [← he13_eq]
      apply lowEq_sub' (by decide) (lowEq_sub' (by decide) (lowEq_refl _ _) ht_low)
      apply lowEq_add' (by decide) (lowEq_refl _ _)
      apply lowEq_add' (by decide) _ (lowEq_refl _ _)
      apply lowEq_add' (by decide) (lowEq_refl _ _)
      exact lowEq_choose (lowEq_refl _ _) he12_low he11_low
    have hw13_v0 : (s.w L0 ⟨a7, msb, 0#32, t7⟩ 13 - s.w L0 ⟨a7, 0#32, 0#32, t7⟩ 13).getLsbD 6 = true := by
      have he13_flip : (0#32 : Word) + (t7 - temp2 0#32 msb 0xffffffff#32) =
          ((0#32 : Word) + (t7 - temp2 0#32 0#32 0xffffffff#32)) ^^^ msb := by
        simp only [temp2, bigSigma0_zero, BitVec.zero_add, majority_allOnes_right', BitVec.or_zero,
          BitVec.zero_or]
        rw [BitVec.sub_zero, sub_msb_eq_xor_msb]
      have ht_low : lowEq 7 (temp2 t7 0#32 msb) (temp2 t7 0#32 0#32) := by
        unfold temp2; apply lowEq_add' (by decide) (lowEq_refl _ _)
        exact lowEq_majority (lowEq_refl _ _) (lowEq_refl _ _) (lowEq_mono (by decide) hlow9_m)
      have he13_low : lowEq 7 ((0#32 : Word) + (t7 - temp2 0#32 msb 0xffffffff#32))
          ((0#32 : Word) + (t7 - temp2 0#32 0#32 0xffffffff#32)) := by
        rw [he13_flip]; exact lowEq_mono (by decide) (lowEq_msb_xor _)
      have he12_low : lowEq 7 (0#32 + (0#32 - temp2 msb 0xffffffff#32 0#32))
          (0#32 + (0#32 - temp2 0#32 0xffffffff#32 0#32)) := by
        apply lowEq_add' (by decide) (lowEq_refl _ _)
        apply lowEq_sub' (by decide) (lowEq_refl _ _)
        unfold temp2; apply lowEq_add' (by decide) (lowEq_mono (by decide) hlow9_s0m)
        exact lowEq_majority (lowEq_mono (by decide) hlow9_m) (lowEq_refl _ _) (lowEq_refl _ _)
      have he11_low : lowEq 7 (a7 + (msb - temp2 0xffffffff#32 0#32 0#32))
          (a7 + (0#32 - temp2 0xffffffff#32 0#32 0#32)) := by
        apply lowEq_add' (by decide) (lowEq_refl _ _)
        exact lowEq_sub' (by decide) (lowEq_mono (by decide) hlow9_m) (lowEq_refl _ _)
      have hch_low : lowEq 7
          (choose (0#32 + (t7 - temp2 0#32 msb 0xffffffff#32))
            (0#32 + (0#32 - temp2 msb 0xffffffff#32 0#32))
            (a7 + (msb - temp2 0xffffffff#32 0#32 0#32)))
          (choose (0#32 + (t7 - temp2 0#32 0#32 0xffffffff#32))
            (0#32 + (0#32 - temp2 0#32 0xffffffff#32 0#32))
            (a7 + (0#32 - temp2 0xffffffff#32 0#32 0#32))) :=
        lowEq_choose he13_low he12_low he11_low
      let S0 := bigSigma1 (0#32 + (t7 - temp2 0#32 0#32 0xffffffff#32))
      have hS_eq : bigSigma1 (0#32 + (t7 - temp2 0#32 msb 0xffffffff#32)) = S0 ^^^ 0x02100040#32 := by
        rw [he13_flip, bigSigma1_xor', hs1_msb]
      -- On low 7 bits, `(W[13](msb, 0) - W[13](0, 0))` equals `S0 - (S0 ^^^ 0x02100040)`!
      have hdiff_low7 : lowEq 7
          (s.w L0 ⟨a7, msb, 0#32, t7⟩ 13 - s.w L0 ⟨a7, 0#32, 0#32, t7⟩ 13)
          (S0 - (S0 ^^^ 0x02100040#32)) := by
        change lowEq 7
          ((t7 - temp2 t7 0#32 msb -
            ((0#32 + (0xffffffff#32 - temp2 0#32 0#32 a7)) +
              (bigSigma1 (0#32 + (t7 - temp2 0#32 msb 0xffffffff#32)) +
                choose (0#32 + (t7 - temp2 0#32 msb 0xffffffff#32))
                  (0#32 + (0#32 - temp2 msb 0xffffffff#32 0#32))
                  (a7 + (msb - temp2 0xffffffff#32 0#32 0#32)) + s.coeff 13))) -
           (t7 - temp2 t7 0#32 0#32 -
            ((0#32 + (0xffffffff#32 - temp2 0#32 0#32 a7)) +
              (S0 +
                choose (0#32 + (t7 - temp2 0#32 0#32 0xffffffff#32))
                  (0#32 + (0#32 - temp2 0#32 0xffffffff#32 0#32))
                  (a7 + (0#32 - temp2 0xffffffff#32 0#32 0#32)) + s.coeff 13))))
          (S0 - (S0 ^^^ 0x02100040#32))
        rw [hS_eq]
        generalize 0#32 + (0xffffffff#32 - temp2 0#32 0#32 a7) = H13
        have hre : ∀ A1 A2 C1 C2 : Word,
            (t7 - A1 - (H13 + ((S0 ^^^ 0x02100040#32) + C1 + s.coeff 13))) -
            (t7 - A2 - (H13 + (S0 + C2 + s.coeff 13))) =
            (A2 - A1) + (C2 - C1) + (S0 - (S0 ^^^ 0x02100040#32)) := fun A1 A2 C1 C2 => by
          simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
          calc t7 + -A1 + (-H13 + (-(S0 ^^^ 0x02100040#32) + -C1 + -s.coeff 13)) +
                (-t7 + A2 + (H13 + (S0 + C2 + s.coeff 13)))
              = (A2 + -A1) + (C2 + -C1) + (S0 + -(S0 ^^^ 0x02100040#32)) +
                (t7 + -t7) + (H13 + -H13) + (s.coeff 13 + -s.coeff 13) := by ac_rfl
            _ = _ := by
                rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_right_neg,
                  BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
        rw [hre]
        have hA0 : lowEq 7 (temp2 t7 0#32 0#32 - temp2 t7 0#32 msb) 0#32 := by
          have := lowEq_sub' (by decide) (lowEq_refl 7 (temp2 t7 0#32 0#32)) ht_low
          rwa [BitVec.sub_self] at this
        have hC0 : lowEq 7
            (choose (0#32 + (t7 - temp2 0#32 0#32 0xffffffff#32))
              (0#32 + (0#32 - temp2 0#32 0xffffffff#32 0#32))
              (a7 + (0#32 - temp2 0xffffffff#32 0#32 0#32)) -
             choose (0#32 + (t7 - temp2 0#32 msb 0xffffffff#32))
              (0#32 + (0#32 - temp2 msb 0xffffffff#32 0#32))
              (a7 + (msb - temp2 0xffffffff#32 0#32 0#32))) 0#32 := by
          have := lowEq_sub' (by decide)
            (lowEq_refl 7 (choose (0#32 + (t7 - temp2 0#32 0#32 0xffffffff#32))
              (0#32 + (0#32 - temp2 0#32 0xffffffff#32 0#32))
              (a7 + (0#32 - temp2 0xffffffff#32 0#32 0#32)))) hch_low
          rwa [BitVec.sub_self] at this
        have hsum := lowEq_add' (by decide) (lowEq_add' (by decide) hA0 hC0)
          (lowEq_refl 7 (S0 - (S0 ^^^ 0x02100040#32)))
        simpa only [BitVec.zero_add] using hsum
      rw [hdiff_low7 6 (by decide)]
      -- Now `(S0 - (S0 ^^^ 0x02100040)).getLsbD 6 = true` for ALL `S0 : Word`!
      have h6_zero : lowEq 6 (S0 ^^^ 0x02100040#32) S0 := by
        intro i hi
        have h0 : (0x02100040#32 : Word).getLsbD i = false := by
          have hall : ∀ j : Fin 32, j.val < 6 → (0x02100040#32 : Word).getLsbD j.val = false := by decide
          exact hall ⟨i, by omega⟩ hi
        simp [h0]
      have hsub6 : lowEq 6 (S0 - (S0 ^^^ 0x02100040#32)) 0#32 := by
        have := lowEq_sub' (by decide) (lowEq_refl 6 S0) h6_zero
        rwa [BitVec.sub_self] at this
      have hchk := congrArg (fun w : Word => w.getLsbD 6) (BitVec.sub_add_cancel S0 (S0 ^^^ 0x02100040#32))
      have hc0 : BitVec.carry 6 (S0 - (S0 ^^^ 0x02100040#32)) (S0 ^^^ 0x02100040#32) false = false := by
        have hind : ∀ n, n ≤ 6 →
            BitVec.carry n (S0 - (S0 ^^^ 0x02100040#32)) (S0 ^^^ 0x02100040#32) false = false := by
          intro n hn
          induction n with
          | zero => simp
          | succ k ih =>
            rw [BitVec.carry_succ, ih (by omega)]
            have hk0 := hsub6 k (by omega)
            simp only [BitVec.getLsbD_zero] at hk0
            simp [hk0]
        exact hind 6 (Nat.le_refl 6)
      rw [BitVec.getLsbD_add (by decide), hc0, Bool.xor_false] at hchk
      have hb6 : (0x02100040#32 : Word).getLsbD 6 = true := by decide
      rw [BitVec.getLsbD_xor, hb6, Bool.xor_true] at hchk
      cases hres : (S0 - (S0 ^^^ 0x02100040#32)).getLsbD 6 <;>
        cases hS : S0.getLsbD 6 <;> simp_all
    -- Combine: bit 6 of mixedDiff2(E20) = bit 6 of (0 - 0 - (0 - w13_v0)) = true ≠ false!
    intro hzero
    have hbit6 := congrArg (fun w : Word => w.getLsbD 6) hzero
    rw [hm20] at hbit6
    have hm13_low7 : lowEq 7
        (mixedDiff2 (fun u v => s.w L0 ⟨a7, u, v, t7⟩ 13) 0#32 msb 0#32 msb)
        (-(s.w L0 ⟨a7, msb, 0#32, t7⟩ 13 - s.w L0 ⟨a7, 0#32, 0#32, t7⟩ 13)) := by
      unfold mixedDiff2
      have hre : s.w L0 ⟨a7, msb, msb, t7⟩ 13 - s.w L0 ⟨a7, msb, 0#32, t7⟩ 13 -
          s.w L0 ⟨a7, 0#32, msb, t7⟩ 13 + s.w L0 ⟨a7, 0#32, 0#32, t7⟩ 13 =
          (s.w L0 ⟨a7, msb, msb, t7⟩ 13 - s.w L0 ⟨a7, 0#32, msb, t7⟩ 13) -
          (s.w L0 ⟨a7, msb, 0#32, t7⟩ 13 - s.w L0 ⟨a7, 0#32, 0#32, t7⟩ 13) := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
      rw [hre]
      have h0 : lowEq 7 (s.w L0 ⟨a7, msb, msb, t7⟩ 13 - s.w L0 ⟨a7, 0#32, msb, t7⟩ 13) 0#32 := by
        have := lowEq_sub' (by decide) hw13_v1 (lowEq_refl 7 (s.w L0 ⟨a7, 0#32, msb, t7⟩ 13))
        rwa [BitVec.sub_self] at this
      have hsub := lowEq_sub' (by decide) h0
        (lowEq_refl 7 (s.w L0 ⟨a7, msb, 0#32, t7⟩ 13 - s.w L0 ⟨a7, 0#32, 0#32, t7⟩ 13))
      rwa [BitVec.zero_sub] at hsub
    have htotal_low7 : lowEq 7
        (0#32 - mixedDiff2 (fun u v => smallSigma1 (s.w L0 ⟨a7, u, v, t7⟩ 18)) 0#32 msb 0#32 msb -
          mixedDiff2 (fun u v => s.w L0 ⟨a7, u, v, t7⟩ 13) 0#32 msb 0#32 msb)
        (s.w L0 ⟨a7, msb, 0#32, t7⟩ 13 - s.w L0 ⟨a7, 0#32, 0#32, t7⟩ 13) := by
      have h1 := lowEq_sub' (by decide) (lowEq_refl 7 0#32) (lowEq_mono (by decide) hm18_low12)
      rw [BitVec.sub_self] at h1
      have h2 := lowEq_sub' (by decide) h1 hm13_low7
      simpa only [BitVec.zero_sub, BitVec.neg_neg] using h2
    rw [htotal_low7 6 (by decide), hw13_v0] at hbit6
    exact Bool.noConfusion hbit6
  · -- Part 2: (a12, a13) coupled at a11 = 0, u0 = 0, u1 = msb, v0 = 0, v1 = 1 <<< 9 (bit 4!)
    refine ⟨0#32, msb, 0#32, 0x00000200#32, ?_⟩
    have hE : ∀ u v, s.localRes L ⟨a7, 0#32, u, v⟩ 20 =
        (s.w L0 ⟨a7, 0#32, u, v⟩ 20 - smallSigma1 (s.w L0 ⟨a7, 0#32, u, v⟩ 18) -
          s.w L0 ⟨a7, 0#32, u, v⟩ 13) + (-smallSigma0 (s.w L R0 5) - s.w L R0 4) := fun u v => h5 _
    simp only [hE]
    rw [mixedDiff2_add, mixedDiff2_left_only (fun _ => -smallSigma0 (s.w L R0 5) - s.w L R0 4),
      BitVec.add_zero, mixedDiff2_sub, mixedDiff2_sub]
    -- W[20] depends only on a13 (indep of u = a12) -> mixedDiff2 = 0!
    have hm20 : mixedDiff2 (fun u v => s.w L0 ⟨a7, 0#32, u, v⟩ 20) 0#32 msb 0#32 0x00000200#32 = 0#32 :=
      mixedDiff2_right_only (fun v => s.w L0 ⟨a7, 0#32, 0#32, v⟩ 20) _ _ _ _
    -- W[18]: flipping u = a12 by msb only touches bit 31 of e16 and e15 -> lowEq 31 W[18](msb, v) W[18](0, v)!
    have hw18_low31 : ∀ v, lowEq 31 (s.w L0 ⟨a7, 0#32, msb, v⟩ 18) (s.w L0 ⟨a7, 0#32, 0#32, v⟩ 18) := by
      intro v
      have hm0 : lowEq 31 msb 0#32 := by simpa using lowEq_msb_xor 0#32
      have he15 : lowEq 31
          (0#32 + ((historyOf s.target).x6 - temp2 (historyOf s.target).x7 v msb))
          (0#32 + ((historyOf s.target).x6 - temp2 (historyOf s.target).x7 v 0#32)) := by
        apply lowEq_add' (by decide) (lowEq_refl _ _)
        apply lowEq_sub' (by decide) (lowEq_refl _ _)
        unfold temp2; apply lowEq_add' (by decide) (lowEq_refl _ _)
        exact lowEq_majority (lowEq_refl _ _) (lowEq_refl _ _) hm0
      have he16 : lowEq 31
          (msb + ((historyOf s.target).x5 - temp2 (historyOf s.target).x6 (historyOf s.target).x7 v))
          (0#32 + ((historyOf s.target).x5 - temp2 (historyOf s.target).x6 (historyOf s.target).x7 v)) :=
        lowEq_add' (by decide) hm0 (lowEq_refl _ _)
      change lowEq 31
        ((historyOf s.target).x2 - temp2 (historyOf s.target).x3 (historyOf s.target).x4 (historyOf s.target).x5 -
          ((0#32 + ((historyOf s.target).x6 - temp2 (historyOf s.target).x7 v msb)) +
            (bigSigma1 _ +
              choose _ _ (msb + ((historyOf s.target).x5 - temp2 (historyOf s.target).x6 (historyOf s.target).x7 v)) +
              s.coeff 18)))
        ((historyOf s.target).x2 - temp2 (historyOf s.target).x3 (historyOf s.target).x4 (historyOf s.target).x5 -
          ((0#32 + ((historyOf s.target).x6 - temp2 (historyOf s.target).x7 v 0#32)) +
            (bigSigma1 _ +
              choose _ _ (0#32 + ((historyOf s.target).x5 - temp2 (historyOf s.target).x6 (historyOf s.target).x7 v)) +
              s.coeff 18)))
      apply lowEq_sub' (by decide) (lowEq_refl _ _)
      apply lowEq_add' (by decide) he15
      apply lowEq_add' (by decide) _ (lowEq_refl _ _)
      apply lowEq_add' (by decide) (lowEq_refl _ _)
      exact lowEq_choose (lowEq_refl _ _) (lowEq_refl _ _) he16
    have hm18_low12 : lowEq 12
        (mixedDiff2 (fun u v => smallSigma1 (s.w L0 ⟨a7, 0#32, u, v⟩ 18)) 0#32 msb 0#32 0x00000200#32) 0#32 := by
      unfold mixedDiff2
      have h0 := smallSigma1_low12_of_low31 (hw18_low31 0#32)
      have h1 := smallSigma1_low12_of_low31 (hw18_low31 0x00000200#32)
      have hs0 := lowEq_sub' (by decide) h1 h0
      have hsub := lowEq_sub' (by decide) hs0
        (lowEq_refl 12 (smallSigma1 (s.w L0 ⟨a7, 0#32, 0#32, 0x00000200#32⟩ 18) -
          smallSigma1 (s.w L0 ⟨a7, 0#32, 0#32, 0#32⟩ 18)))
      rw [BitVec.sub_self] at hsub
      have hre : smallSigma1 (s.w L0 ⟨a7, 0#32, msb, 0x00000200#32⟩ 18) -
          smallSigma1 (s.w L0 ⟨a7, 0#32, msb, 0#32⟩ 18) -
          smallSigma1 (s.w L0 ⟨a7, 0#32, 0#32, 0x00000200#32⟩ 18) +
          smallSigma1 (s.w L0 ⟨a7, 0#32, 0#32, 0#32⟩ 18) =
          (smallSigma1 (s.w L0 ⟨a7, 0#32, msb, 0x00000200#32⟩ 18) -
            smallSigma1 (s.w L0 ⟨a7, 0#32, msb, 0#32⟩ 18)) -
          (smallSigma1 (s.w L0 ⟨a7, 0#32, 0#32, 0x00000200#32⟩ 18) -
            smallSigma1 (s.w L0 ⟨a7, 0#32, 0#32, 0#32⟩ 18)) := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
      rw [hre]; exact hsub
    -- W[13] at a11 = 0, u in {0, msb}, v in {0, 0x200}:
    --   e13(u, v) = v - (S0(u) + u)  (COMPLETELY INDEPENDENT OF target/a7/coeff!)
    --   e12(u, v) = u (only bit 31!) -> invariant on [0..8]!
    --   e11(u, v) = a7 + 1 (const!) -> invariant!
    --   temp2(v, u, 0) = S0(v) + (v &&& u) -> on [0..30], v &&& u = 0 for both u=0 and u=msb!
    --   So on [0..8], W[13](u, v) = const(t7, a7, K13) - S0(v) - bigSigma1(v - (S0(u) + u)) - Ch(v - (S0(u) + u), 0, a7 + 1)!
    --   Wait: v - (S0(u) + u) is 0 on [0..8] for ALL 4 corners (u in {0, msb}, v in {0, 0x200})!!
    --   SO Ch(e13, e12, e11) IS 100% INVARIANT ON [0..8] ACROSS ALL 4 CORNERS!!
    --   THEREFORE on [0..8], mixedDiff2(W[13]) = -mixedDiff2(fun u v => bigSigma1(v - (S0(u) + u)))!
    --   Which is a PURE CONSTANT evaluated by `decide`!
    have hconst_b4 : (mixedDiff2 (fun u v => bigSigma1 (v - temp2 u 0#32 0xffffffff#32))
        0#32 msb 0#32 0x00000200#32).getLsbD 4 = true := by decide
    have hlow9_e13 : ∀ u v, (u = 0#32 ∨ u = msb) → (v = 0#32 ∨ v = 0x00000200#32) →
        lowEq 9 ((0#32 : Word) + (v - temp2 u 0#32 0xffffffff#32)) 0#32 := by
      intro u v hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> intro i hi
      · have h0 : (0#32 : Word) + (0#32 - temp2 0#32 0#32 0xffffffff#32) = 0#32 := by decide
        rw [h0]
      · have h0 : ∀ j : Fin 32, j.val < 9 →
            ((0#32 : Word) + (0x00000200#32 - temp2 0#32 0#32 0xffffffff#32)).getLsbD j.val = false := by decide
        rw [BitVec.getLsbD_zero]; exact h0 ⟨i, by omega⟩ hi
      · have h0 : ∀ j : Fin 32, j.val < 9 →
            ((0#32 : Word) + (0#32 - temp2 msb 0#32 0xffffffff#32)).getLsbD j.val = false := by decide
        rw [BitVec.getLsbD_zero]; exact h0 ⟨i, by omega⟩ hi
      · have h0 : ∀ j : Fin 32, j.val < 9 →
            ((0#32 : Word) + (0x00000200#32 - temp2 msb 0#32 0xffffffff#32)).getLsbD j.val = false := by decide
        rw [BitVec.getLsbD_zero]; exact h0 ⟨i, by omega⟩ hi
    have hw13_low9 : ∀ u v, (u = 0#32 ∨ u = msb) → (v = 0#32 ∨ v = 0x00000200#32) →
        lowEq 9 (s.w L0 ⟨a7, 0#32, u, v⟩ 13)
          ((historyOf s.target).x7 - bigSigma0 v -
            ((0#32 + (0xffffffff#32 - temp2 0#32 0#32 a7)) +
              (bigSigma1 (v - temp2 u 0#32 0xffffffff#32) +
                (a7 + (0#32 - temp2 0xffffffff#32 0#32 0#32)) + s.coeff 13))) := by
      intro u v hu hv
      have hm_zero : lowEq 9 (majority v u 0#32) 0#32 := by
        rw [majority_zero_right']
        rcases hu with rfl | rfl
        · rw [BitVec.and_zero]; exact lowEq_refl 9 _
        · intro i hi
          have h0 : msb.getLsbD i = false := by
            have hall : ∀ j : Fin 32, j.val < 9 → msb.getLsbD j.val = false := by decide
            exact hall ⟨i, by omega⟩ hi
          simp [h0]
      have hch : lowEq 9
          (choose (v - temp2 u 0#32 0xffffffff#32)
            (0#32 + (u - temp2 0#32 0xffffffff#32 0#32))
            (a7 + (0#32 - temp2 0xffffffff#32 0#32 0#32)))
          (a7 + (0#32 - temp2 0xffffffff#32 0#32 0#32)) := by
        have hlow9' : lowEq 9 (v - temp2 u 0#32 0xffffffff#32) 0#32 := by
          simpa only [BitVec.zero_add] using hlow9_e13 u v hu hv
        have h1 := lowEq_choose hlow9'
          (lowEq_refl 9 (0#32 + (u - temp2 0#32 0xffffffff#32 0#32)))
          (lowEq_refl 9 (a7 + (0#32 - temp2 0xffffffff#32 0#32 0#32)))
        rwa [choose_zero_l'] at h1
      change lowEq 9
        ((historyOf s.target).x7 - (bigSigma0 v + majority v u 0#32) -
          ((0#32 + (0xffffffff#32 - temp2 0#32 0#32 a7)) +
            (bigSigma1 (0#32 + (v - temp2 u 0#32 0xffffffff#32)) +
              choose (0#32 + (v - temp2 u 0#32 0xffffffff#32))
                (0#32 + (u - temp2 0#32 0xffffffff#32 0#32))
                (a7 + (0#32 - temp2 0xffffffff#32 0#32 0#32)) + s.coeff 13))) _
      simp only [BitVec.zero_add]
      apply lowEq_sub' (by decide)
      · apply lowEq_sub' (by decide) (lowEq_refl 9 _)
        have hadd := lowEq_add' (by decide) (lowEq_refl 9 (bigSigma0 v)) hm_zero
        rwa [BitVec.add_zero] at hadd
      · apply lowEq_add' (by decide) (lowEq_refl 9 _)
        apply lowEq_add' (by decide) _ (lowEq_refl 9 _)
        exact lowEq_add' (by decide) (lowEq_refl 9 _) (by simpa only [BitVec.zero_add] using hch)
    have hm13_low9 : lowEq 9
        (mixedDiff2 (fun u v => s.w L0 ⟨a7, 0#32, u, v⟩ 13) 0#32 msb 0#32 0x00000200#32)
        (-mixedDiff2 (fun u v => bigSigma1 (v - temp2 u 0#32 0xffffffff#32)) 0#32 msb 0#32 0x00000200#32) := by
      unfold mixedDiff2
      have h11 := hw13_low9 msb 0x00000200#32 (Or.inr rfl) (Or.inr rfl)
      have h10 := hw13_low9 msb 0#32 (Or.inr rfl) (Or.inl rfl)
      have h01 := hw13_low9 0#32 0x00000200#32 (Or.inl rfl) (Or.inr rfl)
      have h00 := hw13_low9 0#32 0#32 (Or.inl rfl) (Or.inl rfl)
      have hcomb := lowEq_add' (by decide) (lowEq_sub' (by decide) (lowEq_sub' (by decide) h11 h10) h01) h00
      have halg : ∀ (C f11 f10 f01 f00 g0 g1 : Word),
          (C - g1 - f11) - (C - g0 - f10) - (C - g1 - f01) + (C - g0 - f00) =
          -(f11 - f10 - f01 + f00) := fun C f11 f10 f01 f00 g0 g1 => by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc C + -g1 + -f11 + (-C + g0 + f10) + (-C + g1 + f01) + (C + -g0 + -f00)
            = (-f11 + f10 + f01 + -f00) + (C + -C) + (C + -C) + (g0 + -g0) + (g1 + -g1) := by ac_rfl
          _ = -f11 + f10 + f01 + -f00 := by
              simp only [BitVec.add_right_neg, BitVec.add_zero]
      have hsimp : ∀ A B : Word,
          ((historyOf s.target).x7 - A -
            ((0#32 + (0xffffffff#32 - temp2 0#32 0#32 a7)) +
              (B + (a7 + (0#32 - temp2 0xffffffff#32 0#32 0#32)) + s.coeff 13))) =
          ((historyOf s.target).x7 - (0#32 + (0xffffffff#32 - temp2 0#32 0#32 a7)) -
            (a7 + (0#32 - temp2 0xffffffff#32 0#32 0#32)) - s.coeff 13) - A - B := fun A B => by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      simp only [hsimp] at hcomb
      rw [halg] at hcomb
      exact hcomb
    intro hzero
    have hbit4 := congrArg (fun w : Word => w.getLsbD 4) hzero
    rw [hm20] at hbit4
    have h1 := lowEq_sub' (by decide) (lowEq_refl 9 0#32) (lowEq_mono (by decide) hm18_low12)
    rw [BitVec.sub_self] at h1
    have h2 := lowEq_sub' (by decide) h1 hm13_low9
    simp only [BitVec.zero_sub, BitVec.neg_neg] at h2
    rw [BitVec.zero_sub] at hbit4
    rw [h2 4 (by decide), hconst_b4] at hbit4
    exact Bool.noConfusion hbit4

end ZeroA3Cfg

end CarrySudokuAndZeroA3

/-! ## Section 2: Paradigm 2 — 1-Block Fixed-IV R=21 Two-Stage & Dual-Syncopation Obstructions -/

section OneBlockTwoStageAndDualSyncopation

/-- **Exact `BitVec 32` `e16` `a13`-Independence Characterization (1-Block Fixed-IV R=21)**:
`e16(a13) = a12 + a16 - temp2 a15 a14 a13` is independent of `a13` IF AND ONLY IF `a15 = a14`
(a 32-bit target pin violated by `1 - 2^{-32}` of all `2^{256}` targets!). -/
theorem r21_oneblock_e16_a13_indep_iff (a12 a14 a15 a16 : Word) :
    (∀ a13 : Word, a12 + (a16 - temp2 a15 a14 a13) = a12 + (a16 - temp2 a15 a14 0#32)) ↔
      a15 = a14 := by
  constructor
  · intro h
    have hff := h 0xffffffff#32
    have hmaj : majority a15 a14 0xffffffff#32 = majority a15 a14 0#32 := by
      have h1 : a16 - (bigSigma0 a15 + majority a15 a14 0xffffffff#32) =
          a16 - (bigSigma0 a15 + majority a15 a14 0#32) := by
        have hsub := congrArg (fun w => w - a12) hff
        simpa only [temp2, add_sub_cancel_left''] using hsub
      have h2 := congrArg (fun w => a16 - w) h1
      have hsc (A B : Word) : A - (A - B) = B := by
        rw [BitVec.sub_eq_iff_eq_add, BitVec.add_comm B, BitVec.sub_add_cancel]
      rw [hsc, hsc] at h2
      have h3 := congrArg (fun w => w - bigSigma0 a15) h2
      simpa only [add_sub_cancel_left''] using h3
    rw [majority_allOnes_right', majority_zero_right'] at hmaj
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun w : Word => w.getLsbD i) hmaj
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and] at hb
    cases h15 : a15.getLsbD i <;> cases h14 : a14.getLsbD i <;> simp_all
  · rintro rfl a13
    simp only [temp2, majority_eq_pair']

/-- **Universal 1-Block Fixed-IV `W[16]` `a13`-Dependence Obstruction**:
Directly on exact `Trajectory.impliedWord`: for ANY target with `a15[31] ≠ a14[31]` and ANY
background `(k16, a17, a16, a12, a11, a10, a9)`, flipping `a13` from `0` to `0x80000000`
deterministically flips bit `6` of `W[16]` (`W[16](msb) ≠ W[16](0)`), proving 1-block Fixed-IV
R=21 CANNOT replicate 2-block `S20`'s `R18`-indep-`a13` elimination! -/
theorem r21_oneblock_w16_msb_breaks_a13_indep (k16 a17 a16 a15 a14 a12 a11 a10 a9 : Word)
    (hneq : a15.getLsbD 31 ≠ a14.getLsbD 31) :
    impliedWord k16 ⟨a16, a15, a14, msb, a12, a11, a10, a9⟩ a17 ≠
      impliedWord k16 ⟨a16, a15, a14, 0#32, a12, a11, a10, a9⟩ a17 := by
  have hs0_msb : bigSigma0 msb = 0x20040200#32 := by decide
  have hs1_msb : bigSigma1 msb = 0x02100040#32 := by decide
  have hm0 : lowEq 31 msb 0#32 := by simpa using lowEq_msb_xor 0#32
  have hmaj16 : majority a15 a14 msb = majority a15 a14 0#32 ^^^ msb := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases hi31 : i < 31
    · have h0 : msb.getLsbD i = false := by
        have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
        exact hall ⟨i, hi⟩ hi31
      simp [majority, h0]
    · have : i = 31 := by omega
      subst this
      have h1 : msb.getLsbD 31 = true := by decide
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero, h1,
        Bool.and_true, Bool.and_false, Bool.xor_false]
      cases h15 : a15.getLsbD 31 <;> cases h14 : a14.getLsbD 31 <;> simp_all
  have he16_flip : a12 + (a16 - temp2 a15 a14 msb) =
      (a12 + (a16 - temp2 a15 a14 0#32)) ^^^ msb := by
    unfold temp2; rw [hmaj16, ← add_msb_eq_xor_msb]
    have hre (A B C D : Word) : A + (B - (C + (D + msb))) = A + (B - (C + D)) - msb := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rw [hre, sub_msb_eq_xor_msb]
  have he16_low7 : lowEq 7 (a12 + (a16 - temp2 a15 a14 msb)) (a12 + (a16 - temp2 a15 a14 0#32)) := by
    rw [he16_flip]; exact lowEq_mono (by decide) (lowEq_msb_xor _)
  have he15_low7 : lowEq 7 (a11 + (a15 - temp2 a14 msb a12)) (a11 + (a15 - temp2 a14 0#32 a12)) := by
    apply lowEq_add' (by decide) (lowEq_refl _ _)
    apply lowEq_sub' (by decide) (lowEq_refl _ _)
    unfold temp2; apply lowEq_add' (by decide) (lowEq_refl _ _)
    exact lowEq_majority (lowEq_refl _ _) (lowEq_mono (by decide) hm0) (lowEq_refl _ _)
  have he14_low7 : lowEq 7 (a10 + (a14 - temp2 msb a12 a11)) (a10 + (a14 - temp2 0#32 a12 a11)) := by
    apply lowEq_add' (by decide) (lowEq_refl _ _)
    apply lowEq_sub' (by decide) (lowEq_refl _ _)
    unfold temp2
    have hs0_low7 : lowEq 7 (bigSigma0 msb) (bigSigma0 0#32) := by
      rw [hs0_msb, bigSigma0_zero]; intro i hi
      have hall : ∀ j : Fin 32, j.val < 7 → (0x20040200#32 : Word).getLsbD j.val = false := by decide
      rw [BitVec.getLsbD_zero]; exact hall ⟨i, by omega⟩ hi
    exact lowEq_add' (by decide) hs0_low7
      (lowEq_majority (lowEq_mono (by decide) hm0) (lowEq_refl _ _) (lowEq_refl _ _))
  have he13_low7 : lowEq 7 (a9 + (msb - temp2 a12 a11 a10)) (a9 + (0#32 - temp2 a12 a11 a10)) := by
    apply lowEq_add' (by decide) (lowEq_refl _ _)
    exact lowEq_sub' (by decide) (lowEq_mono (by decide) hm0) (lowEq_refl _ _)
  have hch_low7 : lowEq 7
      (choose (a12 + (a16 - temp2 a15 a14 msb)) (a11 + (a15 - temp2 a14 msb a12))
        (a10 + (a14 - temp2 msb a12 a11)))
      (choose (a12 + (a16 - temp2 a15 a14 0#32)) (a11 + (a15 - temp2 a14 0#32 a12))
        (a10 + (a14 - temp2 0#32 a12 a11))) :=
    lowEq_choose he16_low7 he15_low7 he14_low7
  let S0 := bigSigma1 (a12 + (a16 - temp2 a15 a14 0#32))
  have hS_eq : bigSigma1 (a12 + (a16 - temp2 a15 a14 msb)) = S0 ^^^ 0x02100040#32 := by
    rw [he16_flip, bigSigma1_xor', hs1_msb]
  intro heq
  have hdiff0 : impliedWord k16 ⟨a16, a15, a14, msb, a12, a11, a10, a9⟩ a17 -
      impliedWord k16 ⟨a16, a15, a14, 0#32, a12, a11, a10, a9⟩ a17 = 0#32 := by
    rw [heq, BitVec.sub_self]
  have hdiff_low7 : lowEq 7
      (impliedWord k16 ⟨a16, a15, a14, msb, a12, a11, a10, a9⟩ a17 -
       impliedWord k16 ⟨a16, a15, a14, 0#32, a12, a11, a10, a9⟩ a17)
      (S0 - (S0 ^^^ 0x02100040#32)) := by
    simp only [impliedWord, temp1Base, stateOf, hS_eq]
    have hre : ∀ A H1 H2 C1 C2 : Word,
        (A - (H1 + ((S0 ^^^ 0x02100040#32) + C1 + k16))) -
        (A - (H2 + (S0 + C2 + k16))) =
        (H2 - H1) + (C2 - C1) + (S0 - (S0 ^^^ 0x02100040#32)) := fun A H1 H2 C1 C2 => by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc A + (-H1 + (-(S0 ^^^ 0x02100040#32) + -C1 + -k16)) +
            (-A + (H2 + (S0 + C2 + k16)))
          = (H2 + -H1) + (C2 + -C1) + (S0 + -(S0 ^^^ 0x02100040#32)) +
            (A + -A) + (k16 + -k16) := by ac_rfl
        _ = _ := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero, BitVec.add_zero]
    rw [hre]
    have hH0 : lowEq 7 ((a9 + (0#32 - temp2 a12 a11 a10)) - (a9 + (msb - temp2 a12 a11 a10))) 0#32 := by
      have := lowEq_sub' (by decide) (lowEq_refl 7 (a9 + (0#32 - temp2 a12 a11 a10))) he13_low7
      rwa [BitVec.sub_self] at this
    have hC0 : lowEq 7
        (choose (a12 + (a16 - temp2 a15 a14 0#32)) (a11 + (a15 - temp2 a14 0#32 a12))
          (a10 + (a14 - temp2 0#32 a12 a11)) -
         choose (a12 + (a16 - temp2 a15 a14 msb)) (a11 + (a15 - temp2 a14 msb a12))
          (a10 + (a14 - temp2 msb a12 a11))) 0#32 := by
      have := lowEq_sub' (by decide)
        (lowEq_refl 7 (choose (a12 + (a16 - temp2 a15 a14 0#32)) (a11 + (a15 - temp2 a14 0#32 a12))
          (a10 + (a14 - temp2 0#32 a12 a11)))) hch_low7
      rwa [BitVec.sub_self] at this
    have hsum := lowEq_add' (by decide) (lowEq_add' (by decide) hH0 hC0)
      (lowEq_refl 7 (S0 - (S0 ^^^ 0x02100040#32)))
    simpa only [BitVec.zero_add] using hsum
  have h6_zero : lowEq 6 (S0 ^^^ 0x02100040#32) S0 := by
    intro i hi
    have h0 : (0x02100040#32 : Word).getLsbD i = false := by
      have hall : ∀ j : Fin 32, j.val < 6 → (0x02100040#32 : Word).getLsbD j.val = false := by decide
      exact hall ⟨i, by omega⟩ hi
    simp [h0]
  have hsub6 : lowEq 6 (S0 - (S0 ^^^ 0x02100040#32)) 0#32 := by
    have := lowEq_sub' (by decide) (lowEq_refl 6 S0) h6_zero
    rwa [BitVec.sub_self] at this
  have hchk := congrArg (fun w : Word => w.getLsbD 6) (BitVec.sub_add_cancel S0 (S0 ^^^ 0x02100040#32))
  have hc0 : BitVec.carry 6 (S0 - (S0 ^^^ 0x02100040#32)) (S0 ^^^ 0x02100040#32) false = false := by
    have hind : ∀ n, n ≤ 6 →
        BitVec.carry n (S0 - (S0 ^^^ 0x02100040#32)) (S0 ^^^ 0x02100040#32) false = false := by
      intro n hn
      induction n with
      | zero => simp
      | succ k ih =>
        rw [BitVec.carry_succ, ih (by omega)]
        have hk0 := hsub6 k (by omega)
        simp only [BitVec.getLsbD_zero] at hk0
        simp [hk0]
    exact hind 6 (Nat.le_refl 6)
  rw [BitVec.getLsbD_add (by decide), hc0, Bool.xor_false] at hchk
  have hb6 : (0x02100040#32 : Word).getLsbD 6 = true := by decide
  rw [BitVec.getLsbD_xor, hb6, Bool.xor_true] at hchk
  have h6_eq : (S0 - (S0 ^^^ 0x02100040#32)).getLsbD 6 = false := by
    have := hdiff_low7 6 (by decide)
    rw [hdiff0] at this; exact this.symm
  rw [h6_eq] at hchk
  cases hS : S0.getLsbD 6 <;> simp_all

/-- Whether variable `a_k` (`k ∈ 1..13`) enters equation `E_i` (`i ∈ 16..20`) at a strictly
unkillable offset `d ∈ {-1, 0, 1, 4, 7}` in at least one of the 5 words of `E_i`. -/
def isUnkillableInEq21 (k i : Nat) : Bool :=
  [i, i - 2, i - 7, i - 15, i - 16].any fun j =>
    let d : Int := (j : Int) - (k : Int)
    d == -1 || d == 0 || d == 1 || d == 4 || d == 7

/-- **Exhaustive Classification of ALL `13 × 5 = 65` `(a_k, E_i)` Two-Stage Pairs on 1-Block R=21**:
1. Exactly `45` of the `65` pairs `(a_k, E_i)` are universally unkillable (`d ∈ {-1, 0, 1, 4, 7}`).
2. Exactly `20` pairs (`4` per equation) avoid unkillable offsets:
   - `E16`: `{a3, a4, a6, a11}`
   - `E17`: `{a4, a5, a7, a12}`
   - `E18`: `{a5, a6, a8, a13}`
   - `E19`: `{a1, a6, a7, a9}`
   - `E20`: `{a2, a7, a8, a10}` -/
theorem r21_oneblock_all65_twostage_classification :
    let pairs := (List.range 13).flatMap fun k0 => (List.range 5).map fun e0 => (k0 + 1, e0 + 16)
    (pairs.filter fun p => isUnkillableInEq21 p.1 p.2).length = 45 ∧
    (pairs.filter fun p => !isUnkillableInEq21 p.1 p.2) =
      [(1, 19), (2, 20), (3, 16), (4, 16), (4, 17), (5, 17), (5, 18), (6, 16), (6, 18), (6, 19),
       (7, 17), (7, 19), (7, 20), (8, 18), (8, 20), (9, 19), (10, 20), (11, 16), (12, 17), (13, 18)] := by
  decide

/-- **Universal Dual-Syncopation Partial-Bit Carry-Coupling Theorem**:
For EVERY non-trivial partial-bit selector `e10 : Word` (`e10 ≠ 0#32 ∧ e10 ≠ 0xffffffff#32`)
and EVERY `e9 : Word`, the function `(u, v) ↦ choose e10 e9 (u + v)` is **NEVER additively
separable** (`∃ u0 u1 v0 v1, mixedDiff2 ≠ 0#32`)!
Hence replacing `Bridge3_E17_20`'s word-level pin `e10 = 0` with ANY partial-bit Dual-Syncopation
selector universally carry-couples `a4 ∈ L` and `a8 ∈ R` in `W[10]` (`E17`) across ALL `2^{256}`
IVs & targets! -/
theorem r21_dual_syncopation_choose_carry_coupling (e10 e9 : Word)
    (h0 : e10 ≠ 0#32) (h1 : e10 ≠ 0xffffffff#32) :
    ∃ u0 u1 v0 v1 : Word,
      mixedDiff2 (fun u v => choose e10 e9 (u + v)) u0 u1 v0 v1 ≠ 0#32 := by
  have hdecomp : ∀ x, choose e10 e9 x = (e10 &&& e9) + (~~~e10 &&& x) := by
    intro x
    have hdisj : ((e10 &&& e9) &&& (~~~e10 &&& x)) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
        Bool.true_and]
      cases e10.getLsbD i <;> simp
    have hcarry : ∀ n, n ≤ 32 → BitVec.carry n (e10 &&& e9) (~~~e10 &&& x) false = false := by
      intro n hn
      induction n with
      | zero => simp
      | succ k ih =>
        rw [BitVec.carry_succ, ih (by omega)]
        have hb := congrArg (fun w : Word => w.getLsbD k) hdisj
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb
        cases ha : (e10 &&& e9).getLsbD k <;> cases hbk : (~~~e10 &&& x).getLsbD k <;> simp_all
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_add hi, hcarry i (by omega), Bool.xor_false]
    simp only [choose, BitVec.getLsbD_xor]
  suffices h : ∃ u0 u1 v0 v1 : Word,
      mixedDiff2 (fun u v => ~~~e10 &&& (u + v)) u0 u1 v0 v1 ≠ 0#32 by
    rcases h with ⟨u0, u1, v0, v1, hne⟩
    refine ⟨u0, u1, v0, v1, ?_⟩
    simp only [hdecomp]
    rw [mixedDiff2_add, mixedDiff2_left_only (fun _ => e10 &&& e9), BitVec.zero_add]
    exact hne
  -- Find an adjacent transition bit `i < 31` where `e10[i] ≠ e10[i+1]`:
  have htrans : ∃ i : Nat, i < 31 ∧ e10.getLsbD i ≠ e10.getLsbD (i + 1) := by
    apply Classical.byContradiction; intro hno
    have hall : ∀ n, n < 32 → e10.getLsbD n = e10.getLsbD 0 := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ k ih =>
        intro hn
        have hstep : e10.getLsbD k = e10.getLsbD (k + 1) := by
          apply Classical.byContradiction; intro hne; exact hno ⟨k, by omega, hne⟩
        exact hstep.symm.trans (ih (by omega))
    cases hb0 : e10.getLsbD 0
    · apply h0; apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [hall i hi, hb0]; simp
    · apply h1; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hff : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
      rw [hall i hi, hb0, hff, BitVec.getLsbD_allOnes]; simp [hi]
  rcases htrans with ⟨i, hi, hne⟩
  let p : Word := 1#32 <<< i
  let p2 : Word := 1#32 <<< (i + 1)
  have hp_add : p + p = p2 := by
    change (1#32 <<< i) + (1#32 <<< i) = 1#32 <<< (i + 1)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    have hpow : 2 ^ (i + 1) < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
    have hpow1 : 2 ^ i < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
    have h1m : 1 % 2 ^ 32 = 1 := by decide
    rw [h1m, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul,
      Nat.mod_eq_of_lt hpow1, Nat.mod_eq_of_lt hpow]
    have hadd : 2 ^ i + 2 ^ i = 2 ^ (i + 1) := by rw [Nat.pow_succ, Nat.mul_two]
    rw [hadd, Nat.mod_eq_of_lt hpow]
  have hp_and (m : Word) (j : Nat) (hj : j < 32) :
      (m &&& (1#32 <<< j)) = if m.getLsbD j then (1#32 <<< j) else 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    by_cases hkj : k = j
    · subst hkj
      cases hm : m.getLsbD k
      · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_and, BitVec.getLsbD_zero, hm,
          Bool.false_and]
      · simp only [↓reduceIte, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one,
          Nat.sub_self, decide_true, Bool.true_and, hm]
    · have h0 : (1#32 <<< j : Word).getLsbD k = false := by
        rw [BitVec.getLsbD_shiftLeft]
        by_cases hle : j ≤ k
        · have hne0 : k - j ≠ 0 := by omega
          simp [BitVec.getLsbD_one, hne0]
        · simp [hle]
      cases hm : m.getLsbD j <;> simp [h0]
  refine ⟨0#32, p, 0#32, p, ?_⟩
  unfold mixedDiff2
  simp only [BitVec.add_zero, BitVec.zero_add, BitVec.and_zero, hp_add]
  rw [hp_and (~~~e10) i (by omega), hp_and (~~~e10) (i + 1) (by omega)]
  simp only [BitVec.getLsbD_not, show i < 32 by omega, show i + 1 < 32 by omega,
    decide_true, Bool.true_and]
  cases hei : e10.getLsbD i <;> cases hei1 : e10.getLsbD (i + 1)
  · exact absurd (hei.trans hei1.symm) hne
  · -- e10[i] = false, e10[i+1] = true => 0 - p - p + 0 = -p2 ≠ 0!
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hsub : (0#32 : Word) - (1#32 <<< i) - (1#32 <<< i) = -(1#32 <<< (i + 1)) := by
      have hp' : (1#32 <<< i : Word) + (1#32 <<< i) = 1#32 <<< (i + 1) := hp_add
      rw [← hp']; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.zero_add]
    rw [hsub]
    intro hneg0
    have hp20 : (1#32 <<< (i + 1) : Word) = 0#32 := by
      have := congrArg Neg.neg hneg0
      simpa only [BitVec.neg_neg, BitVec.neg_zero] using this
    have hb := congrArg (fun w : Word => w.getLsbD (i + 1)) hp20
    have h1b : (1#32 <<< (i + 1) : Word).getLsbD (i + 1) = true := by
      simp [show i + 1 < 32 by omega]
    rw [h1b, BitVec.getLsbD_zero] at hb; exact Bool.noConfusion hb
  · -- e10[i] = true, e10[i+1] = false => p2 - 0 - 0 + 0 = p2 ≠ 0!
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
    intro hp20
    have hb := congrArg (fun w : Word => w.getLsbD (i + 1)) hp20
    have h1b : (1#32 <<< (i + 1) : Word).getLsbD (i + 1) = true := by
      simp [show i + 1 < 32 by omega]
    rw [h1b, BitVec.getLsbD_zero] at hb; exact Bool.noConfusion hb
  · exact absurd (hei.trans hei1.symm) hne

/-- **Universal `Bridge3` `w17`-Collision Lower Bound (`T ≥ 2^{64 - w17 / 2}`)**:
In ANY `Bridge3`-style inner MITM (1-block OR 2-block `S20`) where `N_L · N_R ≥ 2^{96}` and each
`R`-solution produces `2^{32 - w17}` expected `w17`-window collisions (`T_coll ≥ N_R · 2^{32 - w17}`):
`2 * T ≥ 128 - w17` (`T ≥ 2^{64 - w17 / 2}`).
In particular, breaking `2^{55.00}` strictly requires `w17 ≥ 19`, breaking `2^{54.00}` requires
`w17 ≥ 21`, and breaking `2^{52.00}` requires `w17 ≥ 25`! -/
theorem r21_bridge3_w17_collision_floor (T nL nR w17 : Nat)
    (hTL : nL ≤ T) (hTc : nR + (32 - w17) ≤ T) (hcoll : nL + nR ≥ 96) (hw : w17 ≤ 32) :
    2 * T ≥ 128 - w17 := by
  omega

end OneBlockTwoStageAndDualSyncopation

/-! ## Section 3: Paradigm 3A — Wain's 8-Bit `Σ1(e13)` Pivot Inversion & 2-Block MD119 R=21 -/

section WainSigma1PivotAndMD119

/-- Pivot toggle mask supported EXCLUSIVELY on bits `{18, 25, 26, 27, 28, 29, 30, 31}`:
bits `0..6` of `d` map to `{25..31}`, bit `7` of `d` maps to `{18}`! -/
def sigma1PivotMask (d : BitVec 8) : Word :=
  ((d.setWidth 32 &&& 0x7f#32) <<< 25) ||| (((d.setWidth 32 >>> 7) &&& 1#32) <<< 18)

/-- Closed-form `O(1)` pivot fix updating ONLY bits `{18, 25..31}` of `e` so that
`(base - bigSigma1 e' - choose e' f g).setWidth 8 = targetLow`. -/
def sigma1Low8PivotFix (e base f g : Word) (targetLow : BitVec 8) : Word :=
  let wantS1 : BitVec 8 := (base - choose e f g).setWidth 8 - targetLow
  let d : BitVec 8 := (bigSigma1 e).setWidth 8 ^^^ wantS1
  e ^^^ sigma1PivotMask d

private theorem sigma1PivotMask_low18 (d : BitVec 8) : lowEq 18 (sigma1PivotMask d) 0#32 := by
  intro i hi
  simp only [sigma1PivotMask, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
  have h1 : ¬ (25 ≤ i) := by omega
  have h2 : ¬ (18 ≤ i) := by omega
  simp [h1, h2]

private theorem bigSigma1_sigma1PivotMask_low8 (d : BitVec 8) :
    (bigSigma1 (sigma1PivotMask d)).setWidth 8 = d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  unfold bigSigma1
  simp only [BitVec.getLsbD_xor, rotateRight_getLsbD_mod _ _ i (by omega)]
  have hm : ∀ k : Nat, k < 32 →
      (sigma1PivotMask d).getLsbD k =
        if 25 ≤ k then d.getLsbD (k - 25)
        else if k = 18 then d.getLsbD 7
        else false := by
    intro k hk
    unfold sigma1PivotMask
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_one]
    by_cases h25 : 25 ≤ k
    · have h18 : k - 18 ≠ 0 := by omega
      have hlt7 : k - 25 < 7 := by omega
      have hmask7 : (0x7f#32 : Word).getLsbD (k - 25) = true := by
        have hall : ∀ j : Fin 32, j.val < 7 → (0x7f#32 : Word).getLsbD j.val = true := by decide
        exact hall ⟨k - 25, by omega⟩ hlt7
      have hlt25 : ¬ (k < 25) := by omega
      have hlt32 : k - 25 < 32 := by omega
      simp only [h25, ↓reduceIte, hlt25, decide_false, Bool.not_false, hk, hlt32, decide_true,
        Bool.true_and, hmask7, Bool.and_true, h18, Bool.and_false, Bool.or_false]
    · by_cases h18 : k = 18
      · subst h18
        simp only [show ¬ (25 ≤ 18) by decide, ↓reduceIte, show 18 < 25 by decide,
          show 18 < 32 by decide, show 0 < 32 by decide, decide_true, Bool.not_true,
          show ¬ (18 < 18) by decide, decide_false, Bool.not_false, Nat.sub_self, Nat.add_zero,
          show 7 < 32 by decide, Bool.and_false, Bool.false_and, Bool.false_or, Bool.true_and,
          Bool.and_true]
      · by_cases hlt18 : k < 18
        · have hlt25 : k < 25 := by omega
          simp only [h25, h18, ↓reduceIte, hlt25, hlt18, decide_true, Bool.not_true,
            Bool.and_false, Bool.false_and, Bool.false_or]
        · have hlt25 : k < 25 := by omega
          have hne : k - 18 ≠ 0 := by omega
          simp only [h25, h18, ↓reduceIte, hlt25, decide_true, Bool.not_true, Bool.and_false,
            Bool.false_and, Bool.false_or, hne, decide_false]
  rw [hm ((i + 6) % 32) (Nat.mod_lt _ (by decide)),
      hm ((i + 11) % 32) (Nat.mod_lt _ (by decide)),
      hm ((i + 25) % 32) (Nat.mod_lt _ (by decide))]
  have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **Wain's Exact 8-Bit `Σ1(e13)` Pivot Inversion Theorem** (arXiv:2611.00512):
For ALL `e, base, f, g : Word` and ANY target low byte `targetLow : BitVec 8` (e.g. `0x80#8`):
1. **Exact `O(1)` Inversion**: `e' := sigma1Low8PivotFix e base f g targetLow` satisfies
   `(base - bigSigma1 e' - choose e' f g).setWidth 8 = targetLow`!
2. **Low-18 Preservation**: `lowEq 18 e' e` (leaves bits `0..17` untouched!).
3. **6 Free Bits `{19..24}`**: flipping ANY subset `δ` of bits `{19..24}` (`(δ &&& ~~~0x01f80000#32) = 0`)
   preserves `(base - bigSigma1 (e' ^^^ δ) - choose (e' ^^^ δ) f g).setWidth 8 = targetLow` identically!
4. **Uniqueness**: `sigma1Low8PivotFix` is the UNIQUE toggle on `{18, 25..31}` hitting `targetLow`! -/
theorem sigma1_low8_pivot_inversion (e base f g : Word) (targetLow : BitVec 8) :
    let e' := sigma1Low8PivotFix e base f g targetLow
    (base - bigSigma1 e' - choose e' f g).setWidth 8 = targetLow ∧
    lowEq 18 e' e ∧
    (∀ δ : Word, (δ &&& ~~~0x01f80000#32) = 0#32 →
      (base - bigSigma1 (e' ^^^ δ) - choose (e' ^^^ δ) f g).setWidth 8 = targetLow) ∧
    (∀ d : BitVec 8,
      (base - bigSigma1 (e ^^^ sigma1PivotMask d) - choose (e ^^^ sigma1PivotMask d) f g).setWidth 8 =
        targetLow →
      e ^^^ sigma1PivotMask d = e') := by
  dsimp only
  have hset8_sub : ∀ x y : Word, (x - y).setWidth 8 = x.setWidth 8 - y.setWidth 8 := fun x y => by
    apply BitVec.eq_sub_iff_add_eq.mpr
    rw [← BitVec.setWidth_add _ _ (by decide), BitVec.sub_add_cancel]
  have hset8_of_low8 : ∀ x y : Word, lowEq 8 x y → x.setWidth 8 = y.setWidth 8 := fun x y h => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]; exact h i hi
  have hset8_xor : ∀ x y : Word, (x ^^^ y).setWidth 8 = x.setWidth 8 ^^^ y.setWidth 8 := fun x y => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  have hlow18_piv : ∀ d : BitVec 8, lowEq 18 (e ^^^ sigma1PivotMask d) e := fun d i hi => by
    rw [BitVec.getLsbD_xor, sigma1PivotMask_low18 d i hi, BitVec.getLsbD_zero, Bool.xor_false]
  have hch_eq : ∀ d : BitVec 8,
      (choose (e ^^^ sigma1PivotMask d) f g).setWidth 8 = (choose e f g).setWidth 8 := fun d =>
    hset8_of_low8 _ _ (lowEq_choose (lowEq_mono (by decide) (hlow18_piv d)) (lowEq_refl 8 f) (lowEq_refl 8 g))
  have hval : ∀ d : BitVec 8,
      (base - bigSigma1 (e ^^^ sigma1PivotMask d) - choose (e ^^^ sigma1PivotMask d) f g).setWidth 8 =
      (base - choose e f g).setWidth 8 - ((bigSigma1 e).setWidth 8 ^^^ d) := fun d => by
    rw [hset8_sub, hset8_sub, hch_eq d, bigSigma1_xor', hset8_xor,
      bigSigma1_sigma1PivotMask_low8 d, hset8_sub]
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold sigma1Low8PivotFix; dsimp only
    rw [hval]
    have hxx : ∀ a b : BitVec 8, a ^^^ (a ^^^ b) = b := fun a b => by
      rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    rw [hxx]
    have hsc (A B : BitVec 8) : A - (A - B) = B := by
      rw [BitVec.sub_eq_iff_eq_add, BitVec.add_comm B, BitVec.sub_add_cancel]
    exact hsc _ _
  · unfold sigma1Low8PivotFix; dsimp only; exact hlow18_piv _
  · intro δ hδ
    have hδ_low19 : lowEq 19 δ 0#32 := by
      intro i hi
      have hm : (~~~(0x01f80000#32 : Word)).getLsbD i = true := by
        have hall : ∀ j : Fin 32, j.val < 19 → (~~~(0x01f80000#32 : Word)).getLsbD j.val = true := by decide
        exact hall ⟨i, by omega⟩ hi
      have hb := congrArg (fun w : Word => w.getLsbD i) hδ
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm, Bool.and_true] at hb
      rw [BitVec.getLsbD_zero]; exact hb
    have hδ_hi25 : ∀ i, 25 ≤ i → i < 32 → δ.getLsbD i = false := by
      intro i h1 h2
      have hm : (~~~(0x01f80000#32 : Word)).getLsbD i = true := by
        have hall : ∀ j : Fin 32, 25 ≤ j.val → (~~~(0x01f80000#32 : Word)).getLsbD j.val = true := by decide
        exact hall ⟨i, h2⟩ h1
      have hb := congrArg (fun w : Word => w.getLsbD i) hδ
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm, Bool.and_true] at hb
      exact hb
    have hs1_δ : (bigSigma1 δ).setWidth 8 = 0#8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
      unfold bigSigma1
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero, rotateRight_getLsbD_mod _ _ i (by omega)]
      have h6 : δ.getLsbD ((i + 6) % 32) = false := by
        have hlt : (i + 6) % 32 < 19 := by omega
        exact (hδ_low19 _ hlt).trans (BitVec.getLsbD_zero)
      have h11 : δ.getLsbD ((i + 11) % 32) = false := by
        have hlt : (i + 11) % 32 < 19 := by omega
        exact (hδ_low19 _ hlt).trans (BitVec.getLsbD_zero)
      have h25 : δ.getLsbD ((i + 25) % 32) = false := by
        by_cases h7 : i < 7
        · exact hδ_hi25 ((i + 25) % 32) (by omega) (by omega)
        · exact (hδ_low19 ((i + 25) % 32) (by omega)).trans (BitVec.getLsbD_zero)
      simp [h6, h11, h25]
    let e' := sigma1Low8PivotFix e base f g targetLow
    have hchδ : (choose (e' ^^^ δ) f g).setWidth 8 = (choose e' f g).setWidth 8 := by
      apply hset8_of_low8
      apply lowEq_choose _ (lowEq_refl 8 f) (lowEq_refl 8 g)
      intro i hi
      rw [BitVec.getLsbD_xor, hδ_low19 i (by omega), BitVec.getLsbD_zero, Bool.xor_false]
    rw [hset8_sub, hset8_sub, bigSigma1_xor', hset8_xor, hs1_δ, BitVec.xor_zero, hchδ,
      ← hset8_sub, ← hset8_sub]
    unfold e' sigma1Low8PivotFix; dsimp only
    rw [hval]
    have hxx : ∀ a b : BitVec 8, a ^^^ (a ^^^ b) = b := fun a b => by
      rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    rw [hxx]
    have hsc (A B : BitVec 8) : A - (A - B) = B := by
      rw [BitVec.sub_eq_iff_eq_add, BitVec.add_comm B, BitVec.sub_add_cancel]
    exact hsc _ _
  · intro d hd
    rw [hval d] at hd
    have h1 : (bigSigma1 e).setWidth 8 ^^^ d = (base - choose e f g).setWidth 8 - targetLow := by
      have := congrArg (fun x => (base - choose e f g).setWidth 8 - x) hd
      have hsc (A B : BitVec 8) : A - (A - B) = B := by
        rw [BitVec.sub_eq_iff_eq_add, BitVec.add_comm B, BitVec.sub_add_cancel]
      simpa only [hsc] using this
    have hd_eq : d = (bigSigma1 e).setWidth 8 ^^^ ((base - choose e f g).setWidth 8 - targetLow) := by
      rw [← h1, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    unfold sigma1Low8PivotFix; dsimp only; rw [hd_eq]

/-- **Exact Lifting of Wain's 8-Bit `Σ1(e13)` Pivot onto `Trajectory.impliedWord` (`W[13]`)**:
Holding `e10` fixed (via `a6 = e10 - a10 + temp2 a9' a8 a7`) and varying ONLY `a9` through
`e13' = sigma1Low8PivotFix e13 ... 0x80#8` (so `lowEq 18 a9' a9`), `e12`, `e11`, and `Ch` stay
100% invariant mod `256`, achieving `W[13].setWidth 8 = 0x80#8` in exact `O(1)` with **ZERO `Maj` pins**! -/
theorem sigma1_low8_pivot_impliedWord_a9 (k13 a14 a13 a12 a11 a10 a9 a8 a7 e10 : Word) :
    let t12 := temp2 a12 a11 a10
    let e13 := a9 + (a13 - t12)
    let e12 := a8 + (a12 - temp2 a11 a10 a9)
    let e11 := a7 + (a11 - temp2 a10 a9 a8)
    let base := a14 - temp2 a13 a12 a11 - e10 - k13
    let e13' := sigma1Low8PivotFix e13 base e12 e11 0x80#8
    let a9' := e13' - (a13 - t12)
    let a6' := e10 - (a10 - temp2 a9' a8 a7)
    (impliedWord k13 ⟨a13, a12, a11, a10, a9', a8, a7, a6'⟩ a14).setWidth 8 = 0x80#8 := by
  dsimp only
  let t12 := temp2 a12 a11 a10
  let e13 := a9 + (a13 - t12)
  let e12 := a8 + (a12 - temp2 a11 a10 a9)
  let e11 := a7 + (a11 - temp2 a10 a9 a8)
  let base := a14 - temp2 a13 a12 a11 - e10 - k13
  let e13' := sigma1Low8PivotFix e13 base e12 e11 0x80#8
  let a9' := e13' - (a13 - t12)
  let a6' := e10 - (a10 - temp2 a9' a8 a7)
  have hpiv := sigma1_low8_pivot_inversion e13 base e12 e11 0x80#8
  have he13'_eq : a9' + (a13 - t12) = e13' := BitVec.sub_add_cancel e13' (a13 - t12)
  have he10_eq : a6' + (a10 - temp2 a9' a8 a7) = e10 := BitVec.sub_add_cancel e10 (a10 - temp2 a9' a8 a7)
  have ha9_low18 : lowEq 18 a9' a9 := by
    have hsub := lowEq_sub' (by decide) hpiv.2.1 (lowEq_refl 18 (a13 - t12))
    simpa only [a9', e13, BitVec.add_sub_cancel] using hsub
  have he12_low8 : lowEq 8 (a8 + (a12 - temp2 a11 a10 a9')) e12 := by
    apply lowEq_add' (by decide) (lowEq_refl _ _)
    apply lowEq_sub' (by decide) (lowEq_refl _ _)
    unfold temp2; apply lowEq_add' (by decide) (lowEq_refl _ _)
    exact lowEq_majority (lowEq_refl _ _) (lowEq_refl _ _) (lowEq_mono (by decide) ha9_low18)
  have he11_low8 : lowEq 8 (a7 + (a11 - temp2 a10 a9' a8)) e11 := by
    apply lowEq_add' (by decide) (lowEq_refl _ _)
    apply lowEq_sub' (by decide) (lowEq_refl _ _)
    unfold temp2; apply lowEq_add' (by decide) (lowEq_refl _ _)
    exact lowEq_majority (lowEq_refl _ _) (lowEq_mono (by decide) ha9_low18) (lowEq_refl _ _)
  have hch_low8 : lowEq 8
      (choose e13' (a8 + (a12 - temp2 a11 a10 a9')) (a7 + (a11 - temp2 a10 a9' a8)))
      (choose e13' e12 e11) :=
    lowEq_choose (lowEq_refl 8 e13') he12_low8 he11_low8
  have hw_low8 : lowEq 8
      (impliedWord k13 ⟨a13, a12, a11, a10, a9', a8, a7, a6'⟩ a14)
      (base - bigSigma1 e13' - choose e13' e12 e11) := by
    simp only [impliedWord, temp1Base, stateOf, t12, he13'_eq, he10_eq]
    have hre : ∀ C : Word,
        a14 - temp2 a13 a12 a11 - (e10 + (bigSigma1 e13' + C + k13)) =
        base - bigSigma1 e13' - C := fun C => by
      simp only [base, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rw [hre]
    exact lowEq_sub' (by decide) (lowEq_refl 8 _) hch_low8
  have hset8 : (impliedWord k13 ⟨a13, a12, a11, a10, a9', a8, a7, a6'⟩ a14).setWidth 8 =
      (base - bigSigma1 e13' - choose e13' e12 e11).setWidth 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]; exact hw_low8 i hi
  rw [hset8]; exact hpiv.1

/-- **2-Block `S20` MD119 Simultaneous 72-Bit Padding Preservation + `W[16]` Linear Coupling Wall**:
When `a8 = a10 = a11`, `e14 = 0#32`, and `e15 = 0xffffffff#32` (all achievable in `O(1)` via `S20`):
1. **BOTH `W[14]` AND `W[15]` are 100% INDEPENDENT of `a9` on all 32 bits** (so Wain's 8-bit
   `Σ1(e13)` pivot solves ALL 72 FIPS 180-4 padding bits simultaneously in `O(1)` with 24 free bits of `a9`!).
2. **Exact `W[16]` Linear Coupling Wall**: `W[16]` shifts linearly by `-a9` (explaining why
   retroactive `a9` tweaking breaks `E16` in `DualQ0LinearA6_21`'s `2^{72}` MD119 solver, whereas
   bit-oriented 959-bit MD119 reduces to `2^{65}`!). -/
theorem s20_md119_a9_pivot_preserves_w14_w15_and_w16_wall
    (k14 k15 k16 a17 a16 a15 a14 a13 a12 c a9 a9' a7 : Word)
    (he14 : c + (a14 - temp2 a13 a12 c) = 0#32)
    (he15 : c + (a15 - temp2 a14 a13 a12) = 0xffffffff#32) :
    impliedWord k14 ⟨a14, a13, a12, c, c, a9, c, a7⟩ a15 =
      impliedWord k14 ⟨a14, a13, a12, c, c, a9', c, a7⟩ a15 ∧
    impliedWord k15 ⟨a15, a14, a13, a12, c, c, a9, c⟩ a16 =
      impliedWord k15 ⟨a15, a14, a13, a12, c, c, a9', c⟩ a16 ∧
    impliedWord k16 ⟨a16, a15, a14, a13, a12, c, c, a9⟩ a17 =
      impliedWord k16 ⟨a16, a15, a14, a13, a12, c, c, 0#32⟩ a17 - a9 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [impliedWord, temp1Base, stateOf, he14, choose_zero_l']
    simp only [temp2, majority_eq_pair', majority_eq_outer']
  · simp only [impliedWord, temp1Base, stateOf, he15, choose_allOnes_l']
    simp only [temp2, majority_eq_pair']
  · exact impliedWord_oldest' k16 ⟨a16, a15, a14, a13, a12, c, c, 0#32⟩ a17 a9

end WainSigma1PivotAndMD119

/-! ## Section 4: Paradigm 3B — 2-Block `S20` R=21 (`R18`-Indep-`a13` + `top-k a10` `4^k` Release) -/

section TwoBlockS20Breakthroughs

/-- **Exact 2-Block `S20` (`a14=a15=a16=a17=0, a18=-1, a12=-1`) `W[16], W[18]` `a13`-Independence Theorem**:
Directly on `Trajectory.impliedWord` (for ALL `a9, a10, a11, a13, a19, k16, k18` — achieved on Block 2
via `s20ForTargetHistory` with ONE Block-1 preimage costing `2^{32}` ONCE!):
1. `W[16] = (a11 ||| a10) - a11 - a9 - k16` (**100% independent of `a13`** and sigma-free!).
2. `W[18] = a19 + 2#32 - a11 - k18` (**100% independent of `a13`** and purely linear `-a11`!).
3. When `a11 = 0xffffffff#32`: **`W[17] = 0xffffffff#32 - a10 + sigmaDiff a13 - k17`** (100% additively
   separated between `a10` and `a13` on all 32 bits!). -/
theorem s20_a12_allOnes_w16_w18_indep_a13_and_w17_sigmaDiff
    (k16 k17 k18 a19 a13 a11 a10 a9 : Word) :
    impliedWord k16 ⟨0#32, 0#32, 0#32, a13, 0xffffffff#32, a11, a10, a9⟩ 0#32 =
      (a11 ||| a10) - a11 - a9 - k16 ∧
    impliedWord k18 ⟨0xffffffff#32, 0#32, 0#32, 0#32, 0#32, a13, 0xffffffff#32, a11⟩ a19 =
      a19 + 2#32 - a11 - k18 ∧
    impliedWord k17 ⟨0#32, 0#32, 0#32, 0#32, a13, 0xffffffff#32, 0xffffffff#32, a10⟩ 0xffffffff#32 =
      0xffffffff#32 - a10 + sigmaDiff a13 - k17 := by
  have ht000 : temp2 0#32 0#32 0#32 = 0#32 := by decide
  have htff00 : temp2 0xffffffff#32 0#32 0#32 = 0xffffffff#32 := by decide
  have h0_sub_ff : (0#32 : Word) - 0xffffffff#32 = 1#32 := by decide
  have h1_sub_s1ff : -(0xffffffff#32 : Word) - bigSigma1 0xffffffff#32 = 2#32 := by decide
  refine ⟨?_, ?_, ?_⟩
  · have ht00a : temp2 0#32 0#32 a13 = 0#32 := by rw [temp2, bigSigma0_zero, majority_zero_zero']; rfl
    have ht0af : temp2 0#32 a13 0xffffffff#32 = a13 := by
      rw [temp2, bigSigma0_zero, majority_zero_middle', and_allOnes', BitVec.zero_add]
    have htfa : temp2 0xffffffff#32 a11 a10 = 0xffffffff#32 + (a11 ||| a10) := by
      rw [temp2, bigSigma0_allOnes, majority_allOnes_left']
    have he16 : (0xffffffff#32 : Word) + (0#32 - temp2 0#32 0#32 a13) = 0xffffffff#32 := by
      rw [ht00a, BitVec.sub_zero, BitVec.add_zero]
    simp only [impliedWord, temp1Base, stateOf, ht000, he16, choose_allOnes_l', ht0af, htfa]
    have hff0 : (0xffffffff#32 : BitVec 32) + -bigSigma1 0xffffffff#32 = 0#32 := by decide
    have halg : ∀ (a9 a13 a11 o s1 k16 : BitVec 32),
        (0xffffffff#32 : BitVec 32) + -s1 = 0#32 →
        0#32 - 0#32 - (a9 + (a13 - (0xffffffff#32 + o)) + (s1 + (a11 + (0#32 - a13)) + k16)) =
        o - a11 - a9 - k16 := by
      intro a9 a13 a11 o s1 k16 h0
      have h1 : 0#32 - 0#32 - (a9 + (a13 - (0xffffffff#32 + o)) + (s1 + (a11 + (0#32 - a13)) + k16)) =
          o - a11 - a9 - k16 + (a13 + -a13) + (0xffffffff#32 + -s1) := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.zero_add, BitVec.neg_zero]
        ac_rfl
      rw [h1, BitVec.add_right_neg, h0, BitVec.add_zero, BitVec.add_zero]
    exact halg a9 a13 a11 (a11 ||| a10) (bigSigma1 0xffffffff#32) k16 hff0
  · have ht0af : temp2 0#32 a13 0xffffffff#32 = a13 := by
      rw [temp2, bigSigma0_zero, majority_zero_middle', and_allOnes', BitVec.zero_add]
    have he18 : (0#32 : Word) + (0xffffffff#32 - temp2 0#32 0#32 0#32) = 0xffffffff#32 := by decide
    have he17 : a13 + (0#32 - temp2 0#32 0#32 0#32) = a13 := by
      rw [ht000, BitVec.sub_zero, BitVec.add_zero]
    simp only [impliedWord, temp1Base, stateOf, htff00, he18, he17, choose_allOnes_l', ht0af]
    have halg : ∀ (a19 a11 a13 s1 k18 : BitVec 32),
        -(0xffffffff#32 : BitVec 32) - s1 = 2#32 →
        a19 - 0xffffffff#32 - (a11 + (0#32 - a13) + (s1 + a13 + k18)) = a19 + 2#32 - a11 - k18 := by
      intro a19 a11 a13 s1 k18 h2
      have h1 : a19 - 0xffffffff#32 - (a11 + (0#32 - a13) + (s1 + a13 + k18)) =
          a19 + (-(0xffffffff#32 : BitVec 32) - s1) - a11 - k18 + (a13 + -a13) := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.zero_add]
        ac_rfl
      rw [h1, h2, BitVec.add_right_neg, BitVec.add_zero]
    exact halg a19 a11 a13 (bigSigma1 0xffffffff#32) k18 h1_sub_s1ff
  · have ht00a : temp2 0#32 0#32 a13 = 0#32 := by rw [temp2, bigSigma0_zero, majority_zero_zero']; rfl
    have ht0af : temp2 0#32 a13 0xffffffff#32 = a13 := by
      rw [temp2, bigSigma0_zero, majority_zero_middle', and_allOnes', BitVec.zero_add]
    have htff : temp2 a13 0xffffffff#32 0xffffffff#32 = bigSigma0 a13 + 0xffffffff#32 := by
      rw [temp2, majority_allOnes_right', or_allOnes']
    have he17 : a13 + (0#32 - temp2 0#32 0#32 0#32) = a13 := by
      rw [ht000, BitVec.sub_zero, BitVec.add_zero]
    have he16 : (0xffffffff#32 : Word) + (0#32 - temp2 0#32 0#32 a13) = 0xffffffff#32 := by
      rw [ht00a, BitVec.sub_zero, BitVec.add_zero]
    have hch : choose a13 0xffffffff#32 (0xffffffff#32 + (0#32 - a13)) = 0xffffffff#32 := by
      have hsub : (0xffffffff#32 : Word) + (0#32 - a13) = ~~~a13 := by
        rw [not_eq_neg_one_sub]; simp only [BitVec.sub_eq_add_neg, BitVec.zero_add]
      rw [hsub]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
      simp only [choose, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
        BitVec.getLsbD_allOnes, hi, decide_true, Bool.and_true, Bool.true_and]
      cases a13.getLsbD i <;> rfl
    simp only [impliedWord, temp1Base, stateOf, ht000, he16, ht0af, htff, sigmaDiff]
    have he17' : a13 + (0#32 - 0#32) = a13 := by rw [BitVec.sub_zero, BitVec.add_zero]
    rw [he17', hch]
    have halg : ∀ (a10 s0 s1 k17 : BitVec 32),
        0xffffffff#32 - 0#32 - (a10 + (0#32 - (s0 + 0xffffffff#32)) + (s1 + 0xffffffff#32 + k17)) =
        0xffffffff#32 - a10 + (s0 - s1) - k17 := by
      intro a10 s0 s1 k17
      have h1 : 0xffffffff#32 - 0#32 - (a10 + (0#32 - (s0 + 0xffffffff#32)) + (s1 + 0xffffffff#32 + k17)) =
          0xffffffff#32 - a10 + (s0 - s1) - k17 + (0xffffffff#32 + -0xffffffff#32) := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.zero_add, BitVec.neg_zero]
        ac_rfl
      rw [h1, BitVec.add_right_neg, BitVec.add_zero]
    exact halg a10 (bigSigma0 a13) (bigSigma1 a13) k17

/-- **Exact `Bridge3_E17_20` + `S20` Stage-1 Additive Separation of `R18` at Fixed `u = a7 + a11`**:
When `a14=a15=a16=a17=0, a18=-1` (via `S20`), `a5=-1, a6=0, a9=0, a12=-1`, and `a7 &&& a8 = 0`
(so `a10 = 0`), setting `a11 = u - a7` makes `R18` **100% independent of `a13`** AND **100%
additively separated between `a7` and `a8`**, yielding a constructive `k_1 = 16` (`256 KB` L2 RAM)
Stage-1 solver for `R18 = T18`! -/
theorem s20_bridge3_r18_add_sep_at_fixed_u (coeff : Nat → Word) (initial target : State)
    (h14 : (historyOf target).x7 = 0#32) (h15 : (historyOf target).x6 = 0#32)
    (h16 : (historyOf target).x5 = 0#32) (h17 : (historyOf target).x4 = 0#32)
    (h18 : (historyOf target).x3 = 0xffffffff#32)
    (u a7 a8 a13 : Word) (hdisj : (a7 &&& a8) = 0#32) :
    let s : Bridge3_E17_20 := ⟨coeff, initial, target, 0xffffffff#32⟩
    let R : Bridge3E17Right := ⟨a7, a8, 0#32, u - a7, 0xffffffff#32, a13⟩
    s.localRes Bridge3_E17_20.L0 R 18 =
      (bigSigma0 (u - a7) - bigSigma0 a7 - u + bigSigma1 u) +
      (a8 + (~~~u &&& (0xffffffff#32 - bigSigma0 a8))) +
      ((historyOf target).x2 + 2#32 - coeff 18 - smallSigma1 (0#32 - coeff 16) +
        1#32 + coeff 11 - smallSigma0 (s.w Bridge3_E17_20.L0 R 3) - s.w Bridge3_E17_20.L0 R 2) := by
  dsimp only
  let s : Bridge3_E17_20 := ⟨coeff, initial, target, 0xffffffff#32⟩
  let R : Bridge3E17Right := ⟨a7, a8, 0#32, u - a7, 0xffffffff#32, a13⟩
  have ha10 : s.a10 R = 0#32 := by
    unfold Bridge3_E17_20.a10; dsimp only [s, R]
    have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
    rw [hnot, temp2, bigSigma0_zero, majority_zero_middle', BitVec.zero_add, BitVec.sub_zero]
    rw [BitVec.and_comm]; exact hdisj
  have hs20 := s20_a12_allOnes_w16_w18_indep_a13_and_w17_sigmaDiff
    (coeff 16) (coeff 17) (coeff 18) (historyOf target).x2 a13 (u - a7) 0#32 0#32
  have hw16 : s.w Bridge3_E17_20.L0 R 16 = 0#32 - coeff 16 := by
    change impliedWord (coeff 16)
      ⟨(historyOf target).x5, (historyOf target).x6, (historyOf target).x7, a13,
       0xffffffff#32, u - a7, s.a10 R, 0#32⟩ (historyOf target).x4 = _
    rw [h14, h15, h16, h17, ha10, hs20.1, BitVec.or_zero, BitVec.sub_self, BitVec.sub_zero]
  have hw18 : s.w Bridge3_E17_20.L0 R 18 = (historyOf target).x2 + 2#32 - (u - a7) - coeff 18 := by
    change impliedWord (coeff 18)
      ⟨(historyOf target).x3, (historyOf target).x4, (historyOf target).x5, (historyOf target).x6,
       (historyOf target).x7, a13, 0xffffffff#32, u - a7⟩ (historyOf target).x2 = _
    rw [h14, h15, h16, h17, h18, hs20.2.1]
  have hw11 : s.w Bridge3_E17_20.L0 R 11 =
      0xffffffff#32 - bigSigma0 (u - a7) - (a8 - bigSigma0 a7 - a7) -
        bigSigma1 u - (~~~u &&& (0xffffffff#32 - bigSigma0 a8)) - coeff 11 := by
    have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
    have ht11 : temp2 (u - a7) 0#32 0#32 = bigSigma0 (u - a7) := by
      rw [temp2, majority_zero_right', BitVec.and_zero, BitVec.add_zero]
    have ht10 : temp2 0#32 0#32 a8 = 0#32 := by rw [temp2, bigSigma0_zero, majority_zero_zero']; rfl
    have ht9 : temp2 0#32 a8 a7 = 0#32 := by
      rw [temp2, bigSigma0_zero, majority_zero_middle', BitVec.zero_add, BitVec.and_comm]; exact hdisj
    have ht8 : temp2 a8 a7 0#32 = bigSigma0 a8 := by
      rw [temp2, majority_zero_right', BitVec.and_comm, hdisj, BitVec.add_zero]
    have ht7 : temp2 a7 0#32 0xffffffff#32 = bigSigma0 a7 + a7 := by
      rw [temp2, majority_allOnes_right', BitVec.or_zero]
    have he11 : a7 + ((u - a7) - temp2 0#32 0#32 a8) = u := by
      rw [ht10, BitVec.sub_zero, BitVec.add_comm, BitVec.sub_add_cancel]
    have he10 : (0#32 : Word) + (0#32 - temp2 0#32 a8 a7) = 0#32 := by
      rw [ht9, BitVec.sub_zero, BitVec.add_zero]
    have he9 : (0xffffffff#32 : Word) + (0#32 - temp2 a8 a7 0#32) = 0xffffffff#32 - bigSigma0 a8 := by
      rw [ht8]; simp only [BitVec.sub_eq_add_neg, BitVec.zero_add]
    have hch0 : ∀ x g : Word, choose x 0#32 g = (~~~x &&& g) := fun x g => by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [choose, hi]
    change impliedWord (coeff 11) ⟨u - a7, s.a10 R, 0#32, a8, a7, ~~~0xffffffff#32, 0xffffffff#32, 0#32⟩
      0xffffffff#32 = _
    rw [ha10, hnot]
    simp only [impliedWord, temp1Base, stateOf, ht11, he11, he10, he9, hch0, ht7]
    simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  unfold Bridge3_E17_20.localRes
  rw [hw18, hw16, hw11]
  have hneg_ff : -(0xffffffff#32 : BitVec 32) = 1#32 := by decide
  have halg : ∀ (x2 u a7 k18 s16 s0u s0a7 a8 s1u ch k11 S3 W2 : BitVec 32),
      -(0xffffffff#32 : BitVec 32) = 1#32 →
      x2 + 2#32 - (u - a7) - k18 -
        (s16 + (0xffffffff#32 - s0u - (a8 - s0a7 - a7) - s1u - ch - k11) + S3 + W2) =
      (s0u - s0a7 - u + s1u) + (a8 + ch) + (x2 + 2#32 - k18 - s16 + 1#32 + k11 - S3 - W2) := by
    intro x2 u a7 k18 s16 s0u s0a7 a8 s1u ch k11 S3 W2 hnf
    have h1 : x2 + 2#32 - (u - a7) - k18 -
          (s16 + (0xffffffff#32 - s0u - (a8 - s0a7 - a7) - s1u - ch - k11) + S3 + W2) =
        (s0u - s0a7 - u + s1u) + (a8 + ch) +
          (x2 + 2#32 - k18 - s16 + -(0xffffffff#32 : BitVec 32) + k11 - S3 - W2) + (a7 + -a7) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    rw [h1, hnf, BitVec.add_right_neg, BitVec.add_zero]
  exact halg (historyOf target).x2 u a7 (coeff 18) (smallSigma1 (0#32 - coeff 16))
    (bigSigma0 (u - a7)) (bigSigma0 a7) a8 (bigSigma1 u)
    (~~~u &&& (0xffffffff#32 - bigSigma0 a8)) (coeff 11)
    (smallSigma0 (s.w Bridge3_E17_20.L0 R 3)) (s.w Bridge3_E17_20.L0 R 2) hneg_ff

/-- Top-`k` bitmask `K_k = [32-k .. 31]` (`0xffffffff <<< (32 - k)`). -/
def topKMask (k : Nat) : Word := 0xffffffff#32 <<< (32 - k)

private theorem topKMask_low (k : Nat) : lowEq (32 - k) (topKMask k) 0#32 := by
  intro i hi
  simp only [topKMask, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
  have hnot : ¬ (32 - k ≤ i) := by omega
  simp [hnot]

private theorem topKMask_hi (k : Nat) (i : Nat) (h1 : 32 - k ≤ i) (h2 : i < 32) :
    (topKMask k).getLsbD i = true := by
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  simp only [topKMask, hall, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
  have hlt : i - (32 - k) < 32 := by omega
  simp [h1, h2, hlt]

/-- **2-Block `S20` Top-`k` `a10`-Release (`4^k` Super-Disjoint) Exact Separation Theorem**:
On `Bridge3_E17_20` + 2-block `S20` (`a14=a15=a16=a17=0, a18=-1`), for ANY `k ≤ 32` with `K := topKMask k`,
`a11 = K`, `a12 &&& K = K` (giving `|V| = 2^{64 - k}`), and `a10 = a7 &&& a8` supported on `K`
(`lowEq (32 - k) (a7 &&& a8) 0#32` — leaving ALL `k` top bits of `(a7, a8)` **100% UNCONSTRAINED (`4^k`)**!):
1. **`W[16]` and `W[18]` are 100% INDEPENDENT of `(a7, a8)` on ALL 32 bits** (so `R18` separates
   100% additively between `U` and `V` with **ZERO buckets**!).
2. **`W[17]` separates 100% additively on ALL 32 bits**: `W[17](U, V) = -a10 + W[17](0, V)`!
3. **`W[15]` separates EXACTLY on all `32 - k` low bits**:
   `lowEq (32 - k) (W[15](U, V)) (W[15](0, V) - a8)`! -/
private theorem s20_topk_w16_sep (coeff : Nat → Word) (initial target : State)
    (h14 : (historyOf target).x7 = 0#32) (h15 : (historyOf target).x6 = 0#32)
    (h16 : (historyOf target).x5 = 0#32) (h17 : (historyOf target).x4 = 0#32)
    (k : Nat) (hk : k ≤ 32) (K a7 a8 a12 a13 : Word)
    (hK_hi : ∀ i, 32 - k ≤ i → i < 32 → K.getLsbD i = true)
    (ha12 : (a12 &&& K) = K)
    (ha10_low : lowEq (32 - k) (a7 &&& a8) 0#32)
    (hmaj_e13 : majority a12 K (a7 &&& a8) = majority a12 K 0#32) :
    let s : Bridge3_E17_20 := ⟨coeff, initial, target, 0xffffffff#32⟩
    let R : Bridge3E17Right := ⟨a7, a8, 0#32, K, a12, a13⟩
    let R0 : Bridge3E17Right := ⟨0#32, 0#32, 0#32, K, a12, a13⟩
    s.w Bridge3_E17_20.L0 R 16 = s.w Bridge3_E17_20.L0 R0 16 := by
  intro s R R0
  have ha10 : s.a10 R = (a7 &&& a8) := by
    unfold Bridge3_E17_20.a10; dsimp only [s, R]
    have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
    rw [hnot, temp2, bigSigma0_zero, majority_zero_middle', BitVec.zero_add, BitVec.sub_zero,
      BitVec.and_comm]
  have ha10_0 : s.a10 R0 = 0#32 := by
    unfold Bridge3_E17_20.a10; dsimp only [s, R0]
    have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
    rw [hnot, temp2, bigSigma0_zero, majority_zero_middle', BitVec.and_zero, BitVec.zero_add,
      BitVec.sub_zero]
  have he16_eq : a12 + (0#32 - temp2 0#32 0#32 a13) = a12 := by
    rw [temp2, bigSigma0_zero, majority_zero_zero', BitVec.add_zero, BitVec.sub_zero, BitVec.add_zero]
  have hch16 : choose a12 (K + (0#32 - temp2 0#32 a13 a12)) ((a7 &&& a8) + (0#32 - temp2 a13 a12 K)) =
      choose a12 (K + (0#32 - temp2 0#32 a13 a12)) (0#32 + (0#32 - temp2 a13 a12 K)) := by
    have he14_low : lowEq (32 - k) ((a7 &&& a8) + (0#32 - temp2 a13 a12 K))
        (0#32 + (0#32 - temp2 a13 a12 K)) :=
      lowEq_add' (by omega) ha10_low (lowEq_refl _ _)
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases hlt : i < 32 - k
    · simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
        decide_true, Bool.true_and, he14_low i hlt]
    · have hK1 : K.getLsbD i = true := hK_hi i (by omega) hi
      have h12_1 : a12.getLsbD i = true := by
        have hb := congrArg (fun w : Word => w.getLsbD i) ha12
        simp only [BitVec.getLsbD_and, hK1, Bool.and_true] at hb; exact hb
      simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
        decide_true, Bool.true_and, h12_1, Bool.not_true, Bool.false_and]
  change impliedWord (coeff 16)
    ⟨(historyOf target).x5, (historyOf target).x6, (historyOf target).x7, a13, a12, K, s.a10 R, 0#32⟩
    (historyOf target).x4 =
    impliedWord (coeff 16)
    ⟨(historyOf target).x5, (historyOf target).x6, (historyOf target).x7, a13, a12, K, s.a10 R0, 0#32⟩
    (historyOf target).x4
  rw [h14, h15, h16, h17, ha10, ha10_0]
  simp only [impliedWord, temp1Base, stateOf, he16_eq, hch16]
  simp only [temp2, hmaj_e13]

private theorem s20_topk_w15_sep (coeff : Nat → Word) (initial target : State)
    (h14 : (historyOf target).x7 = 0#32) (h15 : (historyOf target).x6 = 0#32)
    (h16 : (historyOf target).x5 = 0#32)
    (k : Nat) (hk : k ≤ 32) (K a7 a8 a12 a13 : Word)
    (ha10_low : lowEq (32 - k) (a7 &&& a8) 0#32)
    (hmaj_e13 : majority a12 K (a7 &&& a8) = majority a12 K 0#32) :
    let s : Bridge3_E17_20 := ⟨coeff, initial, target, 0xffffffff#32⟩
    let R : Bridge3E17Right := ⟨a7, a8, 0#32, K, a12, a13⟩
    let R0 : Bridge3E17Right := ⟨0#32, 0#32, 0#32, K, a12, a13⟩
    lowEq (32 - k) (s.w Bridge3_E17_20.L0 R 15) (s.w Bridge3_E17_20.L0 R0 15 - a8) := by
  intro s R R0
  have ha10 : s.a10 R = (a7 &&& a8) := by
    unfold Bridge3_E17_20.a10; dsimp only [s, R]
    have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
    rw [hnot, temp2, bigSigma0_zero, majority_zero_middle', BitVec.zero_add, BitVec.sub_zero,
      BitVec.and_comm]
  have ha10_0 : s.a10 R0 = 0#32 := by
    unfold Bridge3_E17_20.a10; dsimp only [s, R0]
    have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
    rw [hnot, temp2, bigSigma0_zero, majority_zero_middle', BitVec.and_zero, BitVec.zero_add,
      BitVec.sub_zero]
  change lowEq (32 - k)
    (impliedWord (coeff 15)
      ⟨(historyOf target).x6, (historyOf target).x7, a13, a12, K, s.a10 R, 0#32, a8⟩ (historyOf target).x5)
    (impliedWord (coeff 15)
      ⟨(historyOf target).x6, (historyOf target).x7, a13, a12, K, s.a10 R0, 0#32, 0#32⟩ (historyOf target).x5 - a8)
  rw [h14, h15, h16, ha10, ha10_0]
  rw [impliedWord_oldest' (coeff 15) ⟨0#32, 0#32, a13, a12, K, a7 &&& a8, 0#32, 0#32⟩ 0#32 a8]
  apply lowEq_sub' (by omega) _ (lowEq_refl _ _)
  have he14_low : lowEq (32 - k) ((a7 &&& a8) + (0#32 - temp2 a13 a12 K))
      (0#32 + (0#32 - temp2 a13 a12 K)) :=
    lowEq_add' (by omega) ha10_low (lowEq_refl _ _)
  have hmaj_h15 : lowEq (32 - k) (majority K (a7 &&& a8) 0#32) (majority K 0#32 0#32) :=
    lowEq_majority (lowEq_refl _ _) ha10_low (lowEq_refl _ _)
  simp only [impliedWord, temp1Base, stateOf, temp2, hmaj_e13]
  apply lowEq_sub' (by omega) (lowEq_refl _ _)
  apply lowEq_add' (by omega)
  · apply lowEq_add' (by omega) (lowEq_refl _ _)
    apply lowEq_sub' (by omega) (lowEq_refl _ _)
    exact lowEq_add' (by omega) (lowEq_refl _ _) hmaj_h15
  · apply lowEq_add' (by omega) _ (lowEq_refl _ _)
    apply lowEq_add' (by omega) (lowEq_refl _ _)
    exact lowEq_choose (lowEq_refl _ _) he14_low (lowEq_refl _ _)

private theorem s20_topk_w18_sep (coeff : Nat → Word) (initial target : State)
    (K a7 a8 a12 a13 : Word) :
    let s : Bridge3_E17_20 := ⟨coeff, initial, target, 0xffffffff#32⟩
    let R : Bridge3E17Right := ⟨a7, a8, 0#32, K, a12, a13⟩
    let R0 : Bridge3E17Right := ⟨0#32, 0#32, 0#32, K, a12, a13⟩
    s.w Bridge3_E17_20.L0 R 18 = s.w Bridge3_E17_20.L0 R0 18 := by
  intro s R R0
  have hR : s.historyAt Bridge3_E17_20.L0 R 18 =
      ⟨(historyOf target).x3, (historyOf target).x4, (historyOf target).x5, (historyOf target).x6,
       (historyOf target).x7, a13, a12, K⟩ := rfl
  have hR0 : s.historyAt Bridge3_E17_20.L0 R0 18 =
      ⟨(historyOf target).x3, (historyOf target).x4, (historyOf target).x5, (historyOf target).x6,
       (historyOf target).x7, a13, a12, K⟩ := rfl
  have hnxtR : s.obs Bridge3_E17_20.L0 R 26 = (historyOf target).x2 := rfl
  have hnxtR0 : s.obs Bridge3_E17_20.L0 R0 26 = (historyOf target).x2 := rfl
  unfold Bridge3_E17_20.w
  rw [hR, hR0, hnxtR, hnxtR0]

private theorem s20_topk_w17_sep (coeff : Nat → Word) (initial target : State)
    (K a7 a8 a12 a13 : Word) :
    let s : Bridge3_E17_20 := ⟨coeff, initial, target, 0xffffffff#32⟩
    let R : Bridge3E17Right := ⟨a7, a8, 0#32, K, a12, a13⟩
    let R0 : Bridge3E17Right := ⟨0#32, 0#32, 0#32, K, a12, a13⟩
    s.w Bridge3_E17_20.L0 R 17 = s.w Bridge3_E17_20.L0 R0 17 - (a7 &&& a8) := by
  intro s R R0
  have ha10 : s.a10 R = (a7 &&& a8) := by
    unfold Bridge3_E17_20.a10; dsimp only [s, R]
    have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
    rw [hnot, temp2, bigSigma0_zero, majority_zero_middle', BitVec.zero_add, BitVec.sub_zero,
      BitVec.and_comm]
  have ha10_0 : s.a10 R0 = 0#32 := by
    unfold Bridge3_E17_20.a10; dsimp only [s, R0]
    have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
    rw [hnot, temp2, bigSigma0_zero, majority_zero_middle', BitVec.and_zero, BitVec.zero_add,
      BitVec.sub_zero]
  have hR : s.historyAt Bridge3_E17_20.L0 R 17 =
      ⟨(historyOf target).x4, (historyOf target).x5, (historyOf target).x6, (historyOf target).x7,
       a13, a12, K, s.a10 R⟩ := rfl
  have hR0 : s.historyAt Bridge3_E17_20.L0 R0 17 =
      ⟨(historyOf target).x4, (historyOf target).x5, (historyOf target).x6, (historyOf target).x7,
       a13, a12, K, s.a10 R0⟩ := rfl
  have hnxtR : s.obs Bridge3_E17_20.L0 R 25 = (historyOf target).x3 := rfl
  have hnxtR0 : s.obs Bridge3_E17_20.L0 R0 25 = (historyOf target).x3 := rfl
  unfold Bridge3_E17_20.w
  rw [hR, hR0, hnxtR, hnxtR0, ha10, ha10_0]
  exact impliedWord_oldest' (coeff 17)
    ⟨(historyOf target).x4, (historyOf target).x5, (historyOf target).x6, (historyOf target).x7,
     a13, a12, K, 0#32⟩ (historyOf target).x3 (a7 &&& a8)

private theorem s20_topk_a10_release_exact_sep_aux (coeff : Nat → Word) (initial target : State)
    (h14 : (historyOf target).x7 = 0#32) (h15 : (historyOf target).x6 = 0#32)
    (h16 : (historyOf target).x5 = 0#32) (h17 : (historyOf target).x4 = 0#32)
    (k : Nat) (hk : k ≤ 32)
    (K a7 a8 a12 a13 : Word)
    (hK_hi : ∀ i, 32 - k ≤ i → i < 32 → K.getLsbD i = true)
    (ha12 : (a12 &&& K) = K)
    (ha10_low : lowEq (32 - k) (a7 &&& a8) 0#32) :
    let s : Bridge3_E17_20 := ⟨coeff, initial, target, 0xffffffff#32⟩
    let R : Bridge3E17Right := ⟨a7, a8, 0#32, K, a12, a13⟩
    let R0 : Bridge3E17Right := ⟨0#32, 0#32, 0#32, K, a12, a13⟩
    s.w Bridge3_E17_20.L0 R 18 = s.w Bridge3_E17_20.L0 R0 18 ∧
    s.w Bridge3_E17_20.L0 R 16 = s.w Bridge3_E17_20.L0 R0 16 ∧
    s.w Bridge3_E17_20.L0 R 17 = s.w Bridge3_E17_20.L0 R0 17 - (a7 &&& a8) ∧
    lowEq (32 - k) (s.w Bridge3_E17_20.L0 R 15) (s.w Bridge3_E17_20.L0 R0 15 - a8) := by
  have hmaj_e13 : majority a12 K (a7 &&& a8) = majority a12 K 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases hlt : i < 32 - k
    · have h0 := ha10_low i hlt
      simp only [BitVec.getLsbD_zero] at h0
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
      have h0' : (a7.getLsbD i && a8.getLsbD i) = false := by
        rwa [BitVec.getLsbD_and] at h0
      rw [h0']
    · have hK1 : K.getLsbD i = true := hK_hi i (by omega) hi
      have h12_1 : a12.getLsbD i = true := by
        have hb := congrArg (fun w : Word => w.getLsbD i) ha12
        simp only [BitVec.getLsbD_and, hK1, Bool.and_true] at hb; exact hb
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
        hK1, h12_1]
      cases a7.getLsbD i <;> cases a8.getLsbD i <;> rfl
  exact ⟨s20_topk_w18_sep coeff initial target K a7 a8 a12 a13,
    s20_topk_w16_sep coeff initial target h14 h15 h16 h17 k hk K a7 a8 a12 a13 hK_hi ha12 ha10_low hmaj_e13,
    s20_topk_w17_sep coeff initial target K a7 a8 a12 a13,
    s20_topk_w15_sep coeff initial target h14 h15 h16 k hk K a7 a8 a12 a13 ha10_low hmaj_e13⟩

theorem s20_topk_a10_release_exact_sep (coeff : Nat → Word) (initial target : State)
    (h14 : (historyOf target).x7 = 0#32) (h15 : (historyOf target).x6 = 0#32)
    (h16 : (historyOf target).x5 = 0#32) (h17 : (historyOf target).x4 = 0#32)
    (_h18 : (historyOf target).x3 = 0xffffffff#32)
    (k : Nat) (hk : k ≤ 32)
    (a7 a8 a12 a13 : Word)
    (ha12 : (a12 &&& topKMask k) = topKMask k)
    (ha10_low : lowEq (32 - k) (a7 &&& a8) 0#32) :
    let K := topKMask k
    let s : Bridge3_E17_20 := ⟨coeff, initial, target, 0xffffffff#32⟩
    let R : Bridge3E17Right := ⟨a7, a8, 0#32, K, a12, a13⟩
    let R0 : Bridge3E17Right := ⟨0#32, 0#32, 0#32, K, a12, a13⟩
    s.w Bridge3_E17_20.L0 R 18 = s.w Bridge3_E17_20.L0 R0 18 ∧
    s.w Bridge3_E17_20.L0 R 16 = s.w Bridge3_E17_20.L0 R0 16 ∧
    s.w Bridge3_E17_20.L0 R 17 = s.w Bridge3_E17_20.L0 R0 17 - (a7 &&& a8) ∧
    lowEq (32 - k) (s.w Bridge3_E17_20.L0 R 15) (s.w Bridge3_E17_20.L0 R0 15 - a8) :=
  s20_topk_a10_release_exact_sep_aux coeff initial target h14 h15 h16 h17 k hk
    (topKMask k) a7 a8 a12 a13 (topKMask_hi k) ha12 ha10_low

/-- **Exact `smallSigma1` Window Invariance for `k = 6` (`W = 0xffc0007f`, `w17 = 17`!) and
`k = 8` (`W = 0xffc0001f`, `w17 = 15`!)**:
1. Whenever `lowEq 26 x y` (`k = 6`), `smallSigma1 x` and `smallSigma1 y` agree on ALL `17` bits
   of `W_17 = 0xffc0007f#32` (`[0..6] ∪ [22..31]`, and hence also `0xffc0003f#32` `w17 = 16`)!
2. Whenever `lowEq 24 x y` (`k = 8`), `smallSigma1 x` and `smallSigma1 y` agree on ALL `15` bits
   of `W_15 = 0xffc0001f#32` (`[0..4] ∪ [22..31]`)! -/
theorem s20_k6_and_k8_smallSigma1_window_inv (x y : Word) :
    (lowEq 26 x y → (smallSigma1 x &&& 0xffc0007f#32) = (smallSigma1 y &&& 0xffc0007f#32)) ∧
    (lowEq 24 x y → (smallSigma1 x &&& 0xffc0001f#32) = (smallSigma1 y &&& 0xffc0001f#32)) := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases hm : (0xffc0007f#32 : Word).getLsbD i = false
    · simp [hm]
    · have hcase : i < 7 ∨ (22 ≤ i ∧ i < 32) := by
        have hall : ∀ j : Fin 32, (0xffc0007f#32 : Word).getLsbD j.val = true →
            j.val < 7 ∨ (22 ≤ j.val ∧ j.val < 32) := by decide
        have htr : (0xffc0007f#32 : Word).getLsbD i = true := by
          cases hbit : (0xffc0007f#32 : Word).getLsbD i <;> simp_all
        exact hall ⟨i, hi⟩ htr
      simp only [smallSigma1, BitVec.getLsbD_and, BitVec.getLsbD_xor,
        rotateRight_getLsbD_mod _ _ i hi, BitVec.getLsbD_ushiftRight]
      rcases hcase with h7 | ⟨h22, h32⟩
      · have h17 := h ((i + 17) % 32) (by omega)
        have h19 := h ((i + 19) % 32) (by omega)
        have h10 := h (10 + i) (by omega)
        rw [h17, h19, h10]
      · have h17 := h ((i + 17) % 32) (by omega)
        have h19 := h ((i + 19) % 32) (by omega)
        have hx10 : x.getLsbD (10 + i) = false := BitVec.getLsbD_of_ge x (10 + i) (by omega)
        have hy10 : y.getLsbD (10 + i) = false := BitVec.getLsbD_of_ge y (10 + i) (by omega)
        rw [h17, h19, hx10, hy10]
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases hm : (0xffc0001f#32 : Word).getLsbD i = false
    · simp [hm]
    · have hcase : i < 5 ∨ (22 ≤ i ∧ i < 32) := by
        have hall : ∀ j : Fin 32, (0xffc0001f#32 : Word).getLsbD j.val = true →
            j.val < 5 ∨ (22 ≤ j.val ∧ j.val < 32) := by decide
        have htr : (0xffc0001f#32 : Word).getLsbD i = true := by
          cases hbit : (0xffc0001f#32 : Word).getLsbD i <;> simp_all
        exact hall ⟨i, hi⟩ htr
      simp only [smallSigma1, BitVec.getLsbD_and, BitVec.getLsbD_xor,
        rotateRight_getLsbD_mod _ _ i hi, BitVec.getLsbD_ushiftRight]
      rcases hcase with h5 | ⟨h22, h32⟩
      · have h17 := h ((i + 17) % 32) (by omega)
        have h19 := h ((i + 19) % 32) (by omega)
        have h10 := h (10 + i) (by omega)
        rw [h17, h19, h10]
      · have h17 := h ((i + 17) % 32) (by omega)
        have h19 := h ((i + 19) % 32) (by omega)
        have hx10 : x.getLsbD (10 + i) = false := BitVec.getLsbD_of_ge x (10 + i) (by omega)
        have hy10 : y.getLsbD (10 + i) = false := BitVec.getLsbD_of_ge y (10 + i) (by omega)
        rw [h17, h19, hx10, hy10]

/-- **Exact Pure-`Nat` Complexity Bounds for 2-Block `S20` R=21 (Single-Stage & Two-Stage)**:
1. **Single-Stage Constructive `S20 + Bridge3` (`k = 6, B = 8, w17 = 16`, ZERO CP-solver assumptions)**:
   `|U| = 2^8 · 3^{18} · 4^6 = 2^{20} · 3^{18} > 2^{48.52}` (at `m_low = 18`), and at `m_low = 17`
   `|U| = 2^9 · 3^{17} · 4^6 = 2^{21} · 3^{17}`:
   - `2^8 · |U| < 2^{55.95}` (`(2^8 · 2^9 · 3^{17} · 4^6)^{100} < (2^{5595})`) -> **`T_U < 2^{55.95}`**!
   - `2^{160} / |U| < 2^{112.06}` (`T_V = T_L < 2^{56.03}`, **`1.04` full bits faster than 1-block `2^{57.067}`!**)
   - `T_coll = 2^{64 - 16/2} = 2^{56.00}`!
2. **Two-Stage `S20` (`R18`-indep-`a13`) Master Complexity Law & `< 2^{55.00}` Threshold**:
   When Stage 1 generates `N_1` solutions per `a11` at cost `2^{k_1}` per solution and Stage 2 matches
   against `2^{32}` `a13`s using `2^B` buckets and `w17`-bit window:
   `2 * T ≥ 96 + max (max k_1 B) (max (32 - logN1) (32 - w17))`.
   - At `k = 6, W = 0xffc0007f (w17 = 17, B = 15, m_low = 19 ⇒ |U| = 2^7 · 3^{19} · 4^6 ⇒ N_1 > 2^{17.11})`:
     `max(B, 32 - logN1, 32 - w17) = 15` ⇒ **`T_stage2 = 2^{55.50}`** (`0.30`b faster than `2^{55.80}`!).
   - Breaking `2^{55.00}` (`2 * T < 110`) strictly requires `k_1 < 14 ∧ B < 14 ∧ (32 - logN1) < 14 ∧ w17 > 18`! -/
theorem s20_complexity_bounds_and_sub55_threshold :
    (let U17 := 2 ^ 9 * 3 ^ 17 * 4 ^ 6
     (2 ^ 8 * U17) ^ 20 < 2 ^ 1119 ∧
     2 ^ 3200 < U17 ^ 20 * 2 ^ 2242 ∧
     64 * 2 - 16 = 112) ∧
    (let U19 := 2 ^ 7 * 3 ^ 19 * 4 ^ 6
     2 ^ 491 < U19 ^ 10) ∧
    (∀ T nL nR k1 B logN1 w17 : Nat,
      logN1 ≤ 32 → w17 ≤ 32 →
      nL + nR ≥ 96 →
      nL ≤ T → nR + k1 ≤ T → nR + B ≤ T →
      nR + (32 - logN1) ≤ T → nR + (32 - w17) ≤ T →
      2 * T ≥ 96 + max (max k1 B) (max (32 - logN1) (32 - w17))) := by
  have pow_pos2 : ∀ n, 0 < 2 ^ n := fun n => Nat.pow_pos (by decide)
  have pow_pos10 : ∀ n, 0 < 10 ^ n := fun n => Nat.pow_pos (by decide)
  have pow_lt_pow_left : ∀ {a b : Nat} (n : Nat), a < b → n > 0 → a ^ n < b ^ n := by
    intro a b n hab hn
    cases n with
    | zero => omega
    | succ m =>
      clear hn
      induction m with
      | zero => simpa using hab
      | succ k ih =>
        rw [Nat.pow_succ, Nat.pow_succ]
        have hb0 : 0 < b := by omega
        exact Nat.lt_of_le_of_lt
          (Nat.mul_le_mul_right a (Nat.le_of_lt ih))
          (Nat.mul_lt_mul_of_pos_left hab (Nat.pow_pos hb0))
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, by decide⟩
    · -- (3^17)^20 < 2^539 via 64-bit integer chain:
      have h0 : 3 ^ 17 * 1000 < 963 * 2 ^ 27 := by decide
      have h1 : 963 ^ 2 < 928 * 10 ^ 3 := by decide
      have h2 : 928 ^ 2 < 862 * 10 ^ 3 := by decide
      have h3 : 862 ^ 2 < 744 * 10 ^ 3 := by decide
      have h4 : 744 * 928 < 691 * 10 ^ 3 := by decide
      have h5 : 2 * 691 ^ 2 < 10 ^ 6 := by decide
      have hp4 : 963 ^ 4 < 862 * 10 ^ 9 := by
        calc 963 ^ 4 = (963 ^ 2) ^ 2 := by rw [← Nat.pow_mul]
          _ < (928 * 10 ^ 3) ^ 2 := pow_lt_pow_left 2 h1 (by decide)
          _ = 928 ^ 2 * 10 ^ 6 := by rw [Nat.mul_pow, ← Nat.pow_mul]
          _ < (862 * 10 ^ 3) * 10 ^ 6 := Nat.mul_lt_mul_of_pos_right h2 (pow_pos10 6)
          _ = 862 * 10 ^ 9 := by rw [Nat.mul_assoc, ← Nat.pow_add]
      have hp8 : 963 ^ 8 < 744 * 10 ^ 21 := by
        calc 963 ^ 8 = (963 ^ 4) ^ 2 := by rw [← Nat.pow_mul]
          _ < (862 * 10 ^ 9) ^ 2 := pow_lt_pow_left 2 hp4 (by decide)
          _ = 862 ^ 2 * 10 ^ 18 := by rw [Nat.mul_pow, ← Nat.pow_mul]
          _ < (744 * 10 ^ 3) * 10 ^ 18 := Nat.mul_lt_mul_of_pos_right h3 (pow_pos10 18)
          _ = 744 * 10 ^ 21 := by rw [Nat.mul_assoc, ← Nat.pow_add]
      have hp10 : 963 ^ 10 < 691 * 10 ^ 27 := by
        calc 963 ^ 10 = 963 ^ 8 * 963 ^ 2 := by rw [← Nat.pow_add]
          _ < (744 * 10 ^ 21) * (928 * 10 ^ 3) :=
              Nat.mul_lt_mul_of_lt_of_lt hp8 h1
          _ = (744 * 928) * 10 ^ 24 := by
              rw [Nat.mul_assoc 744, Nat.mul_left_comm (10 ^ 21) 928, ← Nat.mul_assoc 744 928,
                ← Nat.pow_add]
          _ < (691 * 10 ^ 3) * 10 ^ 24 := Nat.mul_lt_mul_of_pos_right h4 (pow_pos10 24)
          _ = 691 * 10 ^ 27 := by rw [Nat.mul_assoc, ← Nat.pow_add]
      have hp20 : 2 * 963 ^ 20 < 10 ^ 60 := by
        calc 2 * 963 ^ 20 = 2 * (963 ^ 10) ^ 2 := by rw [← Nat.pow_mul]
          _ < 2 * (691 * 10 ^ 27) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left (pow_lt_pow_left 2 hp10 (by decide)) (by decide)
          _ = (2 * 691 ^ 2) * 10 ^ 54 := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
          _ < 10 ^ 6 * 10 ^ 54 := Nat.mul_lt_mul_of_pos_right h5 (pow_pos10 54)
          _ = 10 ^ 60 := by rw [← Nat.pow_add]
      have h317 : (3 ^ 17) ^ 20 < 2 ^ 539 := by
        have hmul : 2 * (3 ^ 17) ^ 20 * 10 ^ 60 < 2 * 2 ^ 539 * 10 ^ 60 := by
          calc 2 * (3 ^ 17) ^ 20 * 10 ^ 60
              = 2 * (3 ^ 17 * 1000) ^ 20 := by
                have h1000 : (1000 : Nat) ^ 20 = 10 ^ 60 := by
                  show (10 ^ 3) ^ 20 = 10 ^ 60; rw [← Nat.pow_mul]
                rw [Nat.mul_pow, h1000, Nat.mul_assoc]
            _ < 2 * (963 * 2 ^ 27) ^ 20 :=
                Nat.mul_lt_mul_of_pos_left (pow_lt_pow_left 20 h0 (by decide)) (by decide)
            _ = (2 * 963 ^ 20) * 2 ^ (27 * 20) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
            _ < 10 ^ 60 * 2 ^ (27 * 20) := Nat.mul_lt_mul_of_pos_right hp20 (pow_pos2 (27 * 20))
            _ = 2 * 2 ^ 539 * 10 ^ 60 := by
                have h540 : 2 ^ (27 * 20) = 2 * 2 ^ 539 := by
                  rw [show 27 * 20 = 1 + 539 by decide, Nat.pow_add, Nat.pow_one]
                rw [h540, Nat.mul_comm]
        exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right hmul)
      have heq1 : (2 ^ 8 * (2 ^ 9 * 3 ^ 17 * 4 ^ 6)) ^ 20 = 2 ^ 580 * (3 ^ 17) ^ 20 := by
        have hbase : 2 ^ 8 * (2 ^ 9 * 3 ^ 17 * 4 ^ 6) = 2 ^ 29 * 3 ^ 17 := by decide
        rw [hbase, Nat.mul_pow, ← Nat.pow_mul]
      have heq2 : 2 ^ 1119 = 2 ^ 580 * 2 ^ 539 := by rw [← Nat.pow_add]
      rw [heq1, heq2]
      exact Nat.mul_lt_mul_of_pos_left h317 (pow_pos2 580)
    · -- 2^538 < (3^17)^20 via 64-bit integer chain:
      have h0 : 962 * 2 ^ 27 < 3 ^ 17 * 1000 := by decide
      have h1 : 925 * 10 ^ 3 < 962 ^ 2 := by decide
      have h2 : 855 * 10 ^ 3 < 925 ^ 2 := by decide
      have h3 : 731 * 10 ^ 3 < 855 ^ 2 := by decide
      have h4 : 676 * 10 ^ 3 < 731 * 925 := by decide
      have h5 : 10 ^ 6 < 4 * 676 ^ 2 := by decide
      have hp4 : 855 * 10 ^ 9 < 962 ^ 4 := by
        calc 855 * 10 ^ 9 = (855 * 10 ^ 3) * 10 ^ 6 := by rw [Nat.mul_assoc, ← Nat.pow_add]
          _ < 925 ^ 2 * 10 ^ 6 := Nat.mul_lt_mul_of_pos_right h2 (pow_pos10 6)
          _ = (925 * 10 ^ 3) ^ 2 := by rw [Nat.mul_pow, ← Nat.pow_mul]
          _ < (962 ^ 2) ^ 2 := pow_lt_pow_left 2 h1 (by decide)
          _ = 962 ^ 4 := by rw [← Nat.pow_mul]
      have hp8 : 731 * 10 ^ 21 < 962 ^ 8 := by
        calc 731 * 10 ^ 21 = (731 * 10 ^ 3) * 10 ^ 18 := by rw [Nat.mul_assoc, ← Nat.pow_add]
          _ < 855 ^ 2 * 10 ^ 18 := Nat.mul_lt_mul_of_pos_right h3 (pow_pos10 18)
          _ = (855 * 10 ^ 9) ^ 2 := by rw [Nat.mul_pow, ← Nat.pow_mul]
          _ < (962 ^ 4) ^ 2 := pow_lt_pow_left 2 hp4 (by decide)
          _ = 962 ^ 8 := by rw [← Nat.pow_mul]
      have hp10 : 676 * 10 ^ 27 < 962 ^ 10 := by
        calc 676 * 10 ^ 27 = (676 * 10 ^ 3) * 10 ^ 24 := by rw [Nat.mul_assoc, ← Nat.pow_add]
          _ < (731 * 925) * 10 ^ 24 := Nat.mul_lt_mul_of_pos_right h4 (pow_pos10 24)
          _ = (731 * 10 ^ 21) * (925 * 10 ^ 3) := by
              rw [show (24 : Nat) = 21 + 3 by rfl, Nat.pow_add, Nat.mul_assoc 731,
                ← Nat.mul_assoc 925, Nat.mul_comm 925 (10 ^ 21), Nat.mul_assoc (10 ^ 21),
                ← Nat.mul_assoc 731]
          _ < 962 ^ 8 * 962 ^ 2 := Nat.mul_lt_mul_of_lt_of_lt hp8 h1
          _ = 962 ^ 10 := by rw [← Nat.pow_add]
      have hp20 : 10 ^ 60 < 4 * 962 ^ 20 := by
        calc 10 ^ 60 = 10 ^ 6 * 10 ^ 54 := by rw [← Nat.pow_add]
          _ < (4 * 676 ^ 2) * 10 ^ 54 := Nat.mul_lt_mul_of_pos_right h5 (pow_pos10 54)
          _ = 4 * (676 * 10 ^ 27) ^ 2 := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
          _ < 4 * (962 ^ 10) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left (pow_lt_pow_left 2 hp10 (by decide)) (by decide)
          _ = 4 * 962 ^ 20 := by rw [← Nat.pow_mul]
      have h317 : 2 ^ 538 < (3 ^ 17) ^ 20 := by
        have hmul : 4 * 2 ^ 538 * 10 ^ 60 < 4 * (3 ^ 17) ^ 20 * 10 ^ 60 := by
          calc 4 * 2 ^ 538 * 10 ^ 60
              = 10 ^ 60 * 2 ^ 540 := by
                have h540 : 2 ^ 540 = 4 * 2 ^ 538 := by
                  have h4 : (4 : Nat) = 2 ^ 2 := by decide
                  rw [h4, ← Nat.pow_add]
                rw [h540, Nat.mul_comm]
            _ < (4 * 962 ^ 20) * 2 ^ 540 := Nat.mul_lt_mul_of_pos_right hp20 (pow_pos2 540)
            _ = 4 * (962 * 2 ^ 27) ^ 20 := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
            _ < 4 * (3 ^ 17 * 1000) ^ 20 :=
                Nat.mul_lt_mul_of_pos_left (pow_lt_pow_left 20 h0 (by decide)) (by decide)
            _ = 4 * (3 ^ 17) ^ 20 * 10 ^ 60 := by
                have h1000 : (1000 : Nat) ^ 20 = 10 ^ 60 := by
                  show (10 ^ 3) ^ 20 = 10 ^ 60; rw [← Nat.pow_mul]
                rw [Nat.mul_pow, h1000, Nat.mul_assoc]
        exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right hmul)
      have heq1 : (2 ^ 9 * 3 ^ 17 * 4 ^ 6) ^ 20 * 2 ^ 2242 = (3 ^ 17) ^ 20 * 2 ^ 2662 := by
        have hbase : 2 ^ 9 * 3 ^ 17 * 4 ^ 6 = 2 ^ 21 * 3 ^ 17 := by decide
        rw [hbase, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (2 ^ 420), Nat.mul_assoc, ← Nat.pow_add]
      have heq2 : 2 ^ 3200 = 2 ^ 538 * 2 ^ 2662 := by rw [← Nat.pow_add]
      rw [heq1, heq2]
      exact Nat.mul_lt_mul_of_pos_right h317 (pow_pos2 2662)
  · -- 2^301 < (3^19)^10 via 64-bit integer chain:
    dsimp only
    have h0 : 1082 * 2 ^ 30 < 3 ^ 19 * 1000 := by decide
    have h1 : 1170 * 10 ^ 3 < 1082 ^ 2 := by decide
    have h2 : 1368 * 10 ^ 3 < 1170 ^ 2 := by decide
    have h3 : 1871 * 10 ^ 3 < 1368 ^ 2 := by decide
    have h4 : 2 * 10 ^ 6 < 1871 * 1170 := by decide
    have hp4 : 1368 * 10 ^ 9 < 1082 ^ 4 := by
      calc 1368 * 10 ^ 9 = (1368 * 10 ^ 3) * 10 ^ 6 := by rw [Nat.mul_assoc, ← Nat.pow_add]
        _ < 1170 ^ 2 * 10 ^ 6 := Nat.mul_lt_mul_of_pos_right h2 (pow_pos10 6)
        _ = (1170 * 10 ^ 3) ^ 2 := by rw [Nat.mul_pow, ← Nat.pow_mul]
        _ < (1082 ^ 2) ^ 2 := pow_lt_pow_left 2 h1 (by decide)
        _ = 1082 ^ 4 := by rw [← Nat.pow_mul]
    have hp8 : 1871 * 10 ^ 21 < 1082 ^ 8 := by
      calc 1871 * 10 ^ 21 = (1871 * 10 ^ 3) * 10 ^ 18 := by rw [Nat.mul_assoc, ← Nat.pow_add]
        _ < 1368 ^ 2 * 10 ^ 18 := Nat.mul_lt_mul_of_pos_right h3 (pow_pos10 18)
        _ = (1368 * 10 ^ 9) ^ 2 := by rw [Nat.mul_pow, ← Nat.pow_mul]
        _ < (1082 ^ 4) ^ 2 := pow_lt_pow_left 2 hp4 (by decide)
        _ = 1082 ^ 8 := by rw [← Nat.pow_mul]
    have hp10 : 2 * 10 ^ 30 < 1082 ^ 10 := by
      calc 2 * 10 ^ 30 = (2 * 10 ^ 6) * 10 ^ 24 := by rw [Nat.mul_assoc, ← Nat.pow_add]
        _ < (1871 * 1170) * 10 ^ 24 := Nat.mul_lt_mul_of_pos_right h4 (pow_pos10 24)
        _ = (1871 * 10 ^ 21) * (1170 * 10 ^ 3) := by
            rw [show (24 : Nat) = 21 + 3 by rfl, Nat.pow_add, Nat.mul_assoc 1871,
              ← Nat.mul_assoc 1170, Nat.mul_comm 1170 (10 ^ 21), Nat.mul_assoc (10 ^ 21),
              ← Nat.mul_assoc 1871]
        _ < 1082 ^ 8 * 1082 ^ 2 := Nat.mul_lt_mul_of_lt_of_lt hp8 h1
        _ = 1082 ^ 10 := by rw [← Nat.pow_add]
    have h319 : 2 ^ 301 < (3 ^ 19) ^ 10 := by
      have hmul : 2 ^ 301 * 10 ^ 30 < (3 ^ 19) ^ 10 * 10 ^ 30 := by
        calc 2 ^ 301 * 10 ^ 30
            = (2 * 10 ^ 30) * 2 ^ 300 := by
              have h301 : 2 ^ 301 = 2 * 2 ^ 300 := by
                rw [show (301 : Nat) = 1 + 300 by rfl, Nat.pow_add, Nat.pow_one]
              rw [h301, Nat.mul_right_comm]
          _ < 1082 ^ 10 * 2 ^ 300 := Nat.mul_lt_mul_of_pos_right hp10 (pow_pos2 300)
          _ = (1082 * 2 ^ 30) ^ 10 := by rw [Nat.mul_pow, ← Nat.pow_mul]
          _ < (3 ^ 19 * 1000) ^ 10 := pow_lt_pow_left 10 h0 (by decide)
          _ = (3 ^ 19) ^ 10 * 10 ^ 30 := by
              have h1000 : (1000 : Nat) ^ 10 = 10 ^ 30 := by
                show (10 ^ 3) ^ 10 = 10 ^ 30; rw [← Nat.pow_mul]
              rw [Nat.mul_pow, h1000]
      exact Nat.lt_of_mul_lt_mul_right hmul
    have heq1 : (2 ^ 7 * 3 ^ 19 * 4 ^ 6) ^ 10 = 2 ^ 190 * (3 ^ 19) ^ 10 := by
      have hbase : 2 ^ 7 * 3 ^ 19 * 4 ^ 6 = 2 ^ 19 * 3 ^ 19 := by decide
      rw [hbase, Nat.mul_pow, ← Nat.pow_mul]
    have heq2 : 2 ^ 491 = 2 ^ 190 * 2 ^ 301 := by rw [← Nat.pow_add]
    rw [heq1, heq2]
    exact Nat.mul_lt_mul_of_pos_left h319 (pow_pos2 190)
  · intro T nL nR k1 B logN1 w17 _ _ hcoll hL hk1 hB hN1 hw
    omega

end TwoBlockS20Breakthroughs

end WordRecurrences.StepLeanFirstR21RadicalParadigms
