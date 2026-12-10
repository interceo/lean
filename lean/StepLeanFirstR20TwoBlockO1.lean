import TwoBlockForward
import ReferenceBlockChain
import SHA256TwoBlockPadding
import Step18LinearSolver
import Step19Surjectivity
import Step20LiftA4
import Step20CrossSigmaAndLinearA6
import StepLeanFirstImpliedWord
import StepLeanFirstFreeWordsClaw
import Step21UniversalObstruction

/-!
# Original 2-Block (and Multi-Block) Round-20 SHA-256: Exact `O(1)` Chaining Audit,
# Positive Structural Reductions, & Universal Davies–Meyer Obstructions

Pure `BitVec 32` Lean-First proofs directly on exact definitions (`TwoBlockForward`,
`ReferenceBlockChain`, `SHA256TwoBlockPadding`, `Step18LinearSolver`, `Step19Surjectivity`,
`Step20LiftA4`, `Step20CrossSigmaAndLinearA6`, `StepLeanFirstImpliedWord`,
`StepLeanFirstFreeWordsClaw`, `Step21UniversalObstruction`) — zero `sorry`, zero `bv_decide`,
zero `native_decide`, zero `Lean.ofReduceBool`, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`.

## Main Results
1. **Section 1 (Exact 2-Block Round-20 Model & Unpadded Forward-Block Reduction)**:
   - Exact equivalence of `twoBlockDigest20` with `TwoBlockForward.two_blocks_feed_forward` and
     `ReferenceBlockChain.indexed`, plus exact Davies–Meyer target characterization and
     `unpadded_twoBlock_of_linearA6` (arbitrary `O(1)` Block 1 + `LinearA6_20` Block 2).
2. **Section 2 (Exact Block-1 Chaining Control & `Bridge3_20` 1D-Line Separation)**:
   - Unconditional `O(1)` 96-bit chaining control (`block1_r20_unconditional_O1_control_96`),
     `Step18LinearSolver` 160-bit control (`twoStep_r20_control_160`,
     `block1_r20_linear18_control_160`), exact 160-bit invariance of `Step20LiftA4.SliceA4`
     (`sliceA4_r20_H1_invariants_160`), and 224-bit chaining control from `S19`
     (`block1_r20_from_s19_control_224`).
   - Exact `line1D` (`Δ(a, e)`) 7-word history invariance on BOTH `initial_2` and `target_2`
     (`line1D_history_invariance`), plus the **Positive Breakthrough Bridge**
     `line1D_bridge3_separable`: along `line1D`, ALL FOUR Block-2 equations `(E16..E19)` remain
     100% additively separated across `128`-bit `LEFT(u, a1, a2, a3)` × `192`-bit `RIGHT(a6..a12)`.
3. **Section 3 (Universal Davies–Meyer 2-Block Obstructions Across All `2^256` Backgrounds)**:
   - `dm20_line1D_ae_universal_obstruction`: along `line1D` (`Δ(a, e)`, the unique direction
     entering `target_2` only linearly in `W[19]`), Davies–Meyer forces `+u` into `a0`, which
     universally cannot be killed or made mod-affine in `W[0]`, `W[1]`, or `W[4]`.
   - `dm20_lineH_universal_obstruction`: along `lineH` (`Δh`, the unique single-register direction
     entering `initial_2` only linearly in `W[0]`), Davies–Meyer forces `-u` into `a13`, which
     universally cannot be killed or made mod-affine in `W[14]` (`E16`) or `W[17]` (`E17`).
   - `dm20_any_nonzero_h1_perturbation_hits_all4`: for EVERY `digest` and EVERY pair `h1 ≠ h1'`
     (all `2^256 - 1` nonzero perturbations), the first differing register shifts BOTH `historyOf h1`
     and `historyOf (digest - h1)`, hitting ALL FOUR equations `{E16, E17, E18, E19}`.
   - `dm20_crossword_all9_break_remaining`: on the 20-variable Davies–Meyer circle `Fin 20`, ZERO
     of the 9 cross-word cancellation laws from `StepLeanFirstFullEq` can avoid breaking `≥ 2` of
     the remaining 3 equations (and Laws 1–5 + Families A–B break ALL 3 remaining equations).
4. **Section 4 (Shared-Slice Birthday MITM Budget & R=19 `a12`-Free Triangularity Obstruction)**:
   - `twoBlock_slice_mitm_budget`: beating `2^32` by colliding on `d` uncontrolled bits of `H1`
     requires `c1 + c2 + d < 64` (ruling out `d = 96` from `Step18LinearSolver` even at `c1 = c2 = 0`,
     and forcing `c1 + c2 < 32` on the `d = 32` `S19` slice).
   - `r19_freeA12_unique_linear_q0_chain` & `r19_kill_a4_w9_pins_a3`: on R=19 `{E16..E18}`
     with `a1..a12` all free, every 3-of-3 single-word chain either hits a nonlinear `d ∈ {0, 1, 2, 4}`
     step or is `(16, 17, 18; _, a3, a4)`, where killing `a4` at `d = 5` in `W[9]` universally pins
     `a3 = a5`.
5. **Section 5 (Exact FIPS 180-4 2-Block Padding Audit: `56..63B` & `119B`)**:
   - `twoBlock_pad56_63_block2_fixed`: for every `56..63`-byte message (`SHA256TwoBlockPadding`),
     Block 2 is a fixed constant 16-word vector (`0` free message bits).
   - `twoBlock_md119_forward_pad64_free` & `twoBlock_md119_pad_iff`: constructive 119-byte 2-block
     forward-padding reduction (`MD119Config20`) eliminating 64 of 72 padding bits (`W[14] = 0`,
     `W[15] = 952`) at ZERO cost (`2^104 → 2^40`), and proving that the remaining 8-bit `0x80` byte
     couples strictly linearly (`-a6`) to the unique 3-eq pivot `a6`.
-/

namespace WordRecurrences.StepLeanFirstR20TwoBlockO1

open ReferenceRoundState (state step)
open ReferenceSchedule (word word_seed word_step)
open Step20CrossSigmaAndLinearA6 (LinearA6_20 a9Free a11Free a12LinearA6)
open StepLeanFirstImpliedWord (IsConst IsModAffine sliceX0 sliceX1 sliceX4
  d0_nonConst d0_not_modAffine d1_nonConst d1_not_modAffine d4_nonConst d4_not_modAffine)
open StepLeanFirstFreeWordsClaw (Bridge3_20 Bridge3Left Bridge3Right)
open Step21UniversalObstruction (eqWords canKillVarInWord canKillVarInEq canKillVarInEqDM20)

/-! ## Local BitVec Helpers -/

private theorem add_sub_cancel_left' (x y : Word) : x + (y - x) = y := by
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

private theorem sub_add_cancel_t1 (t1 t2 d iv1 iv2 : Word) :
    (t1 + t2 + iv1) - (d + t1 + iv2) = (iv1 - iv2) + t2 - d := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc t1 + t2 + iv1 + (-d + -t1 + -iv2)
      = (t1 + -t1) + (iv1 + -iv2 + t2 + -d) := by ac_rfl
    _ = iv1 + -iv2 + t2 + -d := by rw [BitVec.add_right_neg, BitVec.zero_add]

private theorem sub_cancel_self_sub (A B : Word) : A - (A - B) = B := by
  rw [BitVec.sub_eq_iff_eq_add, BitVec.add_comm B, BitVec.sub_add_cancel]

private theorem step_word_shift (k w d : Word) (s : State) :
    (step k (w + d) s).a = (step k w s).a + d ∧
    (step k (w + d) s).e = (step k w s).e + d := by
  simp only [step]
  constructor <;> ac_rfl

private theorem translate_untranslate_cancel (d h : State) :
    translateState (untranslateState d h) h = d := by
  cases d; cases h
  simp only [translateState, untranslateState, BitVec.sub_add_cancel]

private theorem untranslate_translate_cancel (s h : State) :
    untranslateState (translateState s h) h = s := by
  cases s; cases h
  simp only [translateState, untranslateState, BitVec.add_sub_cancel]

private theorem translate_eq_iff (s h d : State) :
    translateState s h = d ↔ s = untranslateState d h :=
  ⟨fun heq => (untranslate_translate_cancel s h).symm.trans (congrArg (fun x => untranslateState x h) heq),
   fun heq => (congrArg (fun x => translateState x h) heq).trans (translate_untranslate_cancel d h)⟩

/-! ## Section 1: Exact 2-Block Round-20 Model & Unpadded Forward-Block Reduction -/

/-- Single 20-round Davies–Meyer compression block (`H_out = State_20(H_in, blk) + H_in`). -/
def compress20 (coeff : Nat → Word) (iv : State) (blk : Vector Word 16) : State :=
  translateState (state (word blk) coeff iv 20) iv

/-- Exact 2-block 20-round Merkle–Damgård Davies–Meyer digest. -/
def twoBlockDigest20 (coeff : Nat → Word) (iv : State) (b1 b2 : Vector Word 16) : State :=
  compress20 coeff (compress20 coeff iv b1) b2

/-- Equivalence with `TwoBlockForward.two_blocks_feed_forward` (rolling schedule). -/
theorem twoBlockDigest20_eq_twoBlockForward (coeff : Nat → Word) (iv : State)
    (b1 b2 : Vector Word 16) :
    twoBlockDigest20 coeff iv b1 b2 =
      ((((TwoBlockForward.blockSteps 4 b1 coeff ++ [TwoBlockForward.Step.feedForward]) ++
          TwoBlockForward.blockSteps 4 b2 coeff) ++
          [TwoBlockForward.Step.feedForward]).foldl TwoBlockForward.Step.apply (iv, iv)).2 := by
  rw [TwoBlockForward.two_blocks_feed_forward]
  simp only [twoBlockDigest20, compress20, ReferenceRoundState.scheduledState_eq_state_add]

/-- Equivalence with `ReferenceBlockChain.indexed` on a 2-block list. -/
theorem twoBlockDigest20_eq_indexed (coeff : Nat → Word) (iv : State)
    (b1 b2 : Vector Word 16) :
    twoBlockDigest20 coeff iv b1 b2 =
      ReferenceBlockChain.indexed [⟨b1, 4, coeff⟩, ⟨b2, 4, coeff⟩] iv := rfl

/-- Exact Davies–Meyer characterization of a 2-block Round-20 preimage. -/
theorem twoBlockDigest20_eq_iff (coeff : Nat → Word) (iv digest : State)
    (b1 b2 : Vector Word 16) :
    twoBlockDigest20 coeff iv b1 b2 = digest ↔
      let h1 := compress20 coeff iv b1
      state (word b2) coeff h1 20 = untranslateState digest h1 :=
  translate_eq_iff _ _ _

/-- **Unpadded 2-Block Round-20 Reduction**: any `O(1)` forward Block 1 (`b1`) together with a
`LinearA6_20` witness on Block 2 (`initial = h1`, `target = digest - h1`) gives an exact 2-block
Round-20 preimage without solving Block 1 at all. -/
theorem unpadded_twoBlock_of_linearA6 (coeff : Nat → Word) (iv digest : State)
    (b1 : Vector Word 16) (c a10 a1 a2 a4 : Word) :
    let h1 := compress20 coeff iv b1
    let s : LinearA6_20 := ⟨coeff, h1, untranslateState digest h1, c, a10⟩
    let a6 := s.solveA6 a1 a2 a4
    (sigma0Difference (a2 + s.b1 a1) = s.rhs16 a1 ∧
     sigma0Difference (a4 + s.b3 a1 a2) = s.rhs18 a1 a2 ∧
     s.localRes a1 a2 a4 a6 17 = 0#32) →
    twoBlockDigest20 coeff iv b1 (s.seedBlock a1 a2 a4 a6) = digest := by
  intro h1 s a6 ⟨h16, h18, h17⟩
  have h20 := (Step20CrossSigmaAndLinearA6.round20_linearA6_iff s a1 a2 a4 a6).mpr
    ⟨h16, h18, rfl, h17⟩
  exact (twoBlockDigest20_eq_iff coeff iv digest b1 (s.seedBlock a1 a2 a4 a6)).mpr h20.2

/-! ## Section 2: Exact Block-1 Chaining Control (`96b`, `160b`, `SliceA4`, `224b`) & `Bridge3_20` Line -/

/-- Exact 96-bit chaining invariants across rounds `17 → 20` (for arbitrary `w17, w18, w19`). -/
theorem threeStep_r20_control_96 (k17 k18 k19 w17 w18 w19 : Word) (iv s17 : State) :
    let s20 := step k19 w19 (step k18 w18 (step k17 w17 s17))
    let h1 := translateState s20 iv
    h1.d = s17.a + iv.d ∧ h1.h = s17.e + iv.h ∧
    h1.c - h1.g = (iv.c - iv.g) + temp2 s17.a s17.b s17.c - s17.d := by
  refine ⟨rfl, rfl, ?_⟩
  exact sub_add_cancel_t1 (s17.h + bigSigma1 s17.e + choose s17.e s17.f s17.g + k17 + w17)
    (temp2 s17.a s17.b s17.c) s17.d iv.c iv.g

/-- **Unconditional `O(1)` 96-Bit Block-1 Chaining Control**: for ANY `coeff`, `iv`, and ANY
3 target words `(td, th, tcg)`, `Step19Surjectivity.block17` constructively produces a Block-1
seed achieving `(h1.d, h1.h, h1.c - h1.g) = (td, th, tcg)` with zero search. -/
theorem block1_r20_unconditional_O1_control_96 (coeff : Nat → Word) (iv : State)
    (td th tcg : Word) :
    ∃ b1 : Vector Word 16,
      let h1 := compress20 coeff iv b1
      h1.d = td ∧ h1.h = th ∧ h1.c - h1.g = tcg := by
  let a17 := td - iv.d
  let e17 := th - iv.h
  let d17 := (iv.c - iv.g) + temp2 a17 0#32 0#32 - tcg
  let target17 : State := ⟨a17, 0#32, 0#32, d17, e17, 0#32, 0#32, 0#32⟩
  obtain ⟨b1, _, _, _, hs17⟩ :=
    Step19Surjectivity.step17_arbitrary_reachable coeff iv target17 0#8 0#32 0#32
  refine ⟨b1, ?_⟩
  have hinv := threeStep_r20_control_96 (coeff 17) (coeff 18) (coeff 19)
    (word b1 17) (word b1 18) (word b1 19) iv target17
  have h20 : state (word b1) coeff iv 20 =
      step (coeff 19) (word b1 19) (step (coeff 18) (word b1 18) (step (coeff 17) (word b1 17) target17)) := by
    change step (coeff 19) (word b1 19) (step (coeff 18) (word b1 18)
      (step (coeff 17) (word b1 17) (state (word b1) coeff iv 17))) = _
    rw [hs17]
  change (translateState (state (word b1) coeff iv 20) iv).d = td ∧
    (translateState (state (word b1) coeff iv 20) iv).h = th ∧
    (translateState (state (word b1) coeff iv 20) iv).c -
      (translateState (state (word b1) coeff iv 20) iv).g = tcg
  rw [h20]
  refine ⟨hinv.1.trans (BitVec.sub_add_cancel td iv.d),
    hinv.2.1.trans (BitVec.sub_add_cancel th iv.h), ?_⟩
  rw [hinv.2.2]
  exact sub_cancel_self_sub ((iv.c - iv.g) + temp2 a17 0#32 0#32) tcg

/-- Exact 160-bit chaining invariants across rounds `18 → 20` (for arbitrary `w18, w19`). -/
theorem twoStep_r20_control_160 (k18 k19 w18 w19 : Word) (iv s18 : State) :
    let s20 := step k19 w19 (step k18 w18 s18)
    let h1 := translateState s20 iv
    h1.c = s18.a + iv.c ∧ h1.d = s18.b + iv.d ∧
    h1.g = s18.e + iv.g ∧ h1.h = s18.f + iv.h ∧
    h1.b - h1.f = (iv.b - iv.f) + temp2 s18.a s18.b s18.c - s18.d := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  exact sub_add_cancel_t1 (s18.h + bigSigma1 s18.e + choose s18.e s18.f s18.g + k18 + w18)
    (temp2 s18.a s18.b s18.c) s18.d iv.b iv.f

/-- **160-Bit Block-1 Chaining Control from `Step18LinearSolver`**: any `Linear18Config` hit
targeting `s18` fixes FIVE exact 32-bit combinations (160 bits) of `h1 = compress20 coeff iv b1`. -/
theorem block1_r20_linear18_control_160 (c : Step18LinearSolver.Linear18Config)
    (p : Word × Word) (he9 : c.Compatible) (hp : p ∈ Step18LinearSolver.solutions18Linear c) :
    let b1 := Step18LinearSolver.linear18Block c p.1 p.2
    let h1 := compress20 c.coeff c.initial b1
    h1.c = c.target.a + c.initial.c ∧ h1.d = c.target.b + c.initial.d ∧
    h1.g = c.target.e + c.initial.g ∧ h1.h = c.target.f + c.initial.h ∧
    h1.b - h1.f = (c.initial.b - c.initial.f) +
      temp2 c.target.a c.target.b c.target.c - c.target.d := by
  let b1 := Step18LinearSolver.linear18Block c p.1 p.2
  have hs18 := (Step18LinearSolver.solutions18Linear_sound c p he9 hp).1
  have h20 : state (word b1) c.coeff c.initial 20 =
      step (c.coeff 19) (word b1 19) (step (c.coeff 18) (word b1 18) c.target) := by
    change step (c.coeff 19) (word b1 19)
      (step (c.coeff 18) (word b1 18) (state (word b1) c.coeff c.initial 18)) = _
    rw [hs18]
  dsimp only [compress20]
  rw [h20]
  exact twoStep_r20_control_160 (c.coeff 18) (c.coeff 19) (word b1 18) (word b1 19) c.initial c.target

/-- **Exact `Step20LiftA4.SliceA4` 160-Bit Chaining Invariance & Shift Law**:
As `a4` varies over all `2^32` words in `Step20LiftA4.SliceA4`, `state 18` is constant, so
160 bits of `H1 = compress20 c.coeff c.initial (c.seed a4)` (`c, d, g, h, b - f`) are 100%
invariant, while BOTH `h1.b` and `h1.f` shift by the exact same `sigma0Difference (a4 + c.b3)`. -/
theorem sliceA4_r20_H1_invariants_160 (c : Step20LiftA4.SliceA4) (a4 : Word) :
    let h0 := compress20 c.coeff c.initial (c.seed 0)
    let h1 := compress20 c.coeff c.initial (c.seed a4)
    let δ := sigma0Difference (a4 + c.b3) - sigma0Difference c.b3
    h1.c = h0.c ∧ h1.d = h0.d ∧ h1.g = h0.g ∧ h1.h = h0.h ∧
    h1.b - h1.f = h0.b - h0.f ∧
    h1.b = h0.b + δ ∧ h1.f = h0.f + δ := by
  let s18 := state (word (c.seed 0)) c.coeff c.initial 18
  have hs18 : state (word (c.seed a4)) c.coeff c.initial 18 = s18 :=
    Step20LiftA4.state18_indep_a4 c a4
  have hw18 : word (c.seed a4) 18 = sigma0Difference (a4 + c.b3) + c.base18 :=
    Step20LiftA4.word18_eq_sigma0Difference c a4
  have hw18_0 : word (c.seed 0) 18 = sigma0Difference c.b3 + c.base18 := by
    have h := Step20LiftA4.word18_eq_sigma0Difference c 0
    have hz : (0 : Word) + c.b3 = c.b3 := BitVec.zero_add c.b3
    rwa [hz] at h
  have hw_shift : word (c.seed a4) 18 =
      word (c.seed 0) 18 + (sigma0Difference (a4 + c.b3) - sigma0Difference c.b3) := by
    rw [hw18, hw18_0]
    simp only [BitVec.sub_eq_add_neg]
    calc sigma0Difference (a4 + c.b3) + c.base18
        = (sigma0Difference c.b3 + -sigma0Difference c.b3) +
            (sigma0Difference (a4 + c.b3) + c.base18) := by
          rw [BitVec.add_right_neg, BitVec.zero_add]
      _ = _ := by ac_rfl
  have h20_a4 : state (word (c.seed a4)) c.coeff c.initial 20 =
      step (c.coeff 19) (word (c.seed a4) 19) (step (c.coeff 18) (word (c.seed a4) 18) s18) := by
    change step (c.coeff 19) (word (c.seed a4) 19)
      (step (c.coeff 18) (word (c.seed a4) 18) (state (word (c.seed a4)) c.coeff c.initial 18)) = _
    rw [hs18]
  have h20_0 : state (word (c.seed 0)) c.coeff c.initial 20 =
      step (c.coeff 19) (word (c.seed 0) 19) (step (c.coeff 18) (word (c.seed 0) 18) s18) := rfl
  have hi_a4 := twoStep_r20_control_160 (c.coeff 18) (c.coeff 19)
    (word (c.seed a4) 18) (word (c.seed a4) 19) c.initial s18
  have hi_0 := twoStep_r20_control_160 (c.coeff 18) (c.coeff 19)
    (word (c.seed 0) 18) (word (c.seed 0) 19) c.initial s18
  have hsh := step_word_shift (c.coeff 18) (word (c.seed 0) 18)
    (sigma0Difference (a4 + c.b3) - sigma0Difference c.b3) s18
  dsimp only [compress20]
  rw [h20_a4, h20_0]
  refine ⟨hi_a4.1.trans hi_0.1.symm, hi_a4.2.1.trans hi_0.2.1.symm,
    hi_a4.2.2.1.trans hi_0.2.2.1.symm, hi_a4.2.2.2.1.trans hi_0.2.2.2.1.symm,
    hi_a4.2.2.2.2.trans hi_0.2.2.2.2.symm, ?_, ?_⟩
  · change (step (c.coeff 18) (word (c.seed a4) 18) s18).a + c.initial.b =
      (step (c.coeff 18) (word (c.seed 0) 18) s18).a + c.initial.b + _
    rw [hw_shift, hsh.1]; ac_rfl
  · change (step (c.coeff 18) (word (c.seed a4) 18) s18).e + c.initial.f =
      (step (c.coeff 18) (word (c.seed 0) 18) s18).e + c.initial.f + _
    rw [hw_shift, hsh.2]; ac_rfl

/-- The 1D chaining line `H1(u) = (h0.a + u, h0.b, h0.c, h0.d, h0.e + u, h0.f, h0.g, h0.h)`
generated by varying round 19's `T1_19` after a fixed 7-word `S19.{a..g}` prefix. -/
def line1D (h0 : State) (u : Word) : State :=
  { h0 with a := h0.a + u, e := h0.e + u }

/-- **224-Bit Chaining Control from `S19.{a..g}`**: ANY Block-1 trajectory reaching a 7-word
state `s19.{a..g}` (regardless of `s19.h` and `w19`!) lands strictly on the 1D line
`line1D hBase u` (7 fixed words = 224 bits, 1 free word `u`). -/
theorem block1_r20_from_s19_control_224 (k19 w19 : Word) (iv s19 : State) :
    let hBase : State :=
      ⟨temp2 s19.a s19.b s19.c + iv.a, s19.a + iv.b, s19.b + iv.c, s19.c + iv.d,
       s19.d + iv.e, s19.e + iv.f, s19.f + iv.g, s19.g + iv.h⟩
    let u := w19 + s19.h + bigSigma1 s19.e + choose s19.e s19.f s19.g + k19
    translateState (step k19 w19 s19) iv = line1D hBase u := by
  dsimp only [step, translateState, line1D, temp2]
  congr 1 <;> ac_rfl

/-- **Exact 7-Word History Invariance on BOTH Endpoints Along `line1D`**:
Along `H1(u) = line1D h0 u`, ALL SEVEN words `x1..x7` of `historyOf (H1(u))` AND ALL SEVEN
words `x1..x7` of `historyOf (digest - H1(u))` are 100% invariant in `u`, while `x0` shifts
strictly linearly by `+u` on `initial_2` and `-u` on `target_2`. -/
theorem line1D_history_invariance (h0 digest : State) (u : Word) :
    let hi0 := historyOf h0
    let ht0 := historyOf (untranslateState digest h0)
    historyOf (line1D h0 u) = { hi0 with x0 := hi0.x0 + u } ∧
    historyOf (untranslateState digest (line1D h0 u)) = { ht0 with x0 := ht0.x0 - u } := by
  have hcancel_add (e a T : Word) : (e + u) - ((a + u) - T) = e - (a - T) := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc e + u + (-a + -u + T) = (u + -u) + (e + (-a + T)) := by ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
  have hcancel_sub (de he da ha T : Word) :
      (de - (he + u)) - ((da - (ha + u)) - T) = (de - he) - ((da - ha) - T) := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc de + (-he + -u) + (-da + (ha + u) + T) = (-u + u) + (de + -he + (-da + ha + T)) := by ac_rfl
      _ = _ := by rw [BitVec.add_left_neg, BitVec.zero_add]
  have hx0_tgt : digest.a - (h0.a + u) = (digest.a - h0.a) - u := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  constructor
  · simp only [historyOf, line1D, hcancel_add]
  · simp only [historyOf, untranslateState, line1D, hcancel_sub]
    rw [hx0_tgt]

/-- `Bridge3_20` configuration parameterized along the 1D Block-1 chaining line `line1D h0 u`. -/
def bridge3OnLine (coeff : Nat → Word) (h0 digest : State) (c u : Word) : Bridge3_20 :=
  ⟨coeff, line1D h0 u, untranslateState digest (line1D h0 u), c⟩

/-- **Positive 2-Block Breakthrough Bridge (`line1D_bridge3_separable`)**:
Parameterizing Block 2's `H1` along the 1D chaining line `line1D h0 u` preserves **EXACT 4-of-4
additive separation** across ALL FOUR equations `(E16..E19)` with `u` absorbed 100% into `LEFT`
(`128`-bit `LEFT(u, a1, a2, a3)` × `192`-bit `RIGHT(a6..a12)`):
- `RIGHT` (`W[9..18]` and `W[19](u=0)`) is 100% independent of `u`;
- `a20(u) = a20(0) - u` enters `W[19]` strictly linearly as `-u`, absorbed cleanly into `LEFT`! -/
theorem line1D_bridge3_separable (coeff : Nat → Word) (h0 digest : State) (c u : Word)
    (L : Bridge3Left) (R : Bridge3Right) (i : Nat) (h16 : 16 ≤ i) (h19 : i ≤ 19) :
    let b0 := bridge3OnLine coeff h0 digest c 0#32
    let bu := bridge3OnLine coeff h0 digest c u
    bu.localRes L R i =
      (bu.leftPart i L - if i = 19 then u else 0#32) + b0.rightPart i R := by
  intro b0 bu
  have hsep := bu.localRes_separable L R i h16 h19
  rw [hsep]
  have hht := (line1D_history_invariance h0 digest u).2
  have hht0 : historyOf (untranslateState digest (line1D h0 0#32)) =
      historyOf (untranslateState digest h0) := by
    simpa only [BitVec.sub_zero] using (line1D_history_invariance h0 digest 0#32).2
  have hobs_ge10 : ∀ M : Bridge3Left, ∀ k, 10 ≤ k → k ≤ 26 →
      bu.obs M R k = b0.obs M R k := by
    intro M k hk1 hk2
    have hcases : k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨
        k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change (historyOf (untranslateState digest (line1D h0 u))).x7 =
        (historyOf (untranslateState digest (line1D h0 0#32))).x7
      rw [hht, hht0]
    · change (historyOf (untranslateState digest (line1D h0 u))).x6 =
        (historyOf (untranslateState digest (line1D h0 0#32))).x6
      rw [hht, hht0]
    · change (historyOf (untranslateState digest (line1D h0 u))).x5 =
        (historyOf (untranslateState digest (line1D h0 0#32))).x5
      rw [hht, hht0]
    · change (historyOf (untranslateState digest (line1D h0 u))).x4 =
        (historyOf (untranslateState digest (line1D h0 0#32))).x4
      rw [hht, hht0]
    · change (historyOf (untranslateState digest (line1D h0 u))).x3 =
        (historyOf (untranslateState digest (line1D h0 0#32))).x3
      rw [hht, hht0]
    · change (historyOf (untranslateState digest (line1D h0 u))).x2 =
        (historyOf (untranslateState digest (line1D h0 0#32))).x2
      rw [hht, hht0]
    · change (historyOf (untranslateState digest (line1D h0 u))).x1 =
        (historyOf (untranslateState digest (line1D h0 0#32))).x1
      rw [hht, hht0]
  have hw_10_18 : ∀ M : Bridge3Left, ∀ j, 10 ≤ j → j ≤ 18 → bu.w M R j = b0.w M R j := by
    intro M j hj1 hj2
    unfold Bridge3_20.w Bridge3_20.historyAt
    simp (disch := omega) only [hobs_ge10 M]
    rfl
  have hw19 : ∀ M : Bridge3Left, bu.w M R 19 = b0.w M R 19 - u := by
    intro M
    unfold Bridge3_20.w Bridge3_20.historyAt
    have hhist : (⟨bu.obs M R 26, bu.obs M R 25, bu.obs M R 24, bu.obs M R 23,
        bu.obs M R 22, bu.obs M R 21, bu.obs M R 20, bu.obs M R 19⟩ : History) =
        ⟨b0.obs M R 26, b0.obs M R 25, b0.obs M R 24, b0.obs M R 23,
        b0.obs M R 22, b0.obs M R 21, b0.obs M R 20, b0.obs M R 19⟩ := by
      simp (disch := omega) only [hobs_ge10 M]
    have hnxt : bu.obs M R 27 = b0.obs M R 27 - u := by
      change (historyOf (untranslateState digest (line1D h0 u))).x0 =
        (historyOf (untranslateState digest (line1D h0 0#32))).x0 - u
      rw [hht, hht0]
    rw [hhist, hnxt]
    change impliedWord (coeff 19) _ (b0.obs M R 27 - u) = impliedWord (coeff 19) _ (b0.obs M R 27) - u
    simp only [impliedWord, BitVec.sub_eq_add_neg]; ac_rfl
  have hw9R : bu.w9Right R = b0.w9Right R := rfl
  have hR : bu.rightPart i R = b0.rightPart i R - (if i = 19 then u else 0#32) := by
    have hcases : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · have hne : ¬ ((16 : Nat) = 19) := by decide
      rw [ite_eq_right hne, BitVec.sub_zero]
      change bu.w _ R 16 - (smallSigma1 (bu.w _ R 14) + bu.w9Right R) =
        b0.w _ R 16 - (smallSigma1 (b0.w _ R 14) + b0.w9Right R)
      rw [hw_10_18 _ 16 (by omega) (by omega), hw_10_18 _ 14 (by omega) (by omega), hw9R]
    · have hne : ¬ ((17 : Nat) = 19) := by decide
      rw [ite_eq_right hne, BitVec.sub_zero]
      change bu.w _ R 17 - (smallSigma1 (bu.w _ R 15) + bu.w _ R 10) =
        b0.w _ R 17 - (smallSigma1 (b0.w _ R 15) + b0.w _ R 10)
      rw [hw_10_18 _ 17 (by omega) (by omega), hw_10_18 _ 15 (by omega) (by omega),
        hw_10_18 _ 10 (by omega) (by omega)]
    · have hne : ¬ ((18 : Nat) = 19) := by decide
      rw [ite_eq_right hne, BitVec.sub_zero]
      change bu.w _ R 18 - (smallSigma1 (bu.w _ R 16) + bu.w _ R 11) =
        b0.w _ R 18 - (smallSigma1 (b0.w _ R 16) + b0.w _ R 11)
      rw [hw_10_18 _ 18 (by omega) (by omega), hw_10_18 _ 16 (by omega) (by omega),
        hw_10_18 _ 11 (by omega) (by omega)]
    · rw [ite_eq_left rfl]
      change bu.w _ R 19 - (smallSigma1 (bu.w _ R 17) + bu.w _ R 12) =
        b0.w _ R 19 - (smallSigma1 (b0.w _ R 17) + b0.w _ R 12) - u
      rw [hw19 _, hw_10_18 _ 17 (by omega) (by omega), hw_10_18 _ 12 (by omega) (by omega)]
      simp only [BitVec.sub_eq_add_neg]; ac_rfl
  rw [hR]
  simp only [BitVec.sub_eq_add_neg]; ac_rfl

/-! ## Section 3: Universal Davies–Meyer 2-Block Obstructions Across All `2^256` Backgrounds -/

/-- Single-register `h` perturbation line `H1(u) = { h0 with h := h0.h + u }`. -/
def lineH (h0 : State) (u : Word) : State :=
  { h0 with h := h0.h + u }

/-- Exact 7-word history invariance of `lineH` on BOTH `initial_2` (`x7 := x7 + u`) and
`target_2 = digest - H1` (`x7 := x7 - u`). -/
theorem lineH_history_invariance (h0 digest : State) (u : Word) :
    let hi0 := historyOf h0
    let ht0 := historyOf (untranslateState digest h0)
    historyOf (lineH h0 u) = { hi0 with x7 := hi0.x7 + u } ∧
    historyOf (untranslateState digest (lineH h0 u)) = { ht0 with x7 := ht0.x7 - u } := by
  have hi (h d T : Word) : (h + u) - (d - T) = h - (d - T) + u := by
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  have ht (dh hh d T : Word) : (dh - (hh + u)) - (d - T) = (dh - hh) - (d - T) - u := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  constructor
  · simp only [historyOf, lineH, hi]
  · simp only [historyOf, untranslateState, lineH, ht]

/-- Helper: translating the argument of a function preserves `¬ IsConst` and `¬ IsModAffine`. -/
private theorem not_isConst_shift {f : Word → Word} (h : ¬ IsConst f) (c : Word) :
    ¬ IsConst (fun u => f (c + u)) := by
  intro hc
  apply h
  intro x y
  have hxy := hc (x - c) (y - c)
  dsimp only at hxy
  rwa [add_sub_cancel_left', add_sub_cancel_left'] at hxy

private theorem not_isModAffine_shift {f : Word → Word} (h : ¬ IsModAffine f) (c : Word) :
    ¬ IsModAffine (fun u => f (c + u)) := by
  intro ha
  apply h
  obtain ⟨α, hα⟩ := (StepLeanFirstImpliedWord.isModAffine_iff_exists_slope _).mp ha
  apply (StepLeanFirstImpliedWord.isModAffine_iff_exists_slope f).mpr
  refine ⟨α, fun z => ?_⟩
  have hz := hα (z - c)
  have h0 := hα (-c)
  dsimp only at hz h0
  rw [add_sub_cancel_left'] at hz
  rw [BitVec.add_right_neg] at h0
  have hdiff : f z - f 0#32 = α * (z - c) - α * (-c) := by
    rw [hz, h0]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc f (c + 0#32) + α * (z + -c) + (-f (c + 0#32) + -(α * -c))
        = (f (c + 0#32) + -f (c + 0#32)) + (α * (z + -c) + -(α * -c)) := by ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
  have hmul : α * (z - c) - α * (-c) = α * z := by
    rw [BitVec.sub_eq_add_neg, ← BitVec.mul_neg, BitVec.neg_neg, ← BitVec.mul_add,
      BitVec.sub_add_cancel]
  rw [hmul] at hdiff
  exact (BitVec.sub_eq_iff_eq_add.mp hdiff).trans (BitVec.add_comm _ _)

private theorem not_isConst_sub_shift {f : Word → Word} (h : ¬ IsConst f) (c : Word) :
    ¬ IsConst (fun u => f (c - u)) := by
  intro hc
  apply h
  intro x y
  have hxy := hc (c - x) (c - y)
  dsimp only at hxy
  rwa [sub_cancel_self_sub, sub_cancel_self_sub] at hxy

private theorem not_isModAffine_sub_shift {f : Word → Word} (h : ¬ IsModAffine f) (c : Word) :
    ¬ IsModAffine (fun u => f (c - u)) := by
  intro ha
  apply h
  obtain ⟨α, hα⟩ := (StepLeanFirstImpliedWord.isModAffine_iff_exists_slope _).mp ha
  apply (StepLeanFirstImpliedWord.isModAffine_iff_exists_slope f).mpr
  refine ⟨-α, fun z => ?_⟩
  have hz := hα (c - z)
  have h0 := hα c
  dsimp only at hz h0
  rw [sub_cancel_self_sub] at hz
  rw [BitVec.sub_self] at h0
  have hdiff : f z - f 0#32 = α * (c - z) - α * c := by
    rw [hz, h0]
    have hc (y A B : Word) : (y + A) - (y + B) = A - B := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      calc y + A + (-y + -B) = (y + -y) + (A + -B) := by ac_rfl
        _ = A + -B := by rw [BitVec.add_right_neg, BitVec.zero_add]
    exact hc (f (c - 0#32)) (α * (c - z)) (α * c)
  have hmul : α * (c - z) - α * c = (-α) * z := by
    rw [BitVec.mul_sub, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_mul]
    calc α * c + -(α * z) + -(α * c) = (α * c + -(α * c)) + -(α * z) := by ac_rfl
      _ = -(α * z) := by rw [BitVec.add_right_neg, BitVec.zero_add]
  rw [hmul] at hdiff
  exact (BitVec.sub_eq_iff_eq_add.mp hdiff).trans (BitVec.add_comm _ _)

/-- **Universal Davies–Meyer `line1D` (`Δ(a, e)`) Obstruction (All `2^256` `(h0, digest)`)**:
Varying `H1` along `line1D h0 u` shifts `a20` strictly linearly (`-u`, entering ONLY `W[19]`),
but Davies–Meyer simultaneously shifts `a0` by `+u`, which universally CANNOT be killed or made
mod-affine in `W[0]` (`d = 0`, in `E16`), `W[1]` (`d = 1`, in `E16, E17`), or `W[4]` (`d = 4`,
in `E19`). -/
theorem dm20_line1D_ae_universal_obstruction (coeff : Nat → Word) (h0 digest : State)
    (a1 a2 a3 a4 a5 : Word) :
    let w0u := fun u => impliedWord (coeff 0) (historyOf (line1D h0 u)) a1
    let w1u := fun u => impliedWord (coeff 1) (push (historyOf (line1D h0 u)) a1) a2
    let w4u := fun u => impliedWord (coeff 4)
      (push (push (push (push (historyOf (line1D h0 u)) a1) a2) a3) a4) a5
    (¬ IsConst w0u ∧ ¬ IsModAffine w0u) ∧
    (¬ IsConst w1u ∧ ¬ IsModAffine w1u) ∧
    (¬ IsConst w4u ∧ ¬ IsModAffine w4u) := by
  dsimp only
  let hi0 := historyOf h0
  let p1 := push hi0 a1
  let p4 := push (push (push p1 a2) a3) a4
  have h0_eq : (fun u => impliedWord (coeff 0) (historyOf (line1D h0 u)) a1) =
      fun u => sliceX0 (coeff 0) hi0 a1 (hi0.x0 + u) := by
    funext u; rw [(line1D_history_invariance h0 digest u).1]; rfl
  have h1_eq : (fun u => impliedWord (coeff 1) (push (historyOf (line1D h0 u)) a1) a2) =
      fun u => sliceX1 (coeff 1) p1 a2 (hi0.x0 + u) := by
    funext u; rw [(line1D_history_invariance h0 digest u).1]; rfl
  have h4_eq : (fun u => impliedWord (coeff 4)
      (push (push (push (push (historyOf (line1D h0 u)) a1) a2) a3) a4) a5) =
      fun u => sliceX4 (coeff 4) p4 a5 (hi0.x0 + u) := by
    funext u; rw [(line1D_history_invariance h0 digest u).1]; rfl
  rw [h0_eq, h1_eq, h4_eq]
  exact ⟨⟨not_isConst_shift (d0_nonConst (coeff 0) hi0 a1) hi0.x0,
          not_isModAffine_shift (d0_not_modAffine (coeff 0) hi0 a1) hi0.x0⟩,
         ⟨not_isConst_shift (d1_nonConst (coeff 1) p1 a2) hi0.x0,
          not_isModAffine_shift (d1_not_modAffine (coeff 1) p1 a2) hi0.x0⟩,
         ⟨not_isConst_shift (d4_nonConst (coeff 4) p4 a5) hi0.x0,
          not_isModAffine_shift (d4_not_modAffine (coeff 4) p4 a5) hi0.x0⟩⟩

/-- **Universal Davies–Meyer `lineH` (`Δh`) Obstruction (All `2^256` `(h0, digest)`)**:
Varying `H1` along `lineH h0 u` shifts `a_{-7}` strictly linearly (`+u`, entering ONLY `W[0]`),
but Davies–Meyer simultaneously shifts `a13` by `-u`, which universally CANNOT be killed or made
mod-affine in `W[14]` (`d = 1`, in `E16`) or `W[17]` (`d = 4`, in `E17`), and shifts `W[0]`
strictly linearly by `-u`. -/
theorem dm20_lineH_universal_obstruction (coeff : Nat → Word) (h0 digest : State)
    (a1 a7 a8 a9 a10 a11 a12 : Word) :
    let w0u := fun u => impliedWord (coeff 0) (historyOf (lineH h0 u)) a1
    let w14u := fun u =>
      let ht := historyOf (untranslateState digest (lineH h0 u))
      impliedWord (coeff 14) ⟨ht.x6, ht.x7, a12, a11, a10, a9, a8, a7⟩ ht.x5
    let w17u := fun u =>
      let ht := historyOf (untranslateState digest (lineH h0 u))
      impliedWord (coeff 17) ⟨ht.x3, ht.x4, ht.x5, ht.x6, ht.x7, a12, a11, a10⟩ ht.x2
    (∀ u, w0u u = w0u 0#32 - u) ∧
    (¬ IsConst w14u ∧ ¬ IsModAffine w14u) ∧
    (¬ IsConst w17u ∧ ¬ IsModAffine w17u) := by
  dsimp only
  let ht0 := historyOf (untranslateState digest h0)
  let h14Base : History := ⟨ht0.x6, ht0.x7, a12, a11, a10, a9, a8, a7⟩
  let h17Base : History := ⟨ht0.x3, ht0.x4, ht0.x5, ht0.x6, ht0.x7, a12, a11, a10⟩
  have hw0 : ∀ u, impliedWord (coeff 0) (historyOf (lineH h0 u)) a1 =
      impliedWord (coeff 0) (historyOf (lineH h0 0#32)) a1 - u := by
    intro u
    have h1 := (lineH_history_invariance h0 digest u).1
    have h0' : historyOf (lineH h0 0#32) = historyOf h0 := by
      simpa only [BitVec.add_zero] using (lineH_history_invariance h0 digest 0#32).1
    rw [h1, h0']
    have hbase := impliedWord_oldest (coeff 0) { historyOf h0 with x7 := 0#32 } a1 ((historyOf h0).x7 + u)
    have hbase0 := impliedWord_oldest (coeff 0) { historyOf h0 with x7 := 0#32 } a1 (historyOf h0).x7
    have hEq1 : { historyOf h0 with x7 := (historyOf h0).x7 + u } =
        { ({ historyOf h0 with x7 := 0#32 } : History) with x7 := (historyOf h0).x7 + u } := rfl
    have hEq0 : historyOf h0 =
        { ({ historyOf h0 with x7 := 0#32 } : History) with x7 := (historyOf h0).x7 } := rfl
    rw [hEq1, hbase, hEq0, hbase0]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have h14_eq : (fun u =>
      let ht := historyOf (untranslateState digest (lineH h0 u))
      impliedWord (coeff 14) ⟨ht.x6, ht.x7, a12, a11, a10, a9, a8, a7⟩ ht.x5) =
      fun u => sliceX1 (coeff 14) h14Base ht0.x5 (ht0.x7 - u) := by
    funext u; rw [(lineH_history_invariance h0 digest u).2]; rfl
  have h17_eq : (fun u =>
      let ht := historyOf (untranslateState digest (lineH h0 u))
      impliedWord (coeff 17) ⟨ht.x3, ht.x4, ht.x5, ht.x6, ht.x7, a12, a11, a10⟩ ht.x2) =
      fun u => sliceX4 (coeff 17) h17Base ht0.x2 (ht0.x7 - u) := by
    funext u; rw [(lineH_history_invariance h0 digest u).2]; rfl
  rw [h14_eq, h17_eq]
  exact ⟨hw0,
    ⟨not_isConst_sub_shift (d1_nonConst (coeff 14) h14Base ht0.x5) ht0.x7,
     not_isModAffine_sub_shift (d1_not_modAffine (coeff 14) h14Base ht0.x5) ht0.x7⟩,
    ⟨not_isConst_sub_shift (d4_nonConst (coeff 17) h17Base ht0.x2) ht0.x7,
     not_isModAffine_sub_shift (d4_not_modAffine (coeff 17) h17Base ht0.x2) ht0.x7⟩⟩

/-- Coordinate accessor `0..7` on `History`. -/
def histCoord (h : History) : Fin 8 → Word
  | ⟨0, _⟩ => h.x0 | ⟨1, _⟩ => h.x1 | ⟨2, _⟩ => h.x2 | ⟨3, _⟩ => h.x3
  | ⟨4, _⟩ => h.x4 | ⟨5, _⟩ => h.x5 | ⟨6, _⟩ => h.x6 | ⟨7, _⟩ => h.x7

/-- Whether a simultaneous history change at coordinate `r : Fin 8` (i.e. `a_{-r}` in `initial_2`
AND `a_{20 - r}` in `target_2`) enters at least one schedule word of equation `eq ∈ {16..19}`. -/
def coordHitsEqDM20 (r : Fin 8) (eq : Nat) : Bool :=
  (eqWords eq).any (fun j =>
    let dInit : Int := (j : Int) - (-(r.val : Int))
    let dTgt : Int := (j : Int) - ((20 - r.val : Nat) : Int)
    (-1 ≤ dInit && dInit ≤ 7) || (-1 ≤ dTgt && dTgt ≤ 7))

private theorem coordHitsEqDM20_all :
    ∀ r : Fin 8, coordHitsEqDM20 r 16 = true ∧ coordHitsEqDM20 r 17 = true ∧
      coordHitsEqDM20 r 18 = true ∧ coordHitsEqDM20 r 19 = true := by
  decide

private theorem sub_ne_of_ne (d x y : Word) (hne : x ≠ y) : d - x ≠ d - y := by
  intro heq
  apply hne
  have h1 := congrArg (fun z => d - z) heq
  rwa [sub_cancel_self_sub, sub_cancel_self_sub] at h1

private theorem sub_const_ne (x y c : Word) (hne : x ≠ y) : x - c ≠ y - c := by
  intro heq
  apply hne
  have h1 := congrArg (· + c) heq
  simpa only [BitVec.sub_add_cancel] using h1

/-- **Universal All-`2^256` Davies–Meyer Perturbation Diffusion Theorem**:
For EVERY `digest : State` and EVERY pair of distinct chaining states `h1 ≠ h1'` (covering all
`2^256 - 1` nonzero perturbations, arbitrary multi-register directions included!), there exists a
coordinate `r : Fin 8` where BOTH `historyOf h1` AND `historyOf (digest - h1)` strictly change,
and that simultaneous `(a_{-r}, a_{20 - r})` perturbation enters ALL FOUR equations
`{E16, E17, E18, E19}` of Block 2. -/
theorem dm20_any_nonzero_h1_perturbation_hits_all4 (digest h1 h1' : State) (hne : h1 ≠ h1') :
    ∃ r : Fin 8,
      histCoord (historyOf h1) r ≠ histCoord (historyOf h1') r ∧
      histCoord (historyOf (untranslateState digest h1)) r ≠
        histCoord (historyOf (untranslateState digest h1')) r ∧
      (∀ eq, 16 ≤ eq → eq ≤ 19 → coordHitsEqDM20 r eq = true) := by
  have hall (r : Fin 8) : ∀ eq, 16 ≤ eq → eq ≤ 19 → coordHitsEqDM20 r eq = true := by
    intro eq h16 h19
    have hc := coordHitsEqDM20_all r
    rcases (show eq = 16 ∨ eq = 17 ∨ eq = 18 ∨ eq = 19 by omega) with rfl | rfl | rfl | rfl
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2.1
    · exact hc.2.2.2
  by_cases ha : h1.a = h1'.a
  · by_cases hb : h1.b = h1'.b
    · by_cases hc : h1.c = h1'.c
      · by_cases hd : h1.d = h1'.d
        · by_cases he : h1.e = h1'.e
          · by_cases hf : h1.f = h1'.f
            · by_cases hg : h1.g = h1'.g
              · have hh : h1.h ≠ h1'.h := by
                  intro hh; apply hne; cases h1; cases h1'; simp_all only
                refine ⟨⟨7, by decide⟩, ?_, ?_, hall _⟩
                · simp only [histCoord, historyOf, ha, hb, hc, hd, he, hf, hg]
                  exact sub_const_ne h1.h h1'.h _ hh
                · simp only [histCoord, historyOf, untranslateState, ha, hb, hc, hd, he, hf, hg]
                  exact sub_const_ne (digest.h - h1.h) (digest.h - h1'.h) _
                    (sub_ne_of_ne digest.h h1.h h1'.h hh)
              · refine ⟨⟨6, by decide⟩, ?_, ?_, hall _⟩
                · simp only [histCoord, historyOf, ha, hb, hc, hd, he, hf]
                  exact sub_const_ne h1.g h1'.g _ hg
                · simp only [histCoord, historyOf, untranslateState, ha, hb, hc, hd, he, hf]
                  exact sub_const_ne (digest.g - h1.g) (digest.g - h1'.g) _
                    (sub_ne_of_ne digest.g h1.g h1'.g hg)
            · refine ⟨⟨5, by decide⟩, ?_, ?_, hall _⟩
              · simp only [histCoord, historyOf, ha, hb, hc, hd, he]
                exact sub_const_ne h1.f h1'.f _ hf
              · simp only [histCoord, historyOf, untranslateState, ha, hb, hc, hd, he]
                exact sub_const_ne (digest.f - h1.f) (digest.f - h1'.f) _
                  (sub_ne_of_ne digest.f h1.f h1'.f hf)
          · refine ⟨⟨4, by decide⟩, ?_, ?_, hall _⟩
            · simp only [histCoord, historyOf, ha, hb, hc, hd]
              exact sub_const_ne h1.e h1'.e _ he
            · simp only [histCoord, historyOf, untranslateState, ha, hb, hc, hd]
              exact sub_const_ne (digest.e - h1.e) (digest.e - h1'.e) _
                (sub_ne_of_ne digest.e h1.e h1'.e he)
        · exact ⟨⟨3, by decide⟩, hd, sub_ne_of_ne digest.d h1.d h1'.d hd, hall _⟩
      · exact ⟨⟨2, by decide⟩, hc, sub_ne_of_ne digest.c h1.c h1'.c hc, hall _⟩
    · exact ⟨⟨1, by decide⟩, hb, sub_ne_of_ne digest.b h1.b h1'.b hb, hall _⟩
  · exact ⟨⟨0, by decide⟩, ha, sub_ne_of_ne digest.a h1.a h1'.a ha, hall _⟩

/-- The 7 distinct variable-pair shapes `(p, q)` in `obs` indexing covering all 9 cross-word
cancellation laws from `StepLeanFirstFullEq` (at equation `i ∈ {16..19}`), projected onto
`Fin 20` on the Davies–Meyer cyclic circle (`a_k = obs (k + 7)`). -/
def dm20CrosswordPair (law : Fin 7) (i : Fin 4) : Nat × Nat :=
  let eq := i.val + 16
  match law.val with
  | 0 => ((eq - 11) % 20, eq % 20)        -- Law 1: (i-4, i-13) -> a_{i-11}, a_{i-20}
  | 1 => ((eq - 7) % 20, eq % 20)         -- Law 2: (i, i+7) -> a_{i-7}, a_i
  | 2 => ((eq - 11) % 20, (eq + 19) % 20) -- Law 3: (i-4, i-14) -> a_{i-11}, a_{i-21}
  | 3 => ((eq - 15) % 20, (eq + 18) % 20) -- Law 4: (i-8, i-15) -> a_{i-15}, a_{i-22}
  | 4 => ((eq - 6) % 20, (eq + 18) % 20)  -- Law 5: (i+1, i-15) -> a_{i-6}, a_{i-22}
  | 5 => ((eq - 11) % 20, (eq - 5) % 20)  -- Fam A/B: (i-4, i+2) -> a_{i-11}, a_{i-5}
  | _ => ((eq - 6) % 20, (eq - 13) % 20)  -- Fam C / q0: (i+1, i-6) -> a_{i-6}, a_{i-13}

/-- Number of equations in `{E16..E19} \ {eq}` where BOTH variables of a cross-word pair are
killable on the 20-variable Davies–Meyer circle. -/
def dm20CrosswordOtherKills (law : Fin 7) (i : Fin 4) : Nat :=
  let (ap, aq) := dm20CrosswordPair law i
  let eq := i.val + 16
  ([16, 17, 18, 19].filter (fun e => e != eq && canKillVarInEqDM20 ap e && canKillVarInEqDM20 aq e)).length

/-- **DM20 All-9 Cross-Word Obstruction**: on the 20-variable Davies–Meyer circle `Fin 20`,
ZERO of the 9 cross-word cancellation laws at ANY equation `i ∈ {16..19}` can avoid breaking
`≥ 2` of the remaining 3 equations (`dm20CrosswordOtherKills ≤ 1`), and ALL 6 non-`q0` law
shapes (`law < 6`, covering Laws 1–5 and Families A–B) break ALL 3 remaining equations (`= 0`)! -/
theorem dm20_crossword_all9_break_remaining :
    (∀ law : Fin 7, ∀ i : Fin 4, dm20CrosswordOtherKills law i ≤ 1) ∧
    (∀ law : Fin 6, ∀ i : Fin 4, dm20CrosswordOtherKills ⟨law.val, by omega⟩ i = 0) := by
  decide

/-! ## Section 4: Shared-Slice Birthday MITM Budget & R=19 `a12`-Free Triangularity Obstruction -/

/-- **Shared-Slice Birthday MITM Tradeoff**: colliding on `d` uncontrolled bits of `H1` with
per-hit costs `2^c1` (Block 1) and `2^c2` (Block 2) requires `n1 + n2 ≥ d` (`N1 * N2 ≥ 2^d`),
so the minimax log-cost `max(n1 + c1, n2 + c2)` is strictly `< 32` only if `c1 + c2 + d < 64`. -/
theorem twoBlock_slice_mitm_budget (c1 c2 d n1 n2 : Nat)
    (hcoll : d ≤ n1 + n2) (h1 : n1 + c1 < 32) (h2 : n2 + c2 < 32) :
    c1 + c2 + d < 64 := by
  omega

/-- Corollary 1: `Step18LinearSolver`'s 160-bit slice (`d = 96` uncontrolled bits) CANNOT beat
`2^32` by shared-slice birthday MITM even if BOTH blocks cost `O(1)` (`c1 = c2 = 0`). -/
theorem twoBlock_step18_slice_cannot_beat_2p32 (c1 c2 n1 n2 : Nat)
    (hcoll : 96 ≤ n1 + n2) : ¬ (n1 + c1 < 32 ∧ n2 + c2 < 32) := by
  rintro ⟨h1, h2⟩
  have := twoBlock_slice_mitm_budget c1 c2 96 n1 n2 hcoll h1 h2
  omega

/-- Corollary 2: `S19`'s 224-bit slice (`d = 32` uncontrolled bits) beats `2^32` by birthday MITM
only if `c1 + c2 < 32` (e.g., with `Step19TriangularFold` `c1 = 23`, requires `c2 < 9`). -/
theorem twoBlock_s19_slice_requires_sum_lt_32 (c1 c2 n1 n2 : Nat)
    (hcoll : 32 ≤ n1 + n2) (h1 : n1 + c1 < 32) (h2 : n2 + c2 < 32) :
    c1 + c2 < 32 := by
  have := twoBlock_slice_mitm_budget c1 c2 32 n1 n2 hcoll h1 h2
  omega

/-- Whether variable `a_k` enters equation `E_i` ONLY at linear/`q0`-friendly offsets
`d ∈ {-1, 3, 5, 6, 7}` (no nonlinear `d ∈ {0, 1, 2, 4}`). -/
def isLinearOrQ0InEq (k i : Nat) : Bool :=
  (eqWords i).all (fun j =>
    let d : Int := (j : Int) - (k : Int)
    if -1 ≤ d && d ≤ 7 then (d == -1 || d == 3 || d == 5 || d == 6 || d == 7) else true)

private def isLinearQ0TriangularR19 (e0 e1 e2 : Fin 3) (v1 v2 : Fin 12) : Bool :=
  (e0 != e1) && (e0 != e2) && (e1 != e2) && (v1 != v2) &&
  canKillVarInEq (v1.val + 1) (e0.val + 16) &&
  canKillVarInEq (v2.val + 1) (e0.val + 16) &&
  canKillVarInEq (v2.val + 1) (e1.val + 16) &&
  isLinearOrQ0InEq (v1.val + 1) (e1.val + 16) &&
  isLinearOrQ0InEq (v2.val + 1) (e2.val + 16)

private theorem r19_freeA12_chain_check :
    ∀ e0 e1 e2 : Fin 3, ∀ v1 v2 : Fin 12,
      isLinearQ0TriangularR19 e0 e1 e2 v1 v2 = true →
      (e0.val + 16 == 16 && e1.val + 16 == 17 && e2.val + 16 == 18 &&
       v1.val + 1 == 3 && v2.val + 1 == 4) = true := by
  decide

/-- **R=19 `a12`-Free (`S19.{a..g}`) 3-of-3 Triangularity Classification**:
Across ALL 6 permutations of `{E16, E17, E18}` and ALL 12 free variables `a1..a12`, the ONLY
single-word 3-of-3 triangular chain whose 2nd and 3rd steps avoid nonlinear `d ∈ {0, 1, 2, 4}`
is `(e0, e1, e2) = (16, 17, 18)` with `(v1, v2) = (a3, a4)`. -/
theorem r19_freeA12_unique_linear_q0_chain (e0 e1 e2 : Fin 3) (v1 v2 : Fin 12)
    (he01 : e0 ≠ e1) (he02 : e0 ≠ e2) (he12 : e1 ≠ e2) (hv12 : v1 ≠ v2)
    (hk10 : canKillVarInEq (v1.val + 1) (e0.val + 16) = true)
    (hk20 : canKillVarInEq (v2.val + 1) (e0.val + 16) = true)
    (hk21 : canKillVarInEq (v2.val + 1) (e1.val + 16) = true)
    (hl1 : isLinearOrQ0InEq (v1.val + 1) (e1.val + 16) = true)
    (hl2 : isLinearOrQ0InEq (v2.val + 1) (e2.val + 16) = true) :
    e0.val + 16 = 16 ∧ e1.val + 16 = 17 ∧ e2.val + 16 = 18 ∧
    v1.val + 1 = 3 ∧ v2.val + 1 = 4 := by
  have hb : isLinearQ0TriangularR19 e0 e1 e2 v1 v2 = true := by
    simp only [isLinearQ0TriangularR19, bne_iff_ne, ne_eq, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨he01, he02⟩, he12⟩, hv12⟩, hk10⟩, hk20⟩, hk21⟩, hl1⟩, hl2⟩
  have h := r19_freeA12_chain_check e0 e1 e2 v1 v2 hb
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- **Universal `a3 = a5` Pin Obstruction Killing the Unique `(a3, a4)` R=19 Chain**:
Killing `a4` at `d = 5` in `W[9]` requires `a4` to cancel out of `h9 = a2 + (a6 - T2(a5, a4, a3))`
when `e9 = 0` (`f9` killed in `Ch`, `a6 = a5` killing `a4` in `g9`); directly on `majority`,
`majority a5 a4 a3` is independent of `a4` IF AND ONLY IF `a3 = a5` — pinning `a3` and
destroying its freedom to solve `E17`! -/
theorem r19_kill_a4_w9_pins_a3 (a3 a5 : Word) :
    (∀ a4 : Word, majority a5 a4 a3 = majority a5 0#32 a3) ↔ a3 = a5 := by
  constructor
  · intro h
    have h1 := h 0xffffffff#32
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hb := congrArg (fun w : Word => w.getLsbD i) h1
    have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
    simp only [majority, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_allOnes,
      BitVec.getLsbD_zero, hi, decide_true, Bool.and_true, Bool.true_and, Bool.and_false,
      Bool.false_and, Bool.xor_false, Bool.false_xor] at hb
    cases ha3 : a3.getLsbD i <;> cases ha5 : a5.getLsbD i <;> simp [ha3, ha5] at hb ⊢
  · rintro rfl a4
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases a3.getLsbD i <;> cases a4.getLsbD i <;> rfl

/-! ## Section 5: Exact FIPS 180-4 2-Block Padding Audit (`56..63B` & `119B`) -/

/-- **56..63-Byte Two-Block Padding Constant-Block2 Theorem**:
For every message of `56 ≤ n ≤ 63` bytes under exact FIPS 180-4 `SHA256TwoBlockPadding.pad`,
Block 2 has ALL 16 words fixed (`W[0..14] = 0`, `W[15] = 8 * n`), leaving 0 free message bits
in Block 2. -/
theorem twoBlock_pad56_63_block2_fixed {n : Nat} (m : Vector (BitVec 8) n)
    (hlen : 56 ≤ n ∧ n ≤ 63) (i : Fin 64) :
    SwanBlockModel.blockByte (SHA256TwoBlockPadding.pad m hlen).2 i =
      if i.val < 56 then 0#8 else (BitVec.ofNat 64 (8 * n)).extractLsb' (8 * (63 - i.val)) 8 :=
  (SHA256TwoBlockPadding.pad_byte_eq_nist m hlen i).2

/-- **Constructive 119-Byte 2-Block Forward-Padding Configuration (`MD119Config20`)**:
Given `(coeff, digest, c, a10, a13, a14, w16, w17, w18, w19)` and exact FIPS 180-4 length
`bitLen` (e.g. `952 = 119 * 8`), steps forward rounds `14..19` with `W[14] = 0`, `W[15] = bitLen`,
and free `w16..w19` to obtain `s20`, and sets `H1 := digest - s20` (exact Davies–Meyer!). -/
structure MD119Config20 where
  coeff : Nat → Word
  digest : State
  bitLen : Word
  c : Word
  a10 : Word
  a13 : Word
  a14 : Word
  w16 : Word
  w17 : Word
  w18 : Word
  w19 : Word

namespace MD119Config20

def a9 (cfg : MD119Config20) : Word := a9Free cfg.c
def a11 (cfg : MD119Config20) : Word := a11Free cfg.c cfg.a10
def a12 (cfg : MD119Config20) : Word := a12LinearA6 cfg.c cfg.a10

def h14 (cfg : MD119Config20) : History :=
  ⟨cfg.a14, cfg.a13, cfg.a12, cfg.a11, cfg.a10, cfg.a9, cfg.c, cfg.c⟩

private def adv (k w : Word) (h : History) : History :=
  push h (nextA k w h)

def h15 (cfg : MD119Config20) : History := adv (cfg.coeff 14) 0#32 cfg.h14
def h16 (cfg : MD119Config20) : History := adv (cfg.coeff 15) cfg.bitLen cfg.h15
def h17 (cfg : MD119Config20) : History := adv (cfg.coeff 16) cfg.w16 cfg.h16
def h18 (cfg : MD119Config20) : History := adv (cfg.coeff 17) cfg.w17 cfg.h17
def h19 (cfg : MD119Config20) : History := adv (cfg.coeff 18) cfg.w18 cfg.h18
def h20 (cfg : MD119Config20) : History := adv (cfg.coeff 19) cfg.w19 cfg.h19

def s20 (cfg : MD119Config20) : State := stateOf cfg.h20

/-- Exact Davies–Meyer chaining value `H1 = digest - s20`. -/
def h1 (cfg : MD119Config20) : State := untranslateState cfg.digest cfg.s20

/-- The resulting `LinearA6_20` configuration for Block 2 (`initial = H1`, `target = s20`). -/
def toLinearA6 (cfg : MD119Config20) : LinearA6_20 :=
  ⟨cfg.coeff, cfg.h1, cfg.s20, cfg.c, cfg.a10⟩

/-- Exact baseline `W[13]` at `a6 = 0` (independent of `(a1, a2, a4)`). -/
def w13Base (cfg : MD119Config20) : Word :=
  impliedWord (cfg.coeff 13) ⟨cfg.a13, cfg.a12, cfg.a11, cfg.a10, cfg.a9, cfg.c, cfg.c, 0#32⟩ cfg.a14

private theorem h20_historyOf (cfg : MD119Config20) : historyOf cfg.s20 = cfg.h20 :=
  historyOf_stateOf cfg.h20

private theorem histAt_13 (cfg : MD119Config20) (a1 a2 a4 a6 : Word) :
    cfg.toLinearA6.historyAt a1 a2 a4 a6 13 =
      ⟨cfg.a13, cfg.a12, cfg.a11, cfg.a10, cfg.a9, cfg.c, cfg.c, a6⟩ := by
  change (⟨(historyOf cfg.s20).x7, cfg.a12, cfg.a11, cfg.a10, cfg.a9, cfg.c, cfg.c, a6⟩ : History) = _
  rw [cfg.h20_historyOf]; rfl

private theorem histAt_14 (cfg : MD119Config20) (a1 a2 a4 a6 : Word) :
    cfg.toLinearA6.historyAt a1 a2 a4 a6 14 = cfg.h14 := by
  change (⟨(historyOf cfg.s20).x6, (historyOf cfg.s20).x7,
    cfg.a12, cfg.a11, cfg.a10, cfg.a9, cfg.c, cfg.c⟩ : History) = cfg.h14
  rw [cfg.h20_historyOf]; rfl

private theorem histAt_15 (cfg : MD119Config20) (a1 a2 a4 a6 : Word) :
    cfg.toLinearA6.historyAt a1 a2 a4 a6 15 = cfg.h15 := by
  change (⟨(historyOf cfg.s20).x5, (historyOf cfg.s20).x6, (historyOf cfg.s20).x7,
    cfg.a12, cfg.a11, cfg.a10, cfg.a9, cfg.c⟩ : History) = cfg.h15
  rw [cfg.h20_historyOf]; rfl

end MD119Config20

/-- **Zero-Cost 64-Bit Forward Padding on 119-Byte 2-Block Round 20**:
For EVERY `(a1, a2, a4, a6)`, `cfg.toLinearA6.seedBlock a1 a2 a4 a6` automatically satisfies
`W[14] = 0` AND `W[15] = cfg.bitLen` (eliminating 64 of the 72 FIPS 180-4 padding bits at ZERO
search cost — a `2^64×` gain over naive fixed-`H1` Block 2). -/
theorem twoBlock_md119_forward_pad64_free (cfg : MD119Config20) (a1 a2 a4 a6 : Word) :
    let blk := cfg.toLinearA6.seedBlock a1 a2 a4 a6
    blk[14] = 0#32 ∧ blk[15] = cfg.bitLen := by
  simp only [LinearA6_20.seedBlock, Vector.getElem_ofFn, LinearA6_20.w]
  constructor
  · rw [cfg.histAt_14 a1 a2 a4 a6]
    change impliedWord (cfg.coeff 14) cfg.h14 (historyOf cfg.s20).x5 = 0#32
    rw [cfg.h20_historyOf]
    exact impliedWord_nextA (cfg.coeff 14) 0#32 cfg.h14
  · rw [cfg.histAt_15 a1 a2 a4 a6]
    change impliedWord (cfg.coeff 15) cfg.h15 (historyOf cfg.s20).x4 = cfg.bitLen
    rw [cfg.h20_historyOf]
    exact impliedWord_nextA (cfg.coeff 15) cfg.bitLen cfg.h15

/-- **Exact Linear Coupling of `W[13]` (`0x80` Padding Byte) to the Unique 3-Eq Pivot `a6`**:
On `MD119Config20`, `blk[13] = cfg.w13Base - a6` strictly linearly for ALL `(a1, a2, a4, a6)`. -/
theorem twoBlock_md119_w13_linear_a6 (cfg : MD119Config20) (a1 a2 a4 a6 : Word) :
    (cfg.toLinearA6.seedBlock a1 a2 a4 a6)[13] = cfg.w13Base - a6 := by
  simp only [LinearA6_20.seedBlock, Vector.getElem_ofFn, LinearA6_20.w]
  rw [cfg.histAt_13 a1 a2 a4 a6]
  change impliedWord (cfg.coeff 13) ⟨cfg.a13, cfg.a12, cfg.a11, cfg.a10, cfg.a9, cfg.c, cfg.c, a6⟩
    (historyOf cfg.s20).x6 = cfg.w13Base - a6
  rw [cfg.h20_historyOf]
  exact impliedWord_oldest (cfg.coeff 13)
    ⟨cfg.a13, cfg.a12, cfg.a11, cfg.a10, cfg.a9, cfg.c, cfg.c, 0#32⟩ cfg.a14 a6

/-- **Complete 119-Byte 2-Block MD-Padded Round-20 Block-2 Equivalence**:
For any `MD119Config20`, Block 2 hits `cfg.digest` from `cfg.h1` WITH full FIPS 180-4 padding
(`blk[13].setWidth 8 = 0x80 ∧ blk[14] = 0 ∧ blk[15] = cfg.bitLen`) IF AND ONLY IF:
`q0(a2)` (`E16 = 0`), `q0(a4)` (`E18 = 0`), `a6 = solveA6` (`E19 = 0`), `E17 = 0`, AND the
8-bit pivot check `(cfg.w13Base + localRes 19(a6 = 0)).setWidth 8 = 0x80` (`2^40` total on Block 2). -/
theorem twoBlock_md119_pad_iff (cfg : MD119Config20) (a1 a2 a4 a6 : Word) :
    let s := cfg.toLinearA6
    let blk := s.seedBlock a1 a2 a4 a6
    ((∀ i, i < 20 → word blk i = s.w a1 a2 a4 a6 i) ∧
     compress20 cfg.coeff cfg.h1 blk = cfg.digest ∧
     blk[13].setWidth 8 = 0x80#8 ∧ blk[14] = 0#32 ∧ blk[15] = cfg.bitLen) ↔
      sigma0Difference (a2 + s.b1 a1) = s.rhs16 a1 ∧
      sigma0Difference (a4 + s.b3 a1 a2) = s.rhs18 a1 a2 ∧
      a6 = s.solveA6 a1 a2 a4 ∧
      s.localRes a1 a2 a4 (s.solveA6 a1 a2 a4) 17 = 0#32 ∧
      (cfg.w13Base + s.localRes a1 a2 a4 0#32 19).setWidth 8 = 0x80#8 := by
  dsimp only
  let s := cfg.toLinearA6
  let blk := s.seedBlock a1 a2 a4 a6
  have hpad64 := twoBlock_md119_forward_pad64_free cfg a1 a2 a4 a6
  have hw13 := twoBlock_md119_w13_linear_a6 cfg a1 a2 a4 a6
  have hcomp : compress20 cfg.coeff cfg.h1 blk = cfg.digest ↔
      state (word blk) cfg.coeff cfg.h1 20 = cfg.s20 := by
    rw [compress20, translate_eq_iff]
    have huntr : untranslateState cfg.digest cfg.h1 = cfg.s20 := by
      simp only [MD119Config20.h1, untranslateState]
      cases cfg.digest; cases cfg.s20
      simp only [State.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact sub_cancel_self_sub _ _
    rw [huntr]
  rw [hcomp]
  have hiff := Step20CrossSigmaAndLinearA6.round20_linearA6_iff s a1 a2 a4 a6
  constructor
  · rintro ⟨hw, hst, h13, _, _⟩
    have ⟨h16, h18, ha6, h17⟩ := hiff.mp ⟨hw, hst⟩
    refine ⟨h16, h18, ha6, h17, ?_⟩
    rw [hw13, ha6, LinearA6_20.solveA6, BitVec.sub_neg] at h13
    exact h13
  · rintro ⟨h16, h18, ha6, h17, h13⟩
    have ⟨hw, hst⟩ := hiff.mpr ⟨h16, h18, ha6, h17⟩
    refine ⟨hw, hst, ?_, hpad64.1, hpad64.2⟩
    rw [hw13, ha6, LinearA6_20.solveA6, BitVec.sub_neg]
    exact h13

end WordRecurrences.StepLeanFirstR20TwoBlockO1
