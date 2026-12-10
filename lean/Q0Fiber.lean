import Hypotheses

namespace WordRecurrences.Schedule21

theorem q0FiberInjective (x y : Word) (h : sigma0Difference x = sigma0Difference y)
    (hbits : x &&& 0x200048ff = y &&& 0x200048ff) : x = y := by
  simp only [sigma0Difference, smallSigma0] at h
  bv_decide

theorem q0FiberCriticalBits (x y : Word) (h : sigma0Difference x = sigma0Difference y)
    (hbyte : x.setWidth 8 = y.setWidth 8)
    (hbits : x &&& 0x20004800 = y &&& 0x20004800) : x = y := by
  apply q0FiberInjective x y h
  bv_decide

#print axioms q0FiberInjective
#print axioms q0FiberCriticalBits

def q0FiberCode (x : Word) : BitVec 3 :=
  ((x >>> 11).setWidth 3 &&& 1) |||
  (((x >>> 14).setWidth 3 &&& 1) <<< 1) |||
  (((x >>> 29).setWidth 3 &&& 1) <<< 2)

theorem q0FiberCode_injective (x y : Word)
    (h : sigma0Difference x = sigma0Difference y)
    (hbyte : x.setWidth 8 = y.setWidth 8)
    (hcode : q0FiberCode x = q0FiberCode y) : x = y := by
  apply q0FiberCriticalBits x y h hbyte
  unfold q0FiberCode at hcode
  bv_decide

/-- Any list of distinct roots with the same low byte has at most eight entries. -/
theorem q0Fiber_length_le_eight (xs : List Word) (v : Word) (low : BitVec 8)
    (hnd : xs.Nodup)
    (hmem : ∀ x ∈ xs, sigma0Difference x = v ∧ x.setWidth 8 = low) : xs.length ≤ 8 := by
  have mapped : (xs.map (fun x => (q0FiberCode x).toNat)).Nodup := by
    apply List.pairwise_map.mpr
    apply hnd.imp_of_mem
    intro x y hx hy hxy heq
    apply hxy
    apply q0FiberCode_injective x y
    · exact (hmem x hx).1.trans (hmem y hy).1.symm
    · exact (hmem x hx).2.trans (hmem y hy).2.symm
    · exact BitVec.eq_of_toNat_eq heq
  have subset : xs.map (fun x => (q0FiberCode x).toNat) ⊆ List.range 8 := by
    intro n hn
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hn
    exact List.mem_range.mpr (q0FiberCode x).isLt
  simpa only [List.length_map, List.length_range] using mapped.length_le_of_subset subset

#print axioms q0Fiber_length_le_eight

def q0FullFiberCode (x : Word) : BitVec 11 :=
  (x.setWidth 11 &&& 0xff) ||| ((q0FiberCode x).setWidth 11 <<< 8)

theorem q0FullFiberCode_injective (x y : Word)
    (h : sigma0Difference x = sigma0Difference y)
    (hcode : q0FullFiberCode x = q0FullFiberCode y) : x = y := by
  apply q0FiberInjective x y h
  unfold q0FullFiberCode q0FiberCode at hcode
  bv_decide

/-- Any list of distinct roots of the same output has at most 2048 entries. -/
theorem q0Fiber_length_le_2048 (xs : List Word) (v : Word)
    (hnd : xs.Nodup) (hmem : ∀ x ∈ xs, sigma0Difference x = v) : xs.length ≤ 2048 := by
  have mapped : (xs.map (fun x => (q0FullFiberCode x).toNat)).Nodup := by
    apply List.pairwise_map.mpr
    apply hnd.imp_of_mem
    intro x y hx hy hxy heq
    apply hxy
    apply q0FullFiberCode_injective x y ((hmem x hx).trans (hmem y hy).symm)
    exact BitVec.eq_of_toNat_eq heq
  have subset : xs.map (fun x => (q0FullFiberCode x).toNat) ⊆ List.range 2048 := by
    intro n hn
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hn
    exact List.mem_range.mpr (q0FullFiberCode x).isLt
  simpa only [List.length_map, List.length_range] using mapped.length_le_of_subset subset

#print axioms q0Fiber_length_le_2048

private theorem recon_low (lo y : Word) : reconstructQ0 lo y &&& 0xffff = lo &&& 0xffff := by
  unfold reconstructQ0 q0High
  bv_decide


private theorem recon_index (n : Nat) (hn : n < 256) (low : BitVec 8) (y : Word) :
    let lo := ((BitVec.ofNat 32 n) <<< 8) ||| low.setWidth 32
    ((reconstructQ0 lo y >>> 8).setWidth 8).toNat = n := by
  dsimp only
  have h := recon_low (((BitVec.ofNat 32 n) <<< 8) ||| low.setWidth 32) y
  have hb : ((reconstructQ0 (((BitVec.ofNat 32 n) <<< 8) ||| low.setWidth 32) y >>> 8).setWidth 8) =
      (BitVec.ofNat 32 n).setWidth 8 := by
    bv_decide
  rw [hb]
  simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega)]

theorem q0SolutionsLowByte_nodup (y : Word) (low : BitVec 8) :
    (q0SolutionsLowByte y low).Nodup := by
  unfold q0SolutionsLowByte
  apply List.pairwise_filterMap.mpr
  apply (List.nodup_range (n := 256)).imp_of_mem
  intro n m hn hm hne x hx z hz
  have hn' : n < 256 := List.mem_range.mp hn
  have hm' : m < 256 := List.mem_range.mp hm
  have hnot : reconstructQ0 (((BitVec.ofNat 32 n) <<< 8) ||| low.setWidth 32) y ≠
      reconstructQ0 (((BitVec.ofNat 32 m) <<< 8) ||| low.setWidth 32) y := by
    intro heq
    have hc := congrArg (fun x : Word => ((x >>> 8).setWidth 8).toNat) heq
    rw [recon_index n hn' low y, recon_index m hm' low y] at hc
    exact hne hc
  dsimp only at hx hz
  split at hx
  next _ =>
    simp only [Option.some.injEq] at hx
    split at hz
    next _ =>
      simp only [Option.some.injEq] at hz
      intro heq
      apply hnot
      rw [hx, hz, heq]
    next _ => contradiction
  next _ => contradiction

/-- Each enumerated word satisfies the defining equation and low-byte constraint. -/
theorem q0SolutionsLowByte_sound (x y : Word) (low : BitVec 8)
    (h : x ∈ q0SolutionsLowByte y low) :
    sigma0Difference x = y ∧ x.setWidth 8 = low := by
  simp only [q0SolutionsLowByte, List.mem_filterMap] at h
  obtain ⟨n, _, hn⟩ := h
  split at hn
  next condition =>
    simp only [Option.some.injEq] at hn
    rw [hn] at condition
    exact condition
  next _ => contradiction

/-- The concrete enumeration has at most eight entries, with no duplicates. -/
theorem q0SolutionsLowByte_length_le_eight (y : Word) (low : BitVec 8) :
    (q0SolutionsLowByte y low).length ≤ 8 := by
  apply q0Fiber_length_le_eight _ y low (q0SolutionsLowByte_nodup y low)
  intro x hx
  exact q0SolutionsLowByte_sound x y low hx

#print axioms q0SolutionsLowByte_nodup
#print axioms q0SolutionsLowByte_length_le_eight

/-- Exact fiber at the observed three-root value, restricted to low byte zero. -/
theorem q0ZeroByteTriple (x : Word) :
    (sigma0Difference x = 0xfb6d84e2 ∧ x.setWidth 8 = 0) ↔
      x = 0x99e21d00 ∨ x = 0xb48ae000 ∨ x = 0xe6e3fd00 := by
  unfold sigma0Difference smallSigma0
  bv_decide

#print axioms q0ZeroByteTriple

end WordRecurrences.Schedule21
