# Machine-Checked Algebraic Cryptanalysis of SHA-256: Preimages up to 58 Steps and Collisions up to 39 Steps

[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0-blue)](https://lean-lang.org/)
[![Zero sorryAx](https://img.shields.io/badge/sorryAx-0-brightgreen)](checks/AuditPaperAxioms.lean)
[![Zero bv_decide](https://img.shields.io/badge/paper%20theorems%20bv__decide-0-brightgreen)](checks/AuditPaperAxioms.lean)

Self-contained formal Lean 4 proof artifact and IACR ePrint manuscript accompanying:

> **Stanislav Lezhen & Vladimir Melnikov**,  
> *Machine-Checked Algebraic Cryptanalysis of SHA-256: Preimages up to 58 Steps and Collisions up to 39 Steps* (December 10, 2026).

- **Paper PDF (25 pages, full self-contained proofs):** [paper/main.pdf](paper/main.pdf)
- **Paper LaTeX Source:** [paper/main.tex](paper/main.tex)
- **Axiom Audit Driver (138/138 cited public theorems):** [checks/AuditPaperAxioms.lean](checks/AuditPaperAxioms.lean)

---

## Highlights (Machine-Checked in Lean `v4.36.0`, Zero Mathlib)

- **150 Lean 4 modules / 3,603 public theorems & lemmas** (exact transitive closure of the paper, including 79 `StepLeanFirst*` modules with 2,433 public theorems).
- **138 / 138 cited public theorems** audited directly by Lean 4.36.0's kernel with **0 `sorryAx`**, **0 `Lean.ofReduceBool`/`bv_decide`**, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
- **Universal Structural Theorems:** Full 256-bit SHA-256 round-group action primitivity (`step ∈ A_{2^{256}}`, exact Cayley diameter $D = 8$), all-degree ($1\dots 256$) nonlinear invariant no-go, all-moduli ($M \ge 2$) modular linear invariant no-go, exact $4\times 4$ Carry-MPO ($+5/24$ hull, universal Bent ceiling $|C_4| \le 1/4$), AND-free $2\times$-ARX step identities, Frobenius squaring $\Sigma_1^2(x) = \mathrm{rotr}_{12}(x) \oplus \mathrm{rotr}_{18}(x) \oplus \mathrm{rotr}_{22}(x)$, and $\dim\ker([\sigma_0,\sigma_1]) = 12$.
- **Zero-RAM ARX Inversion:** $S_3$-Clifford Stabilizer-Rank-2 decomposition across all 6 affine axes with a formally verified binary decomposition tree (`2^k = 2^{e/2}` leaves, exact optimality matching the universal `≥ 2^k` classical affine cover lower bound for all `k : Nat`, `StepLeanFirstS3CliffordExactTreeBound.lean`) + 4 variable-target $+3$-equation collapses (`q0` $2^{5.06}$, `sigmaDiff` $2^{5.90}$, Depth-2 $2^{16.51}$), fused with 1-pass 256-wide AVX2 `Tz11` (`73.26M`/s `q0SplitTz11`, `53.08M`/s `sigmaDiffSplitTz11`).
- **Preimages ($R = 16\dots 64$):** $O(1)$ 16R–18R (`0^256` 55B FIPS), live 0-RAM 19R (`4.087 ms` 16c, $2^{11.83}$ leaves), certified 20R (`0^256`), 1-block Fixed-IV **21R per-phase max $< 2^{56.14}$** (100% det `$< 2^{56.56}$`, zero-bucket `$< 2^{57.30}$`; unpadded 2-block `S20` `$< 2^{56.54}$`), **22R $< 2^{72.16}$**, **23R $< 2^{92.37}$**, **24R $< 2^{110.42}$**, complete 1-block Fixed-IV ladder **25R–43R** (extending past 42R via $\Sigma_1^2(2^{31})$ to reach **42R $2^{254.63}$** and **43R $2^{254.78}$**), true zero-recomp MITM **52R ($2^{254.81}$) / 53R ($2^{254.96}$)** & 2-block 0-recomp **44R–46R**, real 119B FIPS 2-block Fixed-IV **58R** with executable `Costed` operation-count semantics certifying $2^{22}$-way message-block injectivity, filter completeness, and machine-derived per-pair cost $<25\%$ (`24.59%` HW gates, `24.67%` strict HW gates, `23.90%` x86 ops; `20.82%` live `-O3`; sharp 59R ceiling `≥ 25%` across all 3 derived metrics, `StepLeanFirstR58R64CertifiedCostAndAlgorithm.lean`), and full **64R pseudo-preimage $2^{254.33}$** (`31.40%` derived x86; `31.95%` derived HW gates).
- **Collisions ($23\text{R}\dots 48\text{R}$):** Live Lean-certified **23R True Davies–Meyer Free-Start** (`IV ≠ IV'`, `S'_23 ≠ S_23`, $2^{224}$ family), live Lean-certified **27R Davies–Meyer SFS** (`0.77 s`, $2^{256}$ family, sharp 28R exact modular zero-window wall), **39R Fixed-IV $2^{82.24}$ (8 GiB) / $2^{85.14}$ (0 B table RAM)**, global active-bit optimality $\{1,2,4\}$ across all $2^{32}-1$ words, and **40R–48R $X2_{40}$ sparse tails** ($P_{\mathrm{tail}} = 2^{-54.48}$).

*Security note:* Full 64-round SHA-256 Fixed-IV preimage and collision resistance remain completely unbroken.

---

## Repository Layout

| Path | Contents |
| --- | --- |
| `paper/main.pdf` | Compiled 25-page IACR ePrint PDF (0 warnings, 0 overfull boxes). |
| `paper/main.tex` | Complete LaTeX source with full self-contained proofs and Appendix A hex witnesses. |
| `paper/verify_paper.py` | Standalone Python verifier checking all cited Lean identifiers, Table 8 module mapping, LaTeX integrity, and all 5 concrete FIPS 180-4 witnesses. |
| `lean/` | Exact transitive closure (**150 Lean 4.36.0 modules, 3,603 public theorems/lemmas**, zero Mathlib). |
| `checks/AuditPaperAxioms.lean` | Executable kernel axiom audit for all **138** cited public theorems. |
| `solvers/lib/` | Shared Lean-annotated header-only C primitive library (`sha256_lean_lib.h`) and self-tests (`test_sha256_lean_lib.c`). |
| `lakefile.toml`, `lean-toolchain` | Standalone Lake configuration (`leanprover/lean4:v4.36.0`). |

---

## Independent Verification

```sh
git clone https://github.com/interceo/lean.git
cd lean
```

### 1. Build & Audit All Lean 4 Proofs (Lean `v4.36.0`, Zero Mathlib)
```sh
lake build
lake env lean checks/AuditPaperAxioms.lean
```
Every `#print axioms` line must be a subset of `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`).

### 2. Verify All Paper References & Concrete FIPS 180-4 Witnesses
```sh
python3 paper/verify_paper.py
```

### 3. Rebuild the Paper PDF
```sh
cd paper && pdflatex main.tex && pdflatex main.tex
```

### 4. Run the Shared Lean-Annotated C Library Self-Tests
```sh
gcc -O3 -march=native -Wall -Wextra -Werror solvers/lib/test_sha256_lean_lib.c -o /tmp/test_sha256_lean_lib -lm
/tmp/test_sha256_lean_lib
rm -f /tmp/test_sha256_lean_lib
```
