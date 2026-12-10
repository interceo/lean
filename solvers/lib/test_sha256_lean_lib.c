/*
 * test_sha256_lean_lib.c — Pure-C Self-Test Suite for solvers/lib/sha256_lean_lib.h
 *
 * Build & Run:
 *   gcc -O3 -march=native -Wall -Wextra solvers/lib/test_sha256_lean_lib.c -o /tmp/test_sha256_lean_lib
 *   nice -n 10 /tmp/test_sha256_lean_lib
 */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include "sha256_lean_lib.h"

static uint64_t g_rng = 0x20261209cafebabeULL;
static inline uint32_t next_u32(void) {
    g_rng ^= g_rng >> 12;
    g_rng ^= g_rng << 25;
    g_rng ^= g_rng >> 27;
    return (uint32_t)((g_rng * 0x2545F4914F6CDD1DULL) >> 32);
}

static int check_contains(const uint32_t *arr, int n, uint32_t x) {
    for (int i = 0; i < n; i++) if (arr[i] == x) return 1;
    return 0;
}

int main(void) {
    printf("=== sha256_lean_lib.h Pure-C Self-Test Suite ===\n");

    /* 1. Standard 64-round FIPS 180-4 SHA-256("abc") test vector */
    {
        uint32_t block[16] = {
            0x61626380u, 0, 0, 0, 0, 0, 0, 0,
            0, 0, 0, 0, 0, 0, 0, 24u
        };
        const uint32_t expected[8] = {
            0xba7816bfu, 0x8f01cfeau, 0x414140deu, 0x5dae2223u,
            0xb00361a3u, 0x96177a9cu, 0xb410ff61u, 0xf20015adu
        };
        uint32_t st[8], dm[8];
        sha256_compress_rounds(SHA256_IV, block, 64, st, dm);
        if (memcmp(dm, expected, sizeof(expected)) != 0) {
            fprintf(stderr, "FAIL: SHA-256(\"abc\") mismatch!\n");
            return 1;
        }
        printf("  [PASS] 1. FIPS 180-4 64-round SHA-256(\"abc\") reference vector\n");
    }

    /* 2. Exact GF(2) inverses (StepSatCarryElim) */
    for (int i = 0; i < 10000; i++) {
        uint32_t x = next_u32();
        if (bigSigma0(bigSigma0Inv(x)) != x || bigSigma0Inv(bigSigma0(x)) != x ||
            bigSigma1(bigSigma1Inv(x)) != x || bigSigma1Inv(bigSigma1(x)) != x ||
            smallSigma0(smallSigma0Inv(x)) != x || smallSigma0Inv(smallSigma0(x)) != x ||
            smallSigma1(smallSigma1Inv(x)) != x || smallSigma1Inv(smallSigma1(x)) != x) {
            fprintf(stderr, "FAIL: GF(2) inverse mismatch at x=%08x\n", x);
            return 1;
        }
    }
    printf("  [PASS] 2. GF(2) inverses (bigS0/bigS1/smallS0/smallS1): 10,000/10,000\n");

    /* 3. stateOf/historyOf, step/unstep, impliedWord round-trips */
    for (int i = 0; i < 10000; i++) {
        uint32_t s[8], h[8], s2[8], sn[8], su[8];
        for (int j = 0; j < 8; j++) s[j] = next_u32();
        uint32_t k = next_u32(), w = next_u32();
        historyOf(s, h);
        stateOf(h, s2);
        if (memcmp(s, s2, sizeof(s)) != 0) {
            fprintf(stderr, "FAIL: stateOf(historyOf(s)) != s\n");
            return 1;
        }
        sha256_step(k, w, s, sn);
        sha256_unstep(k, w, sn, su);
        if (memcmp(s, su, sizeof(s)) != 0) {
            fprintf(stderr, "FAIL: unstep(step(s)) != s\n");
            return 1;
        }
        if (impliedWord(k, h, sn[0]) != w) {
            fprintf(stderr, "FAIL: impliedWord(k, h, sn.a) != w\n");
            return 1;
        }
    }
    printf("  [PASS] 3. stateOf/historyOf, step/unstep, impliedWord: 10,000/10,000\n");

    /* 4. StepQ0Pack16 lossless 16-bit pack/unpack */
    for (int i = 0; i < 100000; i++) {
        uint32_t x = next_u32();
        uint32_t rhs = sigma0Difference(x);
        if (unpack_q0_16(pack_q0_16(x), rhs) != x) {
            fprintf(stderr, "FAIL: unpack_q0_16 mismatch at x=%08x\n", x);
            return 1;
        }
    }
    printf("  [PASS] 4. StepQ0Pack16 pack/unpack: 100,000/100,000\n");

    /* 5. Exact 2^9 3-lane zipper for x +/- bigSigma0(x) */
    for (int i = 0; i < 1000; i++) {
        uint32_t x = next_u32();
        uint32_t roots[64];
        uint32_t ya = x + bigSigma0(x);
        int na = solve_idAddBigSigma0_zipper9(ya, roots, 64);
        if (!check_contains(roots, na < 64 ? na : 64, x)) {
            fprintf(stderr, "FAIL: zipper9 add missed x=%08x\n", x);
            return 1;
        }
        uint32_t ys = x - bigSigma0(x);
        int ns = solve_idSubBigSigma0_zipper9(ys, roots, 64);
        if (!check_contains(roots, ns < 64 ? ns : 64, x)) {
            fprintf(stderr, "FAIL: zipper9 sub missed x=%08x\n", x);
            return 1;
        }
    }
    printf("  [PASS] 5. 2^9 3-lane zipper (x +/- bigSigma0): 1,000/1,000\n");

    /* 6. Exact 2^15 zero-RAM q0 solvers (smallSigma0 +/- x) */
    for (int i = 0; i < 100; i++) {
        uint32_t x = next_u32();
        uint32_t roots[64];
        uint32_t yd = sigma0Difference(x);
        int nd = solve_q0_diff15(yd, roots, 64);
        if (!check_contains(roots, nd < 64 ? nd : 64, x)) {
            fprintf(stderr, "FAIL: q0_diff15 missed x=%08x\n", x);
            return 1;
        }
        uint32_t ys = x + smallSigma0(x);
        int ns = solve_q0_sum15(ys, roots, 64);
        if (!check_contains(roots, ns < 64 ? ns : 64, x)) {
            fprintf(stderr, "FAIL: q0_sum15 missed x=%08x\n", x);
            return 1;
        }
    }
    printf("  [PASS] 6. 2^15 zero-RAM q0 solvers (smallSigma0 +/- x): 100/100\n");

    /* 7. Exact 2^15 split-carry sigmaDiff & sigmaSum solvers */
    for (int i = 0; i < 100; i++) {
        uint32_t x = next_u32();
        uint32_t roots[64];
        int nd = solve_sigmaDiff_split15(sigmaDiff(x), roots, 64);
        if (!check_contains(roots, nd < 64 ? nd : 64, x)) {
            fprintf(stderr, "FAIL: sigmaDiff_split15 missed x=%08x\n", x);
            return 1;
        }
        int ns = solve_sigmaSum_split15(sigmaSum(x), roots, 64);
        if (!check_contains(roots, ns < 64 ? ns : 64, x)) {
            fprintf(stderr, "FAIL: sigmaSum_split15 missed x=%08x\n", x);
            return 1;
        }
    }
    printf("  [PASS] 7. 2^15 split-carry sigmaDiff & sigmaSum: 100/100\n");

    /* 8. Fast AVX2/LUT masked sigmaDiff + GF(2)-echelon Masked DFS */
    static SigmaSplit15Ctx sctx;
    sigma_split15_ctx_init(&sctx);
    uint64_t dfs_leaves = 0;
    for (int i = 0; i < 500; i++) {
        uint32_t m = next_u32() | next_u32();
        uint32_t x = next_u32() & m;
        uint32_t Y = sigmaDiff(x);
        uint32_t r1 = 0, r2 = 0;
        if (!sigma_split15_find_masked(&sctx, m, Y, &r1) || (r1 & ~m) != 0u || sigmaDiff(r1) != Y) {
            fprintf(stderr, "FAIL: sigma_split15_find_masked at i=%d\n", i);
            return 1;
        }
        if (!solve_sigmaDiff_masked_dfs(m, Y, &r2, &dfs_leaves) || (r2 & ~m) != 0u || sigmaDiff(r2) != Y) {
            fprintf(stderr, "FAIL: solve_sigmaDiff_masked_dfs at i=%d\n", i);
            return 1;
        }
    }
    printf("  [PASS] 8. Masked sigmaDiff (AVX2 Split15 + GF(2)-DFS): 500/500 (mean DFS leaves=%.1f)\n",
           (double)dfs_leaves / 500.0);

    printf("ALL 8 LEAN-VERIFIED PRIMITIVE SUITES PASSED!\n");
    return 0;
}
