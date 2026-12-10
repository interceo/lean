/*
 * sha256_lean_lib.h — Reusable Header-Only Lean-Verified SHA-256 Algebraic Primitive Library
 *
 * Every constant, primitive, inverse, state-rail transform, lookup packer, and 1-carry solver
 * in this header mirrors a machine-checked Lean 4 theorem in /home/user/proj/word-recurrences-lean
 * (0 sorry, 0 bv_decide, standard axioms [propext, Classical.choice, Quot.sound]).
 *
 * Zero external dependencies beyond C11 standard headers (optional OpenMP / AVX2 acceleration
 * enabled automatically when compiled with -fopenmp and/or -mavx2 / -march=native).
 */
#ifndef SHA256_LEAN_LIB_H
#define SHA256_LEAN_LIB_H

#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

#if defined(__AVX2__)
#include <immintrin.h>
#endif

#if defined(__linux__)
#include <sys/mman.h>
#endif

/* ============================================================================
 * 1. FIPS 180-4 Constants
 * ============================================================================ */

/* Lean: WordRecurrences.SwanBlockModel.initial */
static const uint32_t SHA256_IV[8] = {
    0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
    0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
};

/* Lean: WordRecurrences.SwanBlockModel.roundConstant */
static const uint32_t SHA256_K[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
    0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
    0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
    0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
    0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
    0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
    0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
    0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
    0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

/* ============================================================================
 * 2. Core 32-Bit Word & Bitwise Primitives
 * ============================================================================ */

/* Lean: BitVec.rotateRight (32-bit word rotation) */
static inline uint32_t rotr32(uint32_t x, unsigned n) {
    return (x >> n) | (x << (32u - n));
}

/* Lean: WordRecurrences.bigSigma0 (Trajectory.lean) */
static inline uint32_t bigSigma0(uint32_t x) {
    return rotr32(x, 2u) ^ rotr32(x, 13u) ^ rotr32(x, 22u);
}

/* Lean: WordRecurrences.bigSigma1 (Trajectory.lean) */
static inline uint32_t bigSigma1(uint32_t x) {
    return rotr32(x, 6u) ^ rotr32(x, 11u) ^ rotr32(x, 25u);
}

/* Lean: WordRecurrences.smallSigma0 (Trajectory.lean) */
static inline uint32_t smallSigma0(uint32_t x) {
    return rotr32(x, 7u) ^ rotr32(x, 18u) ^ (x >> 3u);
}

/* Lean: WordRecurrences.smallSigma1 (Trajectory.lean) */
static inline uint32_t smallSigma1(uint32_t x) {
    return rotr32(x, 17u) ^ rotr32(x, 19u) ^ (x >> 10u);
}

/* Lean: WordRecurrences.choose (Trajectory.lean) */
static inline uint32_t choose(uint32_t x, uint32_t y, uint32_t z) {
    return z ^ (x & (y ^ z));
}

/* Lean: WordRecurrences.majority (Trajectory.lean) */
static inline uint32_t majority(uint32_t x, uint32_t y, uint32_t z) {
    return (x & y) ^ (x & z) ^ (y & z);
}

/* Lean: WordRecurrences.temp2 (Trajectory.lean) */
static inline uint32_t temp2(uint32_t a, uint32_t b, uint32_t c) {
    return bigSigma0(a) + majority(a, b, c);
}

/* Lean: WordRecurrences.sigma0Difference (Trajectory.lean) */
static inline uint32_t sigma0Difference(uint32_t x) {
    return smallSigma0(x) - x;
}

/* Lean: WordRecurrences.StepLeanFirstR20BatchAndSigmaDiff.sigmaDiff */
static inline uint32_t sigmaDiff(uint32_t x) {
    return bigSigma0(x) - bigSigma1(x);
}

/* Lean: WordRecurrences.StepLeanFirstR20OneCarryAndNonTri.sigmaSum */
static inline uint32_t sigmaSum(uint32_t x) {
    return bigSigma0(x) + bigSigma1(x);
}

/* Lean: WordRecurrences.StepSatCarryElim.gf2Apply */
static inline uint32_t gf2Apply32(const uint32_t cols[32], uint32_t x) {
    uint32_t acc = 0u;
    while (x) {
        int b = __builtin_ctz(x);
        acc ^= cols[b];
        x &= x - 1u;
    }
    return acc;
}

/* ============================================================================
 * 3. Exact GF(2) Linear Inverses of SHA-256 Sigma Operators
 * ============================================================================ */

/* Lean: WordRecurrences.StepSatCarryElim.{bigSigma0Inv, bigSigma0_inv, inv_bigSigma0} */
static inline uint32_t bigSigma0Inv(uint32_t x) {
    return x ^ rotr32(x, 1u) ^ rotr32(x, 2u) ^ rotr32(x, 5u) ^ rotr32(x, 7u) ^
           rotr32(x, 8u) ^ rotr32(x, 9u) ^ rotr32(x, 10u) ^ rotr32(x, 12u) ^
           rotr32(x, 16u) ^ rotr32(x, 17u) ^ rotr32(x, 19u) ^ rotr32(x, 22u) ^
           rotr32(x, 23u) ^ rotr32(x, 25u) ^ rotr32(x, 29u) ^ rotr32(x, 30u);
}

/* Lean: WordRecurrences.StepSatCarryElim.{bigSigma1Inv, bigSigma1_inv, inv_bigSigma1} */
static inline uint32_t bigSigma1Inv(uint32_t x) {
    return rotr32(x, 2u) ^ rotr32(x, 3u) ^ rotr32(x, 5u) ^ rotr32(x, 7u) ^
           rotr32(x, 9u) ^ rotr32(x, 11u) ^ rotr32(x, 12u) ^ rotr32(x, 13u) ^
           rotr32(x, 18u) ^ rotr32(x, 21u) ^ rotr32(x, 22u) ^ rotr32(x, 23u) ^
           rotr32(x, 24u) ^ rotr32(x, 26u) ^ rotr32(x, 27u) ^ rotr32(x, 29u) ^
           rotr32(x, 30u);
}

/* Lean: WordRecurrences.StepSatCarryElim.{smallSigma0Inv, smallSigma0_inv, inv_smallSigma0} */
static inline uint32_t smallSigma0Inv(uint32_t x) {
    static const uint32_t cols[32] = {
        0x185744e9u, 0x30ae89d2u, 0x615d13a4u, 0xdaed63a1u,
        0x9cd03a8eu, 0x08fdcc39u, 0x11fb9872u, 0x23f730e4u,
        0x5fb92521u, 0xbf724a42u, 0x57ee6948u, 0xafdcd290u,
        0x76b358ecu, 0xf531f531u, 0xc36917aeu, 0xb78f9679u,
        0x4615d13eu, 0x947ce695u, 0x19a4740fu, 0x2b1facf7u,
        0x4e681d07u, 0x84877ee7u, 0x385344ebu, 0x70a689d6u,
        0xf91a5745u, 0xc36917afu, 0xb78f967bu, 0x4615d13au,
        0x8c2ba274u, 0x290afdcdu, 0x4a42bf73u, 0x94857ee6u
    };
    return gf2Apply32(cols, x);
}

/* Lean: WordRecurrences.StepSatCarryElim.{smallSigma1Inv, smallSigma1_inv, inv_smallSigma1} */
static inline uint32_t smallSigma1Inv(uint32_t x) {
    static const uint32_t cols[32] = {
        0x2ccfffedu, 0x75500037u, 0xeaa0006eu, 0x589d5570u,
        0xb13aaae0u, 0xc367ff81u, 0x27dd5543u, 0x4fbaaa86u,
        0xb3baaae1u, 0xc667ff83u, 0x2ddd5547u, 0x5bbaaa8eu,
        0x9bbaaaf1u, 0x9667ffa3u, 0x8ddd5507u, 0x9667ffa2u,
        0x8ddd5505u, 0x9667ffa6u, 0x8ddd550du, 0x9667ffb6u,
        0x8ddd552du, 0x9667fff6u, 0x8ddd55adu, 0x9667fef6u,
        0x8ddd57adu, 0xbaa8051bu, 0xf88d5f9au, 0x50081575u,
        0xa0102aeau, 0xe132ff95u, 0x6377556bu, 0xc6eeaad6u
    };
    return gf2Apply32(cols, x);
}

/* ============================================================================
 * 4. Working State, a-Rail History, Implied Words, and Reference SHA-256
 * ============================================================================ */

/* Lean: WordRecurrences.stateOf, WordRecurrences.stateOf_historyOf (Trajectory.lean) */
static inline void stateOf(const uint32_t h[8], uint32_t st[8]) {
    st[0] = h[0];
    st[1] = h[1];
    st[2] = h[2];
    st[3] = h[3];
    st[4] = h[4] + (h[0] - temp2(h[1], h[2], h[3]));
    st[5] = h[5] + (h[1] - temp2(h[2], h[3], h[4]));
    st[6] = h[6] + (h[2] - temp2(h[3], h[4], h[5]));
    st[7] = h[7] + (h[3] - temp2(h[4], h[5], h[6]));
}

/* Lean: WordRecurrences.historyOf, WordRecurrences.historyOf_stateOf (Trajectory.lean) */
static inline void historyOf(const uint32_t st[8], uint32_t h[8]) {
    uint32_t a = st[0], b = st[1], c = st[2], d = st[3];
    uint32_t e = st[4], f = st[5], g = st[6], hv = st[7];
    uint32_t x4 = e - (a - temp2(b, c, d));
    uint32_t x5 = f - (b - temp2(c, d, x4));
    uint32_t x6 = g - (c - temp2(d, x4, x5));
    uint32_t x7 = hv - (d - temp2(x4, x5, x6));
    h[0] = a;  h[1] = b;  h[2] = c;  h[3] = d;
    h[4] = x4; h[5] = x5; h[6] = x6; h[7] = x7;
}

/* Lean: WordRecurrences.impliedWord, WordRecurrences.impliedWord_nextA (Trajectory.lean) */
static inline uint32_t impliedWordArgs(uint32_t k,
    uint32_t x0, uint32_t x1, uint32_t x2, uint32_t x3,
    uint32_t x4, uint32_t x5, uint32_t x6, uint32_t x7, uint32_t nxt) {
    uint32_t e  = x4 + (x0 - temp2(x1, x2, x3));
    uint32_t f  = x5 + (x1 - temp2(x2, x3, x4));
    uint32_t g  = x6 + (x2 - temp2(x3, x4, x5));
    uint32_t hv = x7 + (x3 - temp2(x4, x5, x6));
    return nxt - temp2(x0, x1, x2) - (hv + bigSigma1(e) + choose(e, f, g) + k);
}

/* Lean: WordRecurrences.impliedWord (Trajectory.lean) */
static inline uint32_t impliedWord(uint32_t k, const uint32_t h[8], uint32_t nxt) {
    return impliedWordArgs(k, h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7], nxt);
}

/* Lean: WordRecurrences.ReferenceRoundState.{step, round_eq_step} */
static inline void sha256_step(uint32_t k, uint32_t w, const uint32_t s[8], uint32_t out[8]) {
    uint32_t t1 = s[7] + bigSigma1(s[4]) + choose(s[4], s[5], s[6]) + k + w;
    uint32_t t2 = temp2(s[0], s[1], s[2]);
    uint32_t na = t1 + t2;
    uint32_t ne = s[3] + t1;
    out[7] = s[6]; out[6] = s[5]; out[5] = s[4]; out[4] = ne;
    out[3] = s[2]; out[2] = s[1]; out[1] = s[0]; out[0] = na;
}

/* Lean: WordRecurrences.ReferenceRoundState.{unstep, unstep_step, step_unstep} */
static inline void sha256_unstep(uint32_t k, uint32_t w, const uint32_t t[8], uint32_t out[8]) {
    uint32_t t1   = t[0] - temp2(t[1], t[2], t[3]);
    uint32_t base = bigSigma1(t[5]) + choose(t[5], t[6], t[7]) + k + w;
    uint32_t a = t[1], b = t[2], c = t[3], d = t[4] - t1;
    uint32_t e = t[5], f = t[6], g = t[7], h = t1 - base;
    out[0] = a; out[1] = b; out[2] = c; out[3] = d;
    out[4] = e; out[5] = f; out[6] = g; out[7] = h;
}

/* Lean: WordRecurrences.ReferenceSchedule.{word, word_seed, word_step} */
static inline void sha256_schedule_expand(const uint32_t seed[16], uint32_t *W, int rounds) {
    int n_seed = (rounds < 16) ? rounds : 16;
    for (int i = 0; i < n_seed; i++) W[i] = seed[i];
    for (int i = 16; i < rounds; i++) {
        W[i] = smallSigma1(W[i - 2]) + W[i - 7] + smallSigma0(W[i - 15]) + W[i - 16];
    }
}

/* Lean: WordRecurrences.ReferenceRoundState.state + SwanBlockModel.feedForward */
static inline void sha256_compress_rounds(const uint32_t iv[8], const uint32_t seed[16],
                                          int rounds, uint32_t out_state[8], uint32_t out_dm[8]) {
    uint32_t W[64];
    sha256_schedule_expand(seed, W, rounds);
    uint32_t cur[8], nxt[8];
    for (int i = 0; i < 8; i++) cur[i] = iv[i];
    for (int i = 0; i < rounds; i++) {
        sha256_step(SHA256_K[i], W[i], cur, nxt);
        for (int j = 0; j < 8; j++) cur[j] = nxt[j];
    }
    if (out_state) {
        for (int i = 0; i < 8; i++) out_state[i] = cur[i];
    }
    if (out_dm) {
        for (int i = 0; i < 8; i++) out_dm[i] = cur[i] + iv[i];
    }
}

/* ============================================================================
 * 5. Lossless 16-Bit Q0 Packing & HugePage Table (StepQ0Pack16)
 * ============================================================================ */

/* Lean: WordRecurrences.StepQ0Pack16.packQ0_16 */
static inline uint16_t pack_q0_16(uint32_t x) {
    return (uint16_t)((x & 0x7fffu) | ((x >> 1u) & 0x8000u));
}

/* Lean: WordRecurrences.StepQ0Pack16.{unpackQ0_16, unpackQ0_16_packQ0_16_eq} */
static inline uint32_t unpack_q0_16(uint16_t key16, uint32_t rhs) {
    uint32_t lo15 = key16 & 0x7fffu;
    uint32_t s15 = lo15 + (rhs & 0x7fffu);
    uint32_t x18_25 = s15 ^ (lo15 >> 7u) ^ (lo15 >> 3u);
    uint32_t x15 = ((x18_25 >> 4u) ^ (lo15 >> 1u) ^ x18_25 ^ (rhs >> 15u) ^ (s15 >> 15u)) & 1u;
    uint32_t x17 = ((s15 >> 14u) ^ (x18_25 >> 3u) ^ lo15) & 1u;
    uint32_t lo18 = lo15 | (x15 << 15u) | ((uint32_t)(key16 & 0x8000u) << 1u) | (x17 << 17u);
    uint32_t s = (lo18 + rhs) & 0x3ffffu;
    uint32_t x18_28 = (s ^ (lo18 >> 7u) ^ (lo18 >> 3u)) & 0x7ffu;
    uint32_t x = lo18 | (x18_28 << 18u);
    uint32_t x29_31 = ((s >> 11u) ^ x18_28 ^ (lo18 >> 14u)) & 0x7u;
    return x | (x29_31 << 29u);
}

/* Build 2^(32-shift) * 2B packed Q0 table storing roots for (y & ((1<<shift)-1)) == 0.
 * Lean: WordRecurrences.StepQ0Pack16.unpackQ0_16_packQ0_16_eq (shift=3 -> 1.0 GiB, shift=4 -> 512 MiB) */
static inline uint16_t *build_q0_tab16(unsigned shift) {
    const size_t n = 1ULL << (32u - shift);
    const size_t sz = n * sizeof(uint16_t);
    const uint32_t mask = (1u << shift) - 1u;
    void *p = NULL;
    if (posix_memalign(&p, 2ULL << 20, sz) != 0 || !p) return NULL;
#if defined(__linux__) && defined(MADV_HUGEPAGE)
    madvise(p, sz, MADV_HUGEPAGE);
#endif
    memset(p, 0, sz);
    uint16_t *tab = (uint16_t *)p;
#if defined(_OPENMP)
    #pragma omp parallel for schedule(static)
#endif
    for (uint32_t hi = 0; hi < 256u; hi++) {
        uint32_t base = hi << 24u;
        for (uint32_t lo = 0; lo < (1u << 24u); lo++) {
            uint32_t x = base | lo;
            uint32_t y = sigma0Difference(x);
            if ((y & mask) == 0u) tab[y >> shift] = pack_q0_16(x);
        }
    }
    return tab;
}

/* ============================================================================
 * 6. Exact 2^9 = 512 3-Lane Zipper Solver for x +/- bigSigma0(x) = y
 * ============================================================================ */

static inline uint32_t sha256_next_bor(uint32_t ai, uint32_t bi, uint32_t bor) {
    return ((~ai & bi) | ((~(ai ^ bi)) & bor)) & 1u;
}

/* Lean: WordRecurrences.StepLeanFirstR20OneCarryAndNonTri.{zipperXBigSigma0,
 *       zipperXBigSigma0_add_of_root, zipperXBigSigma0_sub_of_root} */
static inline uint32_t zipper_x_bigSigma0(int is_sub, uint32_t y, uint32_t seed9) {
    uint32_t c10 = (seed9 >> 0) & 1u;
    uint32_t x10 = (seed9 >> 1) & 1u;
    uint32_t x11 = (seed9 >> 2) & 1u;
    uint32_t c20 = (seed9 >> 3) & 1u;
    uint32_t x20 = (seed9 >> 4) & 1u;
    uint32_t x21 = (seed9 >> 5) & 1u;
    uint32_t x22 = (seed9 >> 6) & 1u;
    uint32_t x23 = (seed9 >> 7) & 1u;
    uint32_t x24 = (seed9 >> 8) & 1u;

    #define ZBX(I, XI, BOR) ((XI) ^ (((y) >> (I)) & 1u) ^ (BOR))
    #define ZBOR(I, XI, BOR) (is_sub ? sha256_next_bor((XI), (((y) >> (I)) & 1u), (BOR)) \
                                     : sha256_next_bor((((y) >> (I)) & 1u), (XI), (BOR)))

    uint32_t b10 = ZBX(10, x10, c10),   bor11 = ZBOR(10, x10, c10);
    uint32_t b11 = ZBX(11, x11, bor11), bor12 = ZBOR(11, x11, bor11);
    uint32_t b20 = ZBX(20, x20, c20),   bor21 = ZBOR(20, x20, c20);
    uint32_t b21 = ZBX(21, x21, bor21), bor22 = ZBOR(21, x21, bor21);
    uint32_t b22 = ZBX(22, x22, bor22), bor23 = ZBOR(22, x22, bor22);
    uint32_t b23 = ZBX(23, x23, bor23), bor24 = ZBOR(23, x23, bor23);
    uint32_t b24 = ZBX(24, x24, bor24), bor25 = ZBOR(24, x24, bor24);

    uint32_t x1  = b20 ^ x22 ^ x10;
    uint32_t x2  = b21 ^ x23 ^ x11;
    uint32_t x13 = b11 ^ x24 ^ x1;
    uint32_t b0  = x2  ^ x13 ^ x22;
    uint32_t x0  = b0  ^ (y & 1u);
    uint32_t bor1 = ZBOR(0, x0, 0u);
    uint32_t x12 = b10 ^ x23 ^ x0;

    uint32_t b12 = ZBX(12, x12, bor12), bor13 = ZBOR(12, x12, bor12);
    uint32_t b1  = ZBX(1,  x1,  bor1),  bor2  = ZBOR(1,  x1,  bor1);
    uint32_t b13 = ZBX(13, x13, bor13), bor14 = ZBOR(13, x13, bor13);

    uint32_t x3  = b22 ^ x24 ^ x12;
    uint32_t x14 = b1  ^ x3  ^ x23;
    uint32_t x25 = b12 ^ x14 ^ x2;
    uint32_t b2  = ZBX(2,  x2,  bor2),  bor3  = ZBOR(2,  x2,  bor2);
    uint32_t b14 = ZBX(14, x14, bor14), bor15 = ZBOR(14, x14, bor14);
    uint32_t b25 = ZBX(25, x25, bor25), bor26 = ZBOR(25, x25, bor25);

    uint32_t x4  = b23 ^ x25 ^ x13;
    uint32_t x15 = b2  ^ x4  ^ x24;
    uint32_t x26 = b13 ^ x15 ^ x3;
    uint32_t b3  = ZBX(3,  x3,  bor3),  bor4  = ZBOR(3,  x3,  bor3);
    uint32_t b15 = ZBX(15, x15, bor15), bor16 = ZBOR(15, x15, bor15);
    uint32_t b26 = ZBX(26, x26, bor26), bor27 = ZBOR(26, x26, bor26);

    uint32_t x5  = b24 ^ x26 ^ x14;
    uint32_t x16 = b3  ^ x5  ^ x25;
    uint32_t x27 = b14 ^ x16 ^ x4;
    uint32_t b4  = ZBX(4,  x4,  bor4),  bor5  = ZBOR(4,  x4,  bor4);
    uint32_t b16 = ZBX(16, x16, bor16), bor17 = ZBOR(16, x16, bor16);
    uint32_t b27 = ZBX(27, x27, bor27), bor28 = ZBOR(27, x27, bor27);

    uint32_t x6  = b25 ^ x27 ^ x15;
    uint32_t x17 = b4  ^ x6  ^ x26;
    uint32_t x28 = b15 ^ x17 ^ x5;
    uint32_t b5  = ZBX(5,  x5,  bor5),  bor6  = ZBOR(5,  x5,  bor5);
    uint32_t b17 = ZBX(17, x17, bor17), bor18 = ZBOR(17, x17, bor17);
    uint32_t b28 = ZBX(28, x28, bor28);

    uint32_t x7  = b26 ^ x28 ^ x16;
    uint32_t x18 = b5  ^ x7  ^ x27;
    uint32_t x29 = b16 ^ x18 ^ x6;
    uint32_t b6  = ZBX(6,  x6,  bor6),  bor7  = ZBOR(6,  x6,  bor6);
    uint32_t b18 = ZBX(18, x18, bor18);

    uint32_t x8  = b27 ^ x29 ^ x17;
    uint32_t x19 = b6  ^ x8  ^ x28;
    uint32_t x30 = b17 ^ x19 ^ x7;
    uint32_t b7  = ZBX(7,  x7,  bor7);

    uint32_t x9   = b28 ^ x30 ^ x18;
    uint32_t x20p = b7  ^ x9  ^ x29;
    uint32_t x31  = b18 ^ x20p ^ x8;

    #undef ZBX
    #undef ZBOR

    return (x0  << 0)  | (x1  << 1)  | (x2  << 2)  | (x3  << 3)  |
           (x4  << 4)  | (x5  << 5)  | (x6  << 6)  | (x7  << 7)  |
           (x8  << 8)  | (x9  << 9)  | (x10 << 10) | (x11 << 11) |
           (x12 << 12) | (x13 << 13) | (x14 << 14) | (x15 << 15) |
           (x16 << 16) | (x17 << 17) | (x18 << 18) | (x19 << 19) |
           (x20 << 20) | (x21 << 21) | (x22 << 22) | (x23 << 23) |
           (x24 << 24) | (x25 << 25) | (x26 << 26) | (x27 << 27) |
           (x28 << 28) | (x29 << 29) | (x30 << 30) | (x31 << 31);
}

/* Lean: WordRecurrences.StepLeanFirstR20OneCarryAndNonTri.{mem_idAddBigSigma0Roots_iff, idAddBigSigma0Roots_length_le} */
static inline int solve_idAddBigSigma0_zipper9(uint32_t y, uint32_t *roots_out, int max_out) {
    int count = 0;
    for (uint32_t seed = 0; seed < 512u; seed++) {
        uint32_t x = zipper_x_bigSigma0(0, y, seed);
        if ((uint32_t)(x + bigSigma0(x)) == y) {
            if (count < max_out) roots_out[count] = x;
            count++;
        }
    }
    return count;
}

/* Lean: WordRecurrences.StepLeanFirstR20OneCarryAndNonTri.{mem_idSubBigSigma0Roots_iff, idSubBigSigma0Roots_length_le} */
static inline int solve_idSubBigSigma0_zipper9(uint32_t y, uint32_t *roots_out, int max_out) {
    int count = 0;
    for (uint32_t seed = 0; seed < 512u; seed++) {
        uint32_t x = zipper_x_bigSigma0(1, y, seed);
        if ((uint32_t)(x - bigSigma0(x)) == y) {
            if (count < max_out) roots_out[count] = x;
            count++;
        }
    }
    return count;
}

/* ============================================================================
 * 7. Exact 2^15 = 32,768 Zero-RAM Solvers for q0 (smallSigma0(x) +/- x)
 * ============================================================================ */

/* Lean: WordRecurrences.StepLeanFirstR20OneCarryAndNonTri.{q0Peel15InvCols, q0Peel15Inv_left} */
static const uint32_t SHA256_Q0_PEEL15_INV_COLS[32] = {
    0x10020001u, 0x00000002u, 0x00000004u, 0x20040008u,
    0x40080010u, 0x80100020u, 0x10220040u, 0x20440080u,
    0x40880100u, 0x81100200u, 0x12220400u, 0x04400800u,
    0x08801000u, 0x11002000u, 0x22004000u, 0x20040000u,
    0x40080000u, 0x80100000u, 0x10220000u, 0x00400000u,
    0x00800000u, 0x01000000u, 0x02000000u, 0x04000000u,
    0x08000000u, 0x10000000u, 0x20000000u, 0x40000000u,
    0x80000000u, 0x10020000u, 0x44008000u, 0x88010000u
};

/* Lean: WordRecurrences.StepLeanFirstR20OneCarryAndNonTri.q0Peel15Reconstruct */
static inline uint32_t q0_peel15_reconstruct(int is_sum, uint32_t y, uint32_t p15) {
    uint32_t bLo = p15 & 0x7fffu;
    uint32_t aLo = (is_sum ? (y - bLo) : (bLo - y)) & 0x7fffu;
    uint32_t b15 = (uint32_t)(__builtin_parity(aLo & 0x0000080au) ^ __builtin_parity(bLo & 0x00000011u));
    uint32_t b16 = (uint32_t)(__builtin_parity(aLo & 0x00001014u) ^ __builtin_parity(bLo & 0x00000022u));
    uint32_t b17 = bLo | (b15 << 15u) | (b16 << 16u);
    uint32_t a17 = is_sum ? (y - b17) : (b17 - y);
    uint32_t aHi2 = (a17 >> 15u) & 0x3u;
    return gf2Apply32(SHA256_Q0_PEEL15_INV_COLS, aLo ^ (bLo << 15u) ^ (aHi2 << 30u));
}

/* Lean: WordRecurrences.StepLeanFirstR20OneCarryAndNonTri.{mem_sigma0DiffRoots15_iff, sigma0DiffRoots15_length_le} */
static inline int solve_q0_diff15(uint32_t y, uint32_t *roots_out, int max_out) {
    int count = 0;
    for (uint32_t p = 0; p < 32768u; p++) {
        uint32_t x = q0_peel15_reconstruct(0, y, p);
        if (sigma0Difference(x) == y) {
            if (count < max_out) roots_out[count] = x;
            count++;
        }
    }
    return count;
}

/* Lean: WordRecurrences.StepLeanFirstR20OneCarryAndNonTri.{mem_sigma0SumRoots15_iff, sigma0SumRoots15_length_le} */
static inline int solve_q0_sum15(uint32_t y, uint32_t *roots_out, int max_out) {
    int count = 0;
    for (uint32_t p = 0; p < 32768u; p++) {
        uint32_t x = q0_peel15_reconstruct(1, y, p);
        if ((uint32_t)(x + smallSigma0(x)) == y) {
            if (count < max_out) roots_out[count] = x;
            count++;
        }
    }
    return count;
}

/* ============================================================================
 * 8. Exact 2^15 = 32,768 Split-Carry Solver for sigmaDiff / sigmaSum
 * ============================================================================ */

/* Lean: WordRecurrences.StepLeanFirstR20OneCarryAndNonTri.{sigmaSplitInvCols, sigmaSplitInv_left} */
static const uint32_t SHA256_SIGMA_SPLIT_INV_COLS[32] = {
    0x2141ca5eu, 0xbfd0d172u, 0x7fa1a2e5u, 0xde028f94u,
    0x41565ae7u, 0xa3ed7f90u, 0x47daff21u, 0x53a771d2u,
    0x7b5c6c34u, 0x2aaa57f8u, 0x5554aff0u, 0x57fa1a2eu,
    0xaff4345cu, 0x7ea9a2e7u, 0x51f6bbc8u, 0x7ffff800u,
    0x23ed7f90u, 0x47daff20u, 0x53a771d0u, 0x7b5c6c30u,
    0x2aaa57f0u, 0x5554afe0u, 0x57fa1a0eu, 0x52a771d2u,
    0xa54ee3a4u, 0x6bdc0d17u, 0xf6f9d070u, 0x10a0e52fu,
    0xdc128f90u, 0x643790b1u, 0x147daef2u, 0x28fb5de4u
};

/* Lean: WordRecurrences.StepLeanFirstR20OneCarryAndNonTri.sigmaSplit15Reconstruct */
static inline uint32_t sigma_split15_reconstruct(int is_add, uint32_t y, uint32_t seed15) {
    uint32_t c4   = (seed15 >> 14u) & 1u;
    uint32_t aMid = seed15 & 0x3fffu;
    uint32_t yMid = (y >> 4u) & 0x3fffu;
    uint32_t bMid = (is_add ? (yMid - aMid - c4) : (aMid - yMid - c4)) & 0x3fffu;
    uint32_t aSh  = aMid << 4u;
    uint32_t bSh  = bMid << 4u;
    uint32_t a0 = (uint32_t)(__builtin_parity(aSh & 0x000118a0u) ^ __builtin_parity(bSh & 0x00016100u));
    uint32_t a1 = (uint32_t)(__builtin_parity(aSh & 0x00023140u) ^ __builtin_parity(bSh & 0x0002c200u));
    uint32_t a2 = (uint32_t)(__builtin_parity(aSh & 0x0002e130u) ^ __builtin_parity(bSh & 0x00023400u));
    uint32_t a3 = (uint32_t)(__builtin_parity(aSh & 0x000341d0u) ^ __builtin_parity(bSh & 0x0003d800u));
    uint32_t aLo = a0 | (a1 << 1u) | (a2 << 2u) | (a3 << 3u);
    uint32_t bLo = (is_add ? (y - aLo) : (aLo - y)) & 0xfu;
    return gf2Apply32(SHA256_SIGMA_SPLIT_INV_COLS, aMid ^ (bMid << 14u) ^ (bLo << 28u));
}

/* Lean: WordRecurrences.StepLeanFirstR20OneCarryAndNonTri.{mem_sigmaDiffSplit15Roots_iff, sigmaDiffSplit15Roots_length_le} */
static inline int solve_sigmaDiff_split15(uint32_t y, uint32_t *roots_out, int max_out) {
    int count = 0;
    for (uint32_t seed = 0; seed < 32768u; seed++) {
        uint32_t x = sigma_split15_reconstruct(0, y, seed);
        if (sigmaDiff(x) == y) {
            if (count < max_out) roots_out[count] = x;
            count++;
        }
    }
    return count;
}

/* Lean: WordRecurrences.StepLeanFirstR20OneCarryAndNonTri.{mem_sigmaSumSplit15Roots_iff, sigmaSumSplit15Roots_length_le} */
static inline int solve_sigmaSum_split15(uint32_t y, uint32_t *roots_out, int max_out) {
    int count = 0;
    for (uint32_t seed = 0; seed < 32768u; seed++) {
        uint32_t x = sigma_split15_reconstruct(1, y, seed);
        if (sigmaSum(x) == y) {
            if (count < max_out) roots_out[count] = x;
            count++;
        }
    }
    return count;
}

/* Precomputed L2-resident (~240 KiB) 16-lane half-word prefiltered context for ultra-fast
 * masked sigmaDiff (x subset m) via sigmaSplit15Reconstruct.
 * Lean: WordRecurrences.StepLeanFirstR20OneCarryAndNonTri.mem_sigmaDiffSplit15Roots_iff */
typedef struct {
    uint16_t ta_lo[16384] __attribute__((aligned(32)));
    uint16_t ta_hi[16384] __attribute__((aligned(32)));
    uint16_t tb_lo[32768] __attribute__((aligned(32)));
    uint16_t tb_hi[32768] __attribute__((aligned(32)));
    uint8_t  pa[16384]    __attribute__((aligned(32)));
    uint8_t  pb[32768]    __attribute__((aligned(32)));
    uint32_t tblo32[16];
    uint8_t  lut_b0[32]   __attribute__((aligned(32)));
    uint8_t  lut_b1[32]   __attribute__((aligned(32)));
    uint8_t  lut_b2[32]   __attribute__((aligned(32)));
    uint8_t  lut_b3[32]   __attribute__((aligned(32)));
} SigmaSplit15Ctx;

static inline void sigma_split15_ctx_init(SigmaSplit15Ctx *ctx) {
    for (uint32_t v = 0; v < 16384u; v++) {
        uint32_t xa = 0u, xb = 0u;
        for (int b = 0; b < 14; b++) {
            if (v & (1u << b)) {
                xa ^= SHA256_SIGMA_SPLIT_INV_COLS[b];
                xb ^= SHA256_SIGMA_SPLIT_INV_COLS[14 + b];
            }
        }
        ctx->ta_lo[v] = (uint16_t)(xa & 0xffffu);
        ctx->ta_hi[v] = (uint16_t)(xa >> 16u);
        ctx->tb_lo[v] = ctx->tb_lo[v + 16384u] = (uint16_t)(xb & 0xffffu);
        ctx->tb_hi[v] = ctx->tb_hi[v + 16384u] = (uint16_t)(xb >> 16u);

        uint32_t sh = v << 4u;
        uint8_t p_a = (uint8_t)(
            (__builtin_parity(sh & 0x000118a0u) << 0) |
            (__builtin_parity(sh & 0x00023140u) << 1) |
            (__builtin_parity(sh & 0x0002e130u) << 2) |
            (__builtin_parity(sh & 0x000341d0u) << 3));
        uint8_t p_b = (uint8_t)(
            (__builtin_parity(sh & 0x00016100u) << 0) |
            (__builtin_parity(sh & 0x0002c200u) << 1) |
            (__builtin_parity(sh & 0x00023400u) << 2) |
            (__builtin_parity(sh & 0x0003d800u) << 3));
        ctx->pa[v] = p_a;
        ctx->pb[v] = ctx->pb[v + 16384u] = p_b;
    }
    for (uint32_t bLo = 0; bLo < 16u; bLo++) {
        uint32_t x = 0u;
        for (int b = 0; b < 4; b++) {
            if (bLo & (1u << b)) x ^= SHA256_SIGMA_SPLIT_INV_COLS[28 + b];
        }
        ctx->tblo32[bLo] = x;
        ctx->lut_b0[bLo] = ctx->lut_b0[bLo + 16] = (uint8_t)(x & 0xffu);
        ctx->lut_b1[bLo] = ctx->lut_b1[bLo + 16] = (uint8_t)((x >> 8u) & 0xffu);
        ctx->lut_b2[bLo] = ctx->lut_b2[bLo + 16] = (uint8_t)((x >> 16u) & 0xffu);
        ctx->lut_b3[bLo] = ctx->lut_b3[bLo + 16] = (uint8_t)((x >> 24u) & 0xffu);
    }
}

/* Fast masked sigmaDiff root finder (sigmaDiff(x) == Y && (x & ~m) == 0).
 * Uses 16-lane AVX2 half-word prefiltering when __AVX2__ is available, else portable LUT scan.
 * Lean: WordRecurrences.StepLeanFirstR20OneCarryAndNonTri.mem_sigmaDiffSplit15Roots_iff */
static inline int sigma_split15_find_masked(const SigmaSplit15Ctx *ctx,
                                            uint32_t m, uint32_t Y, uint32_t *root_out) {
    uint32_t not_m = ~m;
    uint32_t yMid  = (Y >> 4u) & 0x3fffu;
    uint32_t yLo   = Y & 0xfu;

#if defined(__AVX2__)
    uint16_t nm_lo = (uint16_t)(not_m & 0xffffu);
    uint16_t nm_hi = (uint16_t)(not_m >> 16u);
    int use_hi = (__builtin_popcount(nm_hi) > __builtin_popcount(nm_lo));

    const uint16_t *ta_h = use_hi ? ctx->ta_hi : ctx->ta_lo;
    const uint16_t *tb_h = use_hi ? ctx->tb_hi : ctx->tb_lo;
    uint16_t nm_h = use_hi ? nm_hi : nm_lo;
    __m256i v_la = _mm256_load_si256((const __m256i *)(use_hi ? ctx->lut_b2 : ctx->lut_b0));
    __m256i v_lb = _mm256_load_si256((const __m256i *)(use_hi ? ctx->lut_b3 : ctx->lut_b1));

    __m256i v_nm   = _mm256_set1_epi16((short)nm_h);
    __m256i v_yLo  = _mm256_set1_epi16((short)yLo);
    __m256i v_0f   = _mm256_set1_epi16(0x000f);
    __m256i v_zero = _mm256_setzero_si256();
    __m256i v_sign = _mm256_set1_epi16((short)0x8000u);

    for (uint32_t c4 = 0; c4 < 2u; c4++) {
        uint32_t off = (16384u - yMid - c4) & 0x3fffu;
        __m256i v_c4_xor = _mm256_set1_epi16(c4 ? (short)0x8000u : 0);

        for (uint32_t aMid = 0; aMid < 16384u; aMid += 16u) {
            __m128i pa16 = _mm_load_si128((const __m128i *)(ctx->pa + aMid));
            __m128i pb16 = _mm_loadu_si128((const __m128i *)(ctx->pb + aMid + off));
            __m256i v_aLo = _mm256_cvtepu8_epi16(_mm_xor_si128(pa16, pb16));
            __m256i v_bLo = _mm256_sub_epi16(v_aLo, v_yLo);
            __m256i v_idx = _mm256_and_si256(v_bLo, v_0f);

            __m256i v_xh = _mm256_xor_si256(
                _mm256_load_si256((const __m256i *)(ta_h + aMid)),
                _mm256_loadu_si256((const __m256i *)(tb_h + aMid + off)));
            __m256i v_tbh = _mm256_or_si256(
                _mm256_shuffle_epi8(v_la, v_idx),
                _mm256_slli_epi16(_mm256_shuffle_epi8(v_lb, v_idx), 8));
            v_xh = _mm256_xor_si256(v_xh, v_tbh);

            __m256i v_bad = _mm256_or_si256(
                _mm256_and_si256(v_xh, v_nm),
                _mm256_and_si256(_mm256_xor_si256(v_bLo, v_c4_xor), v_sign));
            __m256i v_ok = _mm256_cmpeq_epi16(v_bad, v_zero);
            int hit = _mm256_movemask_epi8(v_ok);
            if (__builtin_expect(hit != 0, 0)) {
                hit &= 0x55555555;
                while (hit) {
                    int lane = __builtin_ctz(hit) >> 1;
                    hit &= hit - 1;
                    uint32_t i = aMid + (uint32_t)lane;
                    uint32_t j = i + off;
                    uint32_t aLo = (uint32_t)(ctx->pa[i] ^ ctx->pb[j]);
                    uint32_t bLo = (aLo - yLo) & 0xfu;
                    uint32_t xa = (uint32_t)ctx->ta_lo[i] | ((uint32_t)ctx->ta_hi[i] << 16u);
                    uint32_t xb = (uint32_t)ctx->tb_lo[j] | ((uint32_t)ctx->tb_hi[j] << 16u);
                    uint32_t x  = xa ^ xb ^ ctx->tblo32[bLo];
                    if ((x & not_m) == 0u && sigmaDiff(x) == Y) {
                        *root_out = x;
                        return 1;
                    }
                }
            }
        }
    }
    return 0;
#else
    for (uint32_t c4 = 0; c4 < 2u; c4++) {
        uint32_t off = (16384u - yMid - c4) & 0x3fffu;
        for (uint32_t i = 0; i < 16384u; i++) {
            uint32_t j = i + off;
            uint32_t aLo = (uint32_t)(ctx->pa[i] ^ ctx->pb[j]);
            if ((aLo < yLo) != (c4 != 0u)) continue;
            uint32_t bLo = (aLo - yLo) & 0xfu;
            uint32_t xa = (uint32_t)ctx->ta_lo[i] | ((uint32_t)ctx->ta_hi[i] << 16u);
            uint32_t xb = (uint32_t)ctx->tb_lo[j] | ((uint32_t)ctx->tb_hi[j] << 16u);
            uint32_t x  = xa ^ xb ^ ctx->tblo32[bLo];
            if ((x & not_m) == 0u && sigmaDiff(x) == Y) {
                *root_out = x;
                return 1;
            }
        }
    }
    return 0;
#endif
}

/* ============================================================================
 * 9. Masked sigmaDiff (x subset m) GF(2)-Echelon Pre-Branch Carry-Pruned DFS
 * ============================================================================ */

typedef struct {
    uint32_t dep_d;
    uint32_t dep_r0;
    uint32_t col_d;
    uint32_t col_r0;
    uint32_t bit_d;   /* 0 => pre-branch parity check; else (1u << idx_d) */
    uint32_t bit_r0;  /* 0 => A_j forced (no branch); else (1u << idx_r0) */
} MaskedSigmaDiffOp;

typedef struct {
    MaskedSigmaDiffOp ops[32];
    int depth;
} MaskedSigmaDiffPlan;

/* Compile exact bit-by-bit GF(2) echelon & pre-branch pruning plan for V_m = {x | x & ~m == 0}.
 * Lean: WordRecurrences.StepLeanFirstR20AffineAndSubmask.{sigmaDiff_bit_xor_eq_carry,
 *       masked_gf2_parity_sound, masked_sigmaDiff_unique_of_inj} */
static inline void masked_sigmaDiff_compile(uint32_t m, MaskedSigmaDiffPlan *plan) {
    uint32_t piv_vec[32] = {0};
    uint8_t  piv_idx[32] = {0};
    int8_t   idx_d[32], idx_r0[32];
    int w = __builtin_popcount(m), rank = 0, depth = 0;

    for (int j = 0; j < 32 && rank < w; j++) {
        uint32_t r0 = ((1u << ((j + 2) & 31)) | (1u << ((j + 13) & 31)) | (1u << ((j + 22) & 31))) & m;
        uint32_t r1 = ((1u << ((j + 6) & 31)) | (1u << ((j + 11) & 31)) | (1u << ((j + 25) & 31))) & m;
        uint32_t d  = r0 ^ r1;

        uint32_t rem = d, dep = 0u;
        while (rem) {
            int p = __builtin_ctz(rem);
            if (piv_vec[p]) { rem ^= piv_vec[p]; dep ^= (1u << piv_idx[p]); } else break;
        }
        plan->ops[j].dep_d = dep;
        if (!rem) {
            idx_d[j] = -1;
            plan->ops[j].bit_d = 0u;
        } else {
            int p = __builtin_ctz(rem);
            piv_vec[p] = rem;
            piv_idx[p] = (uint8_t)rank;
            idx_d[j] = (int8_t)rank;
            plan->ops[j].bit_d = 1u << rank;
            rank++;
        }

        if (rank == w) {
            plan->ops[j].dep_r0 = 0u;
            idx_r0[j] = -1;
            plan->ops[j].bit_r0 = 0u;
            depth = j + 1;
            break;
        }

        rem = r0; dep = 0u;
        while (rem) {
            int p = __builtin_ctz(rem);
            if (piv_vec[p]) { rem ^= piv_vec[p]; dep ^= (1u << piv_idx[p]); } else break;
        }
        plan->ops[j].dep_r0 = dep;
        if (!rem) {
            idx_r0[j] = -1;
            plan->ops[j].bit_r0 = 0u;
        } else {
            int p = __builtin_ctz(rem);
            piv_vec[p] = rem;
            piv_idx[p] = (uint8_t)rank;
            idx_r0[j] = (int8_t)rank;
            plan->ops[j].bit_r0 = 1u << rank;
            rank++;
        }
        depth = j + 1;
    }

    uint32_t row_inv[32] = {0}, col_x[32] = {0};
    for (int p = 31; p >= 0; p--) {
        if (!(m & (1u << p))) continue;
        uint32_t rinv = 1u << piv_idx[p];
        uint32_t rest = piv_vec[p] & ~(1u << p);
        while (rest) {
            int q = __builtin_ctz(rest);
            rinv ^= row_inv[q];
            rest &= rest - 1u;
        }
        row_inv[p] = rinv;
        uint32_t t = rinv;
        while (t) {
            int idx = __builtin_ctz(t);
            col_x[idx] |= (1u << p);
            t &= t - 1u;
        }
    }

    for (int j = 0; j < depth; j++) {
        plan->ops[j].col_d  = (idx_d[j]  >= 0) ? col_x[idx_d[j]]  : 0u;
        plan->ops[j].col_r0 = (idx_r0[j] >= 0) ? col_x[idx_r0[j]] : 0u;
    }
    plan->depth = depth;
}

/* Exact iterative DFS solver for sigmaDiff(x) == Y subject to x subset m (<= 2^(popcount(m)/2) leaves!).
 * Lean: WordRecurrences.StepLeanFirstR20AffineAndSubmask.{mem_maskedPrefixSolver_iff,
 *       sigmaDiff_bit_xor_eq_carry, masked_gf2_parity_sound} */
static inline int solve_sigmaDiff_masked_dfs(uint32_t m, uint32_t Y,
                                             uint32_t *root_out, uint64_t *leaves_out) {
    MaskedSigmaDiffPlan plan;
    masked_sigmaDiff_compile(m, &plan);

    uint32_t stk_st[32], stk_x[32];
    uint8_t  stk_j[32], stk_bor[32];
    int sp = 0, j = 0;
    uint32_t state = 0u, x_cur = 0u, bor = 0u;
    uint64_t lvs = 0u;

    for (;;) {
        while (j < plan.depth) {
            const MaskedSigmaDiffOp *op = &plan.ops[j];
            uint32_t yj = (Y >> j) & 1u;
            uint32_t val_d = yj ^ bor;
            uint32_t par_d = op->dep_d ? (uint32_t)__builtin_parity(state & op->dep_d) : 0u;
            if (!op->bit_d) {
                if (val_d != par_d) goto pop_stack;
            } else if (val_d ^ par_d) {
                state |= op->bit_d;
                x_cur ^= op->col_d;
            }
            if (!op->bit_r0) {
                if (j + 1 == plan.depth) { j++; break; }
                uint32_t aj = op->dep_r0 ? (uint32_t)__builtin_parity(state & op->dep_r0) : 0u;
                bor = (uint32_t)(aj - yj - bor) >> 31u;
                j++;
            } else {
                uint32_t par_r0 = op->dep_r0 ? (uint32_t)__builtin_parity(state & op->dep_r0) : 0u;
                stk_j[sp]   = (uint8_t)(j + 1);
                stk_st[sp]  = par_r0 ? state : (state | op->bit_r0);
                stk_x[sp]   = par_r0 ? x_cur : (x_cur ^ op->col_r0);
                stk_bor[sp] = (uint8_t)((uint32_t)(1u - yj - bor) >> 31u);
                sp++;
                if (par_r0) { state |= op->bit_r0; x_cur ^= op->col_r0; }
                bor = (uint32_t)(0u - yj - bor) >> 31u;
                j++;
            }
        }
        lvs++;
        if (sigmaDiff(x_cur) == Y) {
            *root_out = x_cur;
            if (leaves_out) *leaves_out += lvs;
            return 1;
        }
    pop_stack:
        if (sp == 0) break;
        sp--;
        j = stk_j[sp]; state = stk_st[sp]; x_cur = stk_x[sp]; bor = stk_bor[sp];
    }
    if (leaves_out) *leaves_out += lvs;
    return 0;
}

#endif /* SHA256_LEAN_LIB_H */
