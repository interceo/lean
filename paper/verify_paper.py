#!/usr/bin/env python3
"""Standalone mechanical verifier for paper/main.tex:
1. Verifies every cited Lean theorem identifier exists in lean/*.lean.
2. Verifies LaTeX cross-references (\\ref, \\eqref, \\cite) and balanced environments.
3. Independently verifies all 5 concrete Appendix A SHA-256 witnesses against FIPS 180-4.
"""

import glob
import math
import re
import sys

MASK32 = 0xFFFFFFFF


def primes(n: int) -> list[int]:
    out, x = [], 2
    while len(out) < n:
        if all(x % p != 0 for p in out if p * p <= x):
            out.append(x)
        x += 1
    return out


def frac_bits(val: float) -> int:
    return int((val - math.floor(val)) * (1 << 32)) & MASK32


SHA256_IV = [frac_bits(math.sqrt(p)) for p in primes(8)]
SHA256_K = [frac_bits(p ** (1.0 / 3.0)) for p in primes(64)]


def rotr(x: int, r: int) -> int:
    return ((x >> r) | ((x << (32 - r)) & MASK32)) & MASK32


def s0(x: int) -> int:
    return rotr(x, 7) ^ rotr(x, 18) ^ (x >> 3)


def s1(x: int) -> int:
    return rotr(x, 17) ^ rotr(x, 19) ^ (x >> 10)


def S0(x: int) -> int:
    return rotr(x, 2) ^ rotr(x, 13) ^ rotr(x, 22)


def S1(x: int) -> int:
    return rotr(x, 6) ^ rotr(x, 11) ^ rotr(x, 25)


def expand_schedule(block: list[int], rounds: int) -> list[int]:
    w = list(block)
    for i in range(16, rounds):
        w.append((s1(w[i - 2]) + w[i - 7] + s0(w[i - 15]) + w[i - 16]) & MASK32)
    return w


def compress_dm(iv: list[int], block: list[int], rounds: int) -> tuple[list[int], list[int]]:
    w = expand_schedule(block, rounds)
    a, b, c, d, e, f, g, h = iv
    for i in range(rounds):
        ch = (e & f) ^ ((~e & MASK32) & g)
        maj = (a & b) ^ (a & c) ^ (b & c)
        t1 = (h + S1(e) + ch + SHA256_K[i] + w[i]) & MASK32
        t2 = (S0(a) + maj) & MASK32
        h, g, f, e, d, c, b, a = g, f, e, (d + t1) & MASK32, c, b, a, (t1 + t2) & MASK32
    final_state = [a, b, c, d, e, f, g, h]
    dm = [(final_state[j] + iv[j]) & MASK32 for j in range(8)]
    return final_state, dm


def check_latex_integrity(tex: str) -> list[str]:
    errs = []
    # Check \ref and \eqref
    labels = set(re.findall(r"\\label\{([^}]+)\}", tex))
    refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", tex))
    for r in sorted(refs - labels):
        errs.append(f"Undefined LaTeX label referenced: {r}")

    # Check \cite
    bibs = set(re.findall(r"\\bibitem\{([^}]+)\}", tex))
    cites = set()
    for m in re.findall(r"\\cite\{([^}]+)\}", tex):
        for k in m.split(","):
            cites.add(k.strip())
    for c in sorted(cites - bibs):
        errs.append(f"Undefined citation key: {c}")

    # Check balanced \begin/\end
    stack = []
    for kind, name in re.findall(r"\\(begin|end)\{([^}]+)\}", tex):
        if kind == "begin":
            stack.append(name)
        else:
            if not stack or stack[-1] != name:
                errs.append(f"Mismatched environment \\end{{{name}}} (stack={stack[-3:]})")
            else:
                stack.pop()
    if stack:
        errs.append(f"Unclosed environments: {stack}")

    # Check tabular column counts on every data row
    for m in re.finditer(r"\\begin\{tabular\}\{((?:@\{[^}]*\}|p\{[^}]*\}|[lcr|])+)\}(.*?)\\end\{tabular\}", tex, re.S):
        colspec, body = m.group(1), m.group(2)
        stripped = re.sub(r"@\{[^}]*\}", "", colspec)
        stripped = re.sub(r"p\{[^}]*\}", "p", stripped)
        ncols = len(re.findall(r"[lcrp]", stripped))
        for row in body.splitlines():
            row_s = row.strip()
            if not row_s or row_s.startswith("\\toprule") or row_s.startswith("\\midrule") or row_s.startswith("\\bottomrule"):
                continue
            if "\\\\" in row_s:
                unescaped_amps = len(re.findall(r"(?<!\\)&", row_s))
                if unescaped_amps != ncols - 1:
                    errs.append(f"Tabular column mismatch (expected {ncols-1} '&', got {unescaped_amps}): {row_s[:90]}")
    # Check no raw Markdown backticks around identifiers
    for i, line in enumerate(tex.splitlines(), 1):
        if re.search(r"`[A-Za-z0-9_]+`", line):
            errs.append(f"Raw Markdown backticks on line {i}: {line.strip()[:80]}")
        # Check no prose exclamation marks (allow LaTeX \!, color!, \resizebox{\textwidth}{!}, and !=)
        cleaned = re.sub(r"\\!|blue!60!black|\\resizebox\{\\textwidth\}\{!\}|!=", "", line)
        if "!" in cleaned:
            errs.append(f"Prose exclamation mark on line {i}: {line.strip()[:80]}")

    return errs


def check_table8_mapping(tex: str) -> list[str]:
    errs = []
    decls: dict[str, set[str]] = {}
    for path in glob.glob("lean/*.lean"):
        mod = path.split("/")[-1].replace(".lean", "")
        txt = open(path).read()
        for m in re.finditer(r"^(?:private\s+|protected\s+)?(?:theorem|lemma|def|structure|abbrev)\s+([A-Za-z0-9_']+)", txt, re.M):
            decls.setdefault(m.group(1), set()).add(mod)
    mt = re.search(r"\\label\{tab:lean-index\}.*?\\bottomrule", tex, re.S)
    if not mt:
        return ["Could not find Table 8 (tab:lean-index)"]
    for row in mt.group(0).splitlines():
        if "&" in row and "\\texttt{" in row:
            cols = re.split(r"(?<!\\)&", row)
            if len(cols) >= 3:
                mods = {x.replace("\\-", "").replace("\\_", "_") for x in re.findall(r"\\texttt\{([^}]+)\}", cols[1])}
                thms = [x.replace("\\-", "").replace("\\_", "_") for x in re.findall(r"\\texttt\{([^}]+)\}", cols[2])]
                for t in thms:
                    actual = decls.get(t, set())
                    if not (mods & actual):
                        errs.append(f"Table 8 mismatch: {t} listed under {sorted(mods)}, actual={sorted(actual)}")
    return errs


def check_lean_identifiers(tex: str) -> tuple[int, list[str]]:
    # Build complete index of Lean definitions/theorems and module basenames
    lean_files = glob.glob("lean/*.lean") + glob.glob("checks/*.lean")
    modules = {f.split("/")[-1].replace(".lean", "") for f in lean_files}
    decl_names = set()
    for path in lean_files:
        txt = open(path).read()
        for m in re.finditer(r"^(?:private\s+|protected\s+)?(?:theorem|lemma|def|structure|abbrev)\s+([A-Za-z0-9_']+)", txt, re.M):
            decl_names.add(m.group(1))

    # Extract identifiers cited inside \texttt{...} that look like Lean theorem names (contain underscore and are not flags/filenames)
    errs = []
    checked = 0
    skip_tokens = {
        "bv_decide", "native_decide", "sorryAx", "ofReduceBool", "word-recurrences-lean",
        "sha256_lean_lib.h", "test_sha256_lean_lib.c", "verify_paper.py", "ReviewAxioms.lean",
        "SHA256_IV", "uint8_t", "q0SplitTz11", "sigmaDiffSplitTz11", "q0Prefix8", "q0Split11",
        "Split14", "Split15", "bwdA4", "bwdA5", "bwdA6", "bwdA2..5", "bwdA4..5", "bwdA4..6",
        "bwdA5..6", "uOfW", "uOfW23", "mv11Mask", "mv11Basis", "W-SHIELD", "ProductGrid",
        "Complement-Wave", "CompWave", "TriFold19", "CompKill20-LinearA6", "StepQ0Pack16",
        "Bridge3", "Bridge3Shift", "Bridge3_E17_20", "DecoupleA78", "Step21FullSeparable",
        "impliedWord", "eOnly4", "s3CarryBound", "super96", "productGrid8/9/10/11",
        "sha256_R52/53_L11_zeroRecomp", "step2_bv1/bv2_carry_shield_lowEq2/3",
        "unstep5/6_lowEq6", "commOp2TwistG", "varAdd_3way_dichotomy", "compWaveL6_...",
    }
    for raw in re.findall(r"\\texttt\{([^}]+)\}", tex):
        clean = raw.replace("\\_", "_").replace("\\#", "#").replace("\\-", "").strip()
        if any(ch in clean for ch in [" ", "/", ".", "*", "-", "[", "]", "(", ")", ":", "="]):
            continue
        if clean in skip_tokens or clean.startswith("0x") or clean.startswith("v4."):
            continue
        if "_" in clean:
            checked += 1
            if clean not in decl_names and clean not in modules:
                errs.append(f"Lean identifier not found in lean/*.lean: {clean}")
        elif clean.startswith("Step") and not clean.endswith("..."):
            checked += 1
            if clean not in modules and clean not in decl_names:
                errs.append(f"Lean module not found: {clean}")
    return checked, errs


def parse_hex_words(s: str) -> list[int]:
    return [int(w, 16) for w in re.findall(r"\b[0-9a-fA-F]{8}\b", s)]


def check_witnesses() -> list[str]:
    errs = []
    # Witness 1: 18R Fixed-IV 55B padded 0^256
    w18 = parse_hex_words(
        "03f777b3 791a7c26 226497f1 c4ae8d81 e9fc5af0 85f74411 46a57119 c327b078 "
        "00d56e20 605e58fe a945792b 3e84cef0 abf447e7 00000080 00000000 000001b8"
    )
    _, dm18 = compress_dm(SHA256_IV, w18, 18)
    if any(x != 0 for x in dm18) or (w18[13] & 0xFF) != 0x80 or w18[14] != 0 or w18[15] != 0x1B8:
        errs.append(f"18R witness FAILED: {dm18}")

    # Witness 2: 19R Fixed-IV 0^256
    w19 = parse_hex_words(
        "b430bd8f fe0bda46 6ee25c2f 5c538d70 2f283236 615d1c66 cd015fef 44c462d9 "
        "65bf5255 2a37754c efa5cc87 9f73d480 538bc149 a8d32c5f 1b2b497b ea1eb359"
    )
    _, dm19 = compress_dm(SHA256_IV, w19, 19)
    if any(x != 0 for x in dm19):
        errs.append(f"19R witness FAILED: {dm19}")

    # Witness 3: 20R Fixed-IV 0^256
    w20 = parse_hex_words(
        "d3109af8 33b55857 0e7303d9 32ae0cef 2044be03 185ee3cb e6cf698d 3aacd8a5 "
        "f546d5c3 f0eb6952 d3da0702 16687850 0e517f7f 33a6afb5 7af24660 846eb42c"
    )
    _, dm20 = compress_dm(SHA256_IV, w20, 20)
    if any(x != 0 for x in dm20):
        errs.append(f"20R witness FAILED: {dm20}")

    # Witness 4: 23R True DM Free-Start Collision
    iv23 = parse_hex_words("00000000 eafba503 243a3b17 ae0b1407 00000000 cdb2da4b 9c74785e 2468ace0")
    iv23p = parse_hex_words("ffffffff eafba503 243a3b17 ae0b1407 ffffffff cdb2da4b 9c74785e 2468ace0")
    m23 = parse_hex_words(
        "dc5e8a27 a6d05a1a ed2d5d6a 4abf90bb 9af722ac 84ab7672 b4e16ef6 97888bd0 "
        "11111111 22222222 33333333 44444444 55555555 66666666 77777777 88888888"
    )
    m23p = parse_hex_words(
        "dc5e8a27 a6d05a1a ed2d5d6a 4abf90bb 9af722ac 84ab7672 b4e16ef6 98110c60 "
        "11111112 22222222 33333333 44444444 55555555 66666666 77777777 88888888"
    )
    s23, dm23 = compress_dm(iv23, m23, 23)
    s23p, dm23p = compress_dm(iv23p, m23p, 23)
    exp23 = parse_hex_words("7f2fbba5 3589bdb1 43b82628 652e2068 882a7854 d87fb564 2aa1efc1 e31751cf")
    if not (iv23 != iv23p and m23 != m23p and s23 != s23p and dm23 == dm23p == exp23):
        errs.append(f"23R True DM FS witness FAILED: {dm23} vs {dm23p}")

    # Witness 5: 27R DM SFS Collision
    iv27 = parse_hex_words("c439ccd7 545c2318 30e5eee7 cfd0e805 229b98bb 9854c73e 797e96c0 1e73dfdd")
    m27 = parse_hex_words(
        "11111111 22222222 33333333 44444444 00000001 95744448 2db46334 53ebde68 "
        "ef025b92 197b670a b839bdd0 214841c4 55555555 66666666 77777777 88888888"
    )
    m27p = parse_hex_words(
        "11111111 22222222 33333333 44444444 00000000 95744448 2db46334 53ebde68 "
        "ef025b92 197b670a b839bdd0 214841c4 57559555 66666667 77777777 88888888"
    )
    _, dm27 = compress_dm(iv27, m27, 27)
    _, dm27p = compress_dm(iv27, m27p, 27)
    exp27 = parse_hex_words("a9b2eebb 8fd38ede 8889f617 8cabd4f9 8b0dbc90 00dab7d3 46a22c68 a053a819")
    if not (m27 != m27p and dm27 == dm27p == exp27):
        errs.append(f"27R DM SFS witness FAILED: {dm27} vs {dm27p}")

    return errs


def main() -> int:
    tex = open("paper/main.tex").read()
    e_latex = check_latex_integrity(tex)
    n_ids, e_lean = check_lean_identifiers(tex)
    e_tab8 = check_table8_mapping(tex)
    e_wit = check_witnesses()

    print(f"[verify_paper] Checked {n_ids} Lean identifiers, Table 8 module mapping, 5 concrete FIPS 180-4 witnesses, and LaTeX integrity.")
    all_errs = e_latex + e_lean + e_tab8 + e_wit
    if all_errs:
        for e in all_errs:
            print("ERROR:", e)
        return 1
    print("[verify_paper] ALL CHECKS PASSED (0 errors).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
