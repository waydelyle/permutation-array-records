#!/usr/bin/env python3
"""
Portable clean-room stress test of both infinite-family theorems in proof.md:
  Theorem 1: M(q^2 + 2, q^2 + 1) >= q(q^2 - 1) + 12  for all prime powers q >= 13
  Theorem 2: M(q^2 + 3, q^2 + 2) >= q(q^2 - 1) + 9   for all prime powers q >= 11

Builds GF(q) from first principles across prime fields and non-prime prime
powers in characteristics 2, 3, 5, and larger primes:
  q in {11, 13, 16, 17, 19, 25, 27, 32}

For each (q, r) case, constructs the full permutation array of size
M = q(q^2 - 1) + 12 (r = 2) or M = q(q^2 - 1) + 9 (r = 3), checks that every
row is a strict bijection on {0, ..., n - 1}, and verifies via exact bitset
cell-incidence tracking that NO two distinct rows agree in >= 2 positions.
After mathematical verification, checks repository inventory, Lean static
certificates, .zenodo.json metadata, codebook sizes, diagnostic figure,
SHA256SUMS, and pinned immutable release digests.

Usage:
  python3 verification/stress_test_theorems.py              # quick suite (q <= 19, plus GF(25,27,32) algebraic checks)
  python3 verification/stress_test_theorems.py --full       # exhaustive permutation-level check for all q up to 32
  python3 verification/stress_test_theorems.py --q 11 13 16 # custom subset
  python3 verification/stress_test_theorems.py --selftest   # run isolated self-test suite
"""
import sys

sys.dont_write_bytecode = True

import argparse
from array import array
import os
import stat
import subprocess
import tempfile
import time

_SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if _SCRIPT_DIR not in sys.path:
    sys.path.insert(0, _SCRIPT_DIR)

import release_guard as rg


class GF:
    """Minimal finite field GF(p^k) built from a monic irreducible polynomial over F_p."""

    def __init__(self, p: int, mod_poly: list[int]):
        p = rg.require_strict_int(p, "p")
        rg.require(p >= 2, "Field characteristic p must be >= 2")
        rg.require(type(mod_poly) is list and len(mod_poly) >= 2, "mod_poly must be a list of length >= 2")
        for idx, coeff in enumerate(mod_poly):
            rg.require_strict_int(coeff, f"mod_poly[{idx}]")
        self.p = p
        self.k = len(mod_poly) - 1
        self.q = p ** self.k
        self.mod_poly = [c % p for c in mod_poly]
        rg.require(self.mod_poly[-1] == 1, "mod_poly must be monic")
        self.add_tbl = [[0] * self.q for _ in range(self.q)]
        self.sub_tbl = [[0] * self.q for _ in range(self.q)]
        self.mul_tbl = [[0] * self.q for _ in range(self.q)]
        self.inv_tbl = [0] * self.q

        polys = [self._int_to_poly(i) for i in range(self.q)]
        for a in range(self.q):
            pa = polys[a]
            for b in range(self.q):
                pb = polys[b]
                self.add_tbl[a][b] = self._poly_to_int([(pa[i] + pb[i]) % p for i in range(self.k)])
                self.sub_tbl[a][b] = self._poly_to_int([(pa[i] - pb[i]) % p for i in range(self.k)])
                prod = [0] * (2 * self.k - 1)
                for i in range(self.k):
                    for j in range(self.k):
                        prod[i + j] = (prod[i + j] + pa[i] * pb[j]) % p
                for deg in range(2 * self.k - 2, self.k - 1, -1):
                    c = prod[deg]
                    if c != 0:
                        for j in range(self.k + 1):
                            prod[deg - self.k + j] = (prod[deg - self.k + j] - c * self.mod_poly[j]) % p
                self.mul_tbl[a][b] = self._poly_to_int(prod[:self.k])

        for a in range(1, self.q):
            invs = [b for b in range(1, self.q) if self.mul_tbl[a][b] == 1]
            if len(invs) != 1:
                raise ValueError(f"Not a field: p={p}, mod={mod_poly}, a={a}")
            self.inv_tbl[a] = invs[0]

        self.gen = None
        for g in range(1, self.q):
            x = 1
            seen = set()
            for _ in range(self.q - 1):
                seen.add(x)
                x = self.mul_tbl[x][g]
            if len(seen) == self.q - 1:
                self.gen = g
                break
        if self.gen is None:
            raise ValueError(f"No multiplicative generator for GF({self.q})")

    def _int_to_poly(self, x: int) -> list[int]:
        res = []
        for _ in range(self.k):
            res.append(x % self.p)
            x //= self.p
        return res

    def _poly_to_int(self, poly: list[int]) -> int:
        v = 0
        for c in reversed(poly):
            v = v * self.p + (c % self.p)
        return v

    def add(self, a: int, b: int) -> int:
        return self.add_tbl[a][b]

    def sub(self, a: int, b: int) -> int:
        return self.sub_tbl[a][b]

    def mul(self, a: int, b: int) -> int:
        return self.mul_tbl[a][b]

    def inv(self, a: int) -> int:
        if a == 0:
            raise ZeroDivisionError("Zero has no multiplicative inverse")
        return self.inv_tbl[a]

    def div(self, a: int, b: int) -> int:
        return self.mul_tbl[a][self.inv(b)]

    def find_irred_quadratic(self) -> tuple[int, int]:
        """Find (B, D) in K^2 such that t^2 - D*t - B has no roots in K."""
        for B in range(1, self.q):
            for D in range(self.q):
                has_root = False
                for t in range(self.q):
                    val = self.sub(self.sub(self.mul(t, t), self.mul(D, t)), B)
                    if val == 0:
                        has_root = True
                        break
                if not has_root:
                    return B, D
        raise ValueError(f"No irreducible quadratic over GF({self.q})")


PROOF_MD_TABLES = {
    (2, 13): (
        [6, 10, 0, 8, 2, 7, 9, 4, 5, 3, 12, 1],
        [4, 3, 10, 7, 5, 6, 8, 1, 11, 9, 2, 12],
    ),
    (2, 17): (
        [7, 4, 10, 13, 1, 12, 6, 2, 14, 16, 15, 5],
        [14, 6, 10, 5, 11, 8, 13, 12, 4, 16, 7, 3],
    ),
    (2, 19): (
        [10, 0, 6, 12, 17, 2, 1, 4, 3, 11, 8, 15],
        [9, 6, 17, 5, 4, 14, 3, 18, 1, 16, 7, 2],
    ),
    (3, 11): (
        [1, 8, 5, 3, 6, 4, 9, 2, 7],
        [7, 8, 2, 3, 9, 6, 4, 5, 10],
    ),
    (3, 13): (
        [3, 10, 6, 11, 1, 2, 4, 8, 0],
        [7, 9, 8, 3, 1, 2, 4, 5, 11],
    ),
}

FIELDS_SPEC = {
    11: (11, [0, 1]),
    13: (13, [0, 1]),
    16: (2,  [1, 1, 0, 0, 1]),       # x^4 + x + 1 over F_2
    17: (17, [0, 1]),
    19: (19, [0, 1]),
    25: (5,  [2, 0, 1]),             # x^2 + 2 over F_5
    27: (3,  [1, 2, 0, 1]),          # x^3 + 2x + 1 over F_3
    32: (2,  [1, 0, 1, 0, 0, 1]),    # x^5 + x^2 + 1 over F_2
}


def check_section5_tables(tables: dict | None = None) -> None:
    print("=== Checking Section 5 explicit tables in proof.md ===")
    src_tables = PROOF_MD_TABLES if tables is None else tables
    for (r, q), (outputs, claimed_slopes) in src_tables.items():
        rg.require_strict_int(r, "r")
        rg.require_strict_int(q, "q")
        rg.require(r in (2, 3), f"Unsupported r={r}")
        m = 12 if r == 2 else 9
        rg.require(
            isinstance(outputs, (list, tuple)) and isinstance(claimed_slopes, (list, tuple)),
            f"Table outputs and slopes must be sequences for r={r}, q={q}",
        )
        if len(outputs) != m or len(claimed_slopes) != m:
            raise ValueError(f"Table length mismatch for r={r}, q={q}")
        for x in outputs:
            rg.require_strict_int(x, "table output")
            if not (0 <= x < q):
                raise ValueError(f"Out-of-range output {x} in table r={r}, q={q}")
        if len(set(outputs)) != m:
            raise ValueError(f"Duplicate output in table r={r}, q={q}")
        for s in claimed_slopes:
            rg.require_strict_int(s, "claimed slope")
            if not (0 < s < q):
                raise ValueError(f"Out-of-range claimed slope {s} in table r={r}, q={q}")
        computed_slopes = []
        for g in range(0, m, 3):
            for off in range(3):
                i = g + off
                j = g + (off + 1) % 3
                num = (outputs[j] - outputs[i]) % q
                den = (j - i) % q
                slope = (num * pow(den, q - 2, q)) % q
                computed_slopes.append(slope)
        if computed_slopes != list(claimed_slopes):
            raise ValueError(
                f"Slope mismatch for r={r}, q={q}: got {computed_slopes}, claimed {claimed_slopes}"
            )
        if 0 in computed_slopes:
            raise ValueError(f"Zero slope in table r={r}, q={q}")
        if len(set(computed_slopes)) != m:
            raise ValueError(f"Duplicate slope in table r={r}, q={q}")
        print(f"  TABLE OK: r={r}, q={q:2d} -> {m:2d} distinct outputs, {m:2d} distinct nonzero slopes")


def prepare_external_out_dir(
    raw_out_dir: str,
    repo_root: str,
) -> tuple[int, tuple[str, ...], set[tuple[int, int]], tuple[int, int] | None]:
    """Validate and bind an external output directory for optional .u16 export."""
    res = rg.resolve_safe_path(raw_out_dir, allow_missing_tail=True, expect_dir=True)
    raw_parts = tuple(p for p in raw_out_dir.split("/") if p and p not in (".", ".."))
    rg.reject_git_components(raw_parts, "--out-dir")
    rg.reject_git_components(rg.path_components(res.existing_ancestor), "--out-dir")
    rg.reject_git_components(res.pending_tail, "--out-dir")

    ancestor_fd, _ident = rg.open_bound_directory(res.existing_ancestor)
    try:
        inside, _rel = rg.is_within_directory(res.existing_ancestor, repo_root)
        rg.require(not inside, f"--out-dir must be outside repository root: {raw_out_dir!r}")
        protected, canonical_fig_id = rg.collect_protected_inodes(
            repo_root,
            exclude_rel=rg.CANONICAL_FIGURE_REL,
        )
        return ancestor_fd, res.pending_tail, protected, canonical_fig_id
    except Exception:
        os.close(ancestor_fd)
        raise


def build_and_verify(
    K: GF,
    r: int,
    verify_rows: bool = True,
    out_binding: tuple[int, tuple[str, ...], set[tuple[int, int]], tuple[int, int] | None] | None = None,
) -> None:
    """
    Construct the algebraic setup and (when verify_rows=True) every permutation
    specified in Sections 1-5 of proof.md, checking strict bijectivity and exact
    pairwise Hamming distance >= n - 1 across all M*(M-1)/2 unordered pairs.
    """
    rg.require_strict_int(r, "r")
    rg.require(r in (2, 3), f"Unsupported r={r}")
    rg.require(type(verify_rows) is bool, "verify_rows must be bool")

    t0 = time.time()
    q = K.q
    n = q * q + r
    num_rec = 12 if r == 2 else 9
    expected_M = q * (q * q - 1) + num_rec

    # Step 1: Irreducible quadratic -> T = [[0, B], [1, D]]
    B, D = K.find_irred_quadratic()

    def apply_T(v0: int, v1: int) -> tuple[int, int]:
        return (K.mul(B, v1), K.add(v0, K.mul(D, v1)))

    for a in range(q):
        det = K.sub(K.sub(K.mul(a, a), K.mul(D, a)), B)
        if det == 0:
            raise ValueError(f"Quadratic has root a={a} in GF({q})")

    # Step 2: Complementary nonhorizontal subspace lists P and Q
    P = list(range(r))
    forbidden = set(P)
    for u in P:
        t0v, t1v = apply_T(u, 1)
        if t1v != 0:
            forbidden.add(K.div(t0v, t1v))
    Q = [u for u in range(q) if u not in forbidden][:r]
    if len(Q) != r:
        raise ValueError(f"Failed to select {r} complementary subspaces Q for q={q}")

    for h in range(r):
        if P[h] in Q:
            raise ValueError(f"P[{h}] collides with Q for q={q}")
        t0v, t1v = apply_T(P[h], 1)
        if t1v != 0 and K.div(t0v, t1v) in Q:
            raise ValueError(f"T(P[{h}]) collides with Q for q={q}")

    # Step 3: Output bijection e and matrix assignment A
    if (r, q) in PROOF_MD_TABLES:
        if K.k != 1:
            raise ValueError(f"Expected prime field for explicit table r={r}, q={q}")
        rec_inputs = list(range(num_rec))
        rec_outputs, rec_slopes = PROOF_MD_TABLES[(r, q)]
    else:
        z = K.gen
        rg.require(type(z) is int, f"Missing generator for GF({q})")
        zpow = [1]
        for _ in range(num_rec - 1):
            zpow.append(K.mul(zpow[-1], z))
        rec_inputs = zpow
        rec_outputs = [K.inv(x) for x in rec_inputs]
        if len(set(rec_inputs)) != num_rec:
            raise ValueError(f"Duplicate recovered inputs for q={q}, r={r}")
        if len(set(rec_outputs)) != num_rec:
            raise ValueError(f"Duplicate recovered outputs for q={q}, r={r}")
        rec_slopes = []
        for g in range(0, num_rec, 3):
            for off in range(3):
                u = g + off
                v = g + (off + 1) % 3
                slope = K.div(K.sub(rec_outputs[v], rec_outputs[u]), K.sub(rec_inputs[v], rec_inputs[u]))
                rec_slopes.append(slope)
        if 0 in rec_slopes:
            raise ValueError(f"Zero slope generated for q={q}, r={r}")
        if len(set(rec_slopes)) != num_rec:
            raise ValueError(f"Duplicate slope generated for q={q}, r={r}")

    e_map = dict(zip(rec_inputs, rec_outputs))
    rem_in = [x for x in range(q) if x not in e_map]
    rem_out = [x for x in range(q) if x not in set(rec_outputs)]
    for inp, out in zip(rem_in, rem_out):
        e_map[inp] = out
    if len(set(e_map.values())) != q:
        raise ValueError(f"Output map e is not a bijection for q={q}, r={r}")

    A_map = dict(zip(rec_inputs, rec_slopes))
    rem_mats = [m for m in range(q) if m not in set(rec_slopes)]
    if 0 not in rem_mats:
        raise ValueError(f"Matrix T (index 0) missing from remaining matrices for q={q}, r={r}")
    for inp, m in zip(rem_in, rem_mats):
        A_map[inp] = m
    if len(set(A_map.values())) != q:
        raise ValueError(f"Matrix assignment A is not a bijection for q={q}, r={r}")

    if not verify_rows:
        dt = time.time() - t0
        print(
            f"  ALGEBRA OK q={q:2d} (char {K.p:2d}, deg {K.k}) r={r}: "
            f"n={n:4d} d={n-1:4d} M={expected_M:5d} (T, P/Q, {num_rec} distinct slopes) [{dt:.2f}s]"
        )
        return

    # Step 4: Emit all M permutations and check bijectivity + exact pairwise distance >= n - 1
    q2 = q * q
    alphabet = set(range(n))
    buckets = [[0] * n for _ in range(n)]
    row_idx = 0
    at_d = 0
    all_u16 = array("H") if out_binding is not None else None

    def check_row(row: list[int]) -> None:
        nonlocal row_idx, at_d
        if len(row) != n or set(row) != alphabet:
            raise ValueError(f"Non-permutation at row {row_idx} for q={q}, r={r}")
        token = 1 << row_idx
        touched = 0
        for col, sym in zip(buckets, row):
            prev = col[sym]
            overlap = touched & prev
            if overlap:
                other = overlap.bit_length() - 1
                raise ValueError(f"Rows {other} and {row_idx} agree >= 2 times for q={q}, r={r}")
            touched |= prev
            col[sym] = prev | token
        at_d += touched.bit_count()
        row_idx += 1
        if all_u16 is not None:
            all_u16.extend(row)

    add_tbl = K.add_tbl
    sub_tbl = K.sub_tbl
    mul_tbl = K.mul_tbl

    # Ordinary rows
    for i in range(q):
        e_i = e_map[i]
        a_i = A_map[i]
        base_f0 = [0] * q2
        base_f1 = [0] * q2
        if a_i != 0:
            for x0 in range(q):
                ax0 = K.add(e_i, K.mul(a_i, K.sub(x0, i)))
                for x1 in range(q):
                    base_f0[x0 * q + x1] = ax0
                    base_f1[x0 * q + x1] = K.mul(a_i, x1)
        else:
            for x0 in range(q):
                dx0 = K.sub(x0, i)
                for x1 in range(q):
                    t0v, t1v = apply_T(dx0, x1)
                    base_f0[x0 * q + x1] = K.add(e_i, t0v)
                    base_f1[x0 * q + x1] = t1v

        solvers = []
        for h in range(r):
            ph = P[h]
            qh = Q[h]
            if a_i != 0:
                solvers.append((ph, qh, K.inv(K.sub(qh, ph)), K.inv(a_i)))
            else:
                t0v, t1v = apply_T(ph, 1)
                denom = K.sub(K.mul(qh, t1v), t0v)
                if denom == 0:
                    raise ValueError(f"Singular subspace solver for q={q}, r={r}, h={h}")
                solvers.append((ph, qh, t1v, K.inv(denom)))

        for b0 in range(q):
            add_b0 = add_tbl[b0]
            for b1 in range(q):
                if b0 == 0 and b1 == 0:
                    continue
                add_b1 = add_tbl[b1]
                row = [add_b0[base_f0[idx]] * q + add_b1[base_f1[idx]] for idx in range(q2)]
                row.extend([0] * r)
                for h in range(r):
                    if a_i != 0:
                        ph, qh, inv_qp, inv_a = solvers[h]
                        beta = mul_tbl[sub_tbl[b0][mul_tbl[ph][b1]]][inv_qp]
                        alpha = mul_tbl[sub_tbl[beta][b1]][inv_a]
                    else:
                        ph, qh, t1v, inv_den = solvers[h]
                        alpha = mul_tbl[sub_tbl[b0][mul_tbl[qh][b1]]][inv_den]
                        beta = add_tbl[b1][mul_tbl[alpha][t1v]]
                    xh = add_tbl[i][mul_tbl[alpha][ph]] * q + alpha
                    yh = add_tbl[e_i][mul_tbl[beta][qh]] * q + beta
                    if row[xh] != yh:
                        raise ValueError(f"Exchange invariant failed for q={q}, r={r}, i={i}, h={h}")
                    row[xh] = q2 + h
                    row[q2 + h] = yh
                check_row(row)

    # Recovered zero-translation rows
    for idx_rec, i in enumerate(rec_inputs):
        g = idx_rec // 3
        off = idx_rec % 3
        if r == 2:
            s = g // 2
            h = g % 2
        else:
            s = g
            h = off
        e_i = e_map[i]
        a_i = A_map[i]
        if a_i == 0:
            raise ValueError(f"Recovered row requires scalar matrix for q={q}, r={r}, i={i}")
        row = [0] * n
        for x0 in range(q):
            y0 = K.add(e_i, K.mul(a_i, K.sub(x0, i)))
            for x1 in range(q):
                row[x0 * q + x1] = y0 * q + K.mul(a_i, x1)
        for j in range(r):
            row[q2 + j] = q2 + ((j + s) % r)
        ci_idx = i * q
        row[ci_idx], row[q2 + h] = row[q2 + h], row[ci_idx]
        check_row(row)

    if row_idx != expected_M:
        raise ValueError(f"Row count mismatch for q={q}, r={r}: got {row_idx}, expected {expected_M}")
    total_pairs = expected_M * (expected_M - 1) // 2
    at_n = total_pairs - at_d

    if out_binding is not None and all_u16 is not None:
        ancestor_fd, pending_tail, protected, canonical_fig_id = out_binding
        if sys.byteorder != "little":
            all_u16.byteswap()
        dst_name = f"stress_q{q}_r{r}.u16"
        rg.publish_bytes_via_dir_fd(
            ancestor_fd,
            pending_tail,
            dst_name,
            all_u16.tobytes(),
            protected_inodes=protected,
            forbidden_extra_inode=canonical_fig_id,
        )

    dt = time.time() - t0
    print(
        f"  PASS q={q:2d} (char {K.p:2d}, deg {K.k}) r={r}: "
        f"n={n:4d} d={n-1:4d} M={expected_M:5d} pairs={total_pairs:,} "
        f"at_d={at_d:,} at_n={at_n:,} [{dt:.2f}s]"
    )


def verify_repository_release(repo_root: str) -> None:
    """
    Validate repository inventory, .git structure, .zenodo.json + ORCID,
    static Lean certificates, codebook sizes, diagnostic PNG structure,
    and post-semantic SHA256SUMS + pinned IMMUTABLE_RELEASE_SHA256 digests
    using a single-read bytes_cache.
    """
    bytes_cache: dict[str, bytes] = {}
    rg.scan_repo_inventory(repo_root, allow_missing_canonical_figure=False)
    rg.validate_zenodo_metadata(repo_root, bytes_cache=bytes_cache)
    rg.audit_lean_files(repo_root, bytes_cache=bytes_cache)
    rg.verify_codebook_sizes(repo_root, bytes_cache=bytes_cache)
    fig_bytes = rg.read_regular_file_bytes(
        os.path.join(repo_root, rg.CANONICAL_FIGURE_REL),
        max_bytes=rg.CANONICAL_FIGURE_MAX_BYTES,
        cache=bytes_cache,
        cache_key=rg.CANONICAL_FIGURE_REL,
    )
    rg.validate_png_bytes(
        fig_bytes,
        max_bytes=rg.CANONICAL_FIGURE_MAX_BYTES,
        expected_size=rg.CANONICAL_FIGURE_SIZE,
        label=rg.CANONICAL_FIGURE_REL,
    )
    rg.verify_release_integrity(repo_root, bytes_cache=bytes_cache)
    print(
        f"  RELEASE INTEGRITY OK: {len(rg.EXPECTED_REPO_FILES)} files, "
        f"{len(rg.IMMUTABLE_RELEASE_SHA256)} immutable digests pinned, Lean + Zenodo + PNG verified"
    )


def _expect_value_error(fn, label: str) -> None:
    try:
        fn()
    except ValueError:
        return
    raise ValueError(f"Selftest failed: expected ValueError for {label}")


def run_selftest() -> None:
    print("=== Running verification selftest suite ===")
    # 1. Strict int rejects bool
    _expect_value_error(lambda: rg.require_strict_int(True, "flag"), "bool as int")
    _expect_value_error(lambda: GF(True, [0, 1]), "bool p in GF")

    # 2. Strict UTF-8 LF-only decoder
    rg.require(rg.decode_strict_utf8_lf(b"ok\n", "ok") == "ok\n", "valid LF text")
    _expect_value_error(lambda: rg.decode_strict_utf8_lf(b"\xef\xbb\xbfok\n", "bom"), "UTF-8 BOM")
    _expect_value_error(lambda: rg.decode_strict_utf8_lf(b"a\r\n", "cr"), "CR byte")
    _expect_value_error(lambda: rg.decode_strict_utf8_lf(b"a\x00\n", "nul"), "NUL byte")
    _expect_value_error(lambda: rg.decode_strict_utf8_lf(b"a\x0b\n", "vt"), "VT control")
    _expect_value_error(lambda: rg.decode_strict_utf8_lf("a\u2028\n".encode("utf-8"), "ls"), "U+2028")
    _expect_value_error(lambda: rg.decode_strict_utf8_lf(b"no_lf", "nolf"), "missing trailing LF")

    # 3. Single strict JSON parser
    _expect_value_error(lambda: rg.parse_strict_json(b'{"a": 1, "a": 2}\n', "dup"), "duplicate JSON key")
    _expect_value_error(lambda: rg.parse_strict_json(b'{"a": NaN}\n', "nan"), "JSON NaN")
    _expect_value_error(lambda: rg.parse_strict_json(b'{"a": -0}\n', "neg0"), "JSON -0")
    _expect_value_error(lambda: rg.parse_strict_json(b'{"a": -0.0}\n', "neg0f"), "JSON -0.0")
    _expect_value_error(lambda: rg.parse_strict_json(b'{"a": 1e500}\n', "ovf"), "JSON overflow")
    _expect_value_error(lambda: rg.parse_strict_json(b'{"a": 1e-400}\n', "udf"), "JSON underflow")
    rg.require(rg.parse_strict_json(b'{"a": 0, "b": 0.0}\n', "zero") == {"a": 0, "b": 0.0}, "valid zero JSON")

    # 4. ORCID checksum
    rg.validate_orcid("0009-0002-3379-4540")
    _expect_value_error(lambda: rg.validate_orcid("0009-0002-3379-4541"), "bad ORCID checksum")

    # 5. Lean comment stripping & forbidden constructs
    cleaned = rg.strip_lean_comments("theorem t : /- nested /- sorry -/ -/ True := by\n  -- axiom\n  trivial\n", "test.lean")
    rg.require("sorry" not in cleaned and "axiom" not in cleaned, "nested comment strip")
    _expect_value_error(lambda: rg.strip_lean_comments("/- unclosed", "bad.lean"), "unclosed Lean comment")
    _expect_value_error(lambda: rg.strip_lean_comments("def x := 1 -/", "bad2.lean"), "stray Lean comment close")

    # 6. Path safety, non-blocking FIFO, and .git validation in temp dir
    with tempfile.TemporaryDirectory() as td:
        td_safe = rg.resolve_safe_path(td, allow_missing_tail=False, expect_dir=True).resolved_path
        reg = os.path.join(td_safe, "file.txt")
        with open(reg, "wb") as f:
            f.write(b"hello\n")
        subdir = os.path.join(td_safe, "sub")
        os.mkdir(subdir)
        sym = os.path.join(td_safe, "sym")
        os.symlink(subdir, sym)
        fifo = os.path.join(td_safe, "pipe.fifo")
        os.mkfifo(fifo)

        _expect_value_error(lambda: rg.resolve_safe_path(reg + "/"), "trailing slash on regular file")
        _expect_value_error(lambda: rg.resolve_safe_path(reg + "/."), "/. on regular file")
        _expect_value_error(lambda: rg.resolve_safe_path(reg + "/../sub"), "file/../ traversal")
        _expect_value_error(lambda: rg.resolve_safe_path(sym + "/../sub"), "sym/../ traversal")
        _expect_value_error(lambda: rg.read_regular_file_bytes(fifo), "non-blocking FIFO rejection")

        # Validate strict .git checks
        gdir = os.path.join(td_safe, ".git")
        os.makedirs(os.path.join(gdir, "objects", "info"))
        os.makedirs(os.path.join(gdir, "objects", "pack"))
        os.makedirs(os.path.join(gdir, "refs", "heads"))
        with open(os.path.join(gdir, "HEAD"), "wb") as f:
            f.write(b"ref: refs/heads/main\n")
        with open(os.path.join(gdir, "config"), "wb") as f:
            f.write(b"[core]\n\trepositoryformatversion = 0\n")
        with open(os.path.join(gdir, "refs", "heads", "main"), "wb") as f:
            f.write(b"0" * 40 + b"\n")
        rg.validate_git_directory(gdir)

        bad_ref = os.path.join(gdir, "refs", "heads", "invalid.")
        with open(bad_ref, "wb") as f:
            f.write(b"0" * 40 + b"\n")
        _expect_value_error(lambda: rg.validate_git_directory(gdir), ".git/refs/heads/invalid.")
        os.unlink(bad_ref)

        bad_pack = os.path.join(gdir, "objects", "pack", "unrelated.txt")
        with open(bad_pack, "wb") as f:
            f.write(b"x\n")
        _expect_value_error(lambda: rg.validate_git_directory(gdir), ".git/objects/pack/unrelated.txt")
        os.unlink(bad_pack)

        bad_info = os.path.join(gdir, "objects", "info", "unrelated.txt")
        with open(bad_info, "wb") as f:
            f.write(b"x\n")
        _expect_value_error(lambda: rg.validate_git_directory(gdir), ".git/objects/info/unrelated.txt")
        os.unlink(bad_info)

        bad_lean = os.path.join(gdir, "extra.lean")
        with open(bad_lean, "wb") as f:
            f.write(b"def x := 1\n")
        _expect_value_error(lambda: rg.validate_git_directory(gdir), "surplus .lean in .git")
        os.unlink(bad_lean)

    # 7. Subprocess flag propagation check (-B and -O/-OO)
    flags = rg.python_subprocess_flags()
    proc = subprocess.run(
        [sys.executable, *flags, "-c", "import sys; print(int(sys.flags.dont_write_bytecode), sys.flags.optimize)"],
        capture_output=True,
        text=True,
        check=True,
    )
    parts = proc.stdout.strip().split(" ")
    rg.require(len(parts) == 2 and parts[0] == "1", f"Child -B flag mismatch: {proc.stdout!r}")
    rg.require(int(parts[1]) == sys.flags.optimize, f"Child -O flag mismatch: {proc.stdout!r}")

    print("  SELFTEST OK: all strict I/O, JSON, ORCID, Lean, path, FIFO, and .git checks passed")


def main() -> None:
    parser = argparse.ArgumentParser(description="Stress-test both infinite-family prime-power theorems.")
    parser.add_argument("--full", action="store_true", help="Run full permutation verification for all q up to 32.")
    parser.add_argument("--q", type=int, nargs="+", help="Specific prime powers q to verify.")
    parser.add_argument("--out-dir", type=str, default=None, help="Optional external directory to write generated .u16 arrays.")
    parser.add_argument("--repo-root", type=str, default=None, help="Optional repository root directory.")
    parser.add_argument("--selftest", action="store_true", help="Run isolated self-test suite and exit.")
    args = parser.parse_args()

    if args.selftest:
        run_selftest()
        return

    if args.repo_root is not None:
        repo_root = rg.resolve_safe_path(args.repo_root, allow_missing_tail=False, expect_dir=True).resolved_path
    else:
        repo_root = rg.detect_repo_root(__file__)

    out_binding = None
    if args.out_dir is not None:
        out_binding = prepare_external_out_dir(args.out_dir, repo_root)

    try:
        # Phase 1: Mathematical / semantic verification FIRST
        check_section5_tables()

        selected_q = args.q if args.q else [11, 13, 16, 17, 19, 25, 27, 32]
        print("\n=== Verifying prime-power realizations across characteristics 2, 3, 5, and larger primes ===")
        for q in selected_q:
            rg.require_strict_int(q, "q")
            if q not in FIELDS_SPEC:
                raise ValueError(f"Unsupported q={q}; supported values: {sorted(FIELDS_SPEC)}")
            p, mod_poly = FIELDS_SPEC[q]
            K = GF(p, mod_poly)
            rs = [3] if q == 11 else [2, 3]
            for r in rs:
                do_rows = args.full or (args.q is not None) or (q <= 19)
                build_and_verify(K, r, verify_rows=do_rows, out_binding=out_binding)

        # Phase 2: Repository, Lean static audit, Zenodo metadata, PNG, and post-semantic release integrity
        print("\n=== Verifying repository certificates, metadata, and release integrity ===")
        verify_repository_release(repo_root)
    finally:
        if out_binding is not None:
            os.close(out_binding[0])


if __name__ == "__main__":
    main()
