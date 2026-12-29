#!/usr/bin/env python3
"""
Portable clean-room stress test of both infinite-family theorems in proof.md:
  Theorem 1: M(q^2 + 2, q^2 + 1) >= q(q^2 - 1) + 12  for all prime powers q >= 13
  Theorem 2: M(q^2 + 3, q^2 + 2) >= q(q^2 - 1) + 9   for all prime powers q >= 11

Builds GF(q) from scratch across prime fields and non-prime prime powers in
characteristics 2, 3, 5, and larger primes:
  q in {11, 13, 16, 17, 19, 25, 27, 32}

For each (q, r) case, constructs the full permutation array of size
M = q(q^2 - 1) + 12 (r = 2) or M = q(q^2 - 1) + 9 (r = 3), checks that every
row is a strict bijection on {0, ..., n - 1}, and verifies via exact bitset
cell-incidence tracking that NO two distinct rows agree in >= 2 positions.

Usage:
  python3 verification/stress_test_theorems.py              # quick suite (q <= 19, plus GF(25,27,32) algebraic checks)
  python3 verification/stress_test_theorems.py --full       # exhaustive permutation-level check for all q up to 32
  python3 verification/stress_test_theorems.py --q 11 13 16 # custom subset
"""
import argparse
from array import array
from pathlib import Path
import sys
import time


class GF:
    """Minimal finite field GF(p^k) built from a monic irreducible polynomial over F_p."""

    def __init__(self, p, mod_poly):
        self.p = p
        self.k = len(mod_poly) - 1
        self.q = p ** self.k
        self.mod_poly = [c % p for c in mod_poly]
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
                raise RuntimeError(f"Not a field: p={p}, mod={mod_poly}, a={a}")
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
            raise RuntimeError(f"No multiplicative generator for GF({self.q})")

    def _int_to_poly(self, x):
        res = []
        for _ in range(self.k):
            res.append(x % self.p)
            x //= self.p
        return res

    def _poly_to_int(self, poly):
        v = 0
        for c in reversed(poly):
            v = v * self.p + (c % self.p)
        return v

    def add(self, a, b): return self.add_tbl[a][b]
    def sub(self, a, b): return self.sub_tbl[a][b]
    def mul(self, a, b): return self.mul_tbl[a][b]

    def inv(self, a):
        if a == 0:
            raise ZeroDivisionError("Zero has no multiplicative inverse")
        return self.inv_tbl[a]

    def div(self, a, b): return self.mul_tbl[a][self.inv(b)]

    def find_irred_quadratic(self):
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
        raise RuntimeError(f"No irreducible quadratic over GF({self.q})")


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


def check_section5_tables():
    print("=== Checking Section 5 explicit tables in proof.md ===")
    for (r, q), (outputs, claimed_slopes) in PROOF_MD_TABLES.items():
        m = 12 if r == 2 else 9
        assert len(outputs) == m and len(claimed_slopes) == m
        assert len(set(outputs)) == m, f"Duplicate output in table r={r}, q={q}"
        assert all(0 <= x < q for x in outputs)
        computed_slopes = []
        for g in range(0, m, 3):
            for off in range(3):
                i = g + off
                j = g + (off + 1) % 3
                num = (outputs[j] - outputs[i]) % q
                den = (j - i) % q
                slope = (num * pow(den, q - 2, q)) % q
                computed_slopes.append(slope)
        assert computed_slopes == claimed_slopes, (
            f"Slope mismatch for r={r}, q={q}: got {computed_slopes}, claimed {claimed_slopes}"
        )
        assert 0 not in computed_slopes
        assert len(set(computed_slopes)) == m, f"Duplicate slope in table r={r}, q={q}"
        print(f"  TABLE OK: r={r}, q={q:2d} -> {m:2d} distinct outputs, {m:2d} distinct nonzero slopes")


def build_and_verify(K: GF, r: int, verify_rows: bool = True, out_dir: Path | None = None):
    """
    Construct the algebraic setup and (when verify_rows=True) every permutation
    specified in Sections 1-5 of proof.md, checking strict bijectivity and exact
    pairwise Hamming distance >= n - 1 across all M*(M-1)/2 unordered pairs.
    """
    t0 = time.time()
    q = K.q
    n = q * q + r
    num_rec = 12 if r == 2 else 9
    expected_M = q * (q * q - 1) + num_rec

    # Step 1: Irreducible quadratic -> T = [[0, B], [1, D]]
    B, D = K.find_irred_quadratic()

    def apply_T(v0, v1):
        return (K.mul(B, v1), K.add(v0, K.mul(D, v1)))

    for a in range(q):
        det = K.sub(K.sub(K.mul(a, a), K.mul(D, a)), B)
        assert det != 0

    # Step 2: Complementary nonhorizontal subspace lists P and Q
    P = list(range(r))
    forbidden = set(P)
    for u in P:
        t0v, t1v = apply_T(u, 1)
        if t1v != 0:
            forbidden.add(K.div(t0v, t1v))
    Q = [u for u in range(q) if u not in forbidden][:r]
    assert len(Q) == r

    for h in range(r):
        assert P[h] not in Q
        t0v, t1v = apply_T(P[h], 1)
        if t1v != 0:
            assert K.div(t0v, t1v) not in Q

    # Step 3: Output bijection e and matrix assignment A
    if (r, q) in PROOF_MD_TABLES:
        assert K.k == 1
        rec_inputs = list(range(num_rec))
        rec_outputs, rec_slopes = PROOF_MD_TABLES[(r, q)]
    else:
        z = K.gen
        zpow = [1]
        for _ in range(num_rec - 1):
            zpow.append(K.mul(zpow[-1], z))
        rec_inputs = zpow
        rec_outputs = [K.inv(x) for x in rec_inputs]
        assert len(set(rec_inputs)) == num_rec
        assert len(set(rec_outputs)) == num_rec
        rec_slopes = []
        for g in range(0, num_rec, 3):
            for off in range(3):
                u = g + off
                v = g + (off + 1) % 3
                slope = K.div(K.sub(rec_outputs[v], rec_outputs[u]), K.sub(rec_inputs[v], rec_inputs[u]))
                rec_slopes.append(slope)
        assert 0 not in rec_slopes
        assert len(set(rec_slopes)) == num_rec

    e_map = dict(zip(rec_inputs, rec_outputs))
    rem_in = [x for x in range(q) if x not in e_map]
    rem_out = [x for x in range(q) if x not in set(rec_outputs)]
    for inp, out in zip(rem_in, rem_out):
        e_map[inp] = out
    assert len(set(e_map.values())) == q

    A_map = dict(zip(rec_inputs, rec_slopes))
    rem_mats = [m for m in range(q) if m not in set(rec_slopes)]
    assert 0 in rem_mats
    for inp, m in zip(rem_in, rem_mats):
        A_map[inp] = m
    assert len(set(A_map.values())) == q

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
    all_u16 = array("H") if out_dir is not None else None

    def check_row(row):
        nonlocal row_idx, at_d
        if len(row) != n or set(row) != alphabet:
            raise AssertionError(f"Non-permutation at row {row_idx} for q={q}, r={r}")
        token = 1 << row_idx
        touched = 0
        for col, sym in zip(buckets, row):
            prev = col[sym]
            if touched & prev:
                other = (touched & prev).bit_length() - 1
                raise AssertionError(f"Rows {other} and {row_idx} agree >= 2 times for q={q}, r={r}")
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
                assert denom != 0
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
                    assert row[xh] == yh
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
        assert a_i != 0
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

    assert row_idx == expected_M
    total_pairs = expected_M * (expected_M - 1) // 2
    at_n = total_pairs - at_d

    if out_dir is not None and all_u16 is not None:
        out_dir.mkdir(parents=True, exist_ok=True)
        out_path = out_dir / f"stress_q{q}_r{r}.u16"
        if sys.byteorder != "little":
            all_u16.byteswap()
        with out_path.open("wb") as f:
            all_u16.tofile(f)

    dt = time.time() - t0
    print(
        f"  PASS q={q:2d} (char {K.p:2d}, deg {K.k}) r={r}: "
        f"n={n:4d} d={n-1:4d} M={expected_M:5d} pairs={total_pairs:,} "
        f"at_d={at_d:,} at_n={at_n:,} [{dt:.2f}s]"
    )


def main():
    parser = argparse.ArgumentParser(description="Stress-test both infinite-family prime-power theorems.")
    parser.add_argument("--full", action="store_true", help="Run full permutation verification for all q up to 32.")
    parser.add_argument("--q", type=int, nargs="+", help="Specific prime powers q to verify.")
    parser.add_argument("--out-dir", type=Path, default=None, help="Optional directory to write generated .u16 arrays.")
    args = parser.parse_args()

    check_section5_tables()

    selected_q = args.q if args.q else [11, 13, 16, 17, 19, 25, 27, 32]
    print("\n=== Verifying prime-power realizations across characteristics 2, 3, 5, and larger primes ===")
    for q in selected_q:
        if q not in FIELDS_SPEC:
            raise ValueError(f"Unsupported q={q}; supported values: {sorted(FIELDS_SPEC)}")
        p, mod_poly = FIELDS_SPEC[q]
        K = GF(p, mod_poly)
        rs = [3] if q == 11 else [2, 3]
        for r in rs:
            do_rows = args.full or (args.q is not None) or (q <= 19)
            build_and_verify(K, r, verify_rows=do_rows, out_dir=args.out_dir)


if __name__ == "__main__":
    main()
