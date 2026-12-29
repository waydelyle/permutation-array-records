# Recovering Zero Translations in Permutation Arrays

We prove two general lower bounds for permutation arrays with Hamming distance `d = n - 1`, valid for every prime power `q` of the indicated size across all characteristics (including characteristic 2 and characteristic 3):

- **Theorem 1:** For every prime power `q >= 13`,
  `M(q^2 + 2, q^2 + 1) >= q(q^2 - 1) + 12`.
- **Theorem 2:** For every prime power `q >= 11`,
  `M(q^2 + 3, q^2 + 2) >= q(q^2 - 1) + 9`.

The same construction with smaller group sizes yields the additional finite records (`n = 52, 66, 123`) in this repository.

**Scope of verification:** The proof below is mathematical, supported by computational stress testing across finite fields of prime and non-prime prime-power order (characteristics 2, 3, 5, and larger primes). The standalone Lean 4.36.0 kernel certificates in `lean/Record52.lean` and `lean/Record66.lean` formally prove the two finite cases `M(52, 51) >= 343` and `M(66, 65) >= 512` directly; the 11 larger finite witnesses and the two general infinite-family theorems below are verified computationally and mathematically without Lean 4 formalization.

## 1. Background and Setup

This construction builds directly on the quadratic-extension nonzero-translation framework and single-exchange recovery method introduced in [tomato414941/truth-mines PR #182](https://github.com/tomato414941/truth-mines/pull/182), which established `M(q^2 + r, q^2 + r - 1) >= q(q^2 - 1) + 6` for `r in {2, 3}` (improving upon the table of Bereg, Miah, and Islam, [arXiv:2612.06826](https://arxiv.org/abs/2612.06826), Table 1).

Here we sharpen the additive constant from `+6` to `+12` (`r = 2`, `q >= 13`) and `+9` (`r = 3`, `q >= 11`). The key idea is to allow up to three recovered zero-translation rows to share a wholly new cell, while assigning scalar slopes cyclically along triangles of centers so that every old coincidence between rows in the same group is deleted by one of the single exchanges.

Let `K = GF(q)` be the finite field of order `q` (any prime power `q = p^k`), let `V = K^2`, and take `r in {2, 3}`. Both the `n = q^2 + r` positions and the `n` symbols are the disjoint union of `V` and `r` new letters indexed by `Z / rZ = {0, ..., r - 1}`. A *cell* is an ordered pair `(position, symbol)`. Two permutations have Hamming distance at least `n - 1` if and only if they share at most one cell.

For each `i in K`, choose:

1. An input center `C_i = (i, 0) in V`.
2. An output center `E_i = (e_i, 0) in V`, where `e : K -> K` is a bijection.
3. A distinct invertible linear map `A_i in GL_2(K)` drawn from the set consisting of the `q - 1` nonzero scalar matrices `a * I` (`a in K*`) together with one matrix `T` whose characteristic polynomial over `K` is irreducible.

**Existence of `T` in every characteristic:** Because `GF(q^2) / K` is a degree-2 simple field extension for every prime power `q` (including `char(K) = 2` and `char(K) = 3`), multiplication by any element `theta in GF(q^2) \ K` in the basis `{1, theta}` yields a `2 x 2` matrix `T = [[0, B], [1, D]]` with irreducible characteristic polynomial `t^2 - D t - B` over `K`. Because `t^2 - D t - B` has no roots in `K`, `T` and every difference `T - a * I` (`a in K*`) have nonzero determinant. Likewise, for distinct nonzero scalars `a != a'`, `(a - a') * I` is invertible. Thus all `q` matrices `A_i` and all pairwise differences `A_i - A_j` (`i != j`) are invertible.

For each `i in K` and each translation vector `b in V`, define the affine bijection `F(i, b) : V -> V` by:

```text
F(i, b)(x) = E_i + b + A_i (x - C_i).
```

- For fixed `i` and distinct `b != b'`, `F(i, b)(x) = F(i, b')(x)` has no solution, so maps within the same block `i` are completely disjoint.
- For distinct `i != j` and any `b, b' in V`, `F(i, b)(x) = F(j, b')(x)` rearranges to `(A_i - A_j) x = (E_j + b' - A_j C_j) - (E_i + b - A_i C_i)`, which has a unique solution `x in V` because `A_i - A_j` is invertible.

Next, choose two lists of nonhorizontal one-dimensional subspaces `P_0, ..., P_{r-1}` and `Q_0, ..., Q_{r-1}` of `V` (where a nonhorizontal line is `span((u, 1))` for some `u in K`), pairwise distinct within each list, satisfying:

```text
A_i P_h != Q_k   for all i in K and all h, k in {0, ..., r - 1}.
```

**Existence of `P_h` and `Q_h`:** There are `q` nonhorizontal one-dimensional subspaces of `V`. Every nonzero scalar matrix `a * I` fixes every one-dimensional subspace, so the union of `A_i P_h` over all `i in K` and `h in {0, ..., r - 1}` is contained in `{P_h} union {T P_h}`, which contains at most `2r` nonhorizontal subspaces (regardless of characteristic). Whenever `q >= 3r`, picking any `r` distinct nonhorizontal subspaces for `P` leaves at least `q - 2r >= r` nonhorizontal subspaces available for `Q`. This covers `q >= 6` when `r = 2` and `q >= 9` when `r = 3`, hence all prime powers in Theorems 1 and 2. For `q = 7, r = 3`, the explicit choices in Section 6 satisfy the condition directly.

## 2. All `q(q^2 - 1)` Ordinary Rows

Fix `i in K` and `b in V \ {0}`. For each `h in {0, ..., r - 1}`, consider the condition:

```text
x_h in C_i + P_h   and   y_h := F(i, b)(x_h) in E_i + Q_h.
```

Write `x_h = C_i + u_h` with `u_h in P_h` and `y_h = E_i + v_h` with `v_h in Q_h`. The equation `y_h = F(i, b)(x_h)` is equivalent to `v_h - A_i u_h = b`. Since `A_i P_h` and `Q_h` are distinct one-dimensional subspaces of the two-dimensional space `V`, we have `V = A_i P_h (+) Q_h`, so `(u_h, v_h)` (and hence `(x_h, y_h)`) is uniquely determined.

Moreover, the `r` inputs `x_0, ..., x_{r-1}` are pairwise distinct: if `x_h = x_k` for `h != k`, then `x_h in (C_i + P_h) cap (C_i + P_k) = {C_i}` because `P_h != P_k`, so `u_h = 0` and `b = v_h in Q_h`; simultaneously `b = v_k in Q_k`. Since `Q_h != Q_k`, `Q_h cap Q_k = {0}`, forcing `b = 0`, a contradiction. Because `F(i, b)` is a bijection, the `r` outputs `y_0, ..., y_{r-1}` are also pairwise distinct.

Form the ordinary permutation `pi(i, b)` on `V union {0, ..., r - 1}` from `F(i, b)` by replacing each of the `r` edges `x_h -> y_h` with the pair of crossing edges:

```text
x_h -> h   and   h -> y_h   (for each h in {0, ..., r - 1}).
```

Since the `x_h` are distinct and the `y_h` are distinct, `pi(i, b)` is a bijection on `V union {0, ..., r - 1}`.

**Pairwise distance among ordinary rows:**

1. *Different blocks `i != j`:* For each `h`, the cosets `C_i + P_h` and `C_j + P_h` are disjoint because `P_h` is nonhorizontal while `C_i - C_j = (i - j, 0)` is nonzero and horizontal. Similarly, `E_i + Q_h` and `E_j + Q_h` are disjoint because `e_i != e_j` and `Q_h` is nonhorizontal. Therefore `pi(i, b)` and `pi(j, b')` share no crossing cell `x_h -> h` or `h -> y_h`, and neither row has any wholly new cell `h -> k`. Their only possible agreement is the unique solution of `F(i, b)(x) = F(j, b')(x)`, giving at most one shared cell.
2. *Same block `i = j`, distinct `b != b'`:* No old cell in `V x V` can match because `F(i, b)` and `F(i, b')` are disjoint. If `pi(i, b)` and `pi(i, b')` agree on `x_h -> h`, then `x_h = x'_h`, so `u_h = u'_h` and `b - b' = v_h - v'_h in Q_h`. If they agree on `h -> y_h`, then `y_h = y'_h`, so `v_h = v'_h` and `b - b' = -A_i(u_h - u'_h) in A_i P_h`. By hypothesis, the `2r` one-dimensional subspaces `Q_0, ..., Q_{r-1}, A_i P_0, ..., A_i P_{r-1}` are pairwise distinct, so the nonzero vector `b - b'` can lie in at most one of them. Hence `pi(i, b)` and `pi(i, b')` share at most one cell.

This produces `q(q^2 - 1)` valid ordinary permutations.

## 3. Recovering Zero-Translation Rows

For each selected center `i in K`, pick a shift `s in Z / rZ` and a hole `h in Z / rZ`. Start with the permutation that acts as `F(i, 0)` on `V` and as `j -> j + s (mod r)` on `{0, ..., r - 1}`, then swap the images of `C_i` and `h`. Call the resulting permutation `rho(i, s, h)`. Its non-`V`-to-`V` cells are:

- Two crossing cells: `C_i -> (h + s mod r)` and `h -> E_i`.
- Exactly `r - 1` wholly new cells: `j -> (j + s mod r)` for `j in (Z / rZ) \ {h}`.

The old cell `C_i -> E_i` of `F(i, 0)` is deleted by this swap.

**Checking `rho(i, s, h)` against ordinary rows:**

- *Ordinary row `pi(j, b)` in another block `j != i`:* Neither crossing cell can match because `C_i in C_i + P_{h+s}` is disjoint from `C_j + P_{h+s}` and `E_i in E_i + Q_h` is disjoint from `E_j + Q_h`. Ordinary rows have no wholly new cells. Thus the only possible agreement is the unique old coincidence of `F(i, 0)` and `F(j, b)`.
- *Ordinary row `pi(i, b)` in the same block `i` (`b != 0`):* No old cell can match since `b != 0`, and ordinary rows have no wholly new cells. Agreement at `C_i -> (h + s)` requires `x_{h+s} = C_i`, i.e., `u_{h+s} = 0`, which forces `b = v_{h+s} in Q_{h+s}`. Agreement at `h -> E_i` requires `y_h = E_i`, i.e., `v_h = 0`, which forces `b = -A_i u_h in A_i P_h`. Since `A_i P_h != Q_{h+s}` and `b != 0`, both cannot occur simultaneously. Hence at most one agreement occurs.

**Grouping recovered rows:**

Consider two recovered rows `rho(i, s, h)` and `rho(j, s', h')` with `i != j`. Their crossing cells cannot match because `C_i != C_j` and `E_i != E_j`. We organize the selected centers into disjoint groups:

- *Case `r = 2`:* Use four groups, one for each pair `(s, h) in (Z / 2Z)^2`. Within a group, all rows share the same single wholly new cell `(1 - h) -> (1 - h + s mod 2)`. Rows in different groups share no wholly new cell because the four cells `{(1 - h, (1 - h + s) mod 2)}` are distinct.
- *Case `r = 3`:* Use three groups indexed by `s in Z / 3Z`. Within group `s`, assign distinct holes `h in Z / 3Z` to the members (so each group has size at most 3). Two rows in the same group `s` with distinct holes `h != h'` share exactly one wholly new cell, namely the unique `j in (Z / 3Z) \ {h, h'}` mapped to `j + s (mod 3)`. Rows in different groups `s != s'` share no wholly new cell because `j + s != j + s' (mod 3)` for every `j`.

Consequently:

- Two recovered rows in *different* groups share 0 crossing cells, 0 wholly new cells, and at most 1 old cell from `F(i, 0)` vs `F(j, 0)`.
- Two recovered rows in the *same* group share 0 crossing cells and exactly 1 wholly new cell. Therefore they are valid together if and only if their unique old coincidence between `F(i, 0)` and `F(j, 0)` is removed by the swap in at least one of the two rows.

## 4. Cyclic Secant-Slope Triangles Remove Every Within-Group Coincidence

Consider a group of three distinct centers `i, j, k in K` arranged in cyclic order `(i -> j -> k -> i)`. For each directed edge `u -> v` of this 3-cycle, assign center `u` the scalar matrix `A_u = a_u * I` with slope:

```text
a_u = (e_v - e_u) / (v - u) in K*.
```

Since `e` is injective and `u != v`, `a_u != 0`. Evaluating `F(u, 0)` at `C_v = (v, 0)` gives:

```text
F(u, 0)(C_v) = (e_u, 0) + a_u * ((v, 0) - (u, 0)) = (e_u + (e_v - e_u), 0) = (e_v, 0) = E_v = F(v, 0)(C_v).
```

Thus the unique old coincidence of `F(u, 0)` and `F(v, 0)` occurs at the cell `C_v -> E_v`. Because row `rho(v, s, h)` swaps `C_v` with `h`, the cell `C_v -> E_v` is deleted from `rho(v, s, h)`. Hence `rho(u, s, h)` and `rho(v, s', h')` share no old cell!

Because the three directed edges `i -> j`, `j -> k`, and `k -> i` cover all three unordered pairs `{i, j}`, `{j, k}`, and `{k, i}`, every pair inside the 3-element group has zero surviving old agreements and exactly one wholly new agreement, giving Hamming distance exactly `n - 1`.

Similarly, a 2-element group `{i, j}` needs only one directed edge `i -> j` (one scalar slope `a_i`), and a singleton group needs none.

Therefore, a valid configuration with `m` recovered rows exists whenever we can choose:

1. Distinct inputs `u_0, ..., u_{m-1} in K` partitioned into groups (at most 4 groups of size `<= 3` for `r = 2`, giving `m <= 12`; at most 3 groups of size `<= 3` for `r = 3`, giving `m <= 9`),
2. Distinct outputs `e(u_0), ..., e(u_{m-1}) in K`, such that
3. All required directed secant slopes `(e(v) - e(u)) / (v - u)` are pairwise distinct nonzero elements of `K*`.

Extending `e` arbitrarily to a bijection on `K` and assigning the remaining unused matrix labels (including `T`) to the remaining centers of `K` completes the array of size `q(q^2 - 1) + m`.

## 5. Proof of Theorems 1 and 2 for All Prime Powers

### Uniform Reciprocal Generator Construction (`q >= 22` for `r = 2`, `q >= 16` for `r = 3`, plus `q = 16` for `r = 2`)

Let `z` be a multiplicative generator of the cyclic group `K*` of order `q - 1`. Set `m = 12` for `r = 2` and `m = 9` for `r = 3`. Take the `m` distinct nonzero inputs:

```text
u_t = z^t   (0 <= t < m),
```

and define their outputs to be their multiplicative inverses:

```text
e(z^t) = z^{-t}   (0 <= t < m).
```

Because `z` has multiplicative order `q - 1 >= m`, the inputs `z^0, ..., z^{m-1}` are pairwise distinct, and the outputs `z^0, z^{-1}, ..., z^{-(m-1)}` are pairwise distinct. Partition the indices `{0, ..., m - 1}` into consecutive triples:

- Triple 0: `(0, 1, 2)`
- Triple 1: `(3, 4, 5)`
- Triple 2: `(6, 7, 8)`
- Triple 3 (for `r = 2` only): `(9, 10, 11)`

For any directed edge from `z^a` to `z^b` (`a != b`), the secant slope in `K*` is:

```text
(z^{-b} - z^{-a}) / (z^b - z^a) = -(z^b - z^a) / (z^{a+b} (z^b - z^a)) = -z^{-(a+b)}.
```

This identity holds in **every** characteristic: in `char(K) = 2`, `-1 = 1` so `-z^{-(a+b)} = z^{-(a+b)}`, and in all characteristics `-z^{-S}` is a bijection from `S mod (q - 1)` onto `K*`. Thus all required slopes are nonzero, and they are pairwise distinct if and only if the exponent sums `a + b` are pairwise distinct modulo `q - 1`.

For each consecutive triple `(3g, 3g + 1, 3g + 2)`, the three cyclic edge sums `a + b` are:

```text
(3g) + (3g + 1) = 6g + 1,
(3g + 1) + (3g + 2) = 6g + 3,
(3g + 2) + (3g) = 6g + 2.
```

Across the triples, the exponent sums are:

- **For `r = 3` (`g = 0, 1, 2`, 9 sums):** `{1, 2, 3, 7, 8, 9, 13, 14, 15}`. The maximum minus minimum is `15 - 1 = 14`, so these 9 residues are pairwise distinct modulo `q - 1` whenever `q - 1 >= 15`, i.e., for every prime power `q >= 16`.
- **For `r = 2` (`g = 0, 1, 2, 3`, 12 sums):** `{1, 2, 3, 7, 8, 9, 13, 14, 15, 19, 20, 21}`. The maximum minus minimum is `21 - 1 = 20`, so these 12 residues are pairwise distinct modulo `q - 1` whenever `q - 1 >= 21`, i.e., for every prime power `q >= 22`. Furthermore, modulo `15` these 12 integers reduce to `{1, 2, 3, 7, 8, 9, 13, 14, 0, 4, 5, 6}`, which are 12 distinct residues modulo `15`; therefore the uniform formula also works at `q = 16` (`q - 1 = 15`)!

### Remaining Small Prime Powers

The only prime powers `q >= 13` not covered by `q >= 22` or `q = 16` for `r = 2` are `q in {13, 17, 19}`. The only prime powers `q >= 11` not covered by `q >= 16` for `r = 3` are `q in {11, 13}`. All five are prime fields `GF(q) = Z / qZ`. Taking inputs `0, 1, ..., m - 1` grouped in consecutive triples `(0,1,2), (3,4,5), ...`, the explicit output lists below yield pairwise distinct outputs and pairwise distinct nonzero cyclic slopes modulo `q`:

| `r` | `q` | Outputs `e(0), ..., e(m-1)` (grouped by triple) | Cyclic slopes `(e(v) - e(u)) / (v - u) mod q` |
|---:|---:|---|---|
| 2 | 13 | `6 10 0 / 8 2 7 / 9 4 5 / 3 12 1` | `4 3 10 / 7 5 6 / 8 1 11 / 9 2 12` |
| 2 | 17 | `7 4 10 / 13 1 12 / 6 2 14 / 16 15 5` | `14 6 10 / 5 11 8 / 13 12 4 / 16 7 3` |
| 2 | 19 | `10 0 6 / 12 17 2 / 1 4 3 / 11 8 15` | `9 6 17 / 5 4 14 / 3 18 1 / 16 7 2` |
| 3 | 11 | `1 8 5 / 3 6 4 / 9 2 7` | `7 8 2 / 3 9 6 / 4 5 10` |
| 3 | 13 | `3 10 6 / 11 1 2 / 4 8 0` | `7 9 8 / 3 1 2 / 4 5 11` |

This exhausts every prime power in both statements and completes the proofs of Theorems 1 and 2. Q.E.D.

*(Note: Theorems 1 and 2 establish existence of the stated lower bounds for all qualifying prime powers. For `q = 16, r = 2`, the uniform bound `16(255) + 12 = 4,092` is below other known bounds at length 258, so `n = 258` is not claimed as a record.)*

## 6. Explicit Small-`q` Realizations (`n = 52, 66, 123`)

For the three finite records below the threshold of Theorems 1 and 2, the same construction applies with smaller group partitions:

- `n = 52` (`q = 7, r = 3`, `M = 343 = 7(48) + 7`): `T = [[0, 1], [1, 1]]` over `GF(7)`, `P = {0, 1, 4}`, `Q = {2, 5, 6}`, group sizes `3, 2, 2`, outputs `e = (0, 3, 2, 1, 5, 4, 6)`, matrix labels `(3, 6, 1, 4, 0, 2, 5)` (where `0` denotes `T`). Formally proved in `lean/Record52.lean`.
- `n = 66` (`q = 8, r = 2`, `M = 512 = 8(63) + 8`): `GF(8) = F_2[x] / (x^3 + x + 1)` with elements indexed `0..7` by polynomial coefficients, `T = [[0, 1], [1, 1]]`, `P = {0, 1}`, `Q = {2, 3}`, group sizes `2, 2, 2, 2`, outputs `e = (5, 4, 1, 6, 2, 0, 7, 3)`, matrix labels `(1, 0, 7, 3, 2, 5, 4, 6)`. Formally proved in `lean/Record66.lean`.
- `n = 123` (`q = 11, r = 2`, `M = 1,331 = 11(120) + 11`): `T = [[0, 1], [1, 2]]` over `GF(11)`, `P = {0, 1}`, `Q = {2, 3}`, group sizes `3, 3, 3, 2`, outputs `e = (3, 0, 10, 7, 1, 8, 9, 2, 4, 5, 6)`, matrix labels `(8, 10, 9, 5, 7, 6, 4, 2, 3, 1, 0)`. Verified exhaustively in `codebooks/M123.u16`.
