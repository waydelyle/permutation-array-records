# Permutation Array Lower-Bound Records `M(n, n - 1)`

This repository contains 13 explicit permutation arrays establishing improved lower bounds on `M(n, n - 1)`, standalone Lean 4.36.0 kernel proofs for `M(52, 51) >= 343` and `M(66, 65) >= 512`, a self-contained mathematical proof of two infinite-family prime-power lower bounds, and clean-room C++20 and Python verifiers.

![Thirteen Verified Permutation Array Records](figures/diagnostic.png)

## Context and Attribution

This work builds directly on two prior foundations:

- **Bereg, Miah, and Islam** ([arXiv:2612.06826](https://arxiv.org/abs/2612.06826), Table 1), which compiled the benchmark lower-bound tables for Hamming permutation arrays `M(n, d)`.
- **[`tomato414941/truth-mines` PR #182](https://github.com/tomato414941/truth-mines/pull/182)**, which established the primary quadratic-extension breakthrough `M(q^2 + r, q^2 + r - 1) >= q(q^2 - 1) + 6` for `r in {2, 3}` in Lean 4 (recorded in [Statement.lean](https://github.com/tomato414941/truth-mines/blob/f4dcaf81f8d0f96e6a73f37760aa5eb7700d362d/TruthMines/Results/PermutationArrays/Statement.lean)).

Our contribution sharpens the additive zero-translation recovery constant of PR #182 from `+6` to `+12` (`r = 2`, `q >= 13`) and `+9` (`r = 3`, `q >= 11`) using cyclic secant-slope triangles and a uniform reciprocal generator construction over `GF(q)`. This yields 13 explicit record arrays exceeding both Bereg, Miah, and Islam Table 1 and PR #182.

## Verification Scope

- **Lean 4.36.0 kernel proofs:** **Only** `M(52, 51) >= 343` (`lean/Record52.lean`) and `M(66, 65) >= 512` (`lean/Record66.lean`) carry standalone Lean 4.36.0 kernel certificates (zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- **Computational and mathematical verification:** The 11 larger finite witnesses (`n = 123` through `n = 532`) are verified exhaustively by the clean-room C++20 checker (`59,816` total permutations and `233,839,652` unordered pairs checked across all 13 codebooks, 0 errors, plus 4/4 adversarial negative controls). Both general infinite-family prime-power theorems are proved mathematically in [`proof.md`](proof.md) across all characteristics (including characteristic 2 and characteristic 3) and stress-tested computationally in [`verification/stress_test_theorems.py`](verification/stress_test_theorems.py) without Lean 4 formalization.

## Infinite-Family Prime-Power Theorems

Proved in full in [`proof.md`](proof.md) for every prime power `q` (all characteristics):

- **Theorem 1:** For every prime power `q >= 13`,
  `M(q^2 + 2, q^2 + 1) >= q(q^2 - 1) + 12`.
- **Theorem 2:** For every prime power `q >= 11`,
  `M(q^2 + 3, q^2 + 2) >= q(q^2 - 1) + 9`.

## All 13 Verified Finite Records

`M(n, d)` denotes the maximum cardinality of a set of permutations on `{0, ..., n - 1}` whose pairwise Hamming distance is at least `d`. Here `d = n - 1`, so any two distinct permutations agree in at most one coordinate.

| `n` | `d` | `q` | `r` | BMI Table 1 | PR #182 | Verified `M` | Gain vs PR #182 | Gain vs BMI | Unordered Pairs | Verification | Codebook |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| 52 | 51 | 7 | 3 | 260 | 342 | **343** | +1 | +83 | 58,653 | Lean 4.36.0 + C++20 | [`M52.u16`](codebooks/M52.u16) |
| 66 | 65 | 8 | 2 | 455 | 510 | **512** | +2 | +57 | 130,816 | Lean 4.36.0 + C++20 | [`M66.u16`](codebooks/M66.u16) |
| 123 | 122 | 11 | 2 | 738 | 1,326 | **1,331** | +5 | +593 | 885,115 | C++20 exhaustive | [`M123.u16`](codebooks/M123.u16) |
| 124 | 123 | 11 | 3 | 744 | 1,326 | **1,329** | +3 | +585 | 882,456 | C++20 exhaustive | [`M124.u16`](codebooks/M124.u16) |
| 171 | 170 | 13 | 2 | 1,368 | 2,190 | **2,196** | +6 | +828 | 2,410,110 | C++20 exhaustive | [`M171.u16`](codebooks/M171.u16) |
| 172 | 171 | 13 | 3 | 1,368 | 2,190 | **2,193** | +3 | +825 | 2,403,528 | C++20 exhaustive | [`M172.u16`](codebooks/M172.u16) |
| 259 | 258 | 16 | 3 | 3,108 | 4,086 | **4,089** | +3 | +981 | 8,357,916 | C++20 exhaustive | [`M259.u16`](codebooks/M259.u16) |
| 291 | 290 | 17 | 2 | 1,746 | 4,902 | **4,908** | +6 | +3,162 | 12,041,778 | C++20 exhaustive | [`M291.u16`](codebooks/M291.u16) |
| 292 | 291 | 17 | 3 | 1,752 | 4,902 | **4,905** | +3 | +3,153 | 12,027,060 | C++20 exhaustive | [`M292.u16`](codebooks/M292.u16) |
| 363 | 362 | 19 | 2 | 2,541 | 6,846 | **6,852** | +6 | +4,311 | 23,471,526 | C++20 exhaustive | [`M363.u16`](codebooks/M363.u16) |
| 364 | 363 | 19 | 3 | 2,548 | 6,846 | **6,849** | +3 | +4,301 | 23,450,976 | C++20 exhaustive | [`M364.u16`](codebooks/M364.u16) |
| 531 | 530 | 23 | 2 | 7,965 | 12,150 | **12,156** | +6 | +4,191 | 73,878,090 | C++20 exhaustive | [`M531.u16`](codebooks/M531.u16) |
| 532 | 531 | 23 | 3 | 7,965 | 12,150 | **12,153** | +3 | +4,188 | 73,841,628 | C++20 exhaustive | [`M532.u16`](codebooks/M532.u16) |
| **Total** | | | | | | **59,816** | | | **233,839,652** | **0 errors** | 13 files |

## Binary Codebook Format (`.u16`)

Each `.u16` file in `codebooks/` is headerless and stores `M` permutations of `{0, ..., n - 1}` in row-major order as unsigned 16-bit little-endian integers (`uint16_t`). The exact file size is `2 * n * M` bytes.

## Reproducing All Verifications

### 1. Check SHA-256 Digests

```sh
shasum -a 256 -c SHA256SUMS
```

### 2. Run the Clean-Room C++20 Exhaustive Verifier

```sh
clang++ -std=c++20 -O3 -pthread verification/clean_verifier.cpp -o clean_verifier
./clean_verifier --all codebooks
rm -f clean_verifier
```

This checks file sizes, strict bijectivity on `{0, ..., n - 1}` for all `59,816` rows, exact pairwise Hamming distances across all `233,839,652` unordered pairs, and 4 adversarial negative controls (1-swap distance violation, duplicate symbol, out-of-range symbol, duplicate row).

### 3. Verify Lean 4.36.0 Kernel Proofs (`n = 52` and `n = 66`)

Requires Lean 4.36.0 (no Mathlib dependency):

```sh
lean -j1 -s 65536 lean/Record52.lean
lean -j1 -s 65536 lean/Record66.lean
```

Each file prints `#print axioms`, confirming dependence only on `[propext, Classical.choice, Quot.sound]`, with zero `sorry` and zero `native_decide`.

### 4. Run the Infinite-Family Prime-Power Stress Test

```sh
python3 verification/stress_test_theorems.py
```

Pass `--full` to also execute full row-by-row permutation verification for `GF(25)`, `GF(27)`, and `GF(32)` in addition to `GF(11)`, `GF(13)`, `GF(16)`, `GF(17)`, and `GF(19)`.

## Repository Layout

```text
permutation-array-records/
├── codebooks/                  # All 13 verified .u16 permutation array witnesses
├── lean/
│   ├── Record52.lean           # Standalone Lean 4.36.0 kernel proof: M(52, 51) >= 343
│   └── Record66.lean           # Standalone Lean 4.36.0 kernel proof: M(66, 65) >= 512
├── verification/
│   ├── clean_verifier.cpp      # Portable C++20 exhaustive verifier + 4 negative controls
│   └── stress_test_theorems.py # Clean-room GF(q) construction & verification suite
├── figures/
│   ├── diagnostic.png          # Publication-grade summary chart
│   └── make_diagnostic.py      # Reproducible figure generator (Pillow)
├── proof.md                    # Complete mathematical proof of Theorems 1 and 2
├── SHA256SUMS                  # SHA-256 digests for all deliverables
├── LICENSE                     # MIT License (Copyright 2026 Wayde Lyle)
└── README.md
```

## License

MIT License. See [`LICENSE`](LICENSE).
