# Circulant weighing matrices

Lean proofs, checkers and data for two GSI papers on circulant weighing matrices, and a note on
the La Jolla table.
[GSI-R-0023](https://generalised.si/research/circulant-weighing-matrices-120r-100): proper
circulant weighing matrices CW(120r, 100) exist for every r ≥ 2, which settles 7 orders from 240 to
960 that La Jolla version 2.0 lists “Open”.
[GSI-R-0005](https://generalised.si/research/circulant-weighing-matrices): proper circulant
weighing matrices exist for CW(120, 36), which Tan (2018) excludes; CW(180, 36), listed “Open”; and
209 pairs listed “No” in La Jolla version 1.3.

A circulant weighing matrix CW(n, k) is an n × n circulant W with entries 0, ±1, k nonzero entries
per row (the weight) and WWᵀ = kI; it is proper if its first row's support lies in no coset of a
proper subgroup of ℤ/n. GSI's discovery engine found two sequences of length 120 from which a known
lifting rule builds a proper CW(120r, 100) for every r ≥ 2; the orders 240, 360, 480, 600, 720, 840
and 960 are listed “Open” in the La Jolla repository, version 2.0. The construction fails at r = 1;
GSI-R-0005 reports no CW(120, 100) of any kind, a result that is not certified and is not used
for GSI-R-0023. GSI-R-0005 gives 6 proper CW(120, 36) and 12 proper CW(180, 36),
inequivalent under shifts, negation and multipliers (units of ℤ/n), and proper matrices for 209
pairs (n, k) listed “No” in La Jolla version 1.3. GSI's discovery engine also found the matrices
of GSI-R-0005.

[GSI-R-0025](https://generalised.si/research/circulant-weighing-matrix-table): of the 2,622 pairs
(n, k) that La Jolla version 2.0 lists “Open”, 1,118 admit no circulant weighing matrix, each by a
certificate, a divisor w of n at which classical theorems leave no image of the first row in ℤ/w;
the checker re-derives each one. GSI papers settle 18 more: GSI-R-0005 and GSI-R-0023 give proper
matrices for 8, and GSI-R-0005 reports none for 10. `checks/gsi-r-0025/data/cw_open.csv` gives
every row; nothing is claimed for the rows marked undecided.

| Path | What it checks | Command | Time |
|---|---|---|---|
| `lean/` | every result of both papers that the files cover, in Lean 4: the lifting rule; CW(120r, 100) for every r ≥ 2, the seven open orders, all 176 pairs, and the failure at r = 1; the 6 and 12 classes with properness and pairwise inequivalence; the 199 rows of weight 4 and 10 of weight 16 | `lake build` | 1 min |
| `checks/gsi-r-0023/check.py` | the identities B·C⁽⁻¹⁾ = 0 and B·B⁽⁻¹⁾ + C·C⁽⁻¹⁾ = 100 for the base pair and its shape; the matrices for r = 2 to 12 by a dense test; the full product WWᵀ for r = 2 and 3; a second test for r up to 200; all 176 pairs in `data/pairs_120_100.json`; the orders 120r up to 1000 against the families 62m, 66m and 142m; controls that must fail | `python3 check.py` | 1.4 s |
| `checks/gsi-r-0025/check.py` | the rows of `data/cw_open.csv`, the 1,118 certificates, and controls on every CW(n, 4) with n ≤ 26 and every CW(13, 9), found by exhaustive search in the script | `python3 check.py` | 1 s |
| `checks/gsi-r-0025/check.py` | the same, and that the rows are exactly the “Open” rows of version 2.0, with the controls on the 926 matrices it lists | `python3 check.py --table cwm.json` | 70 s |
| `checks/gsi-r-0005/check_objects.py` | weight, autocorrelation, properness and pairwise inequivalence of the 6 classes of CW(120, 36) and the 12 of CW(180, 36); the 199 weight-4 rows and the 10 weight-16 rows; controls | `python3 -I check_objects.py .` | 0.2 s |
| `checks/gsi-r-0005/check_orbits.py` | the orbit sizes and the numbers of distinct first rows of the 6 and 12 classes | `python3 -I check_orbits.py .` | 0.4 s |
| `checks/gsi-r-0005/CW120_180.lean` | weight and autocorrelation of one CW(120, 36) and one CW(180, 36) in the Lean 4 kernel, and that a copy of the first with one position moved is not a CW | `lean CW120_180.lean` | 13 s |

## The Lean proofs

The main theorems, in `lean/CirculantWeighing/`:

```lean
theorem weight100 (r : Nat) (hr : 2 ≤ r) :
    IsCW (120 * r) 100 (A r) ∧ IsProper (120 * r) (A r)

theorem weight100_orders :
    ∀ n ∈ [240, 360, 480, 600, 720, 840, 960], ∃ a, IsCW n 100 a ∧ IsProper n a

theorem pairs100 (i j r : Nat) (hi : i < 16) (hj : j < 11) (hr : 2 ≤ r) :
    IsCW (120 * r) 100 (lift r (Bs i) (Cs j)) ∧ IsProper (120 * r) (lift r (Bs i) (Cs j))

theorem cw180 (i : Nat) (hi : i < 12) : IsCW 180 36 (row180 i) ∧ IsProper 180 (row180 i)

theorem cw180_inequivalent (i j : Nat) (hi : i < 12) (hj : j < 12) (hij : i ≠ j) :
    ¬ Equivalent 180 (row180 i) (row180 j)
```

`IsCW n k a` says that the n × n circulant matrix with first row a has entries 0, ±1 and
W Wᵀ = kI; `IsProper` and `Equivalent` are the definitions above, stated in
[`Basic.lean`](lean/CirculantWeighing/Basic.lean). The general lifting rule is `lift_isCW` and
`lift_isProper` in [`Lift.lean`](lean/CirculantWeighing/Lift.lean). The proofs are described in
[`docs/proofs.md`](docs/proofs.md).

| File | Content |
|---|---|
| `Basic.lean` | definitions; the matrix condition is the autocorrelation condition |
| `Sum.lean` | finite sums; bounded quantifiers the kernel evaluates |
| `Lift.lean` | the lifting rule; symmetry of the autocorrelation; the cross-correlation of a periodic sequence |
| `Check.lean` | Boolean tests the kernel evaluates, each with a proof that it implies what it tests |
| `Weight100.lean` | GSI-R-0023: CW(120r, 100) for every r ≥ 2, the seven open orders, the failure at r = 1 |
| `Pairs100.lean` | GSI-R-0023: the 176 pairs, and the inequivalence of the 16 B and of the 11 C |
| `Classes36.lean` | GSI-R-0005: the 6 classes of CW(120, 36) and the 12 of CW(180, 36) |
| `Weight4.lean`, `Weight16.lean` | GSI-R-0005: the 199 orders of weight 4 and the 10 of weight 16 |
| `Data100.lean`, `Data36.lean` | the sequences, written from the JSON files by `lean/scripts/data.py` |

The proofs use core Lean 4.35.0 and nothing else: no Mathlib, no `sorry`, no `native_decide`. The
finite computations are run by the kernel with `decide +kernel`. Every main theorem depends only
on the axioms `propext`, `Classical.choice` and `Quot.sound`; `lake build` prints the list for
each.

## The checkers

Run each command in the folder of the file. `check.py` and `check_objects.py` need only the Python 3
standard library and exit with status 0 if every check passes; `check_orbits.py` prints sizes.
`checks/gsi-r-0023/check.py` and `checks/gsi-r-0025/check.py` also verify the digests in
`SHA256SUMS`. The recorded outputs are `check.out` and `check_objects.log`.
`CW120_180.lean` was run with Lean 4.35.0 and prints nothing when it is accepted. It checks one
matrix of each order, not the results of the papers. Times are wall-clock on one macOS machine,
with Python 3.15.0.

`checks/gsi-r-0023/aux/lajolla_rows.py` reads `cwm.json` of La Jolla version 2.0, which is not
included: github.com/dmgordo/circulant-weighing-matrices at commit
a0b0e52c720bf9719941e4ab129728f067107cf8, 1,394,831 bytes, MD5 ccbabee2ceea7fdad738ec41a9744df8.
Run `python3 aux/lajolla_rows.py cwm.json`. The recorded output is `aux/lajolla_rows.out`.
`checks/gsi-r-0025/check.py --table` reads the same file (SHA-256
d86aab619852a6e77a1aa3304dcb7e18f6f192b25caa80cdb470dc081815602d); the columns of
`data/cw_open.csv` are described in its docstring.

## Not covered

- GSI-R-0025: the 10 rows without a matrix from GSI-R-0005 rest on its computations, which the
  checker does not repeat; nothing is claimed for the 1,486 rows marked undecided. No per-row
  literature search was made, and no priority is claimed for any row.
- GSI-R-0023: the files do not show that the 16 sequences B and 11 sequences C listed are all of
  their kind, and they count no inequivalent matrices at any order. They say nothing about
  CW(120, 100) itself (r = 1), where the construction fails. No one outside the lab has reviewed the
  result. Each matrix is its own certificate, so the check needs no trust in the lab; the proof for
  every r ≥ 2 is on the paper's page and in `lean/`.
- GSI-R-0023: the rule is Sitjar's (Lemma 1 and Corollary 2 of his paper, traced there to Schmidt
  and Smith). The paper adds the pair of sequences of length 120 and weight 100. “Open” is the
  entry of `cwm.json` at commit a0b0e52 of 12 November 2026; the repository may change, and the word
  does not mean that anyone has tried the case.
- GSI-R-0005: the lists of 6 and 12 classes are not shown to be complete, and the non-existence
  results at 12 parameter pairs and among open entries of the La Jolla table are not covered by the
  files. They rest on unpublished exhaustive computations, most by floating-point enumeration
  without an exact certificate of completeness. The list of 12 classes of CW(180, 36) is not
  claimed complete.
- GSI-R-0005: Gordon's existence result of 19 October 2026 is unnamed and its paper unpublished, so
  a matrix of order 120 or 180 may be his. Only part of the “No” entries of version 1.3 was
  audited by computation, so other errors may remain. The paper does not locate the failure of the
  argument for Theorem 4.24 of Tan.
- The discovery engine that found these results is not published.

## Citation

Kishan Kumar, Proper circulant weighing matrices CW(120r, 100) for every r ≥ 2, GSI-R-0023, https://generalised.si/research/circulant-weighing-matrices-120r-100, 2026.

Kishan Kumar, Circulant weighing matrices against the La Jolla tables, GSI-R-0005, https://generalised.si/research/circulant-weighing-matrices, 2026.

Kishan Kumar, The rows of the La Jolla circulant weighing matrix table marked Open, GSI-R-0025, https://generalised.si/research/circulant-weighing-matrix-table, 2026.

## License

Apache License 2.0.
