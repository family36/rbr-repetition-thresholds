# Reproducing the paper and the finite claims

The [eight-page paper](paper/main.pdf) is self-contained. These commands verify the accompanying files and rebuild the paper without using precompiled project artifacts. Run them from the repository root.

## Quick checks

The numerical checker and copy-count calculator use only the Python 3.10+ standard library.

```text
python checks/threshold.py --p 1/8 --rounds 2 --budget 1/512
python checks/threshold.py --p 1/16 --rounds 5 --power 4
python checks/threshold.py --table
python checks/exact.py
```

The first two cutoff sequences are `1, 3, 7` and `1, 4, 9, 16, 24, 34`. The third command reproduces the table of 25 excess-copy counts in Section 5. The calculator uses integer counts and equation (5). Its default limit is 1000 copies; use `--limit` for a larger search. Exceeding the limit gives an error, not an estimate.

The separate finite checker sorts continuation costs to compute optimal budgets, then compares them with binomial sums. It checks 45 complete trees, 256 small adaptive acceptance tables, 3,990 budget comparisons, 405 power-boundary cases, the dyadic cutoff window and the two-round family through k = 64. These checks are not premises of the Lean proofs.

## Full replay

Use Lean **4.36.0** and a full TeX Live distribution (including newpx, microtype, hyperref and bookmark) in addition to Python. Only Lean's standard library is required. The pinned [lean-toolchain](lean-toolchain) is used by elan; install the toolchain first for offline use. There is no Lake or mathlib dependency.

```text
python -I -B -S -X utf8 reproduce.py
```

The driver checks [SHA256SUMS](SHA256SUMS), runs the numerical checks, compiles seven Lean modules from source in a temporary directory, compares all 54 axiom reports to the declared theorem names and allowed axiom lists, and runs pdfLaTeX three times from a fresh copy of [main.tex](paper/main.tex). The final pass must have no warnings, missing characters or box problems. The manifest checks accidental changes, not authenticity.

To run just one stage or save a rebuilt PDF under a new name:

```text
python -I -B -S -X utf8 reproduce.py --only integrity
python -I -B -S -X utf8 reproduce.py --only lean
python -I -B -S -X utf8 reproduce.py --only arithmetic
python -I -B -S -X utf8 reproduce.py --only paper --pdf-out rebuilt.pdf
python -I -B -S -X utf8 reproduce.py --strict-pdf
```

The recorded environment was Python 3.13.15, Lean 4.36.0 and pdfTeX 1.40.29 (TeX Live 2026). The driver fixes the build epoch and omits changing PDF metadata. Other TeX packages or font versions may still change the bytes. Strict mode additionally requires an identical SHA-256 digest for the supplied and rebuilt PDFs.

## Lean statements

The formalization fixes a false input, a common message type, q equiprobable challenge symbols, and the entire history of messages and random symbols. In a parallel round the message vector is fixed before all qⁿ fresh challenge vectors are counted. Write p = m/q and b = u/d, with 0 < m < q and 0 < u < d. The budgets are tested by integer cross-products.

| Claim | Module | Selected declarations |
|---|---|---|
| Theorem 2: uniform count, all joint predicates | [General](lean/General.lean) | `reverse_history`, `uniform_threshold`, `schedule_iff` |
| Theorem 3: power boundary | [Power](lean/Power.lean) | `universal_power`, `copies_lower`, `marked_no_smaller` |
| Proposition 4: finite claims for every k ≥ 3 | [GeneralFamily](lean/GeneralFamily.lean) | `Family.even_iff`, `Family.odd_iff`, `Family.gap`, `Family.two_round_iff` |
| Proposition 6: product lower bound | [Lower](lean/Lower.lean) | `product_floor` |
| Proposition 6: lower endpoint | [Small](lean/Small.lean) | `Small.ordinary_lower`, `Small.optimum_iff` |
| Proposition 6: upper endpoint | [Extremes](lean/Extremes.lean) | `MaxOrd.realized`, `MaxOrd.ordinary_upper`, `MaxOrd.optimum_saturated_iff` |
| Independent Boolean-input example | [Counter](lean/Counter.lean) | `RoundCheck.exactBase`, `exactSix`, `exactSeven`, `weaker_counter` |

The first six modules use namespace `RBRThreshold`. The two endpoint implications use a finite, nonempty message alphabet. The last module has a separate concrete model with arbitrary predicates on the raw three-bit values. The real-parameter extension, the odds-polynomial cutoff, the asymptotic ratio and the fixed-round asymptotic formula are proved on paper.

For a manual replay, copy the Lean sources to an empty directory, set `LEAN_PATH=.` there and use the pinned compiler. The following order builds all dependencies locally:

```text
lean -j 1 -o General.olean General.lean
lean -j 1 Power.lean
lean -j 1 -o Lower.olean Lower.lean
lean -j 1 GeneralFamily.lean
lean -j 1 -o Small.olean Small.lean
lean -j 1 Extremes.lean
lean -j 1 Counter.lean
```

The 54 reports list only `propext` (4 declarations) or `propext, Quot.sound` (50 declarations). No additional axioms, placeholders or native evaluation are needed.
