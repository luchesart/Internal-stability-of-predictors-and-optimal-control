# One comparison curve for the two contact sequences

For j ≥ 1 define

    S_j = 0.3084352 / (j + 0.18)² = 96386 / [125 (50j + 9)²].

The two decimal constants are exact rationals. A single formula separates all 174 pairs immediately before the analytic comparison with the limiting constant takes over.

| Contact indices | Strict order |
|---|---|
| 1 through 99 | Mⱼ < Sⱼ < Kⱼ |
| 100 through 174 | Kⱼ < Sⱼ < Mⱼ |

To discover this curve one can fix the shift 0.18, multiply the two columns by (j+0.18)² and intersect the resulting open intervals. The constant 0.3084352 is an interior rational. The comparison does not assume this heuristic succeeds. The exact integer tests below check both sides at every index.

## Reproduction

Run this command from the repository root.

```sh
python3 -B checks/replay.py separator
```

The Python standard library suffices. The [checker](../Lean/checks/check_separator.py) reads integer witnesses directly from the [Lean sources](../Lean/Extension/). It checks all first-contact price rows and all spline cells against the same rational separator.

* Mⱼ is bracketed by the extremal cubic residuals as in [the price calculation](Peak.md). The checker reads the packed first-contact trials from PricePathBatch.
* K₁ = 1/4 is exact. For 2 ≤ j ≤ 174, the checker reads the angular coordinates in PassageSplineEarly and PassageSplineLater. Each partition consists of j−1 cells with a median and one exceptional interval with its centre fixed at zero. There are 15,051 median cells and 173 boundary cells.
* In the reversed angular coordinate v, the two functions to evaluate are 2v − sin(2v) and 1 − cos(2v). Use their degree-43 Taylor polynomials at zero. The absolute error of each is at most 4⁴⁴/44! since 0 ≤ 2v ≤ 4. All coordinates lie on the grid 10⁻²⁶. For each trial median the checker tests the two sides at angular distance 10⁻¹⁸, then bounds the error of the cell cost. The two small intervals from the trigonometric function evaluations and the two median brackets are handled by integer inequalities.
* The spline test at index j proves that Kⱼ lies between (2y−1)/(2·10¹¹) and (2y+1)/(2·10¹¹), using the integer y attached to the trial partition. This follows by the minimax comparison with that partition. The checker compares the exact endpoints with Sⱼ.

The least certified lower bounds on the distances from Sⱼ are 196098797·10⁻¹⁸ on the price side at j = 100 and 788447·10⁻¹⁸ on the spline side at j = 99. The figures round down.

## Lean declarations

See [PassageJointSeparator](../Lean/Extension/PassageJointSeparator.lean). The declaration PassageAngle.jointSeparator gives both inequalities for every index in the indicated ranges. PassageAngle.finiteCrossing removes the auxiliary curve. The Lean proof uses the earlier price enclosures at low indices, the certified increase of j²Mⱼ, and a few individual lower bounds to reduce the number of repeated price checks. The spline proof uses PassageAngle.minimax and the actual weighted median costs. For both sides j = 1 uses the exact values M₁ = 1/12 and K₁ = 1/4.

The same partition data certify (j + 1/30)²Kⱼ < 0.307524 for 1 ≤ j ≤ 99. The replay script checks this stronger inequality in exact rational arithmetic.

## All positive indices

For j ≥ 100, a trial partition with different widths at the two ends gives (j + 1/30)²Kⱼ ≤ C, where C = π²/32. See `PassageAngle.SplineTail.trialPartition` and `shiftedBound`. The theorem `shiftedAll` joins this argument to the prefix. Since j²Kⱼ < C for every j ≥ 1 and Uⱼ > C for every j ≥ 175, the order cannot change again. The full comparison is `LongContact.Analytic.Right.Path.splineCrossing`.
