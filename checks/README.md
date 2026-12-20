# Reproduce the numerical examples

Run these commands from the **repository root** with Python 3.10 or later and its standard library. The runner locates the sources relative to its own file. It works offline and leaves the supplied files unchanged.

```sh
python3 -B checks/replay.py
python3 -B checks/replay.py peak --end 2048
```

The first command runs all five checks. The second extends the comparison through contact 2,048 and compares every outward-rounded interval with [bounds.csv](bounds.csv). The longer calculation generates additional trial vectors and can take several minutes. Leave Python assertions enabled.

| Individual command | Mathematical question | Scope |
|---|---|---|
| `python3 -B checks/replay.py examples` | How sharp is the gain estimate, and when can the worst error occur? | In 3.4, enclose the gain margin between 1.45471332 and 1.45471334. In 3.6, check a hold with unit mean and zero sampled input coefficient. For 10.1, 10.2 and 11.1, check two 80-stage examples, including the peak 369/19. |
| `python3 -B checks/replay.py miace` | When does the scaled contact price first exceed π²/32? | Check 178 prices via 16,831 cubic rows. Bound the constant using alternating arctangent sums, locate the first excess at 175 and compare 477 with both neighbours. |
| `python3 -B checks/replay.py separator` | When does the contact price overtake the matching spline amplitude? | Check both strict inequalities against a single rational separator at each index from 1 to 174. The order changes between 99 and 100. See [the spline calculation](Separator.md). |
| `python3 -B checks/replay.py barrier` | How does the tail argument start? | Use two directed sweeps to bound the twentieth phase deficit between 0.02454097 and 0.02465114, then test the starting inequalities in Appendix K.8. |
| `python3 -B checks/replay.py peak` | Where is the maximum of the scaled price? | Evaluate 524,800 cubic rows and compare each adjacent pair through 1,024. The strict rise ends at 477. See [the price calculation](Peak.md). |

## Interpretation

The one-sided passage gives the angle π/2. For the excess price Mⱼ = βⱼ − 1/12, the limit of j√(8Mⱼ) is π/2. Squaring and dividing by eight gives the limit π²/32 for Uⱼ = j²Mⱼ. The same limit holds for j²Kⱼ with weight g(t) = (1 + t²)⁻². The finite checks distinguish quantities whose leading constants agree.

The runner uses [the original checkers](../Lean/checks/) and [the separate MIACE checker](check_miace.py). They evaluate integer or rational inequalities using the [trial vectors](../Lean/Extension/). The comparisons rely on the mathematical bounds proved in the paper. Theorem 12.1 covers the infinite tail in [PriceTheorem.lean](../Lean/Extension/PriceTheorem.lean). These tests cover the listed finite examples. They do not compile Lean or certify arbitrary browser simulations.
