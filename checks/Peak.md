# Finite comparison of the normalized first-contact prices

Let Mⱼ = βⱼ − 1/12 and Uⱼ = j²Mⱼ, with j starting at 1. The certificate checks every adjacent pair through j = 2048. It gives

* U₁ < U₂ < … < U₄₇₇,
* U₄₇₇ > U₄₇₈ > … > U₂₀₄₈.

Among these pairs the smallest certified rise occurs from 476 to 477 and is at least 0.000000000995655053. The smallest certified drop occurs from 477 to 478 and is at least 0.000000000865658139. Theorem 12.1 completes the proof with a separate argument for the infinite tail.

## Reproduction

Run from the repository root with the Python standard library.

```sh
python3 -B checks/replay.py peak --end 2048
```

The runner reads the packed witnesses in [the Lean sources](../Lean/Extension/) through 1,024 and checks their cubic inequalities and decimal enclosures. Contact 1 is exact. From 1,025 onward an integer Newton iteration supplies trial vectors. The runner compares the resulting outward-rounded bounds to [bounds.csv](bounds.csv).

To create an independent table using integer Newton iteration for **all** contacts, omit the source directory in the direct call to the original checker.

```sh
python3 -B Lean/checks/check_peak.py --end 2048 --csv replay.csv
```

An optional witness generator uses GCC on systems that support binary128 arithmetic. The same integer checker verifies each proposed vector.

```sh
gcc -O3 -std=gnu11 checks/solver.c -o solver
./solver 1 2048 | python3 -B Lean/checks/check_peak.py --stdin --end 2048
```

A missing row, unordered vector, wrong endpoint, failed separation, or incorrect selected bound causes the checker to fail. All comparisons use exact integers before any rounding.

## Mathematical test

Let S = 10²². For each j, take a nondecreasing trial vector t₀,…,tⱼ₊₁ on the integer grid from 0 to S, with t₀ = 0 and tⱼ = tⱼ₊₁ = S. For a = tᵢ₋₁, x = tᵢ, z = tᵢ₊₁ define

    Rᵢ = 3S²x + 3Sx² − 2x³ − a³ + (S−z)³ − 3S³.

The cubic first-contact equation solved for the excess price gives Rᵢ/(12S³). The comparison of trial phases with the unique nondecreasing solution in Theorem 12.1 gives

    j² min Rᵢ ≤ (12S³) Uⱼ ≤ j² max Rᵢ.

This is why a single vector for each j supplies both endpoints. For adjacent contacts, compare the upper integer at one index to the lower integer at the next, reversing the comparison after 477. There are 2,098,176 rows and 2,047 such comparisons through 2048. The largest certified width of a Uⱼ enclosure on this range is at most 2.06 · 10⁻¹⁶.

The Lean grid is D = 10⁴⁰. Every coordinate is rescaled exactly by the factor D/S = 10¹⁸. The natural number in each packed witness encodes the deficits S − tᵢ in base S, starting with i = 1 at the least significant digit. The first and last endpoints are implicit. The Lean integer orbit uses the price 12βⱼ. The script verifies the two strict row tests with D³ + (D/S)³ Rᵢ, including the margin of six integer units used in WidthFlux. The checker also verifies the interval for Uⱼ rounded to twelve decimal places recorded in the given enclosure. The ordinary Python comparisons are a separate integer replay. Their range need not coincide with that of the Lean proof.

## Selected strict enclosures

Multiply Mⱼ by 10²². The two integers on each row are strict lower and upper bounds. These are bounds on the **unscaled price excess** before multiplication by j².

| j | Lower | Upper |
|---:|---:|---:|
| 477 | 13574203170296139 | 13574203170296141 |
| 512 | 11781748814383816 | 11781748814383817 |
| 768 | 5235751925334935 | 5235751925334936 |
| 1024 | 2944724028271823 | 2944724028271825 |
| 1200 | 2144112547133479 | 2144112547133481 |
| 1536 | 1308498812882543 | 1308498812882544 |
| 2048 | 735927330549874 | 735927330549876 |

## Proof and computation

In the Lean project, [PricePathPeak](../Lean/Extension/PricePathPeak.lean) verifies the strict ordering through 1,024. For later indices, `Tri.derivative` gives the sensitivity of the clipped profile and `Tri.Motion.valueDeriv` differentiates the interpolated price. The theorem `LongContact.Analytic.Right.Path.tailDrop` proves each remaining decrease, beginning with 1,024 to 1,025. The complete result is [`LongContact.Analytic.Right.Path.theorem12_1`](../Lean/Extension/PriceTheorem.lean).
