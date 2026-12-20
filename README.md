# Internal Stability of Predictors with Arbitrarily Long Output Delays

## How the Cost of Waiting Shapes Optimal Control

**Latchezar P. Tomov** · New Bulgarian University · [ORCID](https://orcid.org/0000-0003-1902-6473) · [arXiv 2612.06619](https://arxiv.org/abs/2612.06619)

[Proof map](index.html) · [Numerical laboratory](lab/index.html) · [Article PDF](Lean/Paper/Predictors_arXiv_v2.pdf) · [Lean sources and verification](Lean/README.md) · [Съпоставка на български](Lean/Predictors_Coverage_R8_BG.html)

How can a feedback loop track its reference while an error inside its predictor persists? What changes if the controller must wait for a trustworthy measurement and every command has a magnitude limit? The same delay that constrains stability can change which trajectory minimizes the cost of a complete motion.

## Start with one experiment

Extract the entire archive and open [index.html](index.html) in a browser. The map, formulas, source viewer, experiments and local paper links work offline. No server, package installation or browser extension is needed. The article links below use the included 131-page PDF.

1. Open [One waiting hold](lab/index.html#experiment/wait). Set the displacement to half a cap unit and keep the effort weight at 1/20, as in the preset.
2. With known zero delay the optimum reverses twice and stops after four holding periods.
3. Allow a delay as small as 0.05 of one sampling period. Even when the actual delay stays zero, the controller must allow for a first reading from before the experiment. Finite settling remains possible. Every finite motion now costs more than the infimum.
4. Open [Theorem 11.26](index.html#r=11.26) and choose **Lean**. Expand a declaration and select **View source** to inspect the exact line and the surrounding proof.

The [reading guide](index.html#guide) offers six routes through the article. The [introductory questions](Lean/Paper/Predictors_arXiv_v2.pdf#page=2) and [conclusions](Lean/Paper/Predictors_arXiv_v2.pdf#page=77) connect the predictor problem to optimal control.

## The interactive map

The [result list](Results.csv) contains **40 theorems, 15 propositions, 15 corollaries and 4 lemmas**. Search by theorem number, topic, LaTeX label or Lean name. Filter by origin, statement type, topic, numerical example or the 24 additional derivations. The map preserves 24 entries from the original predictor paper, identifies 17 from the bounded-control study and marks 33 as new in this version. Origin describes the lineage of a result, including revisions to its formulation.

Each entry gives a short explanation, the typeset statement with its original equation numbers, exact LaTeX, a page link and the formal declarations with all hypotheses. A dot marks the 24 results with additional derivations in R8. The **Съпоставка** tab explains the mathematical correspondence in Bulgarian. The map distinguishes references in a statement from the thematic connections in the reading guide.

| Question | Results | Try it |
| --- | --- | --- |
| Which internal states can a delayed output conceal? | [4.1](index.html#r=4.1), [5.1](index.html#r=5.1) | [Predictor signals](lab/predictors.html#experiment) |
| When does a gain of 13 first destabilize the benchmark? | [H.1](index.html#r=H.1), [H.2](index.html#r=H.2) | [Five-phase return](lab/index.html#experiment/sweep) |
| How does an input cap change the time to rest? | [8.1](index.html#r=8.1), [9.3](index.html#r=9.3) | [Capped controller](lab/control.html#sim/1) and [braking deadline](lab/index.html#experiment/clock) |
| Can earlier readings improve the gain? | [11.6](index.html#r=11.6), [11.8](index.html#r=11.8) | [Timing and memory](lab/control.html#timing) |
| Why does a monotone optimum disappear and return? | [11.22](index.html#r=11.22), [11.28](index.html#r=11.28) | [Four cap units](lab/index.html#experiment/four) and [seven holds](lab/index.html#experiment/signed) |
| Why do the levels separate at the next order? | [11.27](index.html#r=11.27), [11.30](index.html#r=11.30), [11.31](index.html#r=11.31) | [Four profiles](lab/index.html#experiment/passage) |
| Where does the scaled price turn? | [12.1](index.html#r=12.1) | [Maximum at 477](lab/index.html#experiment/peak) |

For the last two experiments, the one-sided passage has limiting angle π/2. With Mⱼ = βⱼ − 1/12, the limit of j√(8Mⱼ) is π/2, so the limit of j²Mⱼ is π²/32. The matched spline shares the leading constant. The logarithmic corrections distinguish the two sequences.

## Reproduce the checks

Python 3.10 or later and its standard library suffice for the following commands. Run them in the repository root before rebuilding.

```sh
python3 -B verify.py
python3 -B checks/replay.py
python3 -B checks/replay.py peak --end 2048
```

The first command verifies the distribution checksums, saved Lean evidence, statement texts, source lines, links and numerical data. The next commands replay five independent checks and reproduce all 2,048 intervals of the [price table](checks/bounds.csv). This finite computation evaluates 2,098,176 cubic rows. The [mathematical proof](Lean/Paper/Predictors_arXiv_v2.pdf#page=121) and [Lean proof](index.html#r=12.1&tab=lean) also cover the infinite tail. See the [numerical instructions](checks/README.md) for the scope of each check. The plots and simulations serve as illustrations.

## The full Lean 4.19.0 project

| Directory | Modules | Indexed declarations |
| --- | ---: | ---: |
| [Independent standard-library development](Lean/Extension) | 2,299 | 14,205 |
| [Four Mathlib interfaces](Lean/Bridges) | 13 | 72 |
| [Supplementary arguments](Lean/Appendix) | 2 | 17 |
| **Total** | **2,314** | **14,294** |

The [combined proof index](Proofs.csv) has **704 links to 669 distinct Lean declarations** for the 74 numbered results. The index includes auxiliary lemmas. Each of the [24 additional derivations](Lean/Transitions.csv) is part of the current project. The [full list of types](Lean/Statements.csv), [formal comparison](Lean/Audit74.csv), [joint import log](Lean/AllEvidence/AllR8.log) and [source hashes](Lean/SHA256SUMS) are included.

All 2,314 project modules were rebuilt from source with Lean 4.19.0. To lower memory use, the proofs in nine modules now use smaller computations or factor out a scaling argument. All 14,294 indexed names and types match R8. The [build record](Lean/CleanBuild.json) lists source, object and log hashes for every module. The final [joint inspection](Lean/AllEvidence/AllR8.log) loaded them together and checked 41,985 theorem constants, including private and generated declarations. Lean checked formal declarations and their axiom dependencies. Matching the English hypotheses and conclusions to the formal definitions is a separate mathematical review. For the conventions in 11.7, 11.20–11.21 and H.3, see the [scope notes](Lean/README.md).

To repeat the build, run `lake exe cache get` and `lake env python3 -B rebuild.py --jobs 1` from `Lean/` in a fresh checkout. For details, follow [Lean/README.md](Lean/README.md) in a separate working copy. It specifies the compilation order, Mathlib dependencies and the final joint check. The distributed files omit build caches. The [historical projects](Historical/README.md) preserve earlier proof developments separately. Their versions and counts do not enter the current index.

## Repository layout and GitHub Pages

Keep the contents of the archive together at the repository root, including the hidden files. Use Git or GitHub Desktop to commit the full directory tree. For a static Pages site, select the branch containing these files and its root directory. All local paths are relative, so deployment under a repository subpath works. Open the published site in a browser to use the interactive features. The repository file viewer shows the HTML source.

- `index.html`, `assets/` and `statements/` contain the interactive map, its local data and 74 scalable statements.
- `lab/` contains the 28 laboratory topics, predictor panels, capped-control simulator, source programs and datasets.
- `Lean/Paper/` contains the PDF, [LaTeX source](Lean/Paper/main.tex) and figures for this revision.
- `Lean/` contains the complete R8 formalization, evidence, validation scripts and the Bulgarian comparison.
- `checks/` contains the numerical replay entry point and the exact-arithmetic documentation.
- `.github/workflows/verify.yml` defines a manual, read-only check of the release and the numerical certificates. It does not publish the site or rebuild Lean.
- `.gitattributes` preserves file bytes across platforms. `SHA256SUMS` covers the distributed files except itself.

The article includes the author's declarations and acknowledgements. Please retain them when sharing the companion.
