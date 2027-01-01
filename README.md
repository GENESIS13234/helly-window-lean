# Helly Window

**Random Tverberg partitions with a fixed deletion budget**  
Aster Vale · Research preprints · Lean 4.34.1

[Read the paper](preprints/The-sharp-transition-window-for-random-Tverberg-partitions-with-fixed-tolerance-December-31-2026/paper.pdf) · [See the three formal statements](lean/Vale/WindowTargets.lean) · [Reproduce the proofs](lean/README.md) · [中文导读](preprints/The-sharp-transition-window-for-random-Tverberg-partitions-with-fixed-tolerance-December-31-2026/guide.zh-CN.md)

How many labelled points guarantee that random colour classes have intersecting convex hulls, even after an adversary deletes up to $t$ labels?

Take a nonempty set $E$ in a finite-dimensional real affine space with finite restricted Helly number $h$. Place the labels anywhere in $E$, allowing repeated positions. Colour each label independently and uniformly with one of $r$ colours. After every deletion of at most $t$ labels **in total**, the surviving colour hulls must share a point in $E$. The point may depend on the deletion.

For fixed $t$ and $0<\rho<1$, let $n_\rho$ be the least positive sample size guaranteeing success probability at least $\rho$ for **every** placement. As $r$ grows,

$$
n_\rho(E,r,t) = h r\log r + t r\log\log r + O_{h,t,\rho}(r).
$$

The Helly number sets the leading coefficient. The shared deletion budget sets the next coefficient. For any two fixed probabilities $0<\rho_1<\rho_2<1$, the gap $n_{\rho_2}-n_{\rho_1}$ has order $r$.

## A note on priority and corrections

These results arose from my own study of random Tverberg partitions. I make no claim of priority.

I would be grateful for references to earlier or related work and for any corrections to the statements or proofs. Please open an issue with the relevant citation or passage. I will acknowledge prior contributions and document any corrections in the revision history.

## Proofs

| Fixed-tolerance paper | Lean proof |
|---|---|
| 1. Quantile location and window width | [`Vale.windowTheorem1`](lean/Vale/WindowResults.lean#L19) |
| 2. Probability tails, including the rare-success regime | [`Vale.windowTheorem2`](lean/Vale/WindowResults.lean#L30) |
| 3. Deterministic tests at dyadic scales | [`Vale.windowTheorem3`](lean/Vale/WindowMain.lean#L40) |

[`Vale.sharpTransitionWindow`](lean/Vale/WindowResults.lean#L56) combines all three statements. The [formalization catalogue](lean/formalization.yaml) records the proof dependencies. The [alignment test](lean/Tests/ExactTargetAlignment.lean) compares eleven definitions with a separately named target. The challenge files deliberately leave proof slots open. The solutions do not import them.

The original Lean proofs cover Theorems 1–3. The [supplementary Lean proofs](lean/extension/README.md) now also prove Appendix A’s stronger product statement and the companion paper’s seven exact target predicates, including growing-tolerance and existence results. Both manuscripts await external peer review.

## Reproduce

With Python 3.10 or newer, run the four finite checks and test local links from the repository root.

```sh
python3 -B -S .github/workflows/check.py
```

With [elan](https://github.com/leanprover/elan) installed, build the proofs, compare the 72 axiom reports and run the four Lean tests.

```sh
cd lean
lake exe cache get $(cat cache-imports.txt)
python3 -B -S check.py
```

For module-by-module kernel replay, use `python3 -B -S check.py --replay` in `lean/`. See the [replay notes](lean/audit/README.md) for the umbrella module, negative controls and the separate Comparator check.

For the new supplementary proofs, follow the [extension reproduction instructions](lean/extension/README.md).

## Papers and citation

- [The sharp transition window for random Tverberg partitions with fixed tolerance](preprints/The-sharp-transition-window-for-random-Tverberg-partitions-with-fixed-tolerance-December-31-2026/README.md) · [PDF](preprints/The-sharp-transition-window-for-random-Tverberg-partitions-with-fixed-tolerance-December-31-2026/paper.pdf) · [TeX](preprints/The-sharp-transition-window-for-random-Tverberg-partitions-with-fixed-tolerance-December-31-2026/build/main.tex) · [BibTeX](preprints/The-sharp-transition-window-for-random-Tverberg-partitions-with-fixed-tolerance-December-31-2026/README.md#citation)
- [The Helly number as a threshold for random Tverberg partitions](preprints/The-Helly-number-as-a-threshold-for-random-Tverberg-partitions-December-31-2026/README.md) · [PDF](preprints/The-Helly-number-as-a-threshold-for-random-Tverberg-partitions-December-31-2026/paper.pdf) · [TeX](preprints/The-Helly-number-as-a-threshold-for-random-Tverberg-partitions-December-31-2026/build/main.tex) · [BibTeX](preprints/The-Helly-number-as-a-threshold-for-random-Tverberg-partitions-December-31-2026/README.md#citation)

[Overview](overview.pdf) · [Manuscript map](CONTENTS.md#family-001) · [Proof guide](reasoning_traces/random-tverberg-partitions.pdf) · [Edition history](history.md) · [License](LICENSE)

Aster Vale directed the research. ChatGPT assisted with proofs, writing, code and internal checks. The catalogue layout follows [openai/math](https://github.com/openai/math). This project is independent of OpenAI.
