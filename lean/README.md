# Lean verification of the fixed-tolerance window paper

**Verification release v0.5.0** · [manuscript](../preprints/The-sharp-transition-window-for-random-Tverberg-partitions-with-fixed-tolerance-December-31-2026/paper.pdf) · [中文核验范围](Scope.zh-CN.md)

The three main theorem statements of the fixed-tolerance window paper are stated in [WindowTargets.lean](Vale/WindowTargets.lean) and proved without residual hypotheses:

| Paper | Lean declaration |
| --- | --- |
| Theorem 1: quantile existence, second-order threshold, and two-quantile width | [`Vale.windowTheorem1 : Vale.WindowTheorem1Target`](Vale/WindowResults.lean) |
| Theorem 2: upper failure, lower failure, positivity and matching negative-log success bounds | [`Vale.windowTheorem2 : Vale.WindowTheorem2Target`](Vale/WindowResults.lean) |
| Theorem 3: deterministic dyadic covering tests | [`Vale.windowTheorem3 : Vale.WindowTheorem3Target`](Vale/WindowMain.lean) |

[`Vale.sharpTransitionWindow`](Vale/WindowResults.lean) proves the conjunction of all three exact targets. The target definitions are not themselves proofs; the declarations above inhabit them. The proof uses actual labelled colour words, ordinary real convex hulls, one shared deletion set of size at most t, and the least restricted Helly number, rather than numerical surrogates. No general-position, closedness or full-dimensionality assumption is imposed on E.

The project builds with Lean 4.34.1 and the pinned mathlib revision. The [catalogue](formalization.yaml) lists 72 audited declarations (including earlier auxiliary results); all have only `propext`, `Classical.choice`, and `Quot.sound`. This count is not a measure of mathematical novelty. The original fixed-tolerance audit retains this scope. The [supplementary verification](extension/README.md) now also covers Appendix A’s stronger product theorem and the companion paper’s exact main target predicates.

## Proof map

* [WindowInner](Vale/WindowInner.lean): uniform one-sided approximation, via an alternate rank-order induction for affine forms. It applies to unions of up to h caps.
* [WindowAffine](Vale/WindowAffine.lean): exact affine-span transport and least Helly number; proves intrinsic dimension < h.
* [WindowInitial](Vale/WindowInitial.lean), [WindowForest](Vale/WindowForest.lean), [WindowAggregate](Vale/WindowAggregate.lean), [WindowMain](Vale/WindowMain.lean): actual finite cover representatives, common inner libraries, geometric construction, permanent descendant separation, dyadic queue pruning/termination, uniform per-scale counts and transport to full E.
* [WindowUpper](Vale/WindowUpper.lean), [WindowShort](Vale/WindowShort.lean): finite convex-hull halfspace presentation by Fourier–Motzkin elimination, failure certificate for shared deletion budget, fixed short-cover tests and additive upper tail.
* [WindowLower](Vale/WindowLower.lean): exact site witness and occupancies, negative product dependence, disjoint label factorization and uniform lower failure.
* [WindowMenuIndex](Vale/WindowMenuIndex.lean), [WindowBlockScale](Vale/WindowBlockScale.lean), [WindowLog](Vale/WindowLog.lean), [WindowSuccess](Vale/WindowSuccess.lean): finite fixed-test family, block-size and cost estimates, actual iid colour law via balanced split tree, positive worst success and logarithmic upper rate.
* [WindowAsymptotic](Vale/WindowAsymptotic.lean): least positive integer quantiles, monotonicity, uniform asymptotics and spacing, and matching lower log-success rate.

Some checked proofs use different intermediate constructions from the manuscript; the three target statements remain unchanged. The original manuscript PDFs and TeX are unchanged; the [verification addendum](Manuscript_addendum.md) records the small clarifications requested by the independent mathematical review. The proof here is machine-checkable, not independent external peer review or priority certification.

## Reproduce locally

Use Git, Python 3.10+, elan and a supported Lean platform. The first build needs public dependencies and several GB of disk. The distributed Git manifest pins all revisions; verification used local tarball extractions of those same pinned commits with a temporary path manifest. Do not use a different toolchain and silently call it the same verification.

```sh
lake exe cache get $(cat cache-imports.txt)
python3 -B -S check.py
python3 -B -S check.py --replay
```

The script builds the solution, compares all 72 exact axiom reports, runs the finite semantic controls and exact namespaced target alignment, and optionally replays each of the 35 proof modules with Lean's own kernel. To replay the import entry separately, run `lake env lean audit/ReplayExactUmbrella.lean`. It does not import the challenge modules. [Audit evidence](audit/) includes the expected axiom output, challenge logs and negative controls. Ordinary linter/deprecation warnings are not ignored proof holes.

Comparator's separate frozen challenge [MainWindow.lean](ComparatorChallenges/MainWindow.lean) has exactly three intentional task holes. Use the strict configuration [MainWindow.json](ComparatorChallenges/MainWindow.json) (no definition holes) to reproduce the successful strict replay (exit 0, default Lean kernel accepted) if Comparator is installed as described in [its instructions](ComparatorChallenges/README.md). A Comparator replay using a fake Landrun shim has no additional operating-system sandbox and is not an independent kernel implementation. Neither native Lean checking nor such replay provides security/process isolation or a proof of the soundness of Lean itself.
