# Supplementary Lean proofs

This source-only extension supplements the fixed-tolerance proof, without changing either manuscript or the original Lean statements. The Lean 4.34.1 toolchain and pinned Mathlib revision are unchanged.

## Statements and entry points

| Manuscript result | Lean declaration |
| --- | --- |
| Window paper, Appendix A, stronger product assertion | [`Vale.appendixAPaper`](src/AppendixStatementAudit.lean) |
| Companion, Theorem 1, large deviations | [`Vale.Companion.largeDeviation`](src/CompanionMainResults.lean) |
| Companion, Corollary 2, threshold | [`Vale.Companion.threshold`](src/CompanionMainResults.lean) |
| Companion, logarithmic rate regimes following Corollary 2 | [`Vale.Companion.rateRegimes`](src/CompanionMainResults.lean) |
| Companion, Theorem 3, small deviations | [`Vale.CompanionSmall.smallDeviation`](src/SmallDeviationFinal.lean) |
| Companion, Corollary 4, existence, uniform in the number of parts | [`Vale.CompanionSmall.existenceCorrection`](src/ExistenceCorrectionFinal.lean) |
| Companion, Theorem 10, Helly coefficient, including finite and infinite cases | [`Vale.Companion.hellyCoefficient`](src/CompanionMainResults.lean) |

The exact companion target definitions are in [CompanionTargets.lean](src/CompanionTargets.lean). The proof of the finite-Helly deviation bound is `Vale.Companion.finiteHellyLargeDeviation`. The seven target predicates, including this bound and the two logarithmic regimes, are jointly proved by [`Vale.Companion.allNumbered`](src/CompanionAllNumbered.lean). For the small-deviation theorem, [`IndependentSmall.random_small_measurable_subset`](src/MeasurableGood.lean) additionally constructs a measurable high-probability subset of the simultaneous good event.

The source files are identical to the independently checked proof closures. They contain general proofs, not hardcoded answers to finite test instances. Internal statement, mathematical, independent rebuild/kernel-replay and dependency checks passed for the stated targets; their final declarations use only the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound` (or subsets). The earlier fixed-tolerance proofs and their separate tests remain intact. This is AI-assisted formalization and internal verification, not external human peer review or a claim of priority.

The scope is the named target predicates and Appendix A, not every numbered auxiliary lemma or every unnumbered observation in the manuscripts. The varying-Helly-number discussion and literal Fourier energy identity are not separately formalized here; the required energy estimates are obtained by other proved arguments. No separate exact full-good-set measurability claim is made.

## Reproduce from source

From the repository root, with elan, Git, Python 3.10+ and a supported Lean platform:

```sh
cd lean
lake exe cache get $(cat cache-imports.txt) $(python3 extension/check.py --imports)
lake build Vale
lake env python3 extension/check.py
```

The extension checker verifies the source hashes, builds each of the 150 modules in dependency order in a fresh temporary directory with autoImplicit disabled, and runs canonical Lean kernel replay on every extension module. The base `Vale` library is built from the pinned project. No extension binaries are distributed. For the original fixed-tolerance checks, follow [the base instructions](../README.md). The existing repository CI checks the original fixed-tolerance proof and finite checks; this separate command reproduces the extension.
