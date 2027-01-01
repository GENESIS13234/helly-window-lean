# Edition history

## January 1, 2027

**Repository v0.5.5** · Added the [supplementary Lean proofs](lean/extension/README.md) for the stronger Appendix A assertion and the seven companion target predicates, with precise scope and clean source reproduction instructions. No manuscript or original fixed-tolerance proof source has changed.

**Repository v0.5.4** · Added a statement on priority, attribution and corrections. The two manuscripts, theorem statements, proof sources and tests are unchanged. Tagged runs and manual verification check the file manifest.

**Repository v0.5.3** · The preprint directory now opens the readability revision. The overview, citations and verification notes use the same edition. The 35 proof modules, four tests, mathematical statements, toolchain and dependency pins are unchanged. The public verification directory includes selected logs, the exact axiom outputs and reproducible controls. This repository starts from a clean snapshot. Earlier entries refer to manuscript and verification milestones.

## December 31, 2026

**Manuscript v0.5.2** · [Readability revision](manuscript-revisions/Window-20261231-cold-read/README.md). More detail on common cores, pruning, the shared deletion budget and conditional probabilities.

**Manuscript v0.5.1** · [Editorial revision](manuscript-revisions/Window-20261231/README.md). Clarified assumptions and updated the verification statement.

**Verification release v0.5.0**

Completed the formalization of Theorems 1–3 of the fixed-tolerance window paper without changing the mathematical statements or the manuscript PDFs. New verified components include a rank-based inner approximation, constructed dyadic forest, finite polyhedral certificate, iid occupancy bounds, balanced block recursion and actual quantile asymptotics. See [the Lean project](lean/README.md) and the [formalization catalogue](lean/formalization.yaml). The companion paper is not fully formalized.

**Verification release v0.4.0**

Extended [the Lean development](lean/README.md) to quantile spacing, exact witness-site depth, Helly extraction, local splitting, whole-node pruning and scale counts. The bound in the common-core lemma is sharpened. The [full task](lean/ComparatorChallenges/Window.lean) mirrors all public declarations. Both manuscripts retain their original versions and text.

**Verification release v0.3.0**

Added [Lean proofs and Comparator replay](lean/README.md) for both parts of Lemma 5 in the fixed-tolerance paper. The argument uses linear dependence of the normals. The previous manuscript PDFs and their sources are unchanged. Their original review status describes the paper editions. The leading term, second-order term and probability estimates remain outside the formalization.

**Edition v0.2.0**

*Random Tverberg partitions with tolerance* ([family 001](CONTENTS.md#family-001)). The two papers address different regimes. For fixed tolerance, the window paper sharpens the companion's leading asymptotic. The companion also addresses growing tolerance and existence.

- [The sharp transition window for random Tverberg partitions with fixed tolerance](manuscript-revisions/Window-20261231-original/paper.pdf) · [files](preprints/The-sharp-transition-window-for-random-Tverberg-partitions-with-fixed-tolerance-December-31-2026/)
- [The Helly number as a threshold for random Tverberg partitions](preprints/The-Helly-number-as-a-threshold-for-random-Tverberg-partitions-December-31-2026/paper.pdf) · [files](preprints/The-Helly-number-as-a-threshold-for-random-Tverberg-partitions-December-31-2026/)

This edition makes the sampling conventions, geometric constants and conditional estimates explicit. The window paper proves the needed switch by double counting and retains a stronger Ramsey argument in Appendix A. The two threshold statements are unchanged. The [revision note](preprints/The-sharp-transition-window-for-random-Tverberg-partitions-with-fixed-tolerance-December-31-2026/REVIEW.md) describes the finite checks.

The repository begins with this edition. Earlier working drafts are outside this collection. The original edition preceded the Lean verification of the window theorems.
