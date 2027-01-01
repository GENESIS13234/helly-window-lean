# Verification addendum to the December 31 manuscript

This note accompanies verification release v0.5.0. The original dated PDF and LaTeX source are preserved byte-for-byte. The three mathematical statements are unchanged. Statements about partial verification in the original paper describe its earlier edition; see [Scope](Scope.zh-CN.md) for the current status.

The independent mathematical review identified three useful clarifications in the exposition (none changes the hypotheses or results):

1. In the initial-family argument (Section 2), the convex constraints used for Helly are the ambient closed halfspaces complementary to the open **ambient representatives** of the restricted caps. Their intersections with E enforce exactly the required exclusions. This does not assert that the set-theoretic subset E minus a restricted cap is convex when E itself is not convex. See [smallSubcover](Vale/Helly.lean).
2. In the good-node argument (Section 8), a good node means that every split on the actual path leading to it satisfied the prescribed simultaneous deviation condition; the parent-size invariant is proved from the preceding path before bounding that parent's split. See [fixed_tests_branch](Vale/WindowLog.lean).
3. In the quantile-width proof, the first quantile is eventually greater than one as follows from the preceding uniform threshold location. Thus the predecessor integer used for the lower-width bound exists in the positive-index range. See [WindowAsymptotic](Vale/WindowAsymptotic.lean).

The checked proof also substitutes independent arguments in some sections. The inner approximation is proved inductively using rank estimates for ordered affine functions; the finite hull representation is constructed by Fourier–Motzkin elimination; the good-split control uses a second-moment union bound and permits a coarser polynomial count of tests, while retaining the summable weighted dyadic cost. Detailed exact statements and their verified dependency chain are included in the [proof map](README.md).

This addendum records the earlier formalization of Theorems 1–3 of the fixed-tolerance paper. The [supplementary proofs](extension/README.md) now cover the stronger Appendix A product assertion and the exact companion main target predicates. Neither release certifies novelty or priority.
