# Editorial revision and fidelity record

## Main changes

1. A shorter mathematical abstract states the random model, the fixed-tolerance quantile location and width, and the deterministic covering mechanism. The introduction now separates classical existence from the worst-case probability of a random colouring.
2. The problem definition explicitly names the colour map, deletion set, surviving hulls, and minimization over labelled configurations. This preserves the shared deletion budget, repeated positions and dependence of a common point on the deletion.
3. Related work is organized by sampling model and asymptotic regime rather than as a list of near matches. The comparison from Keller–Parvatikar–Tran is made explicit, including the second-order coefficient lost by its binomial-prefactor route. Recent papers on random partitions, counting and existence are cited in their own scopes.
4. The proof roadmap distinguishes the geometric theorem, upper probability estimate, lower witness and quantile analysis, and the small-success regime. Proof transitions make the role of nested subsets and pruning clear without changing a theorem or lemma.
5. The independent mathematical review's clarifications are integrated: ambient closed-halfspace complements for the restricted Helly argument, good ancestral allocations in the conditional split tree, and the eventually positive predecessor of the lower quantile. The statement about positivity of worst success is made explicit.
6. The obsolete assertion that the original manuscript had not been formally verified is replaced by the actual scope of v0.5.0. The optional appendix and companion paper are excluded from the complete formalization claim. No new peer-review or priority claim is made. AI assistance is disclosed.
7. Standard mathematical typography, MSC/keywords, complete bibliographic metadata, consistent cross-references and source links. No engineering report structure was imposed. The prose preference reflected here is direct discussion of the problem, key mechanism, quantitative conclusion and boundary.

## Fidelity and reproducibility

- Theorem environments 1–3 are byte-for-byte identical to the original TeX.
- All four lemma environments are also byte-for-byte identical.
- All pre-existing equation and theorem labels are preserved.
- All original Lean source modules, exact target definitions, challenge configurations, dependency pins, and archived audit evidence are unchanged; the formal proof release remains v0.5.0.
- The revised PDF was built using pdfLaTeX. All 12 pages were rendered and inspected; no clipping, undefined cross-references, undefined citations, or overfull boxes were found. A harmless underfull abstract line warning remains. The original dated manuscript remains available alongside the new editorial edition.

This check concerns the editorial equivalence of the manuscript, together with the already completed formal verification of its theorem statements. It is not a new external peer review or a claim of an independent second kernel.

## Editorial references

General mathematical journal conventions were checked against SIAM's [instructions for authors](https://epubs.siam.org/sidma/instructions-for-authors), with attention to a self-contained abstract, statement/proof structure, keywords, subject classifications and consistent references. The article itself retains the ordinary AMS article format; no journal-specific submission or acceptance is claimed.
