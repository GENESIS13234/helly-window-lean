# Second editorial revision (readability, December 31, 2026)

[Manuscript (PDF)](paper.pdf) · [LaTeX](main.tex) · [Diff against the first revision](readability.diff)

This edition addresses independent cold-reader feedback. The earlier [editorial version](../Window-20261231/README.md) and [original manuscript](../Window-20261231-original/README.md) remain available. The preprints directory now mirrors this revision. The fidelity check here records the earlier v0.5.2 archive. No theorem, lemma, numbered equation, label, bibliography entry or Lean source was changed. All additions are expository proof steps or local explanations.

- Section 1 explains why the deletion cost at witness sites is additive.
- Sections 2 and 4 make test mass and the independent-set counting argument explicit.
- Section 5 explains why precomputed gap tests remove an entire node and why only boundedly many parent buckets contribute nodes to a given bucket.
- Sections 6 and 7 expand the weight-balancing identity and distinguish single-colour and site probabilities.
- Section 8 separates the within-block union bound from conditional independence between blocks; it expands the two factors in the joint probability estimate.

The revised PDF was compiled and all 13 pages rendered for visual inspection. Formalization scope remains unchanged. This is editorial checking, not an independent peer review or a new kernel replay.

Compile with a complete TeX Live installation:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```
