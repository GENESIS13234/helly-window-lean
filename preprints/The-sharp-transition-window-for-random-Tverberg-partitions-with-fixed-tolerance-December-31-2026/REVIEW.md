# Verification status

[Lean 4 verifies Theorems 1–3](../../lean/README.md) as of proof release v0.5.0. The v0.5.2 manuscript retains these statements. The notes below describe earlier stages of the review.

## Revision 0.2.0

[Original paper](../../manuscript-revisions/Window-20261231-original/paper.pdf) · [Original source](../../manuscript-revisions/Window-20261231-original/main.tex) · [Verification](README.md#verification)

## What changed

Theorem 1 still gives the fixed-tolerance quantile and its order-$r$ width. Theorem 2 still requires sufficiently large $m=n/r$, and its lower bound on failure additionally assumes $m\le r$.

- Section 1 specifies the probability space and the attainable values of the minimum. It compares the second-order term with a coarser consequence of existing shattering methods.
- Section 2 uses indexed sample occurrences and triangulates the closures of the sampled cells inside a closed cube.
- In Section 3 the geometric argument now needs only two covers with identical source choices outside a prescribed coordinate. A hyperplane region bound followed by one double count suffices. The all-coordinate product statement is retained in Appendix A.
- Sections 4 and 5 give an explicit common-core constant, separate the trees for different initial families and fix the order of the scale parameters.
- Sections 7 and 8 spell out the asymptotic ranges, induction on the full parent count and multiplication of conditional probabilities.

## What was reviewed

Three internal mathematical checks examined the earlier argument. A fourth comparison used the problem and statements of the first two theorems without the proof. These checks preceded the direct argument in the revised Lemma 5. A separate internal check considered that argument. No external peer review, Lean verification or claim of priority follows from this record.

## What can be replayed

| Program | Selected scope | Reference output |
| --- | --- | --- |
| [Window](verification/code/window.py) | 15,949 witness colourings, 25,377 line colourings, 72 inequalities, 330 line examples for the stronger selection property and 5,538 numerical budget checks | [record](verification/data/expected.txt) |
| [Geometry](verification/code/geometry.py) | 777,744 input, colouring and tolerance combinations, including 314,778 site-identity comparisons and 72 width tests | [record](verification/data/geometry.txt) |
| [Occupancy](verification/code/occupancy.py) | 13,762 witness colourings, 3,279 repeated-position line colourings, 1,638 exact multinomial inequalities and 84 append inequalities. The log-spread diagnostic uses floating point. | [record](verification/data/occupancy.txt) |

The sets of cases can overlap. The programs include boundary cases such as empty inputs for recurrences. Their output does not prove any asymptotic statement or certify the new geometric lemma.

One negative control colours opposite vertices of a square alike and allows its centre in the intersection domain. All four colour minima at the vertices vanish, yet the two diagonal hulls meet. This illustrates why the site-minimum identity is restricted to the obstruction in Section 7.

## Verification update in v0.3.0

The [Lean development](../../lean/README.md) proves Lemma 5(a) and (b) for the revised manuscript. The source statements use the transversal property from Section 2. The proof of that property and the later argument are outside this check. The previous paragraphs describe the review of the original paper edition.

## Verification update in v0.4.0

The [scope and replay guide](../../lean/README.md) supersedes the scope description above. New results include extraction within a grouped family, a smaller constant for the common cores, elimination of entire nodes, and the quantile gap lower bound subject to existence. The manuscript source and PDF are unchanged.
