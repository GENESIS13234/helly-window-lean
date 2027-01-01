# [The Helly number as a threshold for random Tverberg partitions](paper.pdf)

Aster Vale · December 31, 2026 · v0.2.0 · [Random Tverberg partitions with tolerance](../../CONTENTS.md#family-001)

When each label receives an independent uniform colour, the worst-case sample threshold at zero tolerance has leading coefficient equal to the Helly number of the domain. Theorem 10 gives this statement. The [fixed-tolerance paper](../The-sharp-transition-window-for-random-Tverberg-partitions-with-fixed-tolerance-December-31-2026/paper.pdf) further identifies the second term and the window width.

This paper also gives estimates with a growing deletion budget. For fixed real dimension $d\ge2$ and large $t$, the minimum sample size guaranteeing **existence** of a successful colouring is $rt+\Theta_d(r t^{(d-1)/(2d)})$ uniformly in $r\ge2$ (Corollary 4). This counts the points needed to guarantee at least one colouring, regardless of how rare it is. See the [proof guide](../../reasoning_traces/random-tverberg-partitions.pdf) for an example distinguishing the real and integer domains.

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography. The paper uses the AMS article class and Latin Modern fonts. With a full TeX Live installation, run the following from this manuscript directory to rebuild the [PDF](paper.pdf).

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{AV:The-Helly-number-as-a-threshold-for-random-Tverberg-partitions-December-31-2026,
  author = {Vale, Aster},
  title = {{The Helly number as a threshold for random Tverberg partitions}},
  howpublished = {Aster Vale preprint, Family 001},
  year = {2026},
  note = {December 31 edition, v0.2.0. Unrefereed research manuscript}
}
```

## Verification

The [checker](verification/code/threshold.py) uses the Python 3.10+ standard library. Start in this manuscript directory. Do not disable assertions.

```sh
python3 -B -S verification/code/threshold.py
```

This program compares geometric, counting and occupancy tests on the line, on planar inputs and on a simplex. It also checks binomial estimates numerically. With two labels at every corner of the unit square and three colours, it counts 504 successful assignments over the real plane and zero over the integer lattice out of 6,561 possible assignments.

Compare against the [recorded output](verification/data/expected.txt). The last line of a successful run is `Finite checks passed. No asymptotic inference from this run.`. The checks include numerical diagnostics and do not certify the asymptotic theorems. The [supplementary Lean proofs](../../lean/extension/README.md) verify the exact main target predicates, including the deviation estimates, threshold, Helly coefficient and existence correction. The finite checks remain separate diagnostics.
