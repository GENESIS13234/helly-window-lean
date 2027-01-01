# [The sharp transition window for random Tverberg partitions with fixed tolerance](paper.pdf)

Aster Vale · December 31, 2026 · readability revision v0.5.2 · [Random Tverberg partitions with tolerance](../../CONTENTS.md#family-001)

For $n$ labelled points in $E$, independently choose one of $r$ colours for each label. All colour hulls must meet in $E$ after **every** deletion of up to $t$ labels in total. Repeated positions are allowed. The common point may change. For finite Helly number $h=h(E)$, fixed $t$ and any fixed target probability $0<\rho<1$, the paper obtains

$$
 n_\rho(E,r,t)=hr\log r+tr\log\log r+O_{h,t,\rho}(r).
$$

Theorem 1 gives the threshold and the order of the gap between quantiles. Theorem 3 supplies the geometric reduction to tests at dyadic scales. The [companion](../The-Helly-number-as-a-threshold-for-random-Tverberg-partitions-December-31-2026/paper.pdf) discusses growing tolerances. See also the [proof guide](../../reasoning_traces/random-tverberg-partitions.pdf) and [中文导读](guide.zh-CN.md).

The [original edition](../../manuscript-revisions/Window-20261231-original/README.md) predates the completed [Lean proofs of Theorems 1–3](../../lean/README.md). The current PDF and source match the [readability revision](../../manuscript-revisions/Window-20261231-cold-read/README.md).

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography. The paper uses the AMS article class and Latin Modern fonts. With a full TeX Live installation, run the following from this manuscript directory to rebuild the [PDF](paper.pdf).

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{AV:The-sharp-transition-window-for-random-Tverberg-partitions-with-fixed-tolerance-December-31-2026,
  author = {Vale, Aster},
  title = {{The sharp transition window for random Tverberg partitions with fixed tolerance}},
  howpublished = {Aster Vale preprint, Family 001},
  year = {2026},
  note = {December 31 edition, readability revision v0.5.2. Unrefereed research manuscript}
}
```

## Verification

The [checker](verification/code/window.py) uses the Python 3.10+ standard library. Start in this manuscript directory. Do not disable assertions.

```sh
python3 -B -S verification/code/window.py
```

The program compares deletions and site occupancies on 15,949 words. It compares ordered cuts with direct interval checks on 25,377 words, tests 72 finite width inequalities and checks 330 choices in a one-dimensional recombination example. The 5,538 budget and rounding comparisons use floating-point arithmetic.

Compare against the [recorded output](verification/data/expected.txt). The last line of a successful run is `Finite checks PASS. No inference of asymptotics from experiments.`. The checks include numerical diagnostics and do not certify the asymptotic theorems. The [Lean project](../../lean/README.md) verifies all three main theorems of this fixed-tolerance paper, including the exact quantile location, tail estimates and global deterministic test theorem. The Python checks remain separate finite diagnostics. The stronger Appendix A product statement is now also available as a [supplementary Lean proof](../../lean/extension/README.md).

Two additional programs test geometry and occupancy bounds by different methods.

~~~sh
python3 -B -S verification/code/geometry.py
python3 -B -S verification/code/occupancy.py
~~~

See the [revision note](REVIEW.md) for the scope of these checks and the new proof of Lemma 5.
