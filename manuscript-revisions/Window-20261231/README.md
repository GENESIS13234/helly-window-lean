# Editorial revision (December 31, 2026)

[Revised manuscript PDF](paper.pdf) · [LaTeX source](main.tex) · [Editorial change log](EDITORIAL_REVISION.md)

The [original manuscript](../Window-20261231-original/README.md) and the v0.5.0 proof modules are preserved. This is an editorial revision, not a new mathematical result or an altered proof obligation. In particular the three main theorem environments and the four lemma environments are unchanged.

The revised manuscript is self-contained in one TeX file. With a full TeX Live installation and Latin Modern fonts, build it by running:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

No external data or figure files are required. For the formal targets, sources and reproduction commands, see [Lean verification](../../lean/README.md).
