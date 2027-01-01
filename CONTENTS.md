# Mathematics manuscript collection

**2 manuscripts covering 1 result family.**

[**Read the overview PDF**](overview.pdf).

## Manuscript map

Paper titles open the PDF. Each manuscript directory contains a citation, build instructions, source and finite checks. [Lean formalization](lean/README.md) proves all three main statements of the fixed-tolerance window paper. [Supplementary Lean proofs](lean/extension/README.md) also cover the companion’s exact main target predicates and the window paper’s stronger Appendix A assertion.

<table>
<thead><tr><th>Result</th></tr></thead>
<tbody><tr>
<td>

<a name="family-001"></a>**001. Random Tverberg partitions with tolerance.** A Helly number determines the leading sample threshold for independent uniform allocations. A fixed total deletion budget determines the next term. The second paper considers a wider range of budgets and separately studies existence.

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;[The sharp transition window for random Tverberg partitions with fixed tolerance](preprints/The-sharp-transition-window-for-random-Tverberg-partitions-with-fixed-tolerance-December-31-2026/paper.pdf)

Let $E$ be a nonempty subset of a finite-dimensional real affine space, with finite Helly number $h$. Place $n$ labelled points in $E$, allowing repetitions, and give each an independent uniform colour from $r$ colours. Require the colour hulls to meet in $E$ after every deletion of at most $t$ labels. With $t$ fixed and $r$ tending to infinity, the paper gives $n_\rho=hr\log r+tr\log\log r+O_{h,t,\rho}(r)$ for each fixed worst-case success quantile $0<\rho<1$. Any two distinct fixed quantiles differ by order $r$. A deterministic covering theorem provides boundedly many tests per scale.

[Manuscript files and citation](preprints/The-sharp-transition-window-for-random-Tverberg-partitions-with-fixed-tolerance-December-31-2026/README.md) · [Verification](preprints/The-sharp-transition-window-for-random-Tverberg-partitions-with-fixed-tolerance-December-31-2026/README.md#verification) · [中文导读](preprints/The-sharp-transition-window-for-random-Tverberg-partitions-with-fixed-tolerance-December-31-2026/guide.zh-CN.md)

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;[The Helly number as a threshold for random Tverberg partitions](preprints/The-Helly-number-as-a-threshold-for-random-Tverberg-partitions-December-31-2026/paper.pdf)

At zero tolerance, the ratio of the worst-case quantile to $r\log r$ tends to the Helly number. A wider range of deletion budgets is treated through a binomial rate, with polynomial slack in the large-deviation estimates. Near the existence threshold in real dimension $d\ge 2$, a counting argument yields $N(t,d,r)=rt+\Theta_d(r t^{(d-1)/(2d)})$ for large $t$, uniformly in $r\ge 2$. Here $N$ concerns the existence of at least one successful colouring on every input.

[Manuscript files and citation](preprints/The-Helly-number-as-a-threshold-for-random-Tverberg-partitions-December-31-2026/README.md) · [Verification](preprints/The-Helly-number-as-a-threshold-for-random-Tverberg-partitions-December-31-2026/README.md#verification)

</td>
</tr></tbody>
</table>

[Proof guide](reasoning_traces/random-tverberg-partitions.pdf) · [History](history.md) · [Back to the collection](README.md)
