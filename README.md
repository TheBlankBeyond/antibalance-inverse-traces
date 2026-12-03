# Antibalance and Sharp Submodularity Ratios for Principal Inverse Traces

**The Blank Beyond · Preliminary finding · v1.0.0**

For a real positive-definite matrix, the trace of the inverse of a principal submatrix defines a set function. The paper characterizes the signed supports on which this function is supermodular for every positive-definite realization. It also determines how far the associated trace-reduction gains can depart from diminishing returns under a fixed interaction or diagonal-dominance bound.

- **Antibalance characterization.** The all-dimensional converse completes the characterization, building on Colbrook’s sufficiency theorem and dimension-three converse. A uniform rational construction gives a strict supermodularity violation on a shortest bad signed cycle, including cycles longer than triangles. Completing the prescribed support preserves the witness under arbitrarily strong diagonal dominance. The minimum witness-base size is the shortest bad-cycle length minus two.
- **Sharp full-trace ratio.** For each fixed margin $0<t<1$, the infimum of the aggregate submodularity ratio is $1-t$ in each of the fixed-parameter classes considered in the paper. The construction keeps both parameters equal to $t$ and approaches the infimum for the full trace over all coordinates. No finite matrix in any of the three classes attains the infimum. The lower bound follows from established spectral and residual-regression inequalities. The full-trace construction extends a three-variable, single-target example of Kelner et al.
- **Greedy Nyström approximation.** The ratio bound yields a finite-budget guarantee for the trace reduction and an affine bound on the remaining residual through established greedy approximation results.

## Read and reproduce

- [Manuscript PDF](manuscript.pdf) and [LaTeX source](manuscript.tex)
- [Lean source](lean/) and [formal verification coverage](FORMAL_VERIFICATION.md)
- [Reproduction guide](REPRODUCTION_GUIDE.md) and [exact computational certificates](reproduction/)
- [Versioned release and downloads](https://github.com/TheBlankBeyond/antibalance-inverse-traces/releases/tag/v1.0.0)

Lean checks the arbitrary-dimensional characterization, the rational exact-support obstruction and witness depth, the bundle bound and fixed-margin sharpness, and the stated greedy trace bounds. The manuscript gives conventional proofs for the nuclear-norm identification and the supplementary results listed in the formal verification coverage. The pinned toolchain and dependency manifest are included.

The Blank Beyond used generative AI to assist mathematical development, proof checking, software implementation, and writing. The manuscript records the contribution and the scope of verification.

## Citation and licensing

Cite The Blank Beyond, *Antibalance and Sharp Submodularity Ratios for Principal Inverse Traces*, v1.0.0 (2026). See [citation metadata](CITATION.cff).

The original manuscript and LaTeX source are licensed under CC BY 4.0. The original Lean formalization and reproduction software are licensed under Apache-2.0. See the [license scope](LICENSE.md) and [notices](NOTICE).
