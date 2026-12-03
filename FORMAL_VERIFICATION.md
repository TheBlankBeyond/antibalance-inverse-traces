# Formal verification

The companion project checks the following statements in Lean 4.30.0 with pinned Mathlib. The source uses arbitrary finite index types and Mathlib's real positive definiteness and Euclidean operator norm. All declaration names are in the namespace `InverseTrace`.

| Manuscript | Lean statements |
|---|---|
| Theorem 2.1 | `universalSetPairs_iff_antibalanced` quantifies over all real positive-definite realizations of the exact signed support. |
| Theorem 2.2 | `nonantibalanced_iff_rational_witness_dominance` checks the rational existential quantifier, every positive tolerance and the strict defect. |
| Corollary 2.3 | `shortestBad_minimum_witness_base` checks minimality and attainment for the real and strictly dominant rational classes. |
| Proposition 2.7 and exterior completion | `rational_canonical_uniform_witness`, `cycleWitness_exact_defect` and `rational_prescribed_exterior_margin` check the tuned construction, exact support, exact defect preservation and dominance inequalities. |
| Theorem 3.1 | `principal_inverse_trace_bundle_bound` checks the actual inverse-trace gains on every residual restriction and bundle. `nystromGain_bundleRatio` gives the disjoint base-and-bundle form. `interaction_norm_le_rowDominance` uses the actual two parameters. |
| Theorem 4.1 | `sharp_fixed_margin_hub_witness` checks the full-trace construction at exact fixed parameters. `inf_fixed_margin_bundle_ratios`, `fixed_margin_ratio_strict` and `inf_fixed_margin_bundle_ratios_zero` check the infimum, finite nonattainment for positive margins and the zero endpoint. The union of finite bundle-ratio spectra has the same infimum as the per-matrix minima. |
| Corollary 5.2 | `nystromGreedy_of_interaction`, `nystromGreedy_of_rowDominance` and `nystromGreedy_of_antibalanced` give the gain and affine trace-residual inequalities. `exp_le_greedyFactor` checks the scalar exponential comparison. |

The nuclear-norm identification for the PSD Nyström residual, the pairwise-collapse example, and the optional asymptotic and curvature results are proved conventionally in the manuscript. The examples and census can be reproduced using the separate exact arithmetic tools.

`Audit.lean` independently traverses the theorem dependencies from the built library and permits only `propext`, `Classical.choice` and `Quot.sound`. See the [reproduction guide](REPRODUCTION_GUIDE.md) for the build and audit commands.
