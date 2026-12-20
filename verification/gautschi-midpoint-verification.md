# Gautschi midpoint defect | manuscript and Lean audit

## Revision source

The edit started from the December 18 editable `preprints-dec18/analysis/gautschi-midpoint.tex`. Its companion PDF had Git blob ID `63237d66d0c1f39f26d501a4299296194d650db5`, matching the repository manuscript PDF at `papers/gautschi-midpoint.pdf`. The revised PDF was compiled from the accompanying revised TeX. The byline and affiliation are Shan Chenxi, City University of Hong Kong; the confirmed author-contribution and AI disclosure paragraph is unchanged. No additional personal contribution is claimed. Changes concern exposition and verification provenance, not a new mathematical theorem.

## What the public Lean package checks

[Source archive](https://github.com/SS-SCX/math-results/blob/main/gautschi-midpoint.zip) (Git blob ID `60d4c2f35d0f1a912bfad65722e23c56dc4f0feb`) and [existing verification log](https://github.com/SS-SCX/math-results/blob/main/verification/gautschi-midpoint.log) (Git blob ID `a08b6928daad209eb76846052e3195ea270f5a5e`):

| Manuscript claim | Where it is directly verified |
|---|---|
| For every positive gap, the normalized defect on $u>0$ is positive and tends to zero at $+\infty$. When $d\ge1$, its first derivative is negative and its second derivative is positive. | `src/GautschiFinal.lean`: `GautschiMidpoint.full_midpoint_shape`. |
| When $0<d<1$, the derivative has the stated positive limit from the right at zero. The defect is neither increasing nor decreasing, neither convex nor concave, and it attains an interior maximum. Antitonicity and convexity each hold exactly when $d\ge1$ on the full natural domain. | `src/GautschiFinal.lean`: `full_midpoint_shape` and `low_order_dichotomy`; `src/GautschiEndpoint.lean`: `deriv_defect_right_limit_of_lt_one`. |
| Translation from the unequal shifts in the original formula to the normalized defect. | `src/GautschiFinal.lean`: `originalDefect_eq_normalized`. |
| The 2000 monotonicity claim fails even for positive shifts and positive $x$. | `src/GautschiFinal.lean`: `original_2000_counterexample_positive`, using $s=1/4000,\ t=2001/4000$ and the witness in `src/GautschiWitness.lean`. |
| The 2006 complete-monotonicity claim fails already in order one on the positive half-line. The example $s=x=1/2000,\ t=1001/2000$ has derivative strictly greater than $98/3375$. | `src/GautschiFinal.lean`: `original_2006_not_completely_monotone_even_on_positive`; `src/GautschiEndpoint.lean`: `exact_positive_rational_derivative`. |

The corresponding inequality in the manuscript is the later conjecture of Qi, Guo and Chen about this defect (their Open Problem 1), not their separate Open Problem 2. The prose discussion of failure of complete monotonicity on tails at $d=1$ and for gaps immediately above it is outside this formalization. Neither the manuscript nor this package gives a complete classification of higher derivatives for all gaps.

## What was run

The **existing** replay log records Lean 4.19.0 (commit `6caaee842e94`), seven clean source modules and five terminal theorem axiom lists. Source `README.txt` pins Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Its entry point is `bash verify.sh` with `MATHLIB_DIR` set to the built Mathlib checkout; it uses a fresh *project* build prefix, not a fresh rebuild of Mathlib. The checked declarations in the log list only `propext`, `Classical.choice` and `Quot.sound`. The public log, not a README reference to a file omitted from the ZIP, is the evidence used here.

**This revision:** source/statements and the existing log inspected; new PDF compiled and checked. **Lean was not rerun.**
