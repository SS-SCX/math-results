# Maksa weighted equation | manuscript and Lean audit

## Revision source

The edit started from the December 18 editable `preprints-dec18/functional/maksa-weighted.tex`. Its companion PDF had Git blob ID `c01feda94936643aa379f203f13bd2e70822db7c`, matching the repository manuscript PDF at `papers/maksa-weighted.pdf`. The revised PDF was compiled from the accompanying revised TeX. The byline and affiliation are Shan Chenxi, City University of Hong Kong; the confirmed author-contribution and AI disclosure paragraph is unchanged. No additional personal contribution is claimed. The manuscript in the Lean archive is a separate, older working version, not the editorial source for this revision.

## What the public Lean package checks

[Source archive](https://github.com/SS-SCX/math-results/blob/main/maksa-weighted.zip) (Git blob ID `83be0a140a749aa8b686942eef18d71187f86b9b`) and [existing verification log](https://github.com/SS-SCX/math-results/blob/main/verification/maksa-weighted.log) (Git blob ID `83a93d65b6e356f14f2e5531207859fd62141c79`):

| Manuscript claim | Where it is directly verified |
|---|---|
| For every function $f:[0,1]\to\mathbb R$, the weighted identity $(1-x-y)f(xy)=x f((1-x)y)+y f(x(1-y))$ for **every** pair $x,y\in[0,1]$ is equivalent to agreement with a unique real derivation. There is no measurability or continuity hypothesis. | `WeightedDerivations.lean`: `Maksa.weightedUnitEquation_iff_existsUnique_derivation`; the source models $[0,1]$ as the closed-interval subtype. |
| The corresponding ambient-function formulation imposes the equation and agreement only on $[0,1]$, not outside it. | `WeightedDerivations.lean`: `Maksa.unitEq_iff_existsUnique_derivation`. |
| The proof obtains local dyadic scaling and local additivity, extends the solution additively with the Leibniz rule, and recovers it on the whole closed interval. | `WeightedDerivations.lean`: `unitEq_dyadic`, `unitEq_localAdd`, `extendSolution_add`, `extendSolution_mul`, `extendSolution_unit`. |

The manuscript cites Sahoo's measurable-only result as prior work. The classification here is for **the weighted identity**. The separate prose construction of a nonzero real derivation and the Hamel-basis example distinguishing the unweighted identity are not Lean-checked in this archive; neither is a general classification of unweighted solutions. This equivalence theorem does not by itself prove existence of nonzero derivations.

## What was run

The **existing** log records Lean 4.19.0 (commit `6caaee842e94`) checking `WeightedDerivations.lean`, with seven theorem axiom reports listing only `propext`, `Classical.choice` and `Quot.sound`. The source archive pins Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` and provides `bash verify.sh /absolute/path/to/mathlib`. This checks the Lean file against already available dependencies rather than rebuilding Mathlib. The standalone public log, not the older log filename mentioned in the archive README, is the evidence used here.

**This revision:** source/statements and the existing log inspected; new PDF compiled and checked. **Lean was not rerun.**
