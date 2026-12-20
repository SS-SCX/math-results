# Steinerberger distance variance: manuscript and Lean scope

**Revision:** 21 December 2026 (Hong Kong).  
**Statement:** In every integer dimension \(d\ge1\), minimize the variance of the Euclidean distance between two independent points drawn from the same probability law. The law must have finite second moment and be dominated by \(\kappa_d^{-1}\) times Lebesgue measure, where \(\kappa_d\) is the volume of the unit ball. Uniform laws on sets of volume \(\kappa_d\) are included. The minimizing law is unique up to translation: the unit ball for \(d=1,2,3,4\); a strictly hollow concentric annulus for \(d\ge5\). In the latter case \(R^d-r^d=1\); the positive formal volume cut \(t=r^d\) corresponds to the manuscript's squared radius ratio \(a=(t/(1+t))^{2/d}\). The minimizing set has positive variance; scaling to another set volume is by the squared length-scale factor.

## What changed

- Started from the editable file accompanying the then-current [public PDF](https://github.com/SS-SCX/math-results/blob/660f09cb62a517a6bf6deed6e174d3925c794dbe/papers/steinerberger-distance.pdf). The accompanying local PDF and the raw GitHub PDF matched byte for byte (SHA-256: **b445eb5a0ad8d933ce65b7c20a404fa8e87ebff45594bebf0e1e61f94c50253c**); the older staged PDF was not used.
- Made the density bound and moment hypothesis explicit, included the exact four low-dimensional values, and explained why matching the second moment turns the shape comparison into a maximization of mean distance. The centered shell saturates the cap, so the secant of the concave shell potential gives the needed sign against the density difference.
- Cited [Lavault, Theorems 1–2](https://hexagonmath.org/2612.04687v1): interval optimality in dimension one and an annulus beating the ball for \(d\ge5\) in the fixed-volume set problem. Distinguished the classification and unique optimizer here in the larger bounded-density class. No publication priority is asserted.
- Added the requested byline and affiliation, Shan Chenxi, City University of Hong Kong. The previously confirmed author-contribution and generative-AI statement was retained verbatim.

## Which declarations check the classification?

All rows refer to the published [verification directory](https://github.com/SS-SCX/math-results/tree/main/verification), with file stems prefixed by "steinerberger-distance-variance-". For all rows, toolchain Lean 4.19.0, Mathlib commit “c44e0c8ee63ca166450922a373c7409c5d26b00b”.

| Dimension | Main declaration (namespace SteinerbergerVariance) | Certificate and observed run |
|---|---|---|
| \(1\) | realVariance_minimum_iff_centered_uniform | [d1.zip](https://github.com/SS-SCX/math-results/blob/main/verification/steinerberger-distance-variance-d1.zip), [d1.log](https://github.com/SS-SCX/math-results/blob/main/verification/steinerberger-distance-variance-d1.log). The archive records a clean replay of all 10 project modules. Minimum \(2/9\); equality is the uniform interval after centering. |
| \(2\) | planar_capped_variance_minimum_iff_centered_disk | [d2.zip](https://github.com/SS-SCX/math-results/blob/main/verification/steinerberger-distance-variance-d2.zip), [d2-terminal.log](https://github.com/SS-SCX/math-results/blob/main/verification/steinerberger-distance-variance-d2-terminal.log). The log records terminal new-module kernel checks against existing dependencies. Minimum \(1-(128/(45\pi))^2\); equality is the uniform disk after centering. |
| \(3\) | spatial_capped_variance_minimum_iff_centered_ball | [d3.zip](https://github.com/SS-SCX/math-results/blob/main/verification/steinerberger-distance-variance-d3.zip), [d3-terminal.log](https://github.com/SS-SCX/math-results/blob/main/verification/steinerberger-distance-variance-d3-terminal.log). Terminal source check against existing dependencies. Minimum \(174/1225\); equality is the uniform unit ball after centering. |
| \(4\) | four_capped_variance_minimum_iff_centered_ball | [d4.zip](https://github.com/SS-SCX/math-results/blob/main/verification/steinerberger-distance-variance-d4.zip), [d4-terminal.log](https://github.com/SS-SCX/math-results/blob/main/verification/steinerberger-distance-variance-d4-terminal.log). Terminal source check against existing dependencies, including the actual middle-interval bridge. Minimum \(4/3-(16384/(4725\pi))^2\); equality is the uniform unit ball after centering. |
| \(d\ge5\) | actual_capped_unique_positive_shell_dge5; actual_unique_positive_shell_crossing_dge5 | [dge5.zip](https://github.com/SS-SCX/math-results/blob/main/verification/steinerberger-distance-variance-dge5.zip), [dge5-terminal.log](https://github.com/SS-SCX/math-results/blob/main/verification/steinerberger-distance-variance-dge5-terminal.log). The compact archive contains the upstream sources and replay script; the archived run compiled the normalized score comparison, uniform ball sign and terminal uniqueness against existing dependency objects, not the whole dependency closure. |

The checked statements use the measure domination hypothesis and an
integrable squared norm, not a set-uniformity assumption.
The listed kernel checks report only propext, Classical.choice and
Quot.sound. Some terminal logs note Lean linter warnings; this revision
does not describe those runs as warning-free. The formalized main
classification is distributed across the five bundles, rather than
being packaged as one omnibus theorem.
The new PDF was recompiled; Lean was **not** rerun for this revision.
The files below were compared byte for byte to the existing GitHub
blobs. They were not reuploaded during manuscript preparation.

| Dimension | Source archive Git blob | Log Git blob |
|---|---|---|
| 1 | 3219fdf1890279101927d09bcd84dad015196da1 | d54808540ec45fd28c28566696c453c153599f7f |
| 2 | 428a2a32fafe7945ebe9c316bc0b5fb6d3b59499 | 2fa48fdd7add91017e3354cfc9e51560d0aa344b |
| 3 | ea02b5d28308005d3a855fb5ec505599b6df1cf4 | cb92d608faa5d9dd0c0fc45298a0bd5e3882a83e |
| 4 | 516e8cc9c5d211e18b1cecb0b5badd92f792467c | a1c658899317e3b682428fd5c7c070f27dbac153 |
| ≥5 | 47066d7e8a295ca8c499a4b5ef9c412f59babc28 | 5d61334264413ce920d8dfa928a5b1985b0a47a5 |
