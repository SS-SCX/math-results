# Mathematical results

This repository collects mathematical manuscripts and Lean verification material. Entries are scoped to the claims actually stated and checked in the cited artifacts. A Lean certificate is not peer review or a determination of priority.

## Results with public records

| Result | Manuscript and available verification files |
| --- | --- |
| Spines in countable finite-width posets | [Zenodo](https://doi.org/10.5281/zenodo.25251924) |
| Li–Li–Tu: shadowing, entropy, and DC1 | [Zenodo](https://doi.org/10.5281/zenodo.25252730) |
| Huneke’s prime symbolic-cube containment | [Zenodo](https://doi.org/10.5281/zenodo.25253317) |
| Endpoint bounds for powers of the planar complex Riesz transform | [Zenodo](https://doi.org/10.5281/zenodo.25283196) |
| Cameron Problem 30(ii): tuple inversion | [Zenodo](https://doi.org/10.5281/zenodo.25290731) |
| Cameron Problem 70: random Cayley graphs | [Zenodo](https://doi.org/10.5281/zenodo.25291095) |

## Additional manuscripts and Lean sources

| Result | Public archive | Verification scope |
| --- | --- | --- |
| Jacobi theta quotient counterexamples | [Download](theta-quotients.zip) | Certified counterexamples to the four stated monotonicity claims; see the exact parameter ranges. |
| Sharp depth of iterated Turán inequalities | [Download](sharp-turan.zip) | The LP+ formulation: depth-three nonnegativity and a depth-four counterexample. |
| Pólya’s planar centroidal inertia inequality | [Download](polya-inertia.zip) | Planar inequality and its equality case. |
| Pommerenke Problem 6.55 | [Download](pommerenke-655.zip) | Exact counterexample to the stated boundary-image assertion, not arbitrary polar-set interpolation. |
| Walsh’s diameter parity for unlabeled trees | [Download](walsh-tree-parity.zip) | Ratio of the two diameter parity counts tends to one for unrestricted finite unrooted trees. |
| Byrnes’s differential-poset lattice criterion | [Download](byrnes-double-crown.zip) | The criterion uses cover-preserving stacked double crowns. |
| Schneider’s higher-order difference-body inequality in dimension three | [Download](schneider-petty-3d.zip) | Three-dimensional Schneider and Petty statements, including their equality cases; not a claim in all dimensions. |
| Wu–Takahashi Question 5.1 | [Download](wu-takahashi.zip) | An actual one-step pure-point unitary extension; no all-powers dilation is asserted. |
| Dembo–Peres Lebesgue L¹ endpoint | [Download](dembo-peres.zip) | See the exact probability and approximation statements in the Lean sources. |
| Maksa’s weighted functional equation | [Download](maksa-weighted.zip) | Closed-interval equivalence with a unique Leibniz derivation; the distinct unweighted problem is not certified here. |
| Steinhaus Problem C15 | [Download](steinhaus-c15.zip) | An exact polygonal tiling construction and the corresponding comparison. |
| Gautschi midpoint-defect counterexamples | [Download](gautschi-midpoint.zip) | Unrestricted historical statements are refuted; higher-order remarks are not claimed to be formalized. |
| Edmonds’s simplex center problems | [Download](edmonds-centers.zip) | Certified V2 and V3 endpoints; not every shorter-list or low-dimensional claim in the paper. |
| Stratified Shepp random covering | [Download](shepp-covering.zip) | Polyhedral and quantitatively charted endpoints; not the independent torus scope. |
| Orthogonal comass amplification | [Download](orthogonal-comass.zip) | Certified growth rate and weighted upper bounds; not the sharper manuscript denominator. |
| Aldous–Towsner heat-row realization | [Download](aldous-towsner.zip) | Certified Feller and sampled-array theorem; not every separate canonicity or path-process argument. |

## Reproduction

Read the README in each archive. Most bundles use Lean 4.19.0 and pin a Mathlib revision; run the bundle’s own verification script with those versions. The archive contains sources rather than compiled Lean caches. The checked declaration is the authority on the formalized scope.

## Attribution

The linked papers give the relevant prior work and disclosures. Generative AI contributed to mathematical arguments, drafting and formalization in this collection. Original source notices and third-party license files are retained where present. This index does not assert a blanket license or a historical priority claim.
