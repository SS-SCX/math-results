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
| Walsh’s diameter parity for unlabeled trees | [Zenodo](https://doi.org/10.5281/zenodo.25434991) |
| Jacobi theta quotient counterexamples | [Zenodo](https://doi.org/10.5281/zenodo.25435085) |
| Pólya’s planar centroidal inertia inequality | [Zenodo](https://doi.org/10.5281/zenodo.25435582) |
| Steinhaus Problem C15 | [Zenodo](https://doi.org/10.5281/zenodo.25435846) |
| Byrnes’s differential-poset lattice criterion | [Zenodo](https://doi.org/10.5281/zenodo.25435952) |
| Sharp depth of iterated Turán inequalities | [Zenodo](https://doi.org/10.5281/zenodo.25436132) |
| Dembo–Peres Lebesgue L¹ endpoint | [Zenodo](https://doi.org/10.5281/zenodo.25436212) |

## Manuscripts and Lean sources

| Result | Manuscript | Lean sources | Replay log | Verification scope |
| --- | --- | --- | --- | --- |
| Jacobi theta quotient counterexamples | [PDF](papers/theta-quotients.pdf) | [Source](theta-quotients.zip) | [Log](verification/theta-quotients.log) | Certified counterexamples to the four stated monotonicity claims; see the exact parameter ranges. |
| Sharp depth of iterated Turán inequalities | [PDF](papers/sharp-turan.pdf) | [Source](sharp-turan.zip) | [Log](verification/sharp-turan.log) | The LP+ formulation: depth-three nonnegativity and a depth-four counterexample. |
| Pólya’s planar centroidal inertia inequality | [PDF](papers/polya-inertia.pdf) | [Source](polya-inertia.zip) | [Log](verification/polya-inertia.log) | Planar inequality and its equality case. |
| Pommerenke Problem 6.55 | [PDF](papers/pommerenke-655.pdf), [LaTeX](papers/pommerenke-655.tex) | [Source](pommerenke-655.zip), [replay package](verification/pommerenke-655-replay.zip) | [Log](verification/pommerenke-655.log) | Exact boundary-image counterexample, not arbitrary polar-set interpolation. [Verification scope](verification/pommerenke-655-verification.md). |
| Walsh’s diameter parity for unlabeled trees | [PDF](papers/walsh-tree-parity.pdf) | [Source](walsh-tree-parity.zip) | [Log](verification/walsh-tree-parity.log) | Ratio of the two diameter parity counts tends to one for unrestricted finite unrooted trees. |
| Byrnes’s differential-poset lattice criterion | [PDF](papers/byrnes-double-crown.pdf) | [Source](byrnes-double-crown.zip) | [Log](verification/byrnes-double-crown.log) | The criterion uses cover-preserving stacked double crowns. |
| Schneider’s higher-order difference-body inequality in dimension three | [PDF](papers/schneider-petty-3d.pdf), [LaTeX](papers/schneider-petty-3d.tex) | [Source](schneider-petty-3d.zip) | [116-module source replay](verification/schneider-petty-3d-source-only.log), [independent 16-module replay](verification/schneider-petty-3d.log) | Three-dimensional Schneider and nonpolar Petty inequalities and equality cases. [Verification scope](verification/schneider-petty-3d-verification.md); the random-covering applications are paper arguments. |
| Wu–Takahashi Question 5.1 | [PDF](papers/wu-takahashi.pdf), [LaTeX](papers/wu-takahashi.tex) | [Source](wu-takahashi.zip) | [Core log](verification/wu-takahashi.log), [complex-weight module log](verification/wu-takahashi-complex.log) | An actual one-step pure-point unitary extension and the finite-cycle classification in the weighted-shift class; no all-powers dilation. [Verification scope](verification/wu-takahashi-verification.md). |
| Dembo–Peres Lebesgue L¹ endpoint | [PDF](papers/dembo-peres.pdf) | [Source](dembo-peres.zip) | [Log](verification/dembo-peres.log) | See the exact probability and approximation statements in the Lean sources. |
| Maksa’s weighted functional equation | [PDF](papers/maksa-weighted.pdf), [LaTeX](papers/maksa-weighted.tex) | [Source](maksa-weighted.zip) | [Log](verification/maksa-weighted.log) | Closed-interval weighted equivalence and unique derivation; not the unweighted problem. [Verification scope](verification/maksa-weighted-verification.md). |
| Steinhaus Problem C15 | [PDF](papers/steinhaus-c15.pdf) | [Source](steinhaus-c15.zip) | [Log](verification/steinhaus-c15.log) | An exact polygonal tiling construction and the corresponding comparison. |
| Gautschi midpoint-defect counterexamples | [PDF](papers/gautschi-midpoint.pdf), [LaTeX](papers/gautschi-midpoint.tex) | [Source](gautschi-midpoint.zip) | [Log](verification/gautschi-midpoint.log) | All-gap low-order shape and historical counterexamples are checked; higher-order remarks are not. [Verification scope](verification/gautschi-midpoint-verification.md). |
| Edmonds’s simplex center problems | [PDF](papers/edmonds-centers.pdf) | [Source](edmonds-centers.zip) | [Log](verification/edmonds-centers.log) | Certified V2 and V3 endpoints; not every shorter-list or low-dimensional claim in the paper. |
| Stratified Shepp random covering | [PDF](papers/shepp-covering.pdf) | [Source](shepp-covering.zip) | [Log](verification/shepp-covering.log) | Polyhedral and quantitatively charted endpoints. The [torus extension source](verification/shepp-covering-torus-verified.zip) and [extension log](verification/shepp-covering-torus.log) verify the zero–one law for a fixed compact Ahlfors-regular target on a flat torus with independent Haar centers, including the harmonic equality case. |
| Orthogonal comass amplification | [PDF](papers/orthogonal-comass.pdf) | [Source](orthogonal-comass.zip) | [Log](verification/orthogonal-comass.log) | Certified growth rate and weighted upper bounds. The [sharper lower-bound source](verification/orthogonal-comass-sharp-lean.zip) and [47-module replay](verification/orthogonal-comass-sharp.log) check the manuscript’s numerical denominator for positive degrees; they do not combine all manuscript bounds into one terminal theorem. |
| Aldous–Towsner heat-row realization | [PDF](papers/aldous-towsner.pdf) | [Source](aldous-towsner.zip), [expanded source](verification/aldous-towsner-expanded.zip) | [Log](verification/aldous-towsner.log) | The expanded archive also certifies product-space starting laws and canonicity; not natural-filtration conditional expectation or sample-path regularity. |
| Steinerberger's distance-variance problem | [PDF](papers/steinerberger-distance.pdf), [LaTeX](papers/steinerberger-distance.tex) | [Partial source](verification/steinerberger-distance-core.zip) | [Log](verification/steinerberger-distance.log) | [Verification scope](verification/steinerberger-distance-verification.md). Shell form and existence in dimensions at least three, and first variation. The [dimension-five checkpoint](verification/steinerberger-distance-variance-d5.zip) ([terminal checks](verification/steinerberger-distance-variance-d5-terminal.log)) proves existence of a hollow minimizer and rules out the solid ball in dimension five, but does not certify uniqueness. The [uniform higher-dimensional source](verification/steinerberger-uniform-hollow-minimizer.zip) ([terminal checks](verification/steinerberger-uniform-hollow-minimizer-terminal.log)) proves that for every dimension at least five the solid ball is not optimal and a hollow shell attains the global minimum. The [complete higher-dimensional certificate](verification/steinerberger-distance-variance-dge5.zip) ([terminal checks](verification/steinerberger-distance-variance-dge5-terminal.log)) now proves the unique positive optimal shell parameter for every dimension at least five and characterizes equality up to translation. Its new terminal files were compiled against existing dependency objects; the package supplies a full source replay script. Separate source packages certify the exact minimum and equality in [dimension one](verification/steinerberger-distance-variance-d1.zip) ([fresh replay](verification/steinerberger-distance-variance-d1.log)) [dimension two](verification/steinerberger-distance-variance-d2.zip) ([terminal checks](verification/steinerberger-distance-variance-d2-terminal.log)), [dimension three](verification/steinerberger-distance-variance-d3.zip) ([terminal checks](verification/steinerberger-distance-variance-d3-terminal.log)), and [dimension four](verification/steinerberger-distance-variance-d4.zip) ([terminal checks](verification/steinerberger-distance-variance-d4-terminal.log)). The logs for dimensions two to four use existing dependency objects. |
| Grünbaum’s unequal orthogonal partition for convex quadrilaterals | [PDF](papers/grunbaum-quadrilateral.pdf), [LaTeX](papers/grunbaum-quadrilateral.tex) | [Source](verification/grunbaum-quadrilateral-lean.zip) | [11-module replay](verification/grunbaum-quadrilateral.log) | All nondegenerate convex quadrilaterals and all targets in [0, 1/4], including ties; not arbitrary convex bodies. [Verification scope](verification/grunbaum-quadrilateral-scope.md). |

## Partial results and working notes

- **Signed sums in three fixed equilateral directions.** [Lean source](verification/equilateral-sign-sums-lean.zip) and [16-module replay](verification/equilateral-sign-sums.log). Exact minimizing multiplicities for total at least three and radii from 1 (included) to √3 (excluded), with small cases checked separately. This does not resolve Hollom–Portier–Souza Question 7.2 for arbitrary planar directions.

These entries prove restricted statements related to open problems. They do not settle the general conjectures.

| Note | Scope |
| --- | --- |
| [Third moments of distances in a triangle](notes/triangle-distance-third-moment.md) | Interior versus boundary for all planar triangles; [Lean](verification/triangle-distance-third-moment/TriangleThirdMoment.lean) checks the real-polynomial comparison only ([log](verification/triangle-distance-third-moment/replay.log)). |
| [Cheeger comparison for threefold-symmetric hexagons](notes/yamanouti-cheeger-threefold-hexagons.md) | All threefold-symmetric convex hexagons with width-to-circumradius ratio $5/3$; [Lean](verification/yamanouti-cheeger-hexagon-certificate.zip) certifies the scalar comparison under the geometric identities and Cheeger bounds ([log](verification/yamanouti-cheeger-hexagon-certificate.log)). |

## Reproduction

Read the README in each archive. Most bundles use Lean 4.19.0 and pin a Mathlib revision; run the bundle’s own verification script with those versions. The archive contains sources rather than compiled Lean caches. The checked declaration is the authority on the formalized scope.

## Attribution

The linked papers give the relevant prior work and disclosures. Generative AI contributed to mathematical arguments, drafting and formalization in this collection. Original source notices and third-party license files are retained where present. This index does not assert a blanket license or a historical priority claim.

## Recent research notes

- [Brasco generalized Cheeger equality](papers/brasco-convex-cheeger.md): Complete convex-domain equality classification and square counterexamples. Not Lean-verified or peer-reviewed.
- [Bogosel polygonality conjecture](papers/bogosel-nonpolygonality.md): Counterexample and near-full-area nonpolygonality for every noncircular regular C² strictly convex planar container. Not Lean-verified or peer-reviewed.
- [Sharp planar torsion-gradient bound](papers/torsion-circumradius-sharp.md): Exact optimization at fixed circumradius and uniqueness; numerical approximation not interval-certified. Not Lean-verified or peer-reviewed.
- [Nonsymmetric inertia Mahler](papers/inertia-mahler-planar-partial.md): All planar convex quadrilaterals and sharp local triangle stability, not the general conjecture. Not Lean-verified or peer-reviewed.
- [Ten-triangle translation cover](papers/pentagon-ten-triangle-cover.md): Rhombus reformulation, local optimality and centered-symmetric optimum; unrestricted optimum remains open. Not Lean-verified or peer-reviewed.
- [Shallit shifted Hankel determinants](papers/shallit-hankel-parity-partial.md): Infinite odd-valued orders and quantitative next-order bound for each fixed shift; not all determinants. Not Lean-verified or peer-reviewed.
- [Shallit CFG separation](papers/shallit-cfg-separation-partial.md): Restricted sparse-run and cyclic-shift word classes; general separation question remains open. Not Lean-verified or peer-reviewed.

- [Hawkins random-prime additive representation theorem](papers/hawkins-random-goldbach.md): almost-sure first- and second-order asymptotics for the number of unordered distinct pair representations; complete mathematical argument, not Lean-verified or peer-reviewed. Historical prize eligibility unconfirmed.

- [21 December 2026 research batch](research-notes/2026-12-21/): proof notes, exact computation certificates, and scoped Lean sources and replay logs.

- [1 January 2027 research batch](research-notes/2027-01-01/): complete arguments, exact certificates and explicitly labelled independent reproofs of earlier solutions. Not peer-reviewed or Lean-verified; prize review and priority are not asserted.
