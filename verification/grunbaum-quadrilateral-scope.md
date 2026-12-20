# Verification scope: Grünbaum's convex quadrilateral problem

**What the paper proves.** Given any nondegenerate convex quadrilateral and any target t between 0 and 1/4 inclusive, there are two perpendicular lines with four cyclic area fractions t, t, 1/2−t, 1/2−t. This is the quadrilateral question (Problem 8.1) in [Martínez-Sandoval, arXiv:2609.16757v2](https://arxiv.org/html/2609.16757v2#S8). It is not a resolution for arbitrary planar convex bodies or nonuniform measures. No priority claim is made.

**What Lean checks directly.** The declaration GrunbaumQuad.convexQuadrilateral_grunbaum_quadrants in GrunbaumQuadTies.lean takes two strictly crossing open diagonals with nonzero determinant, forms the actual filled convex hull, and obtains two nonzero perpendicular cut normals with four exact Lebesgue areas. It allows equal half-diagonal lengths, includes both target endpoints, and imposes no symmetry or slenderness hypothesis.

**Verification history.** The bundled log is the December 20 replay of all eleven project modules on Lean 4.19.0, Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. It records 194 of 194 standard-only axiom checks and no sorryAx, warnings, or errors. That replay used already-built upstream libraries. The new archive preserves the exact eleven source files, and the displayed log replaces only ten private local source paths with the corresponding filenames. The supplied portable wrapper is distinct from the historical replay.

**Attribution.** The manuscript uses the requested author name and affiliation and describes the AI role explicitly. It does not assert the author personally reviewed the entire proof, because no project-specific confirmation of that statement was located during preparation.
