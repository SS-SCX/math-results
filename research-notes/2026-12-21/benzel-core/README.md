# No forced tribone meets the pentagonal benzel core

Let $k\ge2$, $K=k^2$, $u=k(k-1)/2$, $v=u+k$, and $w=u-k+1$. Use the [Ferudun packing](https://eulersolve.org/papers/propp-benzel-1/) of the pentagonal benzels of [Kim and Propp](https://arxiv.org/abs/2206.04223v6). The lattice coordinates obey $i+j+h=1$; cyclically permuting them preserves the region. Every site with all three coordinates at most $M=u-2k$ has two different tribone covers in full tilings.

For the packing coordinates $(t,x,y)$ with $y=1-t-x$, let $T_d=d(d+1)/2$. The $d$-th free rectangle, $1\le d<k$, has start row $R_d=v-3T_d-2d$, height $3d$, left edge $X_d=-1-2u+3T_d+d$, and exclusive right edge $Y_d=u+d+1$. In the remaining marker rows the fixed complement is horizontal from $L_t$ through $E_j-1$, with $1-t-L_t\ge w$ and $E_j\ge u+1$. These are specific properties of the published packing and its complement, not generic assertions about tileability.

Every coordinate of a core site is at least $1-2M=1-K+5k$. So each cyclic view lies within the row range and misses the only width-two free rectangle ($d=k-1$). Whenever a view lies in another free rectangle, tile vertically and switch an aligned $3\times3$ square containing the site to horizontal tribones. The rest of the board is unchanged.

Call a view bad if its row is a block row but its column misses the free rectangle. The upper edge is automatic in the core, so bad implies $x<X_d$. Write $t=R_d+\ell$, $0\le\ell<3d$. Substitution gives $y>u-k+3-2d$; hence $2d>k+3$ and, since $d\le k-2$, $y\ge u-3k+8$. In contrast $t\le u+k-(3d^2+d)/2-1\le u-3k+7$, using $k\le2d-4$. Thus bad requires the first coordinate low and the third high, so at most one cyclic view can be bad. If no view fits a free rectangle, at least two of the views are marker rows. In each marker view $y\le w\le1-t-L_t$ and $x<E_j$, so the prescribed horizontal cover passes through the site. The two views keep different coordinates constant and give distinct orientations. No forced tile can meet the core. The outer collar and random-tiling probabilities are not classified here.


## Verification scope and downloadable material

Lean checks the coordinate and rotation dichotomy and the local tile switch. The full-board conclusion uses published extension/tiling premises, not an end-to-end Lean model.

- [benzel.lean](benzel.lean) and [observed log](benzel.log)

Toolchain of the observed Lean replay: Lean 4.19.0; Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The archived logs are not assertions of a new replay during this Git commit.

The proof arguments, code, and drafting in this collection were developed with generative AI. Independent AI reviewers and, where stated, exact replays checked the recorded claims. This is a research archive, not peer review or a claim of publication priority.
