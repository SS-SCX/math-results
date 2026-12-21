# Fishburn's pinned-distance sum with one possible off-circle vertex

**Theorem.** Let $V$ be the $n\ge3$ vertices in strictly convex position in the Euclidean plane, and suppose $m=n-1$ of them belong to a positive-radius circle. For each $p\in V$, let $D_V(p)$ be the number of distinct positive distances from $p$ to the other vertices. Then
$
\sum_{p\in V}D_V(p)\ge\binom n2 .
$
The proof is valid for every $n$, uses no computation, and also gives strictness when $m\ge5$ is odd. Equality is not classified when $m$ is even. The result concerns this family of polygons, not the unrestricted conjecture.

## General counting

Let $S=V\setminus\{x\}$ be the circular set, and normalize its circle to be the unit circle centered at $O$. A distance from $p\in S$ to $S\setminus\{p\}$ occurs at most twice: its occurrences are intersections of the unit circle with a different circle centered at $p$. Consequently $D_S(p)\ge\lceil(m-1)/2\rceil$. If $x\ne O$, the same intersection count gives $D_V(x)\ge\lceil m/2\rceil$. The possible additions to the counts at the old pins are exactly the single new distance $px$ when that length is absent from the old pin's distance set.

If $m=2h$ and $x\ne O$, the two lower bounds immediately give $2h^2+h=\binom{2h+1}{2}$. If $x=O$ (either parity), strict convexity puts all old points in an open semicircle. Sort their angles as $u_1<\cdots<u_m$. At old pin $i$, two equal old distances have equal absolute angular differences, which on this semicircle are $<\pi$. A pair therefore uses one point on either side of $u_i$. It follows that $D_S(u_i)\ge(m-1)-\min(i-1,m-i)$. When $m=2h$ at most two old pins attain $h$, so the extra $m-2$ counts, together with $D_V(x)=1$, cover the deficit $h$ (also for $m=2$). When $m=2h+1$, at most one old pin attains $h$, so $m-1$ extras plus $D_V(x)=1$ suffice; this is strict because at an end pin $D_S=m-1>h+1$ for $h\ge2$.

Suppose now $m=2h+1$ and $x\ne O$. A base pin attains $h$ if and only if the reflection across its diameter preserves $S$. Indeed, it must have $h$ two-point classes, and the equal-chord partner is exactly the reflected point. Conversely, if the reflection preserves $S$, it fixes just one point of $S$: the number fixed must be odd and at most two. It therefore makes $h$ pairs. If there is any axis of reflection, the rotation subgroup of the circle isometry group preserving $S$ is cyclic, of size $d$ dividing $m$, because its orbits all have size $d$. Reflections form a coset of this subgroup. Hence exactly $d$ base pins attain $h$; if there is no reflection put $d=0$. If $S$ is not regular then $d<m$, and odd $m$ forces $d\le m/3$. Thus $D_V(x)\ge h+1>d$ pays for the $d$ deficient base pins relative to their target contribution $h+1$, with strict surplus.

## Odd regular base

Now $S$ is a regular odd $m$-gon, $m=2h+1$. Every old pin originally sees the same $h$ lengths. If $Ox$ is not a reflection axis then all distances $xp$ are distinct: a single pair of equal distances would imply a reflection in $Ox$ exchanging two base vertices, and any reflection in a diameter exchanging a pair of vertices of a regular polygon preserves that polygon. Thus $D_V(x)=m$ and already pays the $m$ deficient units from old pins. Moreover at least one of the $m>h$ distinct lengths is not old, proving strictness here.

On a reflection axis, one ray passes through an old vertex and the other through an old side midpoint, because $m$ is odd. The vertex ray is impossible: before or at the old vertex, $x$ is in the old hull or is equal to that vertex, and beyond it the old vertex lies between $x$ and $O$ in the new hull. Rotate so the midpoint ray is the positive horizontal ray and $x=(r,0)$. Let $\theta=\pi/m$, $c=\cos\theta$, $d_j=2\sin(j\theta)$ for $0\le j\le h$. The old angles are $\pm(2j-1)\theta$, $1\le j\le h$, and $\pi$. The paired lengths and singleton are
$
Y_j(r)=\sqrt{1+r^2-2r\cos((2j-1)\theta)},\qquad r+1.
$
The lengths strictly increase with the absolute angle for $r>0$, so $D_V(x)=h+1$. To cover the remaining deficit need $h$ old-pin additions. Each new $Y_j$ supplies two, and a new singleton supplies one.

Strict convexity forces $r>c$: the point otherwise lies on the segment $O$ to the old side midpoint. If $m\ge5$, it also forces $r<c/\cos2\theta$. Indeed the outward normal of the old edge between angles $\theta,3\theta$ is at angle $2\theta$, with support value $c$. If $r\cos2\theta\ge c$, $x$ is on or past this supporting line as well as strictly outside the old side between $-\theta,\theta$. These two adjacent old edges meet at $p=e^{i\theta}$. In the basis of the two vectors from $p$ to its old neighbors, each of the two edge inequalities is nonnegativity of one coordinate. Here $x-p$ has both coordinates nonpositive and at least one negative. It follows that $p$ is a convex combination of $x$ and one or both neighbors, contradicting strict convex position. For $m=3$ no upper bound is required: the pair and singleton are distinct levels, so at least one differs from the sole old length, covering the one-unit deficit.

For $m\ge5$ and $c<r\le1$, all $h$ paired lengths are new. In fact $Y_j(r)$ increases with $r\ge c$ because $r\ge \cos((2j-1)\theta)$, and $Y_j(1)\in(d_{j-1},d_j)$. At $r=c$ the squared value is the average of $d_{j-1}^2,d_j^2$ minus $\sin^2\theta$; its excess over $d_{j-1}^2$ is
$2\sin((2j-1)\theta)\sin\theta-\sin^2\theta>0$.
Thus $2h>h$ old-pin additions suffice strictly.

For $r>1$, $1+r>2>d_h$, so the singleton is new. It remains to demonstrate at least $\lceil h/2\rceil$ new paired levels; with the singleton this is strictly more than needed.

### All odd $m\ge11$

For $j\le\lceil h/2\rceil$, set $\beta=(2j-1)\theta<\pi/2$ and use the arc distance function $b(z)=2\sin(z/2)$. The gap from $b(\beta)$ to either $d_{j-1}=b(\beta-\theta)$ or $d_j=b(\beta+\theta)$ is at least
$
\theta\cos(\pi/4+\theta/2) > \theta(7/10-1/7)=39\theta/70 >21\theta/41.
$
Here $\theta\le2/7$ from $\pi<22/7$, and cosine is 1-Lipschitz with $\cos(\pi/4)>7/10$. The reverse triangle inequality bounds the change $Y_j(r)-Y_j(1)$ in absolute value by $r-1$, and the convexity upper bound gives
$
r-1 < \frac{\cos\theta-\cos2\theta}{\cos2\theta}
\le \frac{(3/2)\theta^2}{1-2\theta^2}\le21\theta/41 .
$
The middle inequality is the cosine difference identity, $\sin u\le u$, and $\cos2\theta\ge1-2\theta^2$. Hence each of these paired levels stays in its old-length gap.

### $m=5,7,9$

For $m=5$ one new paired level suffices. If $r\le3/2$, monotonicity gives $Y_1^2(r)\le13/4-3c<17/20<d_1^2$ (use $c>4/5$ and $2\theta=2\pi/5>\pi/3$, so $d_1^2>1$). If $r\ge3/2$, then $Y_2^2(r)\ge13/4-3\cos3\theta>4>d_2^2$ because $\cos3\pi/5<-3/10$. The two special cosine bounds follow from $\cos(\pi/5)=(1+\sqrt5)/4$ and $\cos(3\pi/5)=(1-\sqrt5)/4$.

For $m=7,9$ it suffices that $Y_1\in(0,d_1)$ and $Y_2\in(d_1,d_2)$. At the upper endpoint $u=c/\cos2\theta$, $Y_1^2(u)=\sin^2\theta\sec^22\theta<4\sin^2\theta=d_1^2$, since $2\theta<\pi/3$. The lower bound for $Y_2$ follows from the midpoint identity above. For $m=7$, $\cos3\theta=-\cos4\theta$ and $u=1-2\cos4\theta$ since $\cos2\theta-2\cos2\theta\cos4\theta=-\cos6\theta=c$. These identities give $Y_2^2(u)=d_2^2$ exactly, and $r<u$ ensures strict separation. For $m=9$, $\cos3\theta=1/2$ and $u<5/4$: $\cos\theta<19/20$, using $\theta>1/3$ and the quadratic-plus-quartic cosine upper bound at $1/3$; $\cos2\theta>19/25$, using $2\theta<7/10$ and the cosine lower bound through its degree-six Taylor polynomial at $7/10$. Thus $Y_2^2(r)<21/16<d_2^2$, the latter because $\cos4\theta=\sin(\pi/18)<1/4$ gives $d_2^2>3/2$.

## References and scope

- [Fishburn, Distances in Convex Polygons](https://doi.org/10.1007/978-1-4614-7258-2_30) gives precisely the sum conjecture and a separate equality conjecture; the publisher summary notes earlier small orders. The theorem here covers one-cocircular-exception configurations uniformly in all sizes and is not a complete equality classification.
- [Pinned Distances Research Group, Hexagon 2612.03846v1](https://hexagonmath.org/2612.03846v1), proposes the unrestricted bound and equality models for sufficiently large orders. That statement overlaps the large-order conclusion for this family. The direct proof here applies at every order.
- [aiXiv:2612.07812 Theorem 1.1](https://aixiv.online/pdf/2612.07812#page=1) treats the maximum pinned count (Erdős #982) for two arbitrary concentric shells, which does not by itself imply Fishburn's sum; [§3](https://aixiv.online/pdf/2612.07812#page=5) quotes a smaller general mean bound and small-order maximum results.
- [Erdős–Fishburn, A Postscript](https://link.springer.com/content/pdf/10.1007/BF02573998.pdf#page=1) concerns the maximum pinned count and monotone runs, not a solution of this almost-cocircular sum problem. [Fishburn 1995](https://www.sciencedirect.com/science/article/pii/092577219400020V) counts the number of distinct distances pooled over the whole configuration, a different invariant.

## AI use and verification

Generative AI developed the mathematical argument and drafted this note. A separate AI reviewer checked the proof. The complete argument is classical. See the verification scope below for the separate Lean component.


## Verification scope and downloadable material

The complete one-cocircular-exception inequality is Lean-verified for arbitrary positive circle radius and center, all orders n≥3, and finite extreme configurations. The formal result also proves strictness for a noncentral extra point when the circular base has odd size at least five. This is not the unrestricted Fishburn conjecture or an equality classification.

- [Centered and even branches](fishburn-centered-even.lean) and [observed log](fishburn-centered-even.log)
- [Earlier even branch](fishburn.lean) and [observed log](fishburn.log)

Toolchain of the observed Lean replay: Lean 4.19.0; Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The archived logs are not assertions of a new replay during this Git commit.

The proof arguments, code, and drafting in this collection were developed with generative AI. Independent AI reviewers and, where stated, exact replays checked the recorded claims. This is a research archive, not peer review or a claim of publication priority.

## Odd-base Lean extension

The [combined module](fishburn-odd-regular-and-nonregular.lean) and its [observed replay log](fishburn-odd-regular-and-nonregular.log) verify the rotation/reflection count, the strict bound for odd nonregular root polygons, and the strict bound for regular odd polygons with an off-axis additional point. The axial reduction computes the sum in terms of the number of original pins gaining a new distance, closing the case of three old points. It does not prove the general geometric axial count for five or more old points. The independent classical proof above covers that remaining case.

## End-to-end Lean verification

The [standalone source](FishburnOneCircularException.lean) contains the endpoint `FishburnCircular.fishburn_one_circular_exception` and the [observed clean replay](FishburnOneCircularException.log) records 103 standard-axiom audits. This endpoint applies to the actual pinned distances of an arbitrary finite configuration: at least two points on a circle of positive radius, one additional distinct point, and every point outside the convex hull of the other points. It proves the sum bound for all orders, with no case excluded. The formal strictness endpoint additionally requires the extra point not to be the center and the circular base to have odd size at least five; no equality classification is claimed. The earlier branch files above are retained as milestones.

Exact UTF-8 source SHA-256: `c100a421440ec210b25626f6a76503d2aac05dc665c4ea548f1c77aa8f7907e6`. Replay with Lean 4.19.0 and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
