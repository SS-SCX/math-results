# A Cheeger comparison for threefold-symmetric hexagons

**Scope.** This note proves one fixed-width slice for convex hexagons with threefold rotational symmetry, not the full Yamanouti conjecture. The written proof supplies the geometric argument. The [Lean source bundle](../verification/yamanouti-cheeger-hexagon-certificate.zip) and [replay log](../verification/yamanouti-cheeger-hexagon-certificate.log) check the scalar inequalities conditional on the geometric identities and Cheeger estimates. The construction of the sets and the unique geometric maximizer are not formalized there. Generative AI assisted in developing and writing this note.

## Result

Write $h(K)=\inf_{E\subset K,\ |E|>0}P(E)/|E|$ for the Cheeger constant. Let $K$ be a convex hexagon invariant under rotation through $2\pi/3$, with circumradius $R>0$ and minimum width $5R/3$. Let $Y$ be the Yamanouti set with the same circumradius and width. Then
$$
h(K)\le h(K_*)<h(Y).
$$
Here $K_*$, unique up to congruence among the maximizers in this hexagon class, has alternate vertex radii $R$ and $\rho_*R$ at angular gaps of $\pi/3$, where $\rho_*=(77-10\sqrt6)/73$.

## Proof

Scale to $R=1$ and center at the rotation center. The six vertices form two orbits of size three. The outer orbit has radius 1: its equilateral triangle alone needs a circumcircle of that radius. Let the inner radius be $\rho\le1$; after reflection the two angular gaps are $a=\pi/3-\sigma,\ b=\pi/3+\sigma$, $0\le \sigma<\pi/3$. Convexity requires $\rho\cos\sigma\ge1/2$, since the inner vertex lies outside the chord joining consecutive outer vertices. Equality would give the outer triangle alone, of width $3/2$, and is excluded.

For an edge with gap $u=a,b$, let $L_u=\sqrt{1-2\rho\cos u+\rho^2}$ and let $i_u=\rho\sin u/L_u$ be its distance from the center. For $\sigma>0$, comparing the ratios $(1-\rho\cos u)/(\rho\sin u)$ gives $i_a\ge i_b$ exactly when $\sin b-\sin a\le\rho\sin(b-a)$. This is the convexity condition above; for $\sigma=0$, the distances are equal. Hence the inradius is $i_b$: the centered inscribed disk of radius $i_b$ is maximal, since averaging the rotations of any disk center also gives an admissible center for the same radius.

Reflect or rotate a long-gap edge so it joins $(1,0)$ to $\rho(\cos b,\sin b)$, with outward unit normal $n=(\rho\sin b,1-\rho\cos b)/L_b$. Its angle $\phi$ belongs to $[0,\pi/2]$ and satisfies $\phi\le b$, because $\sin(\phi-b)=(\cos b-\rho)/L_b\le0$. The opposite extreme outer vertex is the one at angle $4\pi/3$; the opposite extreme inner vertex is the one at angle $b+2\pi/3$, using $0\le b-\phi\le 2\pi/3$. The outer vertex's projection on $-n$ exceeds the inner vertex's by $\sqrt3(1-\rho^2)/(2L_b)\ge0$. The width in this direction is therefore
$$
F(i_b)=\frac32i_b+\frac{\sqrt3}{2}\sqrt{1-i_b^2}.
$$
Since the minimum width is $5/3$, $F(i_b)\ge5/3$. The smaller root $i_0=(15-\sqrt6)/18$ of $F(i)=5/3$ lies on the increasing branch, so $i_b\ge i_0$.

Put $k_0=\sqrt{1-i_0^2}/i_0<\sqrt3$. The inequality $i_b\ge i_0$ implies $\rho(\cos b+k_0\sin b)\ge1$. In particular the denominator below is positive, and
$$
\rho\cos\sigma\ \ge\
\left(\tfrac12+\tfrac{\sqrt3}2 k_0+
           \tfrac12(k_0-\sqrt3)\tan\sigma\right)^{-1}
\ \ge\ \rho_* .
$$
The last inequality is strict when $\sigma>0$. The hexagon area is $3\sqrt3\,\rho\cos\sigma/2$. Thus both the inradius and the area are bounded below by those of the aligned hexagon. In the aligned case the six equivalent edges have the same support distance $i_0$. The edge-normal widths are all $F(i_0)=5/3$; the minimum width of a convex polygon occurs at an edge normal. Hence this hexagon belongs to the class.

The upper bound $h(K)\le 1/r(K)+\sqrt{\pi/|K|}$ now gives the claimed maximum. It is attained by the aligned hexagon because its inner parallels are homothetic, and the Cheeger radius $t$ satisfies $|(K_*)_{-t}|=\pi t^2$. If $\sigma>0$, the strictly larger area makes the upper bound strictly smaller. At $\sigma=0$, equality requires $\rho=\rho_*$.

For the strict comparison, the matching $Y$ is built over the equilateral triangle of side $\sqrt3$. Set $w=5/3$, $\beta=\arctan(\sqrt2/5)$. Each of its three circular arcs has angle $\pi/3-2\beta$, with two adjacent tangent segments of length $\sqrt2/3$. Thus the perimeter, and the area from the Yamanouti formula, are
$$
P(Y)=2\sqrt2+3w(\pi/3-2\beta),\qquad
|Y|=\tfrac12\big(\pi w^2-3\sqrt3+6w^2(\tan\beta-\beta)\big).
$$
With $3.14159<\pi<3.14160,\ 1.41421<\sqrt2<1.41422,\ 1.73205<\sqrt3<1.73206,\ 2.44948<\sqrt6<2.44950$, the alternating arctangent series through degrees seven and nine bounds $\beta$ between $0.2756409$ and $0.2756441$. Substitution gives $P(Y)>5.3079$, $|Y|<1.8253$, and $h(K_*)<2.74$. The lower bound $h(Y)\ge P(Y)/(2|Y|)+\sqrt{\pi/|Y|}$ gives $h(Y)>2.76$.

The Cheeger bounds, inner-parallel characterization, Yamanouti area formula, and the original conjecture are in [Ftouhi, Masiello and Paoli](https://arxiv.org/html/2206.13158v3) (inequalities (2)–(3), formula (49), and Section 6, respectively). This note makes no claim of historical priority.
