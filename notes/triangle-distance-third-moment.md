# Third moments of distances in a triangle

**Scope.** This is a restricted result in the higher-moment Zaporozhets–Tarasov problem, not a solution for arbitrary planar convex bodies. The written proof establishes the geometric result. The [Lean source](../verification/triangle-distance-third-moment/TriangleThirdMoment.lean) and [replay log](../verification/triangle-distance-third-moment/replay.log) certify only the normalized real-polynomial comparison, not the probability integrals or the geometric projection and averaging. Generative AI assisted in developing and writing this note.

## Result

For any nondegenerate planar triangle $K$, let $X,X'$ be independent uniform area points of $K$, and let $Y,Y'$ be independent normalized arclength points of $\partial K$. Then
$$
\mathbb E\lVert X-X'\rVert^3<\mathbb E\lVert Y-Y'\rVert^3 .
$$
The same strict inequality holds for the third absolute moment of the projection of the difference in every direction with three distinct vertex projections. For the remaining directions, the non-strict inequality follows by continuity.

## Proof

Fix a generic projection direction, and translate and scale the projected interval to $[0,1]$. Write the ordered vertex projections as $0,x,1$ and $y=1-x$. The slice length of the triangle is linear on $[0,x]$ and on $[x,1]$, vanishing at 0 and 1. The area projection therefore assigns mass $x$ to the left interval with increasing triangular density, and mass $y$ to the right interval with decreasing triangular density.

For the arclength law, each edge contributes its length times a uniform probability law on its projected interval. Let $l_{01},l_{12},l_{02}$ be the side lengths in the order of the projected vertices, with $P=l_{01}+l_{12}+l_{02}$. The whole-interval uniform component splits in proportions $x,y$. Hence the arclength projection is uniform on each of the two intervals with respective weights $A=(l_{01}+xl_{02})/P$ and $1-A$. By the triangle inequality,
$$
 2PA-xP=(2-x)l_{01}+x(l_{02}-l_{12})\ge0.
$$
Reflecting gives $1-A\ge y/2$, so $A\in[x/2,(1+x)/2]$.

For independent $U,V$ with density $2(1-u)$ on $[0,1]$, direct integration gives $\mathbb E|U-V|^3=2/35$, and $\mathbb E U=1/3,\ \mathbb E U^2=1/6,\ \mathbb E U^3=1/10$. In the arclength calculation the analogous uniform quantities are $1/10$ for the absolute difference moment, and $1/2,1/3,1/4$ for the first three moments. Splitting pairs into those on the same interval and those on opposite intervals gives
$$
\begin{aligned}
M_{\rm area}
 &= \frac{2}{35}(x^5+y^5)+2xy\left(\frac{x^3+y^3}{10}+\frac{xy}{6}\right)
  = \frac{2}{35}-\frac{3xy}{35}+\frac{2(xy)^2}{105},\\
M_{\rm arc}
 &= \frac{A^2x^3+(1-A)^2y^3}{10}
    +\frac{A(1-A)(1-xy)}{2}.
\end{aligned}
$$
In the cross terms, the distance is the sum of the two distances from the split point $x$. The coefficient of $A^2$ in $M_{\rm arc}$ is $(xy-2)/5<0$, so it suffices to check the endpoints of the allowed interval. At $A=x/2$,
$$
840(M_{\rm arc}-M_{\rm area})
=9+27(1-x)^2+x^2(95-52x)+26x^4>0.
$$
The other endpoint follows by $x\leftrightarrow y$ and $A\leftrightarrow 1-A$. Finally, averaging $|u\cdot v|^3$ over unit directions $u$ gives a fixed positive multiple of $\lVert v\rVert^3$. The exceptional directions have measure zero, so the strict comparison integrates to the stated result.

## Context

The argument extends the triangle projection setup in [Lotnikov, §11](https://arxiv.org/html/2608.14848v1#S11), which proves the directional first-moment comparison. [Shen, §3](https://arxiv.org/html/2608.06470v4#S3) treats the first and second moments for general planar convex bodies. [Kukushkin, §6](https://arxiv.org/pdf/2608.14833) asks about higher moments. This note makes no claim of historical priority.
