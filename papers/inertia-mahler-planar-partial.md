# Two planar results for the nonsymmetric inertia Mahler conjecture

**Shan Chenxi (research coordinator) · research completed 23 December 2026; public note 27 December 2026**

## Abstract

For the product of the determinants of the unnormalized centered second-moment matrices of a planar convex body and its Santaló polar, we establish the conjectured strict lower bound for every nondegenerate convex quadrilateral. We also prove strict local minimality at triangles, among arbitrary planar convex bodies, with a sharp first-order bound in a normalization by a maximum-area inscribed triangle. The first argument is an exact polynomial certificate; the second uses the boundary profiles of the portions of a body outside an inscribed triangle and the corresponding thin strips removed from its polar.

## 1. Definitions and statements

For a convex body $K\subset\mathbb R^2$ with area $|K|$ and centroid $g_K$, let

$$
M(K)=\int_K(x-g_K)(x-g_K)^{\mathsf T}\,dx,\qquad
D(K)=\det M(K)\,\det M(K^s),
$$

where $K^s=(K-s(K))^\circ$ and $s(K)$ is its Santaló point (the unique interior point minimizing polar area). Here $C^\circ=\{y:\langle y,x\rangle\leq1\text{ for all }x\in C\}$, for $0\in\operatorname{int} C$. Both factors of $D$ are computed with their own centroids.

Conjecture 2 in [1, §11] proposes that simplices minimize this determinant product, with no other equality cases. Its planar candidate value is $729/4096$. We prove the following restricted results.

**Theorem 1.** For each nondegenerate planar convex quadrilateral $K$ with four extreme vertices,

$$
D(K)>\frac{729}{4096}.
$$

Every nondegenerate triangle realizes equality.

**Theorem 2.** Let $T$ be any maximum-area triangle inscribed in a planar convex body $K$, and let $\lambda_i$ be its three barycentric coordinate functions. Set

$$
\varepsilon(K,T)=\max_{x\in K,\ 1\leq i\leq3}(-\lambda_i(x))_+.
$$

Uniformly over $K,T$ as $\varepsilon=\varepsilon(K,T)$ tends to zero through positive values,

$$
\liminf_{\varepsilon\downarrow0}\frac{\log(D(K)/(729/4096))}{\varepsilon}\ \geq\ \frac32.
$$

The constant $3/2$ is sharp, even for a family in which the maximizing inscribed triangle is unique as a set. In particular, triangles are strict local minimizers of $D$ up to affine equivalence.

Theorems 1 and 2 do **not** settle the unrestricted planar conjecture. The original paper [1] proves a different, symmetric matrix inequality in the plane. Earlier local stability for the ordinary volume product [2] and covariance–polarity relations [3] concern different functionals.

### Affine invariance and the triangle constant

For invertible $A$ and any translation $b$, the centroid change of variables gives $M(AK+b)=|\det A|A M(K)A^{\mathsf T}$. The Santaló point transforms affinely, because the polar area is multiplied by $|\det A|^{-1}$ under the corresponding transformation, and $(AK+b)^s=A^{-\mathsf T}K^s$. Thus $D$ is affine invariant.

Take the centered equilateral triangle $T$ of circumradius $1$, with vertices $v_1,v_2,v_3$. Its covariance is $I/8$. Indeed, a point uniformly distributed in a triangle has barycentric second moments $E[\lambda_i^2]=1/6$ and $E[\lambda_i\lambda_j]=1/12$ for $i\ne j$ (integrate over the standard simplex); the vertex sum vanishes and $\sum_i v_iv_i^{\mathsf T}=3I/2$. By symmetry $s(T)=0$. The polar $P=T^\circ$ is an equilateral triangle of circumradius $2$ and covariance $I/2$. Since $|T|=3\sqrt3/4$ and $|P|=3\sqrt3$, we obtain

$$
\det M(T)\det M(P)=\frac{|T|^2}{64}\frac{|P|^2}{4}=\frac{729}{4096}.
$$

## 2. Proof of Theorem 1

For an interior center $a$, the polar area is

$$
|(K-a)^\circ|=\frac12\int_{S^1}(h_K(w)-a\cdot w)^{-2}\,dw,
$$

where $h_K$ is the support function. Its gradient with respect to $a$ is $3\int_{(K-a)^\circ}y\,dy$, as follows from the radial integral of $y$. It vanishes at $a=s(K)$, so $Q=K^s$ has centroid zero. By polarity, $Q^\circ=K-s(K)$, and hence $D(K)=\det M(Q)\det M(Q^\circ)$.

In the quadrilateral case $Q$ is also a quadrilateral. A linear change of basis combined with translation to the intersection of its diagonals gives the representative

$$
Q_0=\operatorname{conv}\{(1+x,0),(0,1+y),(-1+x,0),(0,-1+y)\},\qquad |x|,|y|<1.
$$

To preserve the centroid-centered polar, we use $Q_0-g_{Q_0}$ for the transformed $Q$. The transformation from $Q$ to $Q_0-g_{Q_0}$ is linear, since $g_Q=0$.

### 2.1. The quadrilateral moment formula

The four triangles cut out by the axes have areas $(1\pm x)(1\pm y)/2$ with the signs matching their quadrants, and their total area is $2$. For a uniform point $(U,V)$ in $Q_0$, integrating over these four triangles gives

$$
E[U]=\frac{2x}{3},\quad E[V]=\frac{2y}{3},\quad
E[U^2]=\frac{1+3x^2}{6},\quad E[V^2]=\frac{1+3y^2}{6},\quad E[UV]=\frac{xy}{3}.
$$

For instance, in the triangle with vertices $(0,0),(a,0),(0,b)$, with signed $a,b$, the expectations are $a/3,b/3,a^2/6,b^2/6,ab/12$, respectively. Weighting by the four areas divided by $2$ yields the formulas above. It follows that the covariance entries are $(3+x^2)/18,(3+y^2)/18$ on the diagonal and $-xy/9$ off the diagonal, so

$$
\det M(Q_0)=\frac{3+x^2+y^2-x^2y^2}{27}.
$$

For any quadrilateral of area $W$, let $t,s\in(0,1)$ denote the fractions along its two diagonals at their intersection. Its normalized parameters satisfy $(1-x^2)(1-y^2)=16t(1-t)s(1-s)$. Since the determinant of $M$ transforms by the fourth power of the absolute determinant of the linear change of coordinates, the resulting general formula is

$$
\det M=\frac{W^4}{432}\left(4-16t(1-t)s(1-s)\right). \tag{1}
$$

### 2.2. Polarity and exact polynomial reduction

Write $u=x^2,\ v=y^2,\ z=(1-u)(1-v)$, and define

$$
A=3-u-v-uv,\qquad X=x(1-v),\qquad Y=y(1-u).
$$

Let $P=(Q_0-g_{Q_0})^\circ$. To compute its vertices, solve the two equations $\langle p,q_i-g_{Q_0}\rangle=\langle p,q_{i+1}-g_{Q_0}\rangle=1$ for each adjacent pair of vertices $q_i,q_{i+1}$ of $Q_0$. In cyclic order the answers are

$$
\begin{aligned}
p_1&=3(1+y,1+x)/f_1,& f_1&=3+x+y-xy,\\
p_2&=3(-1-y,1-x)/f_2,& f_2&=3-x+y+xy,\\
p_3&=3(-1+y,-1+x)/f_3,& f_3&=3-x-y-xy,\\
p_4&=3(1-y,-1-x)/f_4,& f_4&=3+x-y+xy.
\end{aligned}
$$

The denominators are positive: for example $f_1=4-(1-x)(1-y)$, and the others arise by sign changes. Set $F=f_1f_2f_3f_4$, which expands as

$$
F=81-18(u+v)-44uv+u^2+v^2-2u^2v-2uv^2+u^2v^2.
$$

Using $[a,b]=a_1b_2-a_2b_1$, the shoelace formula $2|P|=\sum_i[p_i,p_{i+1}]$ yields $2|P|=216A/F$. For the diagonal parameters, with $d=p_3-p_1,\ e=p_4-p_2$, solve $p_1+t d=p_2+s e$. The explicit formulas $t=[p_2-p_1,e]/[d,e]$ and $s=[p_2-p_1,d]/[d,e]$ give

$$
t=\frac12+\frac{X+Y}{A},\qquad s=\frac12+\frac{Y-X}{A}.
$$

Thus $16t(1-t)s(1-s)=(1-4(X+Y)^2/A^2)(1-4(Y-X)^2/A^2)$. Inserting this and the area formula into (1) gives

$$
D(K)=\frac{11664(4-z)}{F^4}
       \left(3A^4+8A^2(X^2+Y^2)-16(Y^2-X^2)^2\right).
$$

Here $X^2=u(1-v)^2$ and $Y^2=v(1-u)^2$. After clearing the positive denominator, the desired strict inequality is equivalent to positivity of

$$
h(u,v)=65536(4-z)\left(3A^4+8A^2(X^2+Y^2)-16(Y^2-X^2)^2\right)-F^4
$$

on $0\leq u,v<1$.

### 2.3. Positivity certificate

This integer polynomial has degree at most $8$ in each variable. Substitute $u=p/(1+p)$ and $v=q/(1+q)$, where $p,q\geq0$. If $h_{kl}$ is the coefficient of $u^kv^l$, the coefficient of $p^i q^j$ in $(1+p)^8(1+q)^8h(p/(1+p),q/(1+q))$ equals

$$
B_{ij}=\sum_{k\leq i,\ l\leq j}h_{kl}
          \binom{8-k}{i-k}\binom{8-l}{j-l}.
$$

The exact table, with rows $i=0,\ldots,8$ and columns $j=0,\ldots,8$, is

```text
[4729023, 42475968, 152791296, 293801984, 331063296, 220463104, 80740352, 12582912, 0]
[42475968, 326821056, 1039901440, 1798512640, 1841709056, 1122762752, 378535936, 54525952, 0]
[152791296, 1039901440, 2949229056, 4556722176, 4169965568, 2272002048, 684720128, 88080384, 0]
[293801984, 1798512640, 4556722176, 6218776576, 4956946432, 2317615104, 590348288, 62914560, 0]
[331063296, 1841709056, 4169965568, 4956946432, 3318939648, 1241513984, 236978176, 16777216, 0]
[220463104, 1122762752, 2272002048, 2317615104, 1241513984, 327155712, 33554432, 0, 0]
[80740352, 378535936, 684720128, 590348288, 236978176, 33554432, 0, 0, 0]
[12582912, 54525952, 88080384, 62914560, 16777216, 0, 0, 0, 0]
[0, 0, 0, 0, 0, 0, 0, 0, 0]
```

Every entry is nonnegative and the constant term is positive. The transformed polynomial is therefore strictly positive on the nonnegative quadrant. Since its multiplying factors are positive, $h>0$ on the required domain. This proves Theorem 1. The calculation is finite integer algebra, not sampling. The appendix provides reproducible code for all 81 coefficients.

## 3. Proof of Theorem 2

Normalize a maximum-area inscribed triangle affinely to the centered equilateral triangle $T$ of circumradius $1$, with vertices $v_i$. The area obtained by replacing vertex $i$ by $x\in K$ is $|\lambda_i(x)|\,|T|$. Maximality gives $|\lambda_i(x)|\leq1$. Since the coordinates sum to one, at most one coordinate is negative. Thus the three caps outside the respective sides of $T$ are disjoint apart from boundaries, $\varepsilon>0$ unless $K=T$, and $T\subset K\subset(1+3\varepsilon)T$. The last inclusion follows from the half-plane descriptions $\lambda_i\geq0$ of $T$ and $\lambda_i\geq-\varepsilon$ of its dilation.

Consider an arbitrary sequence $K_j$ in this normalization with $\varepsilon_j=\varepsilon(K_j,T)>0$ tending to zero. For the cap opposite $v_3$, write

$$
x=t v_1+(1-t)v_2+h(v_2-v_3),\qquad
(\lambda_1,\lambda_2,\lambda_3)=(t,1+h-t,-h).
$$

The cap is the set $0\leq t\leq1,\ 0\leq h\leq\varepsilon_j f_j(t)$, for a concave function $0\leq f_j\leq1$. The base segment belongs to $T$, each vertical fiber is an interval by convexity, and its upper endpoint is concave. We have $h\leq t$ because $\lambda_2\leq1$. Use cyclic coordinates to describe the other two caps.

On any compact subinterval of $(0,1)$ bounded concave functions have uniformly bounded slopes. Taking a common subsequence, the three profiles converge locally uniformly on $(0,1)$ to concave functions $f$. Write $a=f(0+)$ and $b=f(1-)$ separately for each cap, and extend $f$ continuously at the endpoints. These limits exist and satisfy $0\leq a,b\leq1$.

One also has the endpoint estimates

$$
\limsup_{j\to\infty} f_j(t_j)\leq b\quad\text{if }t_j\to1,\qquad
\limsup_{j\to\infty} f_j(t_j)\leq a\quad\text{if }t_j\to0.
$$

For the first, fix an interior $t>0$; eventually $t<t_j$ and concavity with $f_j(0)\geq0$ gives $f_j(t)\geq(t/t_j)f_j(t_j)$. Pass to the limit and then let $t\uparrow1$. The second estimate is identical with the coordinate reversed. The same estimates bound the suprema on any endpoint windows shrinking to zero width, by choosing near-maximizing points. Concavity also gives $f(t)\geq a(1-t)+bt$.

At least one cap has a normalized peak of height $1$ for each $j$, by the definition of $\varepsilon_j$. After another subsequence, choose this same cap and take a limit of its peak locations. The interior convergence or endpoint estimates show that its continuously extended limit $f$ has maximum $1$.

### 3.1. The primal determinant increment

We use the following elementary expansion for a body $K_j$ containing $T$ and differing from it by area $O(\varepsilon_j)$. Its centroid satisfies $g_{K_j}=O(\varepsilon_j)$, because $T$ is centered and the bodies are uniformly bounded. The centered matrix satisfies

$$
M(K_j)-M(T)=\int_{K_j\setminus T}xx^{\mathsf T}\,dx-|K_j|g_{K_j}g_{K_j}^{\mathsf T}.
$$

Since $M(T)=|T|I/8$, the Taylor expansion of the log determinant yields

$$
\log\frac{\det M(K_j)}{\det M(T)}
=\frac{8}{|T|}\int_{K_j\setminus T}|x|^2\,dx+O(\varepsilon_j^2).
$$

The cap coordinates have Jacobian $2|T|$. Put $w(t)=|t v_1+(1-t)v_2|^2=1-3t+3t^2$. Across each cap $|x|^2=w(t)+O(\varepsilon_j)$ uniformly. By bounded convergence after dividing by $\varepsilon_j$,

$$
\lim_{j\to\infty}\frac{1}{\varepsilon_j}\log\frac{\det M(K_j)}{\det M(T)}
=16\sum_{\rm caps}\int_0^1 f(t)w(t)\,dt. \tag{2}
$$

### 3.2. The polar loss at the fixed center

Write $P=T^\circ$; its vertices may be chosen as $w_i=-2v_i$, so $\langle w_i,v_i\rangle=-2$ and $\langle w_i,v_k\rangle=1$ if $k\ne i$. For $y=\sum_i\mu_iw_i\in P$, one has $\langle y,x\rangle=1-3\sum_i\mu_i\lambda_i(x)$. A point is removed from $P$ by the cap opposite $v_3$ if there exists a cap point $x$ with $\sum_i\mu_i\lambda_i(x)<0$.

Set $r=\mu_1,\ s=\mu_2$; then $r,s\geq0,\ r+s\leq1$. In terms of the cap coordinates this exclusion condition is

$$
r(t+h)+s(1-t)<h(1-2s). \tag{3}
$$

Equivalently, $r\lambda_1+s\lambda_2<h\mu_3$. Since $\lambda_1+\lambda_2=1+h\geq1$, one is at least $1/2$. Consequently every excluded point lies in $r\leq2\varepsilon_j$ or $s\leq2\varepsilon_j$.

Fix $\delta>0$ and first study the strip $r\leq2\varepsilon_j,\ s\geq\delta$. Condition (3) forces $s<1/2$ and $1-t\leq\varepsilon_j/\delta$. Also,

$$
r<\frac{h(1-2s)}{t+h}.
$$

The endpoint estimate for $f_j$ therefore bounds the width of the excluded strip in the $r$ direction by

$$
\varepsilon_j\,\frac{(b+o(1))(1-2s)_+}{1-\varepsilon_j/\delta}
$$

uniformly for $s\geq\delta$. Here and below the little-oh refers to $j\to\infty$ for fixed $\delta$; if necessary the numerator is enlarged by a nonnegative error tending to zero.

In the strip $s\leq2\varepsilon_j,\ r\geq\delta$, equation (3) forces $t+h\leq\varepsilon_j/\delta$, and rearranging it gives

$$
s(1-t+2h)<h(1-r)-rt\leq h(1-2r),
$$

where the last step uses $h\leq t$. Thus the corresponding width in the $s$ direction is at most $\varepsilon_j(a+o(1))(1-2r)_+/(1-\varepsilon_j/\delta)$. The remaining excluded part, with both $r,s<\delta$ and at least one at most $2\varepsilon_j$, has barycentric area $O(\varepsilon_j\delta)$.

Now $K_j^\circ\subset P$ and $(1+3\varepsilon_j)^{-1}P\subset K_j^\circ$, so the lost area is $O(\varepsilon_j)$. The centroid displacement of $K_j^\circ$ is $O(\varepsilon_j)$, and the same determinant expansion as in part 3.1, now with a subtraction and $M(P)=|P|I/2$, gives

$$
\log\frac{\det M(P)}{\det M(K_j^\circ)}
=\frac{2}{|P|}\int_{P\setminus K_j^\circ}|y|^2\,dy+O(\varepsilon_j^2).
$$

For the $r$ strip the boundary point at $r=0$ is $(1-s)w_3+s w_2$ and its squared norm is $4w(s)$; the Jacobian is $2|P|$. For the $s$ strip the same formula holds with $r$ in place of $s$. The errors in replacing the weights by their boundary values are $O(\varepsilon_j^2)$. The polar loss from each cap, divided by $\varepsilon_j$, is therefore at most in the limit

$$
(a+b)\,16\int_0^{1/2}(1-2s)w(s)\,ds
=\frac52(a+b).
$$

Indeed, we first use the strip bounds for fixed $\delta$ and then let $\delta\downarrow0$ to remove the $O(\delta)$ contribution from their remaining intersection region. The complement of $K_j^\circ$ in $P$ is the union of exclusions from the three caps. No disjointness is needed for an upper bound on its integral, since the integrand is nonnegative. We conclude that

$$
\limsup_{j\to\infty}\frac1{\varepsilon_j}\log\frac{\det M(P)}{\det M(K_j^\circ)}
\leq \frac52\sum_{\rm caps}(a+b). \tag{4}
$$

### 3.3. Moving the polar center to the Santaló point

It remains to replace the origin by $s(K_j)$. On a fixed small ball of centers about the origin, the support denominators $h_{K_j}(w)-z\cdot w$ are uniformly bounded away from zero, and $h_{K_j}-h_T=O(\varepsilon_j)$ uniformly. The area and the raw first and second moments of $(K_j-z)^\circ$ are radial integrals with these denominators raised to powers $-2,-3,-4$, respectively, with bounded direction-dependent numerators. These integrals and their first two derivatives in $z$ converge uniformly to those for $T$; the errors on the ball are $O(\varepsilon_j)$ by the mean value theorem applied to the denominators.

The Hessian of the polar area is $3\int_{S^1}ww^{\mathsf T}(h_{K_j}(w)-z\cdot w)^{-4}\,dw$, hence uniformly positive definite there. Its gradient at zero is $O(\varepsilon_j)$, because the corresponding gradient for $T$ vanishes. Convexity of polar area as a function of the center, together with the positive radial derivative on the fixed small ball's boundary for sufficiently large $j$, forces the minimizer into the ball. Integrating the Hessian on the segment from $0$ to this minimizer gives $s(K_j)=O(\varepsilon_j)$.

The centered moment determinant of the polar is also smooth in the center on this ball, by the raw moment formulas and the uniform lower bounds for area and eigenvalues. For $T$, the gradient of its log determinant at the origin vanishes by the threefold rotational symmetry. Its gradient for $K_j$ is therefore $O(\varepsilon_j)$ at the origin and $O(\varepsilon_j+|z|)$ nearby. Integration along the segment to $s(K_j)$ gives

$$
\log\det M(K_j^s)-\log\det M(K_j^\circ)=O(\varepsilon_j^2). \tag{5}
$$

### 3.4. The sharp uniform coefficient

By (2)–(5), any limit inferior of the normalized log product along the chosen subsequence is bounded below by

$$
\sum_{\rm caps}\left[16\int_0^1 f(t)w(t)\,dt-\frac52(a+b)\right]. \tag{6}
$$

Notice that $\int_0^1 t w(t)\,dt=\int_0^1(1-t)w(t)\,dt=1/4$. Writing $B=a+b$ for each cap, its summand is nonnegative and at least $3B/2$, since $f$ lies above its endpoint chord.

For the cap whose extended limiting profile has maximum $1$, set $g(t)=f(t)-a(1-t)-bt$. This is concave, nonnegative, and zero at the endpoints. Its maximum is at least $(1-B)_+$. A nonnegative concave function lies above the two line segments joining a highest point to its endpoint values, so $\int_0^1 g(t)\,dt\geq (1-B)_+/2$. Since $w(t)\geq1/4$, the summand for this cap is at least

$$
\frac32B+2(1-B)_+\ \geq\ \frac32.
$$

Together with the nonnegative contributions of the other caps this proves (6) is at least $3/2$. The argument applies to a subsequence of any sequence (in particular a subsequence realizing its limit inferior), proving the stated uniform bound. It implies strict positivity of the log gap for every sufficiently small positive $\varepsilon$.

Finally, near an arbitrary triangle in Hausdorff distance up to affine transformations, maximum-area inscribed triangles converge to that triangle up to relabeling. To justify this, after putting the approximating bodies close to a fixed triangle, compactness yields subsequential limits of their maximizing triples. Their areas tend to the area of the fixed triangle, by continuity of area and the availability of inscribed triangles tending to it. A triangle contained in the fixed triangle with equal area is the fixed triangle itself. The affine transformations from the maximizing triples to the equilateral normalization consequently converge along each such subsequence, and $\varepsilon$ tends to zero. This proves local minimality on the affine quotient (and in the Banach–Mazur topology).

### 3.5. Sharpness

Let $K_h=\operatorname{conv}(T,v_1+h(v_2-v_3))$ for $h>0$ small. The added point has coordinates $(1,h,-h)$. Since the maximum area of a triangle in a polygon is attained by vertices (maximize the absolute determinant in each vertex in turn), and each triple has area at most $|T|$ here, $T$ is a maximum-area inscribed triangle. Also $\varepsilon=h$. Only one cap has a nonzero profile and it is exactly $f(t)=t$. The primal log determinant increment is $4h+O(h^2)$. For the polar it suffices to test against the one extra vertex, and (3) with $t=1$ shows that the removed region is exactly

$$
0\leq s<1/2,\qquad 0\leq r<\frac{h(1-2s)}{1+h}.
$$

The weighted integral from part 3.2 has leading term $(5/2)h$, so the centered polar log determinant loss is $(5/2)h+O(h^2)$. The center change is $O(h^2)$ by (5), and hence

$$
\log(D(K_h)/(729/4096))=\frac32h+O(h^2).
$$

There can be ties among the maximizing triangles of this first family. To avoid ties, replace the extra point by one with barycentric coordinates $(1-h^2,h+h^2,-h)$, calling the new body $\widetilde K_h$. Each triple of distinct vertices other than the original triple has strictly smaller area for all small $h>0$, by the replacement formula. Any triangle in the polygon uses convex combinations of vertices; the determinant is separately affine in them, so equality in the maximum absolute determinant forces every positively weighted vertex triple to attain the maximum with the same sign. The only possibility is the original triple up to relabeling. Thus $T$ is unique as a set, and still $\varepsilon=h$.

The two added points differ by $O(h^2)$ and the bodies differ in Hausdorff distance by $O(h^2)$. On this family both contain a fixed ball about the origin. A Hausdorff distance $\eta$ between them implies mutual dilated inclusions with factors $1+O(\eta)$ about that origin (use support functions and the fixed lower bound for the supports). Areas, raw moments, and centered log determinants therefore differ by $O(\eta)$, using the bounded integrands on the symmetric difference. Their origin polars obey the reverse dilated inclusions and the same bounds. By (5), each Santaló-center correction is $O(h^2)$. Consequently the same expansion holds for $\widetilde K_h$, proving sharpness even with a unique maximizing triangle. $\square$

## 4. A limitation of an endpoint-reduction argument

The exact formula in part 2 gives, near the centered parallelogram case $x=y=0$,

$$
D(K)=\frac{16}{81}\left(1+\frac{5}{27}(x^2+y^2)
 +O((x^2+y^2)^2)\right).
$$

Thus parallelograms are themselves strict local minimizers within quadrilaterals modulo affine equivalence. In particular, moving one vertex of a parallelogram parallel to the diagonal connecting its two neighboring vertices preserves area, but increases $D$ for sufficiently small nonzero displacements. For instance the family with vertices $(0,0),(1+t,t),(1,1),(0,1)$ has area one. This obstructs a naive endpoint quasiconcavity argument for that slide: at any symmetric sufficiently small parameter interval, its interior center has smaller determinant product than both endpoints. It does not rule out all vertex-reduction methods.

## Appendix. Reproduction of the exact integer certificate

The following standalone JavaScript (modern Node.js or browser console, no dependencies) constructs the polynomial in section 2 and computes every transformed coefficient. It prints the table and checks strict positivity of its constant term and nonnegativity of every other entry. The arithmetic is exact BigInt arithmetic. The algebraic proof and coefficient table were also independently cross-checked with a direct polar polygon moment calculation.

```js
const mono = (i,j,c=1n) => new Map([[i+','+j,c]]);
const con = c => mono(0,0,BigInt(c));
const u = mono(1,0), v = mono(0,1), one = con(1);
function sum(...ps) {
  const q = new Map();
  for (const p of ps) for (const [k,c] of p)
    q.set(k,(q.get(k)||0n)+c);
  return q;
}
function scale(p,c) {
  c=BigInt(c); return new Map([...p].map(([k,a])=>[k,a*c]));
}
function product(...ps) {
  let p=one;
  for (const r of ps) {
    const q=new Map();
    for (const [k,a] of p) for (const [l,b] of r) {
      const [i,j]=k.split(',').map(Number), [m,n]=l.split(',').map(Number);
      const key=(i+m)+','+(j+n);
      q.set(key,(q.get(key)||0n)+a*b);
    }
    p=q;
  }
  return p;
}
const pow=(p,n)=>product(...Array(n).fill(p));
const sub=(p,q)=>sum(p,scale(q,-1));
const z=product(sub(one,u),sub(one,v));
const A=sum(con(3),scale(u,-1),scale(v,-1),scale(product(u,v),-1));
const XX=product(u,pow(sub(one,v),2)), YY=product(v,pow(sub(one,u),2));
const F=sum(con(81),scale(sum(u,v),-18),scale(product(u,v),-44),
            pow(u,2),pow(v,2),scale(product(pow(u,2),v),-2),
            scale(product(u,pow(v,2)),-2),product(pow(u,2),pow(v,2)));
const H=sum(scale(pow(A,4),3),scale(product(pow(A,2),sum(XX,YY)),8),
            scale(pow(sub(YY,XX),2),-16));
const h=sub(scale(product(sub(con(4),z),H),65536),pow(F,4));
function choose(n,k) {
  if(k<0||k>n)return 0n;
  let x=1n;
  for(let t=1;t<=k;t++)x=x*BigInt(n-t+1)/BigInt(t);
  return x;
}
let B=Array.from({length:9},()=>Array(9).fill(0n));
for (const [k,c] of h) {
  if(c===0n)continue;
  const [i,j]=k.split(',').map(Number);
  if(i>8||j>8)throw Error("degree");
  for(let m=i;m<=8;m++)for(let n=j;n<=8;n++)
    B[m][n]+=c*choose(8-i,m-i)*choose(8-j,n-j);
}
if(B[0][0]!==4729023n||B.flat().some(x=>x<0n))throw Error("certificate");
console.log(B.map(row => row.map(String)));
```

## Status and attribution

Full proofs of the two scoped theorems above are given here, not a resolution of Conjecture 2 for general planar convex bodies. No Lean formalization or external peer review has been performed for these results. A bounded literature search located the originating preprint and related older work on the ordinary volume product and isotropic constants; no earlier publication of the two exact results was identified by that search. No historical-priority guarantee is made.

Generative AI developed and cross-checked the arguments under Shan Chenxi's research direction and assisted with the preparation of this note.

## References

1. H. Li, Y. Wan, and Y. Zhang, [*Volume inequalities and matrix Mahler conjectures for inertia ellipsoids*](https://arxiv.org/html/2612.28784v1#S11), arXiv:2612.28784v1, 17 December 2026, §11, Conjecture 2.
2. J. Kim and S. Reisner, [*Local minimality of the volume-product at the simplex*](https://arxiv.org/abs/1001.0217), Mathematika 57 (2011), DOI: 10.1112/S0025579310001555.
3. B. Klartag, [*Isotropic constants and Mahler volumes*](https://arxiv.org/abs/1710.08084), Advances in Mathematics 330 (2018), 74–108.
