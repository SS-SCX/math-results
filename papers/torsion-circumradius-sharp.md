# The sharp planar torsion-gradient bound at fixed circumradius

**Shan Chenxi (research coordinator) · 22 December 2026; public note 27 December 2026**

Let \(w_D\) be the Dirichlet torsion function of a bounded nonempty open convex planar domain \(D\), normalized by
\[
-\Delta w_D=1\quad\text{in }D,\qquad w_D=0\quad\text{on }\partial D.
\]
Write \(R(D)\) for the radius of its smallest enclosing disk. Van den Berg, Bucur and Nahon reduce the extremal problem for \(\|\nabla w_D\|_\infty\) with \(R(D)=m\) to chorded disks and give bounds on the extremal value in [arXiv:2610.08408v2, Proposition 20](https://arxiv.org/html/2610.08408v2). Here we determine the sharp value by a one-variable integral equation, with a unique optimizer up to rigid motions.

## 1. The sharp constant

For \(\pi/2\le\beta<\pi\), define
\[
D_\beta=\{(x,y):x^2+(y+\cos\beta)^2<1,\ y>0\},\qquad
I(\beta)=\int_0^\infty\frac{\xi^2\coth(\beta\xi)}{\sinh(\pi\xi)}\,d\xi,
\]
and
\[
g(\beta)=-\frac{\cos\beta}{2}+2\sin\beta\, I(\beta).
\]
Extend \(g\) continuously to \(\pi\), where \(g(\pi)=1/2\).

**Theorem.** There exists exactly one \(\beta_*\in(\pi/2,\pi)\) satisfying \(g'(\beta_*)=0\). For every \(m>0\),
\[
\sup_{R(D)=m}\|\nabla w_D\|_\infty=m\,g(\beta_*).
\]
Equality is attained only by rigid motions of \(mD_{\beta_*}\). Numerically, \(\beta_*\approx 2.4919816479\), \(g(\beta_*)\approx0.6051383690\), and the chord length is approximately \(1.2097533757m\). These decimal values are numerical quadrature, not certified interval bounds.

### Boundary reduction

Scaling reduces the proof to \(m=1\). Theorem 1 of van den Berg–Bucur–Nahon gives differentiability relative to the closure at all boundary points of a convex domain, zero gradient at angular points, and attainment of the gradient maximum on the boundary. Proposition 20 establishes existence of a maximizing chorded disk. We make explicit the cap parameters and boundary evaluation.

If \(\pi/2\le\beta<\pi\), both horizontal antipodes of the disk belong to the cap's closure, so \(R(D_\beta)=1\). For \(\beta<\pi/2\), the cap is contained in the disk \(x^2+y^2\le\sin^2\beta\), since its defining inequality gives \(x^2+y^2<\sin^2\beta-2y\cos\beta\). Thus its circumradius is less than one. The remaining chorded-disk cases of circumradius one are the above family and the uncut disk.

On the circular boundary the gradient magnitude is at most \(1/2\), by comparison with the whole disk torsion function and division along the common inward normal. The two endpoints of the chord have vanishing gradient by the boundary differentiability result. On the chord the largest inward normal derivative occurs at its midpoint. Indeed, for \(t\ge 0\) reflect the part of the cap with \(x>t\) across \(x=t\). The reflected points stay in the cap since \(|2t-x|\le x\) there. The reflected torsion function minus the original is harmonic, with nonnegative boundary values, on this subdomain. The maximum principle, followed by division by \(y>0\) and passage to \(y=0\), gives the midpoint comparison by taking \(t=x/2\). Symmetry covers the other half of the chord. It follows that the maximum stress of the cap is at most \(\max\{1/2,\partial_y w_{D_\beta}(0,0)\}\), and is at least its chord-midpoint derivative.

### Evaluating the chord-midpoint derivative

Put \(a=\sin\beta\) and identify \((x,y)\) with \(z=x+iy\). The conformal map
\[
z=a\tanh((u+iv)/2)
\]
takes the strip \(0<v<\beta\) onto \(D_\beta\): the lower edge maps onto the chord, and the upper edge maps onto the circular arc of the unit disk centered at \(-i\cos\beta\). This follows by composing the exponential map from the strip to the sector of angle \(\beta\) with the Möbius map \(s\mapsto a(s-1)/(s+1)\). The derivative at zero is \(a/2\).

The full-disk torsion function is
\[
q(x,y)=\tfrac14(1-x^2-(y+\cos\beta)^2).
\]
The difference \(U=q-w_{D_\beta}\) is harmonic in the cap and vanishes along the circular arc. Its pullback \(F\) to the strip has upper boundary zero, and lower boundary
\[
f(u)=\frac{a^2}{4}\operatorname{sech}^2(u/2).
\]
In the convention \(\widehat f(\xi)=\int_\mathbb R e^{-i\xi u}f(u)\,du\), the Fourier transform is \(\widehat f(\xi)=\pi a^2\xi/\sinh(\pi\xi)\), with the value at zero given by the limit. The bounded harmonic strip extension is
\[
F(u,v)=\frac1{2\pi}\int_\mathbb R e^{i\xi u}\widehat f(\xi)
\frac{\sinh((\beta-v)|\xi|)}{\sinh(\beta|\xi|)}\,d\xi.
\]
The quotient at zero is interpreted continuously. This formula follows by solving the Fourier-transformed Laplace equation; the exponential decay of \(\widehat f\) gives the stated boundary data and permits differentiation at \(v=0\). Uniqueness among bounded harmonic functions follows from the strip maximum principle (or its conformal identification with the disk and bounded harmonic boundary uniqueness, the two endpoints being a null set). Consequently \(\partial_v F(0,0)=-a^2 I(\beta)\). Converting to physical coordinates gives \(\partial_y U(0,0)=-2a I(\beta)\), and hence
\[
\partial_y w_{D_\beta}(0,0)=\partial_y q(0,0)-\partial_y U(0,0)
=-\cos\beta/2+2\sin\beta I(\beta)=g(\beta).
\]

### Strict concavity and the unique maximum

The integral defining \(I\) is finite and may be differentiated twice, including at the endpoints of \([\pi/2,\pi]\). Near zero the integrands of \(I,I',I''\) are bounded uniformly in that interval, and the large-\(\xi\) tails are exponentially decaying. In particular,
\[
I'(\beta)=-\int_0^\infty \frac{\xi^3}{\sinh^2(\beta\xi)\sinh(\pi\xi)}\,d\xi.
\]
Since \(\sinh t\ge t\) for \(t>0\), and since the positive geometric expansion of \(1/\sinh(\pi\xi)\) gives
\[
\int_0^\infty\frac{\xi}{\sinh(\pi\xi)}\,d\xi
=\frac2{\pi^2}\sum_{n=0}^\infty(2n+1)^{-2}=\frac14,
\]
we have \(-I'(\beta)\le 1/(4\beta^2)\). Also,
\[
I''(\beta)=2\int_0^\infty\frac{\xi^4\cosh(\beta\xi)}{\sinh^3(\beta\xi)\sinh(\pi\xi)}\,d\xi\le\frac1{2\beta^3}\le\frac4{\pi^3}<I(\beta).
\]
For the first inequality use \(\cosh t/\sinh^3t\le t^{-3}\): indeed \(3\log(\sinh t/t)-\log\cosh t\) starts at zero and has positive derivative, the sign being that of \(s(2+\cosh s)-3\sinh s\), \(s=2t\). The linear and cubic series terms vanish and every higher odd coefficient is positive. The strict final comparison follows by dropping \(\coth(\beta\xi)>1\) and using \(1/\sinh(\pi\xi)>2e^{-\pi\xi}\), whose weighted integral is \(4/\pi^3\).

Twice differentiating \(g\) yields
\[
g''(\beta)=\cos\beta(1/2+4I'(\beta))+2\sin\beta(I''(\beta)-I(\beta)).
\]
On \([\pi/2,\pi]\) we have \(1/2+4I'(\beta)\ge1/2-4/\pi^2>0\), while \(I''-I<0\). Therefore \(g''<0\) throughout the interval. At its endpoints \(g'(\pi/2)\ge1/2-2/\pi^2>0\) and \(g'(\pi)=-2I(\pi)<0\). There is a unique critical point and it gives a strict maximum, exceeding \(g(\pi)=1/2\). The boundary reduction and Proposition 20 now give the asserted optimal value.

## 2. Equality for arbitrary convex domains

Suppose a domain \(D\) of circumradius one attains this maximum. It lies in its minimal enclosing unit disk. By the cited boundary theorem choose a boundary maximizer \(P\) of nonzero gradient. This point has a unique supporting line, with an inward normal segment locally inside \(D\). Let \(H\) be the containing open half-plane with boundary through \(P\), and \(C\) the intersection of \(H\) with the open enclosing disk. Then \(D\subset C\), and \(R(C)=1\) by monotonicity of circumradius. Torsion comparison at the common boundary point gives
\[
|\nabla w_D(P)|\le |\nabla w_C(P)|\le g(\beta_*).
\]
Because this value exceeds \(1/2\), \(P\) lies in the relative interior of the chord, not on an arc or at a corner. The preceding strict concavity forces \(C\) to be a rigid motion of \(D_{\beta_*}\).

If \(D\) were properly contained in \(C\), convex openness would provide a closed ball \(B\Subset C\setminus\overline D\). To see this, a point of \(C\setminus D\) cannot all lie in \(\overline D\), since \(D=\operatorname{int}(\overline D)\). Compare \(w_D\le w_{C\setminus B}\le w_C\). The difference \(w_C-w_{C\setminus B}\) is harmonic and strictly positive in the connected set \(C\setminus B\): its boundary value is zero on the outer boundary and strictly positive on \(\partial B\). Hopf's boundary lemma applies at \(P\), a smooth chord point away from \(B\), so the difference has strictly positive inward derivative there. Dividing the comparison inequalities on the inward normal ray by the distance to \(P\) gives a strict inequality, contrary to equality in the maximum. Thus \(D=C\), which proves uniqueness up to rigid motions.

## 3. Context, numerical evaluation, and scope

Conformal solution techniques for torsion on circular-arc regions are classical: I. S. and E. S. Sokolnikoff, [Torsion of regions bounded by circular arcs](https://doi.org/10.1090/S0002-9904-1938-06759-6), Bull. AMS 44 (1938), 384–387; A. Weigand's [NACA TM 1182](https://ntrs.nasa.gov/citations/20050031085) concerns approximate circular-segment stresses. The cap reduction and existence were established by van den Berg–Bucur–Nahon in Proposition 20 cited above. The present argument gives an exact integral optimization and uniqueness for the **circumradius** constraint, distinct from Caden Young's [arXiv:2612.19668](https://arxiv.org/abs/2612.19668) planar **area**-constrained result. We make no claim of historical priority for the circular-segment stress formula.

For reproducible numerical evaluation the integral may be computed by quadrature or the positive series
\[
I(\beta)=4\sum_{n\ge0}((2n+1)\pi)^{-3}
+8\sum_{n\ge0,\ j\ge1}((2n+1)\pi+2j\beta)^{-3}.
\]
This follows by expanding both hyperbolic factors and integrating each exponential term. The exact characterization of the sharp constant does not depend on numerical quadrature. No certified decimal enclosure, higher-dimensional sharp constant, or result for other constraints is asserted here.

**Attribution and checking.** Generative AI developed and cross-checked the arguments under Shan Chenxi's research direction. This note has not been formalized in Lean or independently peer reviewed. A directed literature search did not locate the same fixed-circumradius optimization, but it is not a guarantee of historical priority.
