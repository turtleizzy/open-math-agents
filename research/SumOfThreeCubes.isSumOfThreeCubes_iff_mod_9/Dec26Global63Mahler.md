# Sharp growth from the exceptional polynomial curves

This note deduces consequences of the [uniform theorem](Dec26Global63Uniform.md), with the same external inputs. Write \(r_+(n)\) for the number of ordered **positive** integral triples summing in cubes to \(n\). For \(m\ge1\) put
\[
              M(m)=\max\{b\ge1:b^4\mid9m\}.
\]
Then
\[
\begin{aligned}
     r_+(m^3)&=6\left\lfloor M(m)/\sqrt[3]9\right\rfloor
                                     +O(m^{1/5}),\\
     r_+(n)&\ll n^{1/27} \quad(n>0\ \text{not a cube}),\\
     \limsup_{n\to\infty}\frac{r_+(n)}{n^{1/12}}&=6\cdot9^{-1/12}.
\end{aligned}
\]
The last equality uses only the degree-four classification below and the uniform theorem. The stronger noncube bound uses the [existing degree-six exclusion](fixed_target_polynomials/README.md), including its exact elimination. We also give signed, one-coordinate and exact-denominator conclusions. These are paper proofs. Lean checks the [normalized quartic elimination](Dec26Global63Quartic.lean), [integrality equivalence and extremal construction](Dec26Global63Height.lean).

## Low degrees

For a birational polynomial parametrization on level \(n\), permute coordinates so \(x,y\) have opposite leading coefficients and \(z\) has strictly smaller degree, by Fermat's theorem for cubes applied to the leading coefficients. Set \(f=x+y,\ g=x-y\). Thus
\[
              f^3+3fg^2+4z^3=4n.
\]
If \(f=0\) this gives a line at a cube, never a positive triple. For constant \(f\ne0\), the equation defines a genus-one curve in \(g,z\) unless \(4n=f^3\), so a nonconstant parametrization forces \(n=2m^3,\ f=2m\). Then \(z^3=-3mg^2/2\), again excluding positive triples. The birational cuspidal parametrization is
\((m+6mt^3,m-6mt^3,-6mt^2)\).

For nonconstant \(f\), write \(d=\deg g\), \(e=\deg z\), \(c=\deg f\). Cancellation gives \(c+2d=3e\), \(0<c<e<d\). At a noncube every irreducible factor of \(f\) has degree divisible by three by reducing \(z^3=n\bmod f\), so \(3\mid c,d\). A nonconstant \(f\) is impossible for \(d\le3\) at any level. At \(d=4\) we must have \(c=1,e=3\), and \(n\) is a cube. For positive \(n=m^3\) divide all coordinates by \(m\) to put the level at one.

## The quartic, with both orientations

Use \(t=f/3\) as parameter on the normalized level. At \(t=0\) one has \(z=1\). If \(C,D\ne0\) are the leading coefficients of \(z,g\), then \(9D^2+4C^3=0\). Set \(r=-3D/(2C)\), giving \(C=-r^2,\ D=2r^3/3\). With \(s=rt\), write
\[
\begin{aligned}
       Z(s)&=r z(s/r)=r+(2h-b^2)s+2bs^2-s^3,\\
       V(s)&=3r g(s/r)=u+vs+ws^2+ps^3+2s^4.
\end{aligned}
\]
Then \(27s^3+sV^2+4Z^3=4r^3\). The coefficients at powers eight down through five give
\[
       p=-6b,\quad w=6(b^2-h),\quad
       v=6hb-2b^3-3r,\quad u=3h^2+3br.
\]
The fourth gives \(h(bh+r)=0\). If \(h\ne0\) then \(r=-bh\ne0\), the second coefficient gives \(bh^2(b^2+h)=0\) and the third gives \(27+b^6=0\), impossible. Thus \(h=0\), the second coefficient forces \(b=0\) and the third gives \(r^2=9\). Consequently \(z=1-9t^3\) and \(g=(r/3)(18t^4-3t)\). Either sign is possible, exchanging \(x,y\). This is the [Lean calculation](Dec26Global63Quartic.lean).

The unordered quartic is therefore the classical [Mahler family](https://thomasbloom.org/notes/hypothesisk.html)
\[
                 m(9t^4,\ 3t-9t^4,\ 1-9t^3).
\]
There are six distinct ordered curves. The smaller-degree coordinate singles out its position. For a fixed position the two other entries have sum \(3mt\), which determines \(t\), and they do not coincide identically. Distinct images intersect in boundedly many points by Bézout, uniformly in \(m\).

For \(t=a/b\) reduced with \(b>0\), integrality is equivalent to \(b^4\mid9m\), equivalently \(t\in M(m)^{-1}\mathbb Z\). Indeed the first coordinate requires this divisibility. It implies \(b^3\mid9m\) and \(b\mid3m\), giving the other two. Positivity holds precisely for \(0<t<9^{-1/3}\), with irrational upper endpoint. Thus each curve contributes exactly \(\lfloor M(m)/\sqrt[3]9\rfloor\) points. The remaining polynomial images of degree at least five contribute \(O(m^{1/5})\) in the box of side \(m\) by the uniform theorem with any fixed \(\epsilon<1/5\). At a noncube, the constant pair sum was already excluded for positive triples. Nonconstant pair sum allows only degrees at least nine by the degree-six exclusion, valid also for twice-cubes in this nonconstant case. The invariant Picard calculation there requires only a noncube. The verifier for the sextic uses the nonconstant degree profile, independent of the cube class of the target. Taking \(\epsilon<1/9\) gives the second estimate.

Since \(M(m)\le(9m)^{1/4}\), the displayed leading constant in the limsup is an upper bound. At \(m=9u^4\), \(M(m)=3u\), and the family takes the integer form
\[
       (j^4,\ 9u^3j-j^4,\ 9u^4-3uj^3),\qquad
                0<j^3<3u^3.
\]
This attains the constant in the limit. The sum of cubes is \(729u^{12}\) as [checked directly](Dec26Global63Height.lean).

## Signed triples, including the hard residue classes

For every \(n\) neither a cube nor twice a cube, the same argument gives
\[
     \#\{F=n,\ \max(|x|,|y|,|z|)\le B\}\ll B^{1/9}
\]
uniformly, for integral triples. For a fixed such \(n\) the sharper one-coordinate consequence is
\[
      \#\{F=n,\ \min(|x|,|y|,|z|)\le Y\}\ll_n Y^{1/7}
      \qquad(Y\ge2).
\]
This includes \(114,390,627\) and all \(n\equiv3,6\bmod9\). There is **no bound assumed** on the two companions. Indeed if \(|z|\le Y\), the nonzero integer \(x+y\) gives
\[
     x^2,y^2\le2(x^2-xy+y^2)\le2|n-z^3|\le2(|n|+Y^3).
\]
This [Lean inequality](Dec26Global63Height.lean) allows use of the uniform theorem at \(B\ll_n Y^{3/2}\). Outside its finite list take \(\epsilon<2/21\). On the list at fixed \(n\), the parameter denominators are bounded, and all three coordinates have degree at least \((2\cdot9+3)/3=7\). Bounding any one coordinate gives \(O_n(Y^{1/7})\) parameters. The [earlier estimate](Dec26AnalyticIntegralCoordinateScarcity.md) with exponent \(18/19+\epsilon\) uses no December external results.

In fact for each fixed nonzero \(n\), either there exists a nonconstant rational polynomial triple of constant level \(n\) having an integral specialization at a rational parameter, or the full box count is \(O_{n,\epsilon}(B^\epsilon)\) for **every** \(\epsilon>0\). In the former case let \(d\) be the least degree of such a parametrization. Then the full box count is \(\asymp_n B^{1/d}\). The upper estimate follows by taking \(\epsilon<1/d\). For the lower estimate, translate the successful parameter to zero and clear all other coefficient denominators by scaling the parameter. The resulting integer polynomials give \(\gg_n B^{1/d}\) distinct triples since one coordinate has degree \(d\). This dichotomy does not classify which \(n\) admit such a polynomial.

## Prescribing a denominator on a given noncube

Given \(\epsilon>0\), for all noncube \(n\) and cubefree \(q>Q_\epsilon\) coprime to \(n\),
\[
  \#\{(x,y,z)\in\mathbb Z^3:F=nq^3,\,
       \gcd(x,y,z,q)=1,\ \max(|x|,|y|,|z|)\le B\}
                     \ll_\epsilon B^\epsilon.
\]
Here \(\gcd(x,y,z,q)=1\) specifies exact denominator \(q\) on level \(n\). For fixed noncube \(n\) coprimality between \(n,q\) can be omitted by allowing \(Q_{\epsilon,n}\). To see this, any contribution of (1) in the [uniform theorem](Dec26Global63Uniform.md) has scaling factor \(qu_0\) with \(n=c_i u_0^3\). Exclude from consideration finitely many primes dividing coefficient denominators or the numerator of a leading coefficient of maximal degree in one of the finitely many parametrizations. For every other prime \(p\mid q,\ p\nmid n\), an integral parameter at \(p\) would force all three entries divisible by \(p\). A parameter with pole order \(a\ge1\) gives minimum output valuation \(v_p(q)-a d_i\), negative since \(d_i\ge3\) at a noncube. This excludes every such parametrization once \(q\) is large enough to have a prime outside the finite list, which follows from cubefreeness. For fixed \(n\) enlarge the list by its prime divisors. The bound does not apply to the missing integral case \(q=1\).
