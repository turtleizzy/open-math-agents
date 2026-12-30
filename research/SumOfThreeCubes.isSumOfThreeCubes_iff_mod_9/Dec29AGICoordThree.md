# Third coordinates of degree three over a local field

The logarithm calculation in [Dec29AGIPairThree.md](Dec29AGIPairThree.md)
has a shorter application to individual coordinates.

**Theorem.** Let \(p\ge7\) be prime, \(p\equiv1\bmod3\), with
\(2\notin\mathbb F_p^{\times3}\). If \(3\nmid v_p(n)\), then
there are no \(x,y\in\mathbb Q_p(T)\), \(f\in\mathbb Q_p[T]\)
with
\[
                    x^3+y^3+f^3=n,\quad 1\le\deg f\le3 .
\]
In particular this covers 42 at seven and 114 at nineteen over
the rationals without any condition at three or at a marked
argument. Compare the [trace obstruction](Dec27Trace.md), which
handles all rational levels of 3-adic valuation one for cubics with
a 3-integral value. There is no condition here on the companion
poles and no exclusion of individual triples.

We use the notation, Gauss valuation argument and logarithm comparison
of the pair-sum paper above. The [Lean checks](Dec29AGICoordThree.lean)
verify the change of model and relevant algebraic maps. This is a
paper proof.

Take \(Z^3=1-n/f^3\) and
\[
         \Phi=\left(-\frac{x}{fZ},-\frac{y}{fZ}\right)
               :C\longrightarrow E,\qquad E:X^3+Y^3=1 .
\]
This is a geometrically connected cover by simplicity of the zeros
of \(f^3-n\), since critical points have degree at most two. Under
\(Z\mapsto\omega Z\) the map transforms by
\(D:(X,Y)\mapsto(\omega^{-1}X,\omega^{-1}Y)\).
The origin \(O=(1:-1:0)\) is fixed by \(D\), which has no fixed
affine point. Thus \(\Phi\) is nonconstant. The target has good
reduction and over \(\mathbb Q_p\) it is isomorphic to the target
of the pair-sum paper by
\[
              U=-1/(X+Y),\qquad W=\sqrt{-3}(X-Y)/(X+Y),
              \qquad W^2=1+4U^3.
\]
The origin maps to infinity and \(D\) becomes multiplication by
\(\omega\) on \(U\). In particular the geometric endomorphisms
on reduction are precisely \(\mathbb Z[\omega]\), all defined over
\(\mathbb F_p\) and lifting by the same formulas. The differential
\(dX/Y^2\) transforms by \(\omega\).

As before put \(\theta^3=n\) and extend the good-reduction valuation
of the target, obtaining a Gauss valuation below on
\(\overline{\mathbb Q}_p(T)\). Both \(v(f)<v(\theta)\) and
\(v(f)>v(\theta)\) give rational residue fields in this problem.
Indeed either \(Z\) or \(Z f/\theta\) has nonzero constant reduced
cube. For equality a constant reduction of \(f/\theta\) also gives
a rational field, using the same linear reduction of \(f-\lambda\)
if \(\lambda^3=n\) is close to \(f\). In the nonconstant case
one again has
\[
            \overline{f/\theta}=U^d,\quad
            Z^3=1-1/U^{3d},\quad d\in\{1,2,3\}
\]
with a normalized domain coordinate \(U\). Inertia excludes \(d=3\)
and excludes \(d=1\) unless the center is a root generating a totally
ramified cubic extension. The fixed field in the excluded cases is
the rational \(Z\)-field.

For \(d=2\), the map descends by inertia to
\(r^2=1-Z^3\), \(r=U^{-3}\), over a residue field of degree
prime to three, just as in the pair-sum argument. An isomorphism
from this elliptic curve to \(W^2=1+4U^3\) takes
\((Z,r)\mapsto(\alpha Z,r)\), with \(\alpha^3=-1/4\).
After subtracting the image of the origin we would have a nonzero
homomorphism over the stated field. Frobenius changes the
isomorphism by a nontrivial order-three automorphism and fixes
the endomorphisms of the target, a contradiction.

In the remaining case \(\deg f=3\) and we are precisely in (2)
of the pair-sum paper with \(v(A)<v(\theta)\). Let
\(\delta=\theta/A\) and \(u=\delta/g(V)\). The central lines
have \(Z^3=1\) on reduction. The three other components have
constant model
\[
                        u^3+Z^3=1,
\]
with the same smooth and node charts as before using cube roots
in place of sixth roots. At \(u=\infty\) one uses \(1/u,Z/u\)
as coordinates. The map
\[
                      \phi=(-u/Z,1/Z)
\]
is an isomorphism to \(E\) intertwining the deck action and \(D\).
Any equivariant map is therefore \([m]\phi+Q\) with
\(m\in\mathbb Z[\omega]\) and \(Q\) fixed by \(D\). All fixed
points and all images at \(u=0\) under \(\phi\) are flexes, hence
killed by three. Take \(F=[3]\Phi\), which reduces to \(O\)
on the central lines and to \([m_i]\phi\) on the other components,
with at least one \(m_i\ne0\).

The \(m_i\) are rotated by a nontrivial cube root around the inertia
orbit, just as for the first map in (5) of the pair-sum paper.
Indeed \(u\mapsto\omega u\) acts on \(\phi\) by
\((X,Y)\mapsto(\omega X,Y)\), whose linear part is multiplication
by \(\omega\), as seen on \(dX/Y^2\). Any translation term
does not affect this assertion about the linear part.

Take \([m_i]\phi\) as the reference maps. At the nodes with
\(Z=1\) the corresponding logarithm of (3) is
\[
      -m_i\sum_{h\ge0}
         (-1)^h\binom{-2/3}{h}\frac{t^{3h+1}}{3h+1},
      \qquad t=u,\quad r=g(V),\quad rt=\delta,
\]
by pulling \(dX/Y^2\) back to \(-du/Z^2\).
The constant term is zero because the images there have been
killed by three. The other nodes are obtained by the deck action.
As \(v(\delta)\ge1/3\), the first term has strictly lower central
order than every other term. Therefore the same logarithm argument
applies with \(j=1\). At that order the central function on \(Z=1\)
has simple principal parts \(\mu_i/\bar g\) at the three roots
of \(\bar g\), with nonconstant \(\mu_i\), zero constant terms
in the parameters \(\bar g\), and no other poles. Multiplication
by \(\bar g\) gives a polynomial of degree at most three having
zero derivative at all three roots, hence constant since \(p>3\).
This is impossible.
