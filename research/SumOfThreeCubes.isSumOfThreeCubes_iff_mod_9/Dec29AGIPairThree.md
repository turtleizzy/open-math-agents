# A local exclusion of cubic polynomial pair sums

**Theorem.** Let \(p\ge7\) be prime, \(p\equiv1\bmod 3\), with
\(2\notin\mathbb F_p^{\times3}\). Let \(n\in\mathbb Q_p^\times\),
\(3\nmid v_p(n)\). There are no \(x,y,z\in\mathbb Q_p(T)\)
with
\[
                 x^3+y^3+z^3=n,\qquad x+y=f(T)
\]
for a polynomial \(f\) of degree three.

In particular the conclusion holds over the rationals for 42 at seven and
114 at nineteen. Together with [the quadratic and linear result](Dec27CRQuadraticPair.md)
this rules out nonconstant polynomial pair sums of degree at most three over
the rationals at these levels. The companions may have arbitrary poles.
There is no exclusion of individual triples.

The proof studies maps of curves to an elliptic curve of good reduction.
Two potential nonconstant reductions survive a first inspection. In each case
an obstruction to lifting is obtained by comparing logarithms across nodes,
including reductions which factor through Frobenius. The [Lean file](Dec29AGIPairThree.lean)
checks the initial covering identity, several formulas for maps and changes of
coordinates, and the last interpolation argument in arbitrary degree. The
theorem, including all the nonarchimedean geometry, is a paper argument.

## The covering and the target

Put \(K=\mathbb Q_p\), \(k=\overline{\mathbb F}_p\), \(e=v(n)\)
with \(v(p)=1\), \(\theta^3=n\), \(\omega\) a primitive cube root of
unity. A translation gives \(S=f(T)=a(T^3+bT+c)\). Work with the
smooth complete curve with function field
\[
              Z^6=1-4n/S^3.
\]
All zeros of \(f^3-4n\) are simple. A critical point of \(f\) has
degree at most two, so the valuation of its critical value cannot equal
\(e/3\). In particular the cover is geometrically connected. We have
a map to \(E:Y^2=1+4X^3\) given by
\[
       \Phi=\left(\frac z{S Z^2},\
             \frac{\sqrt{-3}(x-y)}{S Z^3}\right).
\]
It is defined over \(K\) and satisfies
\[
    \Phi(T,\zeta Z)=D_\zeta\Phi(T,Z),\qquad
    D_\zeta(X,Y)=(\zeta^{-2}X,\zeta^{-3}Y) \quad(\zeta^6=1).      \tag{1}
\]
The only common fixed point is the origin \(O\) at infinity.
Thus \(\Phi\) is nonconstant. The differential \(dX/Y\) transforms by
\(\zeta\).

Over \(k\) the endomorphism ring of \(E\) is \(\mathbb Z[\omega]\)
with \(\omega\) acting by multiplication of \(X\) by \(\omega\).
In fact the Frobenius trace modulo \(p\) equals
\(4^{(p-1)/3}\binom{(p-1)/2}{(p-1)/3}\ne0\), by summing
\((1+4X^3)^{(p-1)/2}\). The Frobenius traces over all finite
extensions are still nonzero modulo \(p\) by the characteristic
polynomial. Thus over every finite extension Frobenius is nonscalar.
The endomorphism ring there is an order in an imaginary quadratic field
by [Sutherland, Lecture 14, Theorems 14.6 and 14.8](https://math.mit.edu/classes/18.783/2019/LectureNotes14.pdf#page=3).
It contains the maximal order \(\mathbb Z[\omega]\), and every
geometric endomorphism is defined over some finite extension.
We use the same formulas for these endomorphisms in characteristic
zero. On \(dX/Y\) each acts by the indicated element of \(K\).

## Locating the nonconstant reduction

Extend the good-reduction valuation of \(\overline K(E)\) to
\(\overline K(T,Z)\) along \(\Phi\). The reduced map there has
transcendental image. On \(\overline K(T)\) the restriction has
transcendence degree one in the residue field, since the extension is
finite. It is Gauss in some \(U=(T-T_0)/\rho\). Indeed some scaled
linear polynomial must have transcendental residue, by factoring
rational functions over \(\overline K\).

For this valuation the residue extension is obtained simply by
adjoining the normalized reduction of \(Z\). After scaling \(Z\)
by a constant to a unit its sixth-power equation has separable
reduction. Hensel factorization over the completion lifts the
irreducible factor belonging to our residue and bounds the field
degree by the residue degree. In particular a symmetry fixing
constants in the residue field, preserving the Gauss valuation and
preserving the chosen residue factor preserves the valuation upstairs.
A rational residue field cannot give the nonconstant map to \(E_k\)
by Lüroth's theorem.

If \(v(S)<e/3\), the residue field is rational. At equality, write
\(u=S/\theta\). Constant reduction of \(u\) again gives a rational
field unless \(\bar u^3=4\). In that event normalize
\(S-\lambda\) to a unit with \(\lambda^3=4n\) and
\(v(S-\lambda)>e/3\). Its reduction has degree at most one,
since otherwise a finite critical point of this reduced polynomial
lifts to a critical point of \(f\) with critical value of valuation
\(e/3\). Here and below lifting a root of a reduced polynomial
to some root in the unit disc follows by factoring over
\(\overline K\), including for multiple roots. The normalized
sixth-power equation consequently has constant or linear right
side up to a constant factor, still giving a rational field.

Suppose \(\bar u\) has positive degree \(d\). Every critical point
of \(\bar u\) has critical value zero by the same lifting argument.
Thus it has just one distinct zero, by counting roots of the derivative
with multiplicity. For \(d=1\) center at the actual root \(T_0\)
of \(f\). For \(d\ge2\) center at a critical point lifting the
reduced critical point. Rescale by a unit so that
\[
     \rho^d=\theta/a_d,\qquad
     \bar u=U^d,\qquad Z^6=1-4/U^{3d}
\]
on reduction, writing \(a_d\) for the coefficient of
\((T-T_0)^d\). This last residue equation is irreducible by
its simple zeros.

* For \(d=3\) inertia fixing \(T_0\) acts on \(U\) through all
  ninth roots, since \(a_3=a\) and \(v(\rho)\) has denominator
  nine. The invariant field is \(k(Z)\), impossible.
* For \(d=1\), unless \(K(T_0)/K\) is totally ramified cubic,
  inertia fixing \(T_0\) acts on \(U\) through all cube roots,
  giving the same contradiction.
* For \(d=2\), inertia fixing \(T_0\) contains the rotations by
  cube roots on \(U\). The map thus descends to
  \(4r^2=1-Z^6\), \(r=U^{-3}\). It is negated by \(Z\mapsto-Z\)
  by (1) and by \(r\mapsto-r\), since its sum with the latter
  conjugate descends to the rational \(Z\)-line and is fixed by
  every \(D_\zeta\). It therefore factors through
  \[
      D:\quad Y^2=X^3-1,\qquad (X,Y)=(1/Z^2,2r/Z^3).
  \]
  The map from \(D\) sends the origin to the origin by (1).
  It is defined over a residue field of degree prime to three
  containing \(i=\sqrt{-1}\), since \(T_0,\rho^3,i\) lie in
  a tower of quadratic extensions and \(r\) only uses \(\rho^3\).
  Indeed the Galois group fixing this tower preserves the valuation
  and acts coefficientwise on \(r,Z\). Over \(k\) an isomorphism
  to \(E\) is \((X,Y)\mapsto(\alpha X,iY)\) with
  \(\alpha^3=-1/4\). An origin-preserving map between elliptic
  curves is a homomorphism, hence here an endomorphism of \(E\)
  composed with that isomorphism. All such endomorphisms are
  defined over \(\mathbb F_p\). The isomorphism is changed by
  a nonidentity order-three automorphism under the indicated
  Frobenius since 2 remains a noncube. No nonzero homomorphism
  can be unchanged.

The inertia actions used here follow by adjoining roots of the
uniformizer over the maximal unramified extension. All indices in
question are prime to \(p\). The domain parameter \(T\) and \(Z\)
are fixed by Galois and the reduced map is invariant under inertia.

In the surviving \(d=1\) case the conjugate roots of \(f\) have
equal valuation \(s\) and are permuted transitively by inertia.
We have \(s\notin\mathbb Z\), since otherwise scaling by a rational
number would give them all the same nonzero residue, contradicting
their zero sum. Thus \(v(c)=3s\), \(v(b)>2s\) by the root
expansion and \(s\in\frac13\mathbb Z\). All pairwise root
distances have valuation \(s\). Indeed inertia is transitive on
the three unordered pairs, and all scaled roots cannot coincide.
The linear reduction means \(v(\rho)>s\) by comparing the
linear and cubic terms. Hence \(v(a c)<e/3\).

Finally suppose \(v(S)>e/3\). The reduction is obtained by
adjoining a square root of the normalized reduction of \(S\),
since its normalized negative third power occurs in the sixth-power
equation. A nonrational field requires a cubic with three distinct
roots. We can center at zero by the quadratic coefficient of the
translated cubic. Write \(s=v(\rho)\). Then \(v(b)\ge2s\),
\(v(c)\ge3s\) with at least one equality. Put \(A=a\rho^3\).
For a constant \(C^6=-4\), a normalized generator is
\[
                    \xi=C\sqrt{\theta/A}/Z.
\]
If \(s\in\frac12\mathbb Z\), take \(\rho\) in a quadratic extension.
Inertia fixing \(\rho\) can multiply \(\sqrt{\theta/A}\) by a
nontrivial cube root of unity. Combining this with the same
rotation on \(Z\) fixes the scaled variable and \(\xi\), so
preserves the valuation and acts trivially on the residue.
By (1) this is impossible. Thus \(s\) has denominator three,
\(v(c)=3s\) and \(v(b)>2s\). Take \(\rho^3=c\), so \(A=a c\).
The integer \(3v(A)-e\) must be even, since otherwise inertia
fixing \(\rho\) can negate \(\sqrt{\theta/A}\) and the same
argument uses \(Z\mapsto-Z\). To see this, the valuation of
\(\sqrt{\theta/A}\) is then outside \(\frac13\mathbb Z\), while
\(\rho,\theta\) both lie over the maximal unramified extension
with a cube root of \(p\) adjoined.

Both remaining cases therefore take the form
\[
        V=T/\lambda,\quad \lambda^3=c,\quad S=A g(V),\quad
        A=a c,\quad g(V)=V^3+\beta V+1,\quad
        \beta=b/\lambda^2,\quad v(\beta)\ge 1/3.              \tag{2}
\]
The two alternatives are \(v(A)<e/3\) and \(v(A)>e/3\). In the
second case \(3v(A)-e\) is positive even.

## Comparing logarithms at a node

Here are details of the local argument to be used twice. All charts
are taken over the valuation ring \(\mathcal O\) of a sufficiently
large finite extension of \(K\), allowing further finite extensions.
Write \(\pi\) for a uniformizer. At a component we use the indicated
Gauss valuation and the corresponding completion of the function
field over this finite extension, a discretely valued field. Its
residue field is the function field of the indicated component, after
extending constants as necessary.

A rational map to \(E\) extends over local charts with completed
rings
\[
     \mathcal O[[s]],\qquad
     B=\mathcal O[[r,t]]/(rt-\delta),\quad v(\delta)>0.
\]
Here the charts have the given function field embedded in the
fraction field of the ring, so this is just extension of a rational
map on the spectrum of the ring. For the second chart absorb a unit
to take \(\delta=\pi^h\). It is normal, being a hypersurface regular
in codimension one. Blowing up \((r,\pi)\) leaves on one chart
\(r=\pi r_1,\ r_1 t=\pi^{h-1}\) and on the other
\(\pi=r\pi_1,\ t=r^{h-1}\pi_1^h\), regular there. Iteration resolves
the node with a chain of rational exceptional curves. On the regular
surface resolve the rational map by point blowups
([Stacks, Lemma 0C5H](https://stacks.math.columbia.edu/tag/0C5H)).
Every exceptional curve is contracted because the special target is
a smooth elliptic curve. The exceptional fiber is connected, so the
proper graph closure has finite fibers over the original normal
chart and is isomorphic to it by proper quasi-finiteness and
normality.

Use the logarithm at \(O\) associated with \(dX/Y\), that is, the
primitive of the invariant differential with zero constant term.
It is additive by invariance, with the denominator of its coefficient
of degree \(i>0\) dividing \(i\). It thus converges for a formal
parameter of positive valuation. If a map to \(E\) reduces identically
to \(O\) on a given component, its logarithm in the corresponding
completed field, possibly divided by a fixed nonzero scalar, has a
well-defined valuation. We allow \(+\infty\) for zero. Its reduction
after any scaling to integrality at that valuation is a rational
function on that component. It is regular at every smooth point with
the first chart above where the same reduction holds. Indeed the
parameter of the map there is in \(\pi\mathcal O[[s]]\), so the
logarithm has bounded denominators and no negative powers of \(s\).
The same conclusion holds for differences with reference maps defined
on the formal chart if they reduce to the given map.

At a node write the central component as \(t=0\) with parameter
\(r\), the other component as \(r=0\) with parameter \(t\).
We will have a map \(F\) reducing identically to \(O\) on the
central component and a reference map \(F_0\) matching the reduction
of \(F\) on the other component. Its value at the reduced node is
also \(O\). We compare
\[
         H=\log F,\qquad J=\log(F-F_0)
\]
on the respective components. In one application both are divided by
the same scalar, and we can also subtract a known rational function
on the central side.

For clarity, the expansions of \(H,J\) in \(r,t\) respectively
have coefficients in the constant field with valuations bounded below
by the valuation of the corresponding logarithm. Indeed substitute
\(t=\delta/r\) in the central computation, using the \(\pi\)-adic
completion of \(\mathcal O[[r]][1/r]\), and use \(r=\delta/t\)
on the other side. These substitutions realize the component valuations,
since after reduction the fields embed via the local parameters at the
node. Coefficientwise reduction of an integral series gives its Laurent
expansion at the corresponding point. The identity
\[
              H(r)-J(t)=\log F_0,\qquad rt=\delta             \tag{3}
\]
holds by Laurent coefficients on the annulus, with the same changes
for any scalar or known subtraction.

To justify this last assertion directly, the formal parameter of
\(F\) belongs to \((\pi,t)\subset B\). Thus its logarithm converges
for \(0<v(t)<v(\delta)\), with the same Laurent coefficients as on
the central side where \(r\) has valuation zero. In our applications
the reference parameter either is a power series integral in \(t\)
vanishing at \(t=0\), or one in
\(t(1+\beta/t^2)^{1/6}\) with the same properties. On substituting
\(r=\delta/t\), the two parameters have integral Laurent coefficients
with negative tails decaying at least linearly in the exponent in
valuation, and reduce to the same series in \(t k[[t]]\). This follows
for the second substitution by the binomial series, since its exponents
are \(p\)-integral and \(v(\beta)>0\). The formal group difference
therefore has all coefficients divisible by \(\pi\), still with a
linearly decaying negative tail. One can expand the formal group law
coefficientwise modulo any \(\pi^N\), where only finitely many
negative powers and finitely many terms contributing to a given
coefficient occur, since the two parameters reduce into \(t k[[t]]\).
The linear bound follows by weighting the exponents by any sufficiently
small \(v(t)>0\), where both parameters have positive valuation.
Consequently the logarithm of the difference converges on the
\(t\)-side of valuation zero in the completed Laurent ring, and on
the overlap for sufficiently small \(v(t)>0\), with the same
coefficients. Additivity there proves (3). This argument allows
division of logarithms by nonzero scalars of arbitrarily high
valuation in the constant field, without division of points in
the formal group.

We record how (3) will be used. Write its right side \(D\).
For \(k>0\) the negative \(r\)-coefficient of \(H\) at \(-k\)
is \(\delta^k\) times the sum of the \(t^k\)-coefficients of
\(J,D\). The negative \(t\)-coefficient of \(J\) at \(-k\)
is \(\delta^k\) times the \(r^k\)-coefficient of \(H\) minus the
\(t^{-k}\)-coefficient of \(D\). Thus if all logarithms at all
components have valuation at least \(l\), the opposite logarithm
does not contribute to any principal part on reduction at order
\(l\). Only the terms of \(D\) at that order contribute, counting
the factor \(\delta^k\) for its positive powers of \(t\). In
particular, if \(l\) is their minimum valuation and all terms
of \(D\) have strictly higher order, then all reduced logarithms
are regular, hence constant on their complete components. Below,
equivariance or the constant terms of (3) force all these constants
to be zero. This contradicts the minimum. If all logarithms have
higher valuation than a nonzero principal part prescribed by \(D\),
the same coefficient comparison is immediately impossible.

## Separated roots, \(v(A)<e/3\)

Set \(\delta=\theta/A\), so \(v(\delta)\ge1/3\).
The central reductions are the six \(V\)-lines \(Z=\zeta\)
away from the distinct roots \(a_i\) of \(\bar g=V^3+1\).
At each root, on the scale where \(u=\delta/g(V)\) is a unit,
the component has model
\[
                           Z^6=1-4u^3.                     \tag{4}
\]
These are exactly the three possible nonconstant reductions found
in the linear case. Away from \(u=0\) one solves \(g(V)=\delta/u\)
near the chosen simple root. The constant model (4) is smooth,
including at infinity using \(1/Z,u/Z^2\). This gives the smooth
charts needed above, and on the central lines the sixth root is
smooth away from the three indicated points, including at \(V=\infty\).
For the six nodes of each component (4) use the second chart with
\[
             r=g(V),\qquad t=u,\qquad rt=\delta.
\]
Here \(V\) is recovered by a simple root near \(a_i\), and \(Z\)
is a selected sixth root of \(1-4t^3\). These charts apply at all
points of the complete residual curves.

We need the following description of the maps from (4) to \(E_k\)
satisfying (1). Triple any such map. The result is
\[
       m\phi_1+n'\phi_2,\qquad m,n'\in\mathbb Z[\omega],
       \qquad
       \phi_1=(u/Z^2,1/Z^3),\quad
       \phi_2=(u^2/Z^2,(1-2u^3)/Z^3).                       \tag{5}
\]
Indeed the trace under \(u\mapsto\omega u\) is constant by the
rational \(Z\)-quotient and is zero by (1). The other two sums
\(\sum_{i=0}^2[\omega^{-ij}]\Phi(\omega^i u,Z)\), \(j=1,2\),
add to \(3\Phi\). For \(j=1\) the sum factors through the quotient
by \((u,Z)\mapsto(\omega^2u,\omega Z)\), given by \(\phi_1\).
For \(j=2\) take the quotient by simultaneous rotation by
\(\omega\), with coordinates
\[
      R=u/Z,\qquad W=(1-2u^3)/Z^3,\qquad W^2=1+4R^6.
\]
These quotient assertions also follow by solving for \(Z^3\)
and then \(u\). The map on this second quotient is negated
under \((R,W)\mapsto(-R,-W)\) by (1), and under
\((R,W)\mapsto(R,-W)\) by summing over the rational
\(R\)-line and applying (1). Hence it factors through
\((R^2,W)=\phi_2\). On each elliptic quotient the descended
map fixes \(O\) by (1), proving (5). The coefficients in (5)
are unique by the different eigenvalues under \(u\mapsto\omega u\).

Take \(F=[9]\Phi\), using three extra multiples to kill the images
of \(u=0\) in (5), which are the flexes \((0,\pm1)\). Write
\(m_i,n_i\) for its coefficients on the three copies of (4).
At least one is nonzero. The central lines have constant reductions,
so by the node charts their values for \(F\) are \(O\). Inertia
rotates the roots transitively, since \(v(\lambda)\) has denominator
three, and \(u\) is simultaneously rotated by a nontrivial cube
root since \(3\nmid e\). More explicitly a generator on the tame
cubic extension over the maximal unramified field scales
\(\lambda,\theta\) by \(\omega^a,\omega^b\) with
\(a,b\not\equiv0\bmod3\). On a point and its conjugate the
normalized variable \(V\) is rotated on reduction by \(\omega^a\)
and \(u\) by \(\omega^{-b}\). Equivariance under Galois therefore
multiplies the \(m_i\) around the orbit by \(\omega^b\) and the
\(n_i\) by \(\omega^{2b}\). In particular either list, if nonzero,
has constant valuation but nonconstant residues after scaling to
units.

On component \(i\) take \(F_0=[m_i]\phi_1+[n_i]\phi_2\) by
the very same formulas in characteristic zero. This is an exact
reference map since \(u=\theta/S\). At the nodes with \(Z=1\)
its logarithm is
\[
              D=m_i L_1(t)+n_i L_2(t),\qquad
              L_j(t)=t^j+\sum_{h\ge1}c_{j,h} t^{3h+j},\quad
              v(c_{j,h})\ge-v_p(3h+j).
\]
Indeed integrate \(dX/Y\) at \((0,1)\) after translating to
the origin, using the displayed maps and
\(Z=(1-4t^3)^{1/6}\). The constant translations vanish for
\(F_0\). The other nodes transform by (1). Put
\[
           l=\min\{v(m_i)+v(\delta),\ v(n_i)+2v(\delta)\}.
\]
Exactly one term attains it, since \(v(\delta)\) is nonintegral
and the scalar valuations are integers. The terms with \(h\ge1\)
have strictly larger order after substitution \(t=\delta/r\)
because \(3h v(\delta)\ge h>v_p(3h+j)\) for \(j=1,2\).

By the coefficient comparison, all logarithms have valuation at
least \(l\). Otherwise at their minimum the reductions are regular,
the functions on (4) are zero by (1), and the constants on the
central lines are zero by matching the constant terms at the nodes.
At order \(l\) the functions on (4) are still regular and zero.
On the central line \(Z=1\) the reduced logarithm \(H_*\) has at
each root \(a_i\) expansion
\[
                    \frac{\mu_i}{\bar g(V)^j}+O(\bar g(V)),
\]
where \(j\) is the winning index and the \(\mu_i\) are nonconstant
scaled residues from its list. There is no constant term by (3).
There are no other poles. Thus \(P=H_*\bar g^j\) is a polynomial
of degree at most \(3j\) with
\((V-a_i)^{j+1}\mid P-\mu_i\) for all \(i\). Its derivative
is divisible by \(\bar g^j\) and has smaller degree, so is zero.
As \(p>3j\), this forces \(P\) constant, a contradiction.

## Clustered roots, \(v(A)>e/3\)

Choose \(\delta^6=A/\theta\), so \(v(\delta)\) is a positive
multiple of \(1/9\) by the parity condition. Put \(R=\delta^2 V\).
Then
\[
     S/\theta=R^3+\beta\delta^4 R+\delta^6,\qquad
     Z^6=1-4/(S/\theta)^3.
\]
On the central component \(Z^6=1-4/R^9\) the map reduces to a
constant by the degree-three inertia argument above, necessarily
\(O\) by (1). This model is smooth away from \(R=0\), using
\(1/R\) at infinity. At \(R=0\) there are three geometric points
with \(R\) of order two and \(Z\) of order minus three.

On the \(V\)-scale there are three components with elliptic reduction.
In the completion there, use
\[
      \xi=C\delta^{-3} Z^{-1}
                      (1-\delta^{18}g(V)^3/4)^{1/6},\qquad C^6=-4.
\]
Taking the sixth root near 1 and choosing \(C\) up to sign for
the given component gives \(\xi^2=V^3+\beta V+1\). These
equations give smooth charts everywhere on the finite part,
including at \(\xi=0\), since \(p\ge7\). At each node take
\(rt=\delta\) and
\[
  R=r^2,\quad V=t^{-2},\quad
  L(t)=1+\beta t^4+t^6,\quad
  \xi=t^{-3}L(t)^{1/2},\quad
  Z=C r^{-3} L(t)^{-1/2}
             (1-r^{18}L(t)^3/4)^{1/6}.                      \tag{6}
\]
These satisfy the exact equations and give the stated local
parameters on reduction. Changing \(C,r,t\) simultaneously to
their negatives gives the other choice of sign for the chart.

Take the component giving nonconstant reduction. Choose
\(4\alpha^3=1\). On it the reduced map equals
\([m](\alpha V,\xi)\) for some nonzero \(m\in\mathbb Z[\omega]\),
since it sends the point at infinity to \(O\). On the other
components take the translates of this description by (1).
For a reference map in the completion on the finite part set
\[
     V'=V/(1+\beta V)^{1/3},\quad
     \xi'=\xi/(1+\beta V)^{1/2},\quad
     F_0=[m](\alpha V',\xi').
\]
This is exact since \((\xi')^2=(V')^3+1\). Use (3) with
\(F=\Phi\), dividing both logarithms by the same scalar \(m\).
Use the same division on the other components and take the
corresponding \(D_\zeta F_0\). In particular, the central
logarithm transforms by \(\zeta\), and the other logarithms
are negated under \(Z\mapsto-Z\) on their own components.
In (6) set \(\tau=t(1+\beta/t^2)^{1/6}\). The reference
logarithm after division by \(m\) is
\[
   D=\sum_{j\ge0}d_j\tau^{6j+1},\qquad
   d_j=\frac{-2\alpha}{6j+1}\binom{-1/2}{j},                 \tag{7}
\]
from integrating \(-2\alpha\,d\tau/(1+\tau^6)^{1/2}\).

We describe the lowest orders of (7) for coefficient comparison.
Use the convention \(v(0)=+\infty\). For a term using
\(\beta^k\), \(k\ge1\), the coefficient of
\(t^{6j+1-2k}\) has valuation at least
\[
                 k v(\beta)-v_p(k).
\]
Indeed the binomial expansion cancels \(6j+1\) with
\(\binom{(6j+1)/6}{k}=\frac{6j+1}{6k}
                         \binom{(6j+1)/6-1}{k-1}\).
This bound is strictly greater than \(v(\beta)\) for \(k\ge2\)
when \(\beta\ne0\), by \(v_p(k)\le(k-1)/(p-1)\). Thus among
negative \(t\)-powers the possible first term is
\(d_0\beta/(6t)\), and all positive powers in these \(k\ge1\)
terms have order greater than \(v(\delta)\) after multiplication
by the corresponding power of \(\delta\).

For \(k=0\), the \(j=0\) term is \(d_0t\), of order
\(v(\delta)\) on the central side. For \(j\ge2\),
\(v_p(6j+1)<2j/3\), as seen directly for \(j=2,3\) and from
\(6j+1<7^{2j/3}\) for \(j\ge4\). Thus these terms have
strictly higher order. The same holds for \(j=1\) except when
\(p=7,\ v(\delta)=1/9\). In that case subtract
\[
                      (d_1/C)\delta^7 Z/R^2
\]
from the central logarithm and from the right side of (3). This
is regular away from the nodes on the central chart and transforms
by \(\zeta\). The formerly exceptional term is replaced by
\[
  d_1 t^7\left[1-L(t)^{-1/2}
             (1-r^{18}L(t)^3/4)^{1/6}\right].
\]
Terms involving \(r^{18}\) have coefficient valuation at least
\(18v(\delta)-1>v(\delta)\) on setting \(r=\delta/t\).
The rest have positive powers, with central order at least
\(\min(11v(\delta)+v(\beta),13v(\delta))-1>v(\delta)\).
The same subtraction works on the other branches by (1).

Let \(l=\min(v(\delta),v(\beta))\). All logarithms, with the
indicated possible subtraction, have valuation at least \(l\).
Otherwise comparing at their minimum gives regular functions,
necessarily zero by (1) on the central component and by negation
on each elliptic component. If \(v(\beta)<v(\delta)\), reduction
at order \(l\) now prescribes a function with precisely a single
simple pole at the point at infinity of an elliptic curve, which
would be a degree-one map to a projective line. Otherwise the
central function has a simple pole at each of the three points
of \(R=0\) and no other poles. By (1) it is \(Z h(R)\) for
a rational function \(h\). A pole of \(h\) away from zero would
give a pole of the product, including at the zeros of \(Z\)
where the ramification index is six. Thus \(h\) is a polynomial
in \(1/R\). Every nonzero such product has pole order at least
three at the points above zero, again impossible.

Both reductions are excluded, finishing the proof.
