# Zero constant term in a variable-level coordinate of degree at most two

**Theorem on paper.** There are no \(a,b\in\mathbf Q_{37}\) and
\(x,y\in\mathbf Q_{37}(T)\) satisfying
\[
         x^3+y^3+Z^3=T,\qquad Z=T(b+aT).                         \tag{1}
\]
The hypothesis concerns an identity as the **level** varies. It excludes
one way to produce a rational pair and one integral coordinate uniformly.
Indeed for rational coefficients one could evaluate at \(T=nu^3\) and
divide the three coordinates by \(u\). Then \(Z(nu^3)/u\) would be integral
for every integral \(n\) and all nonzero \(u\) sufficiently divisible.
There is no conclusion about the solubility of an individual level.

The [tame reduction test](Dec26GUTame.md) covers many polynomial
coordinates at three. Here we use ordinary reduction at 37 and the
[comparison of logarithms at a node](Dec29AGIPairThree.md), allowing
coefficients of arbitrary valuations. Lean checks the
[finite-field certificate](Dec30IXCartier.lean) and
[chart identities and point count](Dec30IXCharts.lean). The
specialization, geometry and comparison arguments are on paper.

## Normalization

Let \(p=37,\ v(p)=1\), and choose a primitive cube root \(\omega\)
in \(\mathbf Q_p\). Take \(E:X^3+Y^3=1\) with origin \(O=[1:-1:0]\),
good reduction, and \(D(X,Y)=(X/\omega,Y/\omega)\). Its action
on the invariant differential \(dX/Y^2\) is multiplication by
\(\omega\). Its three fixed points are flexes at infinity.

If \(a=b=0\), divide by \(w\) on \(w^3=T\). This gives a nonconstant map
from a rational curve to \(E\), impossible. Otherwise take
\(h=\max(-v(a)/5,-v(b)/2)\) omitting zero coefficients and put
\(\lambda=p^h\). Substitute \(\lambda^3 T\) in (1) and divide the
coordinates by \(\lambda\). The new coefficients \(A=a\lambda^5\),
\(B=b\lambda^2\) are integral with at least one a unit in a totally
ramified extension \(K\) with residue field \(\mathbf F_p\).
If both are units then \(h\) is an integer.

Take the smooth projective curve with function field
\[
                w^3=f(T)=T-T^3(B+AT)^3.
\]
It is geometrically connected by the simple zero at zero.
Dividing the new pair by \(w\) gives a nonconstant map
\(\Phi\) to \(E\). It intertwines the action \(w\mapsto\omega w\)
with \(D\). A constant map is impossible because a nonzero coordinate
of the new pair lies in \(K(T)\) whereas \(w\) does not.

## The central component

Use the Gauss valuation in \(T\). The residue curve \(C\) is the
normalization of \(\bar w^3=\bar f(T)\), geometrically connected
for the same reason. The specialization of \(\Phi\) at its generic
point exists by properness and is defined over \(\mathbf F_p\).
Suppose this specialization is nonconstant. Extract common
\(p\)-th roots of both coordinates in the residue function field
until the map is separable. Each extraction divides the degree by
\(p\) and preserves the equation and equivariance since the
constants in them belong to \(\mathbf F_p\).

The pullback of \(dX/Y^2\) is nonzero and regular. Its character under
\(\bar w\mapsto\omega\bar w\) gives the shape
\(Q(T)dT/\bar w^2\). The coefficient \(Q\) is a polynomial. Indeed
at each simple zero of \(\bar f\) the displayed basic differential
has order zero, and at a double zero it has order \(-2\), so \(Q\)
must even vanish there. There are no higher multiplicities, since
\[
 (1-T^2(B+AT)^3)'=-T(B+AT)^2(2B+5AT).
\]
In this section \(A,B\) denote residues. At infinity the degree bound is
\(\deg Q\le2\) for \(A\ne0\), and \(\deg Q\le0\) for \(A=0\), by
the pole order of \(\bar w\), respectively two and one.

Here is the coefficient test directly. In the residue function field \(L\)
define the Cartier operator by
\[
  \mathcal C\left(\sum_{i=0}^{p-1} b_i^p T^i\,dT\right)=b_{p-1}\,dT .
\]
This is well-defined as \([L:L^p]=p\) by comparing degrees over
\(\mathbf F_p(T^p)\), and \(T\notin L^p\) by separability. It
annihilates exact differentials. The rule
\(z\mapsto\mathcal C(z^{p-1}dz)\) is a derivation. The product rule
is immediate. For addition the mixed part before applying
\(\mathcal C\) is the differential of the reduction of the integral
polynomial \(((z_1+z_2)^p-z_1^p-z_2^p)/p\).
Since this derivation takes \(T\) to \(dT\), it is \(d\).
Consequently, using \(Y^3=1-X^3\) on the pulled back coordinates,
\[
 \mathcal C(dX/Y^2)=
 \frac1{Y^2}\mathcal C((1-X^3)^{24}dX)=
 {24\choose12}\frac{dX}{Y^2}=11\frac{dX}{Y^2}.
\]
In fact only exponent 36 survives among the powers of \(X\).
On \(Q(T)dT/\bar w^2\) one similarly extracts coefficients
of \(Q\bar f^{24}\) at \(37(i+1)-1\), for \(0\le i\le2\) in degree six
and only \(i=0\) in degree three.

For \(A=0\) the scalar \([T^{36}]\bar f^{24}\) is never 11. Otherwise
rescale by a residue unit \(u\), which replaces \((A,B)\) by
\((Au^5,Bu^2)\). Take \(u=B^2/A\) if \(B\ne0\), and \(u=A^7\)
if \(B=0\). After this change \(A=B^2\) or \((A,B)=(1,0)\).
The [Lean certificate](Dec30IXCartier.lean) proves the scalar test
and that
\[
 \left([T^{37(i+1)-1-j}]\bar f^{24}\right)_{0\le i,j\le2}
\]
has no 11-eigenvector in all these cases. It tests the entire
three-dimensional space, so no adjustment is needed for a double
root. This contradicts nonzero pullback. Thus the specialization
on \(C\) is constant and fixed by \(D\).

## Comparing the components

Replace \(\Phi\) by \(F=[3]\Phi\), still nonconstant, with central
specialization \(O\). We work after finite extensions, over the
valuation ring \(\mathcal O\), allowing further extensions as needed.
All the local charts below have completed rings
\(\mathcal O[[z]]\) or \(\mathcal O[[q,t]]/(qt-\gamma)\) with
\(v(\gamma)>0\). The map to \(E\) extends on them. As explained
in [the local comparison](Dec29AGIPairThree.md), resolving the
second ring introduces only rational curves. On regular surfaces
one can resolve the map by point blowups
([Stacks, Lemma 0C5H](https://stacks.math.columbia.edu/tag/0C5H)).
The exceptional curves all contract on mapping to \(E\), so the
map descends by normality and proper quasi-finiteness of its graph.

We recall the needed logarithm comparison to specify how orders
are measured. On the central component use \(H=\log F\), defined
using the invariant differential \(dX/Y^2\) and completed at the
component valuation. On a second component use
\(J=\log(F-F_0)\), where the reference map \(F_0\) is given below
and agrees with the specialization there. Each logarithm has a
valuation, possibly infinite, and upon scaling to order zero gives
a rational function on the corresponding complete residue curve.
Its reduction is regular at each smooth point with the indicated
chart on which the reference map is defined and the reduction of
the difference is \(O\). The formal parameter there belongs to
\(\pi\mathcal O[[z]]\) for a uniformizer \(\pi\), and the degree
\(i\) logarithm coefficient has denominator dividing \(i\).
The valuation of \(H\) is finite, since a point of zero logarithm
in the formal group is torsion. Indeed repeated multiplication by
\(p\) increases parameter valuation until the linear term dominates
the logarithm. A torsion-valued map is constant.

At a node, \(q\) is a parameter on the central side and \(t\)
on the other. The Laurent coefficients of \(H(q),J(t)\) are
bounded below in valuation by the respective component valuations.
They satisfy
\[
                    H(q)-J(t)=\log F_0,\qquad qt=\gamma           \tag{2}
\]
on an annulus \(0<v(t)<\eta\). For this statement one may use
the proof in [the local comparison](Dec29AGIPairThree.md). In
our cases the reference parameter is an integral power series
vanishing at zero, in \(t\) or in \(t(1+\beta/t)^{5/3}\) for
\(v(\beta)>0\). This latter substitution has integral Laurent
coefficients with negative degrees decaying at least linearly
in valuation by binomial expansion, just as for the substitution
there. More explicitly the parameter of \(F\) at the node lies
in \((\pi,t)\). On putting \(q=\gamma/t\), its Laurent series
and that of the reference parameter reduce to the same series
in \(t k[[t]]\), for residue field \(k\). The formal difference
has all coefficients divisible by \(\pi\), with a linear bound
on the negative tail from any sufficiently small positive weight
on \(t\). Its logarithm therefore gives the same coefficients on
the annulus as in the completed field at the second component.
For \(H\) use \(t=\gamma/q\) on the central side. Additivity on
the annulus gives (2), including its constant term.

Let \(l\) be the minimum valuation of \(H,J\), taking just \(H\)
if there is no other component. At order \(l\) only the reference
can contribute principal parts at the nodes. For \(k>0\), the
coefficient of \(q^{-k}\) in \(H\) is \(\gamma^k\) times the
coefficient of \(t^k\) in \(J+\log F_0\). Similarly the coefficient
of \(t^{-k}\) in \(J\) is \(\gamma^k\) times the coefficient of
\(q^k\) in \(H\) minus that of \(t^{-k}\) in \(\log F_0\).
If no principal parts occur then the reductions of both logarithms
at order \(l\) are constants. But both logarithms transform by
\(\omega\), since our references intertwine the two actions.
These constants are therefore zero, contradicting the minimum.
The same argument handles a single component if all points are
smooth in our charts.

For the references, the geometric endomorphisms of the special \(E\)
are exactly \(\mathbf Z[\omega]\) acting via \(D\), hence all lift.
Indeed the [affine count](Dec30IXCharts.lean) is 24, giving trace
\(38-27=11\). Thus the reduction is ordinary. Over each finite
extension the endomorphism ring is an imaginary quadratic order
([Sutherland, Lecture 14, Theorems 14.3, 14.6, 14.8](https://math.mit.edu/classes/18.783/2019/LectureNotes14.pdf#page=3)),
already containing the maximal order \(\mathbf Z[D]\). All
geometric endomorphisms occur over finite extensions. In both
cases below the second component is identified equivariantly
with \(E\). The specialization of \(\Phi\) there is a homomorphism
up to translation, and the translation is fixed by \(D\). Thus
\(F\) specializes to multiplication by \(m\in3\mathbf Z[\omega]\)
under this identification. If \(m=0\) use \(F_0=O\) and the
minimum argument above. We may assume \(m\ne0\). With our choice
of \(D\), the action on the logarithm is multiplication by the
scalar \(m\), whose valuation is allowed to be arbitrarily high.

## A pair of roots with the same reduction

Suppose \(A\) is a unit. Infinity is smooth in the coordinates
\(1/T,w/T^2\), since the leading coefficient is a unit.
All finite points likewise have smooth charts except possibly
above the single double root of \(\bar f\). In that case both
\(A,B\) are units, so \(K=\mathbf Q_p\). Factor
\[
            f(T)=((T-c)^2-d)L(T)
\]
by Hensel lifting the relatively prime quadratic and remaining
factors. Then \(c,d\) are integral, \(v(d)>0\), and \(L(c)\)
is a unit. Locally write \(r=T-c,\ U=w/L(T)^{1/3}\), taking
an analytic cube root of a unit after extending residues. If
\(d=0\), the normalization has the smooth chart \(r=q^3,U=q^2\).
This and the case of no double root are covered by the
single-component argument.

Otherwise take \(\delta^6=d\), so \(v(\delta)\ge1/6\).
The second component has
\[
         V=U/\delta^2,\quad R=r/\delta^3,\qquad V^3=R^2-1 .
\]
These give smooth charts at all its affine points. At infinity
take the node
\[
       qt=\delta,\quad U=q^2,\quad r=q^3\sqrt{1+t^6}.
\]
On the central side \(q\) is a parameter on the normalization,
and on the second side \(V=t^{-2},\ R=t^{-3}\sqrt{1+t^6}\).
The actions are \(U,V\mapsto\omega U,\omega V\), with
\(q\mapsto\omega^2q,\ t\mapsto\omega t\).
Choose units \(2\kappa^3=-1,\ 6\kappa\rho^2=1\), after extending.
The reference \(F_0\) is \([m]\) times the isomorphism
\[
         (X,Y)=((\kappa+\rho R)/V,(\kappa-\rho R)/V).
\]
It sends infinity to \(O\) and pulls \(dX/Y^2\) back to
\(dV/(2\rho R)=-dt/(\rho\sqrt{1+t^6})\), before applying \([m]\).
Therefore
\[
       \log F_0=-\frac m\rho\sum_{j\ge0}
                 {-1/2\choose j}\frac{t^{6j+1}}{6j+1}.
\]
The leading principal part transferred to the central side has
order \(l_0=v(m)+v(\delta)\), with nonzero simple pole, and every
subsequent term has higher order because
\(v_p(k)\le(k-1)/(p-1)\) for \(k\ge1\). The minimum \(l\)
cannot be smaller by regularity, or larger by (2). At equality
the central reduction of \(H\) would have just one simple pole.
That is impossible on the positive-genus central normalization
(genus three by the five branch points).

## Three attachments at infinity

It remains to treat \(A\) a nonunit, \(B\) a unit. The central
curve is \(\bar w^3=T-\bar B^3 T^3\), smooth over the finite
line. For \(A=0\) the chart \(1/T,w/T\) likewise gives good
reduction at infinity, so suppose \(A\ne0\).
Take \(\delta^3=-A/B\). Since \(K\) has ramification degree at
most two, \(v(\delta)\ge1/6\). Set
\[
     s=1/T,\quad q=s-\delta^3,\quad Z=Bq/s^2,\quad R=w/Z,
     \qquad qt=\delta^5.
\]
There are three nodes. Indeed
\[
  B^3(1+R^3)=\frac{(q+\delta^3)^5}{q^3}
     =q^2+5\delta^3 q+10\delta^6+
             10\delta^4 t+5\delta^2 t^2+t^3 .
\]
For each \(\zeta^3=1\) take the analytic solution reducing
at the node to \(R=-\zeta\). On the central side these
are exactly the three points at infinity, each with parameter
\(q\). The second component is seen in the coordinates
\[
  U=\delta Z,\quad W=\delta w,\quad D_0=\delta^3T,\qquad
  U^3+W^3=D_0,\qquad \delta^2 U=B D_0(1-D_0).
\]
The branch \(D_0\equiv1\) is smooth at all its affine points
and has the indicated component valuation (Gauss in \(U\)).
There use \(U'=U/D_0^{1/3}\), \(W'=W/D_0^{1/3}\), with cube
root congruent to one. This yields \(U'^3+W'^3=1\). On the
overlap \(0<v(t)<2v(\delta)\),
\[
  D_0=(1+\delta^2/t)^{-1},\qquad
  z=1/U'=\frac{t}{B}(1+\delta^2/t)^{5/3},\qquad W'/U'=R .
\]
Thus \(t\) reduces to a parameter at each of the three points
at infinity of the second curve, and these are all the remaining
points to check.

Use \([m]\) times the equivariant isomorphism
\[
           (X,Y)=(-U'/W',1/W')=(-1/R,z/R)
\]
as \(F_0\). At \(z=0,\ R=-\zeta\), the image before applying
\([m]\) is a flex killed by \([3]\). The pullback differential
before applying \([m]\) is \(dz/R^2\). Hence
\[
    \log F_0=m\zeta\sum_{j\ge0}(-1)^j{-2/3\choose j}
                                \frac{z^{3j+1}}{3j+1}.
\]
Put \(b_0=v(\delta)\) and \(l_0=v(m)+2b_0\). A term of
the \(k=3j+1\) summand at exponent \(t^{k-i}\), \(i\ge0\),
has valuation at least \(v(m)+2ib_0-v_p(k)\).
For \(i<k\), transfer to the central principal part adds
\(5(k-i)b_0\). For \(i>k\) the coefficient directly
controls the second principal part. Both bounds are strictly
above \(l_0\), by \(b_0\ge1/6\) and \(v_p(k)\le(k-1)/36\).
For \(i=k\) the same strict inequality holds except at \(k=1\).
Consequently at each node the constant coefficient has leading
term
\[
                    \frac{5m\zeta}{3B}\delta^2
\]
of order exactly \(l_0\). Equation (2) prevents \(l>l_0\), but
\(l\le l_0\) supplies no principal part on either component
and contradicts the minimum argument. This completes the proof.
