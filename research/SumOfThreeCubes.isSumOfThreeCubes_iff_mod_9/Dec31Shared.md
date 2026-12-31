# Two rows with a common coordinate

This is a paper argument for the general signed three-cubes
problem. It uses [PowerBits](Dec30SCritPowerBits.md) and the
recovery lemmas of [One](Dec30SCritOne.md). In particular it
depends on the dynamical arguments in [Joint](Dec30SCritJoint.md).
There is no combined Lean verification.

Write \(F(X)=\sum X_i^3,\ J(X)=(X_i^2)_i\), and fix a signed
integer \(n\). A row specifies \(U_p\in\mathbb Z_p^3\) of level
\(F(U_p)=n\) at every prime. Use \(M(q)\) for the minimum maximum
norm of an integer triple of level \(n\bmod q^2\) reducing to the
specified points modulo \(q\). Such triples exist by CRT at the
squared prime powers.

**Criterion.** The integer \(n\) is a sum of three signed
integer cubes if and only if there are two rows with

1. the same first coordinate at each prime, as a full local value,
2. \(\min_i M_i(q)\ll q^{4/3}\) and \(\max_i M_i(q)\ll q^{2-\delta}\)
   for every positive integer \(q\), for some \(\delta>0\),
3. \(M_i(p^e)=o(p^{3e/2})\) as \(e\to\infty\) for both rows at
   all but finitely many primes \(p\). The rate may depend on \(p\).

No equality of the other two coordinates is required. A constant
pair proves necessity. See [the finite-precision version](Dec31Digits.md)
for another choice of hypotheses and a variant avoiding dynamics.

Here is more information on a possible failure under just 1 and 2.
Assume \(n\) has no representation. Then \(n\) is a nonzero
noncube. There must be two fixed rational points \(P_i\) of
level \(n\) with distinct first coordinates and coprime reduced
denominators, both denominators greater than one, such that
\[
 \begin{split}
              J(P_i)\cdot U_{i,p}&=n\qquad(i=1,2),\\
            U_{1,p}=P_1\quad&\text{or}\quad U_{2,p}=P_2
 \end{split}                                                     \tag{1}
\]
at every prime. Consider the two lines
\[
           X_1=(P_{3-i})_1,\qquad J(P_i)\cdot X=n .
\]
Restrict \(F-n\) to each line. One restriction has an irreducible
cubic factor with Galois group \(S_3\), and the other has an
irreducible quadratic factor whose field is the quadratic subfield
of the splitting field of that cubic. At primes acting by a
3-cycle the row of the quadratic must have
\(\limsup_e M_i(p^e)p^{-3e/2}>0\), up to finitely many exclusions.

## A first center with many matches

The following construction uses only condition 2.
All heights here are reduced rational heights, and precision
at \(r\) is \(\nu_r(\cdot)\log r\), taking the minimum over
entries. Use the maximum of the logarithms of the heights
of finitely many entries as their log height. Boundedly many
field operations cost at most a bounded multiple of one plus
the starting log height. The same bound applies to the log
height of any rational root of a nonzero polynomial of bounded
degree, by clearing denominators.

For each large integer \(T\), we will find an index \(i\) and a
rational point \(P\) of level \(n\), of log height \(O(T^{10})\),
such that
\[
      U_{i,\ell}\equiv P\bmod\ell
        \quad\text{on a set of primes }\ell\le e^T
        \text{ of product }G,\qquad \log G\gg e^T .              \tag{2}
\]
Only primes at which \(P\) is integral are counted.

For every prime \(\ell\le e^T\) and every \(d=2,\ldots,10\),
take \(B=\ell^e\) with \(T^d\le s=\log B<T^d+\log\ell\).
From [(7) of PowerBits](Dec30SCritPowerBits.md#eliminating-a-row-by-a-single-multiplier)
take one row and one integral equation \(w\cdot X=a\).
By [(3)–(4) of One](Dec30SCritOne.md#a-stable-set-of-rational-equations),
\[
 \begin{gathered}
      0<\|w\|\le e^{0.7s},\qquad |a|\le e^{3s},\\
      \operatorname{ord}_\ell(w\cdot U_{i,\ell}-a)\ge2s,\\
      w\cdot U_{i,p}\equiv a\bmod p^f
                  \quad(p^f\le e^{cs},\ p\text{ any prime}),\\
       w\equiv m\,J(U_{i,\ell})\bmod B
                         \quad(\ell\nmid 3n) .                  \tag{3}
 \end{gathered}
\]
Here \(c>0\) is fixed and \(m\in\mathbb Z_\ell\).
Only the primes outside \(3n\) will be used for (2).

In each row take the cumulative span over the rationals of
the augmented equations from all those primes, in order of \(d\).
Every prefix projects injectively to its normals. Indeed a
failure would give a nonzero minor of order at most four, of
log size \(O(T^{10})\), vanishing modulo every prime through
\(e^T\), since each system is consistent there by (3). This
contradicts the [elementary prime count](Dec30BAInert.md).
The sum of the ranks is at most six. Choose consecutive \(d,d+1\)
with no increase. Set \(t=T^d\), and in each row choose a basis
through \(d\) of log height \(O(t)\).

Take a prime \(\ell\) and its row at \(d+1\). There are two
important pieces of information in the same residue field.
The point \(U_{i,\ell}\bmod\ell\) solves the low basis equations.
Also \(J(U_{i,\ell})\bmod\ell\) lies in the span of the low
normals, except at primes dividing a fixed nonzero basis minor
for that row. Indeed \(\nu_\ell(m)\log\ell\le0.7s\), so we can
divide the last congruence in (3) by that power of \(\ell\)
and retain at least one digit. The divided vector still belongs
to the rational span, which reduces into the desired span
at all primes away from that minor.

At least one row is used for primes of total log weight
\(\gg e^T\). For this row a bounded number of nonzero rationals
of log height \(O(t)\) may be kept nonzero and integral modulo
the primes by discarding log weight \(O(t)\). This convention
applies also to the minors just mentioned. We now find a single
rational point reducing to the prescribed point on this set.

* In rank three, solve the low equations. The level equation
  holds exactly by reduction at all the retained primes.
* In rank two, write the intersection line as \(B_0+zN\)
  with one coordinate \(z\). Its coefficients have log height
  \(O(t)\). The polynomial \(f(z)=F(B_0+zN)-n\) is nonzero by
  [the no-line argument](Dec30SCritDensity.md#the-center-and-the-pole).
  At each retained prime there is a root with \(f'=0\) by the
  gradient information. A nonzero constant polynomial is
  excluded by log weight. If \(f\) were squarefree, a nonzero
  resultant of log height \(O(t)\) would vanish at those primes.
  Thus there is a repeated root, necessarily rational and unique
  among repeated roots by degree at most three. Outside primes
  dividing the leading coefficient, denominators, 6 or the
  difference from a possible simple root, it is the only
  repeated root modulo the prime.
* In rank one write the equation as \(v\cdot X=a\).
  Since \(J(U)\cdot U=n\), the gradient information gives
  \(a\ne0\) and \(U_j^2=n v_j/a\bmod\ell\) for each coordinate.
  The [rank-one calculation](Dec30SCritSparse.md#recovering-one-rational-point-from-bounded-data)
  applies here. More explicitly put \(b_j=n v_j/a\). The
  product of \(n-\sum_j\pm b_j\sqrt{b_j}\) over all signs is
  rational of log height \(O(t)\) and reduces to zero at
  all retained primes. Hence there is a point of level \(n\)
  with these squares. Two different sign choices giving different
  triples would force two nonzero cubes to cancel and a third
  square to have cube \(n^2\), impossible over \(\mathbb Q\)
  for the rational square at a noncube. Thus the point is
  unique and fixed by Galois. Reduce it modulo each prime and
  discard primes where any nonvanishing sign discrepancy
  disappears. This gives exactly the prescribed points.

This proves (2). In all three cases the points have log height
\(O(t)\). The use of many prime towers allows this first step
without any common full local point.

## Finding the other center

For a rational point \(R=A/D\) of level \(n\) in reduced form,
write \(H_R\) for the affine equation \(J(A)\cdot X=nD^2\).
If the row matches \(R\) modulo a product \(G\) and the log
height of \(R\) is \(o(\log G)\), then \(H_R\) holds on the
row modulo all prime powers of log size at most \(c_1\log G\)
for some fixed \(c_1>0\). This is
[the subquadratic amplification](Dec30SCritOne.md#precision-and-height)
by testing \(G h\). Thus \(H_P\) holds in row \(i\) for all
prime powers of log size \(\le c_2 e^T\).

Write \(j=3-i\) and choose the least denominator prime \(r\)
of \(P\). It exists since there is no integral solution. We
claim that for some \(t\) with \(T^{20}\le t\le T^{30}\)
there is a rational point \(Q\) of level \(n\) such that
\[
        \log\operatorname{ht}(Q)=O(t),\qquad
        \operatorname{ord}_r(U_{j,r}-Q)\gg t T^{1/3}.             \tag{4}
\]
Use all exponents of \(r\) with
\(T^{20}\le s=e\log r\le T^{30}\), with the observations
of [One](Dec30SCritOne.md#a-stable-set-of-rational-equations).
Adjoin \(H_P\) to row \(i\) alone. All the span arguments there
apply with lower scale \(T^{20}\) and scale ratio \(T\),
since \(\log r=O(T^{10})\). Choose an interval from \(t\)
to \(tT\) with both spans unchanged, and take the upper
observations \(tT^{1/3}\le s\le tT^{2/3}\).

We spell out a useful consequence of the low basis method.
Suppose \(R\) is the point from (2), or is a fixed rational
point which equals the row's local value at some fixed prime.
If an upper observation belongs to this row with an adjoined
tangent \(H_R\), with \(R\) of log height \(o(t)\), and the
tangent equation is valid to local precision \(\gg tT\) and
on the small moduli used to form the basis, it forces
\[
                \operatorname{ord}_r(U_{i,r}-R)\gg s             \tag{5}
\]
for that row (using \(i\) for its index). In particular \(r\)
cannot be a pole of \(R\). This assertion also applies away
from denominator primes.

Indeed the [calculation at a pole in One](Dec30SCritOne.md#second-use-at-a-pole)
works until its final contradiction, with the following
details for nonpoles. In rank one \(w\) is parallel to \(J(R)\),
so \(J(U_{i,r})\) is proportional to \(J(R)\) to precision
\(\gg s\), using the congruence with the primitive gradient
and the bound on \(w\) as in (6) of One. In any rank the same
conclusion holds when \(w\) is parallel to \(J(R)\). Recovery
fact 1 there, with \(v=J(R)\) and the test point \(R\), gives
(5), by its uniqueness argument for the squares of the
coordinates. Otherwise in rank two the other low equation
evaluates correctly at \(U_{i,r}\) to precision \(\gg s\)
by solving for its value using \(w\) and \(H_R\).
The coefficient of this second equation in \(w\) has log
valuation at most \(0.7s+O(t)\), and the first coefficient
has log valuation at least \(-O(t)\). Thus recovery fact 2
applies exactly as in One. In rank three use (8) there.
The result in either rank is a rational point \(R'\) of level
\(n\), of log height \(O(t)\), on \(H_R\) and close to the row
at precision \(\gg s\). Amplify at a power of \(r\) to get
\(H_{R'}\) in this row. When \(R=P\), reducing on the primes
of (2) now gives \(J(R')\cdot R=n\) by log weight.
The same conclusion holds when \(R\) is a fixed point known to
equal this row's local value at one prime, by reduction at a
sufficiently high power of that prime. **These are the two
match hypotheses under which we use (5).** For the second,
we take at least \(c_3 s\) log precision and subtract \(O(t)\)
for denominators. In both uses \(R\) and \(R'\) are mutually
tangent, hence equal. Indeed if distinct, \(F-n\) on their
line would have two double roots and the rational line would
lie in the cubic.

In our application, \(R=P\) and \(r\) is its pole. So every
observation in the upper interval belongs to row \(j\).
Now apply [the argument at the common prime in One](Dec30SCritOne.md#first-use-at-the-common-prime)
to that interval alone. All its exponents use the very same
local point of row \(j\). In rank two either some neighboring
normals are independent or they all have one direction.
In the latter case the first vector has log height
\(O(tT^{1/3})\), so we clarify the height bound in (4).
Use this height and obtain precision
\(\gg tT^{2/3}\), replacing \(t\) in (4) by \(tT^{1/3}\),
and allowing \(t\le T^{30}\) from now on.
In rank one, rank three or the independent case (4) already
holds with the original \(t\). Consequently \(H_Q\) holds
in row \(j\) modulo every prime power of log size at most
\(c_4tT^{1/3}\), by amplification.

## Stabilization with one common coordinate

At each \(T\), attach \(P\) to row \(i\) and \(Q\) to row \(j\).
Compare the choices at \(T\) and \(T+1\) in each row. If at least
one choice is a point of type (2), the choices in that row are
equal. In fact apply the tangent equation for the other choice
on the primes in (2). These have log size at most \(T+1\),
and their product has log size \(\gg e^T\), whereas all the
points have log heights \(O(T^{30})\). This proves one contact.
If both points are of type (2) interchange them. If the other
point is of type (4), use the tangent equation of the first
at the prime of (4) to precision \(\gg tT^{1/3}\). This gives
the reverse contact since the joint log height is \(O(t)\).
Hence equality follows.

It remains to compare two choices \(Q,Q'\) of type (4) in
the same row \(j\). The other row then has the same \(P\)
at the two times, and we have selected the very same prime
\(r\) in (4). Put \(\alpha=P_1\), writing 1 here for a
coordinate. At each prime of (2) the point of row \(j\)
satisfies the following three equations modulo that prime
after denominators are cleared,
\[
                   X_1=\alpha,\qquad H_Q,\qquad H_{Q'}.          \tag{6}
\]
This uses just the common coordinate. Inconsistency over
the rationals would give a nonzero minor of log size
\(O(T^{30})\) vanishing at all these primes away from
pivots of the same log size. This contradicts (2).

If the three equations have rank three, the unique rational
solution \(R\) has level \(n\) and matches row \(j\) on the
primes of (2) apart from log weight \(O(T^{30})\). This gives
a new match of type (2) with log height \(O(T^{30})\).
To compare it to \(Q,Q'\), one needs to respect their
possibly different scales. Take \(Q'\) to have the larger
parameter \(t'\). The log height of \(R\) is \(O(t')\).
Its tangent, valid up to log precision \(\gg e^T\), therefore
gives \(R=Q'\) by the reverse contact argument at \(r\).
Now \(R\) and \(Q\) are both close to row \(j\) at \(r\),
but a direct height comparison there might be insufficient.
Instead use the shared coordinate as follows.

At the pole \(r\) of \(P\), the first coordinate of row \(i\)
is then close to \(\alpha=R_1=Q'_1\) to precision
\(\gg t'T^{1/3}\). It also satisfies \(H_P\) to precision
\(\gg e^T\). The line \(H_P,\ X_1=\alpha\) passes through \(P\)
and is tangent to the cubic there. It is a line since the
other two coordinates of \(P\) cannot both vanish. The
restriction of \(F-n\) has a double root there and degree
at most three, is nonzero, and hence splits over the rationals.
An integral local point solving these equations to the stated
precision must be close to a rational root \(R_0\) to precision
\(\gg t'T^{1/3}\). Indeed solve the linear equations leaving a
free coordinate, at cost \(O(T^{10})\) in precision, factor
the polynomial and use its degree. All root log heights are
\(O(T^{10})\). A constant nonzero restriction would already
contradict the precision. Amplification at \(r\) gives \(H_{R_0}\)
on the primes of (2), whence \(J(R_0)\cdot P=n\). This forces
\(R_0=P\), impossible at a pole. Thus rank three cannot occur.

The remaining possibility in (6) is rank two. Both tangents cut
the very same line on \(X_1=\alpha\). In particular, writing
\(Q=(x,y,z)\), \(Q'=(x',y',z')\),
\[
           ((y')^2,(z')^2,n-\alpha(x')^2)
                     =u^2(y^2,z^2,n-\alpha x^2)
\]
for some nonzero rational \(u\), by choosing a nonzero one
of \(y,z\). Thus \(y'=\pm uy,\ z'=\pm uz\), and
\[
             (x')^3+K u^3=n,\qquad
                 \alpha(x')^2+L u^2=n,\quad
       K=\pm y^3\pm z^3,\qquad L=n-\alpha x^2 .                    \tag{7}
\]
The sign choices are fixed by the coordinates. We have \(K\ne0\) since \(n\) is a noncube.
If \(L=0\), \(n=\alpha x^2\) and the first
equation of (7) with \(u\) determined by \(x'\) still has
only finitely many possibilities since \((x')^2=n/\alpha\).
If \(L\ne0\), eliminate \(u\) to get
\[
            L^3(n-(x')^3)^2=K^2(n-\alpha(x')^2)^3 .
\]
The coefficient of \((x')^3\) in the difference is
\(-2nL^3\ne0\). Thus in all cases the log height of \(Q'\)
is \(O(1+\log\operatorname{ht}(P)+\log\operatorname{ht}(Q))\).
Interchange \(Q,Q'\) to bound both in terms of the smaller
\(t\). The two approximations at the same \(r\) now have
precision greater than the log height bound for their difference.
This proves \(Q=Q'\).

We have proved equality between adjacent choices for all
sufficiently large \(T\). Denote the resulting fixed rational
points, now indexed by row, by \(P_1,P_2\).
Both tangent equations hold at every prime by unbounded
amplification. Each \(P_i\) equals its row at some prime
if it occurs as a type (4) point infinitely often, by the
fixed choice of \(r\). For a point occurring only in (2),
use its arbitrarily large prime products directly in (5).
At any chosen prime apply the observation procedure once more,
adjoining both fixed tangents, one in each row. Formula (5)
forces one of the two equalities of (1) to arbitrary precision.
One row occurs infinitely often, giving exact equality at this
prime. This proves (1), including coprimality of denominators.

## The two fibers

In a row having a fixed tangent and a match as above, a rational
local value can only be its own center. Indeed amplification at
that prime gives the reverse contact using the other match, and
a rational line is impossible. If the centers had the same first
coordinate, take a prime at a pole of one of them. The opposite
row must be at its center there. By condition 1, the row at the
pole lies on a rational tangent line through its own center cut
out by that coordinate. Its only possible intersections are
rational by the double root, which is impossible at the pole.
This also shows that the two alternatives of (1) are disjoint.

Write \(f_i\in\mathbb Q[t]\) for \(F-n\) on the line
\(X_1=(P_{3-i})_1,\ H_{P_i}\). Neither restriction vanishes
identically. At every prime exactly one row is away from its
center. That row is at a nonrational root of \(f_i\) in
\(\mathbb Q_p\), necessarily a root of an irreducible factor
of degree two or three. Each row is away from its center at
some prime, and each \(f_i\) has degree at most three, so each
has exactly one such factor.

Take the compositum of the two splitting fields. Every element
of its Galois group must fix a root of at least one of the two
nonlinear factors. Otherwise the
[Chebotarev density theorem](https://math.mit.edu/classes/18.785/2018fa/LectureNotes28.pdf#page=7)
gives infinitely many unramified primes whose Frobenius fixes
no root of either. A root in \(\mathbb Q_p\) is fixed by the
decomposition group at the corresponding embedding, so such
primes are impossible.

If the two degrees are equal to \(d\), take a Sylow \(d\)-subgroup.
Its image on each root set has order \(d\), by transitivity and
the Sylow theorems. The two kernels are proper and cannot cover
the subgroup. This contradicts the fixed-root requirement. Thus
the degrees are two and three. If the quadratic field is outside
the splitting field of the cubic, we can combine its nonidentity
automorphism with a 3-cycle on the cubic. This is again impossible.
Hence the cubic has group \(S_3\) and the quadratic field is its
unique quadratic subfield. At each unramified prime acting by
a 3-cycle the quadratic row must be away from its center.

## Cost of a quadratic local value

Here is the elementary obstruction giving the exponent in
condition 3. For an irrational point \(U\) with coordinates
in a quadratic field embedded in \(\mathbb Q_p\), write
\(J(U)=A+\theta B\) with \(A,B\) rational vectors and \(\theta\)
a quadratic integer generating the field. We may ignore the
finitely many primes dividing denominators and other fixed
factors. There are only finitely many algebraic points in the
two line sections.

Let \(q=p^e\), and take minimum representatives \(Z_e\) in
the row. For any integral vector \(v\) on the gradient line
modulo \(q\), Taylor expansion gives
\[
                    q^2\mid3v\cdot(Z_{e+1}-Z_e).
\]
Assume \(M(q)=o(q^{3/2})\). Then for every fixed \(C\) and
large \(e\) the difference of dot products is zero for all
such \(v\) of length at most \(C\sqrt q\). Here \(p\) is fixed.

These vectors span at least the rational space of \(A,B\).
If that space has dimension one use a fixed integral generator,
omitting primes at which the scalar vanishes modulo \(p\).
Otherwise consider the lattice
\[
           (a,b)\in\mathbb Z^2,\qquad b\equiv a\theta\bmod q .
\]
It has index \(q\) and every nonzero element has length
\(\gg\sqrt q\), by taking the nonzero integral norm of
\(b-a\theta\). There is a shortest vector of length
\(O(\sqrt q)\) by pigeonhole. It is primitive in this lattice,
so extend it to a basis. The perpendicular component of the
second vector has length \(q\) divided by the length of the
first, using Euclidean length. Adjust by an integral multiple
of the first to make the other component at most half the
first length. This gives two independent vectors of length
\(O(\sqrt q)\). Their images \(aA+bB\), multiplied by a fixed
common denominator, supply the required tests.

It follows that \(A\cdot Z_e,B\cdot Z_e\) are eventually
constant. Passing to the local limit shows \(A\cdot U,B\cdot U\)
are rational. Consequently \(U\) and its distinct conjugate
are mutually tangent. The line joining them is defined over
\(\mathbb Q\), using their midpoint and the rational direction
obtained by dividing the difference by \(\theta-\bar\theta\).
This again contradicts the no-line property. The supposed
little-oh bound fails at every such prime. This proves the
criterion, since there are infinitely many primes acting
by a 3-cycle.

The open construction problem here is to satisfy the three
conditions simultaneously for all admissible levels. The
[quadratic lifts](Dec30HA.md) meet the second condition alone,
and the [one-pole construction](Dec30SCritJet.md) improves the
individual exponent but has its own exceptional mixed moduli.
