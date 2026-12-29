# A reduction restriction for every two-pole curve at a noncube prime

Let \(n\) be a nonzero integer, and suppose that \(p\ne3\) is a prime
with \(3\nmid v_p(n)\). Such a prime exists for every level other than
a cube, three times a cube or nine times a cube. Each exceptional class
already has integer solutions since \(1,3,9\) do.

Write \(F=x^3+y^3+z^3\), and let \(E:F=0\) be the projective Fermat
curve with origin \(O=(1:-1:0)\). Consider a nonconstant rational
parametrization over \(\mathbb Q\) with
\[
                    F(x(t),y(t),z(t))=n
\]
whose poles consist of two points conjugate over a quadratic field
\(K\). Write \(m\) for the maximum pole order of the three functions
at either pole and \(P,Q\) for their projective leading directions on
\(E\). Then \(T=P+Q\) is rational and \(3T=0\), by the exponent-three
Fermat theorem. Reduce the points on the smooth Fermat curve at a
place above \(p\). In the statements below lower-case \(p\) always
denotes the prime. Bars denote point reduction.

**Theorem.** Either \(\bar P=\bar Q\), or all the following assertions
hold.

* \(p\) splits in \(K\).
* There are positive integers \(d,e\), prime to three, with
  \(3\mid d+e\) and \(3\max(d,e)\le m\). The point
  \(\bar P+\bar T\) is killed by \(|d-e|\), which is prime to three,
  and is not killed by two.
* In particular \(m\ge15\). At \(m=15\) the point
  \(\bar P+\bar T\) has order four.

Thus, for example, a degree-six parametrization must have coalescing
endpoint images at **every** such prime. The result imposes no
condition on isolated integer points. It is also distinct from the
[degree bound with varying target](Dec28PoleFifteen.md). Here the
level is fixed and all pole orders are allowed.

## A local calculation

The split-pole calculation works over any complete discretely valued
field of characteristic zero with residue characteristic different
from three. Use integer-normalized valuation \(v\) and assume
\(3\nmid v(n)\). We need only equal pole orders and \(3T=0\) in this
calculation.

Choose a parameter \(u\) with poles of the parametrization at zero
and infinity. Write the coordinate vector as
\[
  X(u)=\sum_{i=-m}^m A_i u^i,\qquad
  g(a)=\min_i\{v(A_i)+ia\},
\]
where vector valuation is the minimum of its coordinate valuations
and zero has infinite valuation. This is a concave piecewise affine
function with slopes \(m\) and \(-m\) on the two ends. By the equation
\(g(a)\le v(n)/3\). At a rational weight \(a\), scale \(u\) by an
element of valuation \(a\) in a finite extension, divide \(X\) by a
scalar of valuation \(g(a)\), and reduce. Where the inequality is
strict the result is a nonzero scalar Laurent polynomial times a
fixed point on the reduced \(E\). Indeed the three leading
polynomials define a rational map from the projective line to a smooth
genus-one curve. It is constant, also in positive characteristic by
Lüroth's theorem. At a break in the strict range the two adjacent
leading directions therefore agree.

In the nonsplit case over \(\mathbb Q_p\), work in the quadratic
completion of \(K\) and use \(u=(t-a_1)/(t-a_2)\) with \(a_1,a_2\)
the two conjugate poles, after making them finite. The nontrivial
local automorphism interchanges \(u,1/u\). Thus \(g\) is even and
has maximum \(g(0)\), an integer. Since the ramification index is
at most two, \(v(n)/3\) is not integral. The strict range is the
whole line and \(\bar P=\bar Q\).

Suppose now \(\bar P\ne\bar Q\). There must be a weight of equality.
It is unique because the value \(v(n)/3\) precludes a flat interval
of equality. Write that weight as \(r/s\) in lowest terms, \(s>0\),
and its largest and smallest active exponents as \(M,-L\) with
\(M,L>0\). Both are at most \(m\). Their directions on reduction
are \(\bar P,\bar Q\), respectively, by the strict ranges on either
side. Every active exponent is congruent to \(-L\) modulo \(s\)
by integrality of the coefficient valuations.

### Why the two extreme exponents are multiples of three

Choose an ordinary coordinate pair sum nonzero at both reduced
directions. This is possible because no two pair sums can vanish at
the same point on the Fermat curve. Let \(S(u)\) denote this Laurent
polynomial before reduction. Its extreme exponents are \(m,-m\)
and its active extremes at the equality weight are \(M,-L\).
At each nonzero root \(\alpha\) of \(S\) the remaining coordinate
cubes to \(n\), so \(3\mid [K_v(\alpha):K_v]\) for the complete
coefficient field \(K_v\). Indeed \(Z^3-n\) has no root by the
valuation assumption. The \(2m\) roots counted with multiplicities
therefore occur in groups of size divisible by three, each group
having constant valuation by completeness. In particular \(3\mid m\).
The slopes of the Gauss valuation function of \(S\) are consequently
all divisible by three. Explicitly, factoring
\(S=c u^{-m}\prod_\alpha(u-\alpha)\) gives that function as
\[
              v(c)-ma+\sum_\alpha\min(a,v(\alpha)).
\]
This proves \(3\mid M,L\) without restrictions on repeated roots
or on the other breaks of \(g\).

### Passing to a smaller plane curve

Let \(A(v)\) denote the reduced leading vector at equality, with
variable \(v\). Its cube sum is a nonzero constant \(\kappa\).
Writing \(A(v)=v^{-L}B(v^s)\) gives
\[
             F(B(w))=\kappa w^e,\qquad
             k=(M+L)/s,\qquad e=3L/s,\quad d=3M/s .
\]
In particular the displayed exponents are integers, the maximum
degree of \(B\) is \(k\), and \(e+d=3k\). The two active coefficients
give
\[
 v(n)=3v(A_M)+dr=3v(A_{-L})-er .
\]
Thus \(3\nmid de\), and \(s\) is a multiple of nine because
\(sd=3M\) and \(3\mid M\). Hence \(3d\le M,\ 3e\le L\).

The plane map given by \(B\) has no basepoint, since the cube sum
has no nonzero finite zero and the two endpoint vectors are nonzero.
Its intersection divisor with \(E\), pushed forward to \(E\), is
\(d[\bar P]+e[\bar Q]\). Equivalently, the plane image curve
taken with its mapping degree cuts this divisor, by the projection
formula including any inseparable degree. A plane curve of degree
\(k\) cuts a divisor linearly equivalent to \(3k[O]\), so
\(d\bar P+e\bar Q=0\) in the group. Put \(P'=\bar P+\bar T\) and
\(Q'=\bar Q+\bar T\). Then \(Q'=-P'\) and \((d-e)P'=0\).
The integer \(d-e\) is prime to three since \(3\mid d+e,\ 3\nmid e\).
Since \(2P'\ne0\), necessarily \(|d-e|\ge4\). This proves all the
claims, including the equality case where \(\{d,e\}=\{5,1\}\).

## Families at a fixed level

There is a further consequence for constructions using elliptic
curves. Let \(B\) now be a smooth projective geometrically integral
parameter curve over \(\mathbb Q\). Suppose a family as above over
\(\mathbb Q(B)\) varies through a dense union of curves in the cubic
surface. Let \(C\) be the smooth projective curve obtained by ordering
the two poles, using a component if they already split. Its constant
field \(J\) has degree at most two. The first endpoint gives a
nonconstant map \(\phi:C\to E_J\), and the sum of the two endpoints
is again a rational flex.

To see the last statement, projecting each member to the plane and
applying the same divisor argument before reduction gives
\(3m(P+Q)=0\). The sum is defined over \(\mathbb Q(B)\), and its
torsion points on the constant elliptic curve are constant and hence
rational. For nonconstancy, choose a nonzero parameter derivation
\(\partial\) at fixed \(u\). The cross product
\[
        (u\partial_u X)\times(\partial X)
                     =h(X_1^2,X_2^2,X_3^2)
\]
has \(h\) regular off the two poles since \(F(X)=n\ne0\).
At either pole it has order at least zero by comparing the two
sides with a coordinate of maximal pole order. So \(h\) is constant
in \(u\). If the first direction is constant, the leading two
derivative vectors there are proportional and \(h=0\), contrary to
dominance in characteristic zero.

For every place of \(J\) above \(p\), take the discrete valuation at
the generic point of the smooth special fiber of \(E\). **Every**
valuation above it in the function field of \(C\) has ramification
index divisible by three. Otherwise \(v(n)\) is still prime to three
after completion and the reduced first endpoint is the generic
point of the elliptic special fiber, of infinite order. This
contradicts both alternatives of the local calculation. In
particular \(3\mid\deg\phi\), by summing ramification indices times
residue degrees in the normalization of the discrete valuation ring.

If \(B\) has even one rational point then \(C\) has geometric genus
at least two. Indeed it has a point over a number field of degree
at most two by taking a point above that parameter. Genus zero is
excluded by the nonconstant endpoint map. In genus one, use that
point as origin. The map to \(E\) is a translate of an isogeny,
so composing with the dual isogeny gives a translate of nonzero
integer multiplication on \(E\). Pull the entire family back along
this dual isogeny. At the generic point of the smooth special fiber
of \(E\), the endpoint is still nonconstant after reduction since
translation extends by properness and nonzero integer multiplication
is finite on the smooth elliptic fiber. But the constant field has
ramification index at most two, giving the same contradiction.

In particular an elliptic parameter curve with positive rational
rank and **constant quadratic pole field** cannot supply such a
family. On a rational parameter line the quadratic splitting cover
must have at least six geometric branch points by Riemann–Hurwitz.
These conclusions do not preclude variable quadratic extensions
with higher-genus splitting curves.

## Verification scope

[Lean checks](Dec29AGIEndpoint.lean) include the ordinary pair
calculation, the numerical implications of the break equations,
translation by a flex and the sharp arithmetic implication for
\(m\le15\). The valuation, intersection and family arguments above
are paper proofs.
