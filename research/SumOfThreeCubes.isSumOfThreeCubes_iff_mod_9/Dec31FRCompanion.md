# The third intersection of an aligned tangent

This note concerns class II of [Cost](Dec31FRCost.md). Its
factorization and the nonsingularity calculation for the plane
quartic are checked in Lean. The height estimate is elementary.
The counting application at the end is conditional on two external
bounds.

Put \(F(X)=\sum_i X_i^3,\ J(X)=(X_i^2)_i\), and let \(n\) be
a signed integer which is not a rational cube. Suppose
\(P=A/D,\ F(P)=n\), in primitive coordinates with \(D>1\).
Let \(N\ne0\) be primitive integral with
\[
                   J(A)\cdot N=0,\qquad D\mid A\times N .
\]
We have \(F(N)\ne0\) by the exponent-three case of Fermat's
theorem and the elementary argument in [Cost](Dec31FRCost.md#finiteness-and-explicit-hits).
For the algebra below take \(F(N)\ne0\) as given.

## A companion point

There exist integers \(c\ne0,r\) and an integral triple \(B\) with
\[
\begin{gathered}
    F(N)=cD^2,\quad F(B)=nc^3,\qquad cA-DB=rN,\\
    3J(N)\cdot B=-2rDc,\qquad 3J(B)\cdot N=r^2c .                \tag{1}
\end{gathered}
\]
In particular \(B/c\) has denominator dividing \(|F(N)|/D^2\).
If \(D\) is minimal among all positive denominators of rational
points of level \(n\), this implies \(|F(N)|\ge D^3\).

To see this write \(A=uN+DE\) with \((u,D)=1\), using a
Bézout row on \(N\) and then primitivity of \((A,D)\).
In particular \(u\ne0\). The homogeneous cubic
\[
   F(xN+yE)-ny^3=\alpha x^3+\beta x^2y+\gamma xy^2+\delta y^3
\]
has the double root \((u:D)\). If \(a,b\) are its value
and its first partial in \(x\) there, both vanish and
\[
      ub-2a=u^3\alpha-D^2(u\gamma+2D\delta),\qquad
      a-ub=D^3\delta-u^2(2u\alpha+D\beta).
\]
Thus \(\alpha=cD^2,\ \delta=du^2\) with integers \(c,d\).
Substitution gives the integral factorization
\[
              F(xN+yE)-ny^3=(Dx-uy)^2(cx+dy).
\]
Take \(B=cE-dN,\ r=uc+Dd\). The identities (1) follow.
This is [split_line](Dec31FRFactor.lean) and
[get_companion](Dec31FRCompanion.lean).

## The quartic and its height implication

For \(B\) as above, (1) implies
\[
       G_B(N)=3(J(N)\cdot B)^2-4(J(B)\cdot N)F(N)=0.              \tag{2}
\]
The projective quartic (2) is smooth even geometrically. Write
\(a=J(N)\cdot B,\ b=J(B)\cdot N,\ f=F(N)\), working here over
the algebraic closure of \(\mathbb Q\). At a singular point,
\[
 (2f B_i-3aN_i)^2=-f\,\partial_iG_B(N)+3N_i^2G_B(N)=0 .
\]
Multiplying the resulting linear equations by \(N_i^2\) and
summing gives \(fa=0\). If \(f\ne0\) then \(B=0\), impossible.
Thus \(f=0,\ a=0\), and the derivatives give \(b=0\).
This makes the line through \(B/c\) in direction \(N\) a line
on the cubic. Equivalently the [fifth-power identity](Dec29BlockMoments.lean)
gives
\[
        F(B)(F(B)-B_j^3)(F(B)-B_k^3)N_i^5=0
                    \qquad (\{i,j,k\}=\{1,2,3\}).
\]
No \(B_j^3\) equals \(F(B)=nc^3\) since \(n\) is a noncube,
so this is impossible. See [differential and smooth](Dec31FRQuartic.lean)
for the derivative expansion and the characteristic-zero proof.
Thus (2) is a smooth plane curve of genus three. For fixed \(B,c\)
each projective rational direction \([N]\) with \(F(N)\ne0\)
recovers at most one \(P\). Indeed (1) gives
\[
                 P=\frac1c\left(B-\frac{3a}{2f}N\right).
\]

Use Euclidean lengths. Write \(P=P_0+tN,\ P_0\perp N,\ L=\|N\|\).
Tangency gives
\[
                ft^2+2(J(N)\cdot P_0)t+J(P_0)\cdot N=0 .
\]
Multiplying the quadratic root formula by \(|f|\) shows
\(|ft|\ll L^2\|P_0\|\) since \(|f|\le L^3\). The coefficient
of \(x^2\) in the polynomial \(F(P_0+xN)-n\) is
\(3J(N)\cdot P_0\), so the third root \(t'\) satisfies
\(f(t'+2t)=-3J(N)\cdot P_0\). The point \(B/c=P_0+t'N\)
therefore satisfies
\[
             \|B\|\ll\frac{L^3\|P_0\|}{D^2}.
\]
At the class II bounds \(L\le H,\ L\|P_0\|^2\le H^9\)
we get
\[
                 1\le |c|\le H^3/D^2,\qquad
                      \|B\|\ll H^7/D^2 .                         \tag{3}
\]
In particular a point in this class with \(D>H\) has a
companion with \(|c|<H,\ \|B\|\ll H^5\). Formula (3) does
not require reduction of the companion fraction.

## Conditional counting consequence

Assume the following two estimates.

1. There is an absolute bound for the number of rational points
   on any smooth plane quartic over \(\mathbb Q\).
2. For each \(\epsilon>0\), the integral triples of level \(m\)
   and height at most \(T\), for \(m\ne0\), are \(O_\epsilon(T^\epsilon)\)
   in number except for finitely many fixed polynomial images,
   scaled by \(u\in\mathbb Z\) when \(m=c_i u^3\) with \(c_i\)
   a positive cubefree integer. The polynomials on each such
   image are rational, of maximum degree \(d_i\), with nonconstant
   parameter in \(\mathbb Q\).

The first bound is the genus-three case of uniform Mordell used
in [Global](Dec26Global63Uniform.md). The second is the conclusion
there. That paper argument invokes substantial external inputs
including a form of Vojta and rank bounds. These assumptions are
not part of the Lean certificates here.

For \(n\) outside the cube and twice-cube classes, the number of
class II points with \(D>H\) is then \(O_{n,\epsilon}(H^{1+\epsilon})\).
Indeed the triples \(B\) in (3) outside the polynomial images
contribute this much upon summing over \(1\le|c|\le H\)
and applying the first estimate to (2). For an exceptional image
the corresponding \(c_i\) must be in the rational cube class of
\(n\), so \(u=a_0 c\) for one fixed nonzero rational \(a_0\).
By the [fixed-target degree bound](fixed_target_polynomials/README.md),
\(d_i\ge9\).

For completeness, take a coordinate polynomial of degree
\(d=d_i\). At a reduced parameter \(s/t,\ t>0\), clear the fixed
coefficients of \(a_0\) times this polynomial to get a homogeneous
integral form \(G(s,t)\) with leading coefficient \(g\ne0\).
Integrality of \(B\) implies \(t^d\mid cG(s,t)\). Since
\(\gcd(t,G(s,t))\mid g\), we have \(t^d\mid g^d c\).
For fixed \(c\) all these \(t\) divide one integer
\(\prod_p p^{\lfloor \nu_p(g^dc)/d\rfloor}\ll |c|^{1/d}\).
The real bound in (3) gives
\(|s/t|\ll1+(H^5/|c|)^{1/d}\).
For distinct \(c\) it is wasteful to recount the same parameter.
All parameters have
\[
      t\ll H^{1/d},\qquad |s|\ll H^{5/d}.
\]
They give \(O(H^{6/d})\) distinct rational companions \(B/c\).
Rescaling \(B\) does not change its quartic, and the reconstruction
of \(P\) only uses \(B/c\). Thus these exceptional companions
contribute \(O(H^{2/3})\) points \(P\) by the first estimate.

It follows, under the stated assumptions, that
\[
                       \kappa_n\le 1
\]
for these levels in [Cost](Dec31FRCost.md). Indeed primes through
a constant times \(H\) suffice for class I and for class II with
\(D\le H\). The remaining points each require at most one prime.
This proves a conditional upper test exponent
\(\alpha+\sigma/3+\epsilon\) without an auxiliary affine
congruence. It does not prove existence of the required tables.
