# The cube class of a regular map is fixed

Let \(U_a\) be the affine surface \(x^3+y^3+z^3=a\), for \(a\) a
nonzero rational. Suppose the nonzero rational \(b\) lies outside the
cube classes of \(1,3,9\).

**Theorem.** There exists a dominant regular map \(U_a\to U_b\)
over the rationals if and only if \(b/a\) is a rational cube.
For every such map, its reduced degree \(D\) and the integer multiplier
\(m\) on the elliptic boundary satisfy
\[
                   D\equiv1\bmod3,\qquad 3\nmid m.                 \tag{1}
\]
When both levels are units at three and both are \(1\bmod3\), the
map has coefficients integral at three and reduces to a permutation of
the coordinates modulo three, as a map on the entire special fiber.

This excludes the source class \(b^2\) even at fixed levels. For
integer targets the three exceptional classes already have integer
representations, by scaling \(1,3,9\). The theorem is about maps
defined on the whole affine surface. It leaves open both rational
formulas with poles and isolated solutions.

## Inputs

Sufficiency follows by scaling. For necessity, write \(f_1,f_2,f_3\)
for the outputs in reduced form, using \(z\)-degree at most two.
Their maximum degree is \(D\). As in the
[integral reduction argument](Dec29AGITransfer.md), the leading terms
define a nonconstant map of the elliptic boundary to itself, equal to
multiplication by \(m\ne0\) followed by a translation. Every pair sum
of the outputs therefore has degree \(D\), since no line contains
that boundary. The degree of the boundary map is \(m^2\le D\), by
pulling back a line and allowing for a common divisor of the three
sections of degree \(3D\) on the curve.

The [conic pencil](Dec29MapThreePencil.md) gives
\[
                    3\nmid D,\qquad b/a^D\in\mathbb Q^{\times3}.   \tag{2}
\]
Scale the levels independently by rational cubes so their valuations
at three are \(e,g\in\{0,1,2\}\). By (2), \(g\equiv De\bmod3\).
Write \(v(3)=1\). The [test at three](Dec29MapThreeTame.md) shows that
if \(g=2\) or \(3\nmid Dm\), then \(e=g\) and \(3\nmid Dm\).
In particular \(g=2\) gives (1) at once. In the other cases we will
need the more detailed coefficient information in that test.

## The degree on a generic plane

Choose a pair of outputs and label them \(f_1,f_2\). Take an
indeterminate \(\tau\) over \(\mathbb Q\), put \(K=\mathbb Q(\tau)\)
and set \(y=\tau x\). Consider
\[
    S_0=K[x,z]/(z^3-q),\quad q=a-(1+\tau^3)x^3,\qquad
    B_0=S_0/(f_1+f_2).
\]
The ring \(S_0\) is a domain since \(q\) has simple zeros and so is
a noncube in \(K(x)\). The dimension of \(B_0\) over \(K\) is \(3D\).

Indeed, writing \(f_1+f_2=p+rz+hz^2\), with coefficients in \(K[x]\),
the determinant of multiplication on \(S_0\) over \(K[x]\) is
\[
                   p^3+qr^3+q^2h^3-3qprh.
\]
Its coefficient at \(x^{3D}\) is the norm of the degree-\(D\)
form at \((1,\tau,Z)\) with \(Z^3=-(1+\tau^3)\). This last cubic
is irreducible over \(K\), again by simple zeros. The form is nonzero
there by the \(z\)-degree bound. Hence the determinant has degree
\(3D\), proving the dimension assertion by Smith normal form.
[Norm](Dec29BallNormCubic.lean) · [Degree](Dec29BallNormTop.lean)

In \(B_0\) we have \(f_3^3=b\). Since \(b\) is a noncube in \(K\),
we have an algebra over \(K'=K[T]/(T^3-b)\) with \(T\) acting by
\(f_3\), of dimension \(D\). This dimension counts multiplicities.
[Field action](Dec29BallNormDivide.lean) · [Intersection](Dec29BallNormDimension.lean)
The linked combined calculation with the three degree bounds uses
\(D\ge2\). At \(D=1\) one has \(h=0\) and the same determinant
argument applies directly.

Extend \(\mathbb Q_3\) finitely to contain \(\alpha^3=a\), all roots
of \(T^3-b\), and \(\gamma^3=3\). Complete its rational function
field in \(\tau\) for the Gauss valuation. Call this field \(L\),
its valuation ring \(O\), and its residue field \(k(\tau)\), with
\(k\) the residue field of the constant extension. Indeed reduction
of fractions after scaling to unit denominator gives that residue
field and completion does not change it or the discrete value group.

For **each** choice of \(\beta^3=b\) take
\(B=B_0\otimes_{K'}L\) via \(T\mapsto\beta\). Thus \(f_3=\beta\)
and \(\dim_L B=D\). Decompose \(B\) into local Artin factors.
With \(X=x/\alpha,\ Z=z/\alpha\), call a factor bounded if \(X\)
has nonnegative valuation at its residue point. The valuation is
unambiguous by completeness, and then \(Z\) is integral as well.

## The unbounded contribution is divisible by three

In the product \(A\) of the other factors put
\[
              w=1/X,\qquad s=(1+\tau+Z/X-w)/\gamma.
\]
Suppose \(r=\dim_L A>0\). All eigenvalues of multiplication by
\(w\) have positive valuation. Hence its characteristic polynomial
is monic integral and reduces to \(T^r\). By the source equation
\[
   s^3+\gamma(w-1-\tau)^2s+\gamma^2(w-1-\tau)s^2
               =(1+\tau)(w-1)(w-\tau).
\]
So \(O[w,s]\) is finite over \(O\). This torsion-free module is free
of rank \(r\), since over \(L\) the inverse of \(w\) is a polynomial
in \(w\) by Cayley–Hamilton, and \(w,s\) then recover \(X,Z\).

In the reduction of this model, \(w^r=0\), and so
\(s^3-\tau(1+\tau)\) is nilpotent. Taking the algebra norm gives
\[
                  N(s)^3=(\tau(1+\tau))^r
                      \quad\text{in } k(\tau).
\]
Indeed a sufficiently large power of Frobenius kills the nilpotent
part and is injective on the residue field. Degrees force \(3\mid r\).
This holds also for the empty product of factors. Thus the bounded
part has dimension congruent to \(D\) modulo three, in particular it
is nonempty for **every pair and every choice of root**.
[Generic residue field](Dec29BallNormGeneric.lean) ·
[Norm with multiplicity](Dec29BallNormSpecial.lean) ·
[Free model](Dec29BallNormBase.lean)

## Coefficients at three

Use \(P=x+y,\ Q=x-y,\ S=x+y+z\), with primes for the corresponding
outputs. In \(P',Q',S'\) take \(S\)-degree at most two. Recall
from [the test at three](Dec29MapThreeTame.md) that a term
\(P^{i-j}Q^r S^j\) with coefficient valuation \(n\) has weight
\[
             12n+4(e(i+r)-g)-6i-3r+4j+3o,                       \tag{3}
\]
at least zero for \(P',Q'\) with \(o=2,1\) respectively, and at
least \(-2\) for \(S'\) with \(o=0\). In the notation of that test
the changed coordinates reduce to \(uA,V,At+B\). There are two
cases at the origin.
* If \(3\mid Dm\), then \(A(0,0)=0,\ B(0,0)=1\).
* Otherwise \(A(0,0)=1,\ B(0,0)=0\), and the linear coefficient
  of \(V(0,v)\) is \(1\) or \(-1\).

Suppose \(g=1\). Then \(e=1\) or \(2\). If \(e\ne1\) or \(3\mid Dm\)
we are in the first case. For the nonzero \(B(0,0)\), the constant
term of \(S'\) would have to have weight zero or the constant term
of \(P'\) weight two. Only the latter is possible, forcing valuation
zero for that coefficient. For all nonconstant terms of \(P'\),
(3) gives \(12n+4(e(i+r)-1)\ge0\). These terms have valuation
at least \(1/3\) at any bounded point, since \(x,y,z\) each have
valuation at least \(e/3\). Hence \(P'\) has no bounded zero, a
contradiction. We obtain \(e=g=1,\ 3\nmid Dm\), so \(D\equiv1\bmod3\).
[Weights](Dec29BallNormWeights.lean)

## The unit case on the full special fiber

There remains \(e=g=0\). Choose signs to make \(a,b\) both
\(1\bmod3\), so the residues of \(\alpha,\beta\) are one.
All coefficients are integral at three by (3). Modulo three the
outputs have degree at most two and
\[
             S'=c+dS,\qquad c=B(0,0),\quad d=A(0,0).
\]
Indeed the only surviving terms of \(S'\) are the constant and
the linear \(S\) term. The constant in the changed last coordinate
comes only from \(S'\), since the constant of \(P'\) has weight at
least six. The \(S\) term has weight \(-2\) when its coefficient
is a unit. Its coefficient reduces to that of \(t\) at \(u=v=0\)
in \(At+B\), by the formula for the changed coordinates. The
possible contributions there from \(P'\) containing \(S\) have
positive weight even after division by the factor of valuation
\(1/6\). [Unit bounds](Dec29BallNormUnit.lean)

Put \(G=(x+y)(y+z)(z+x)\) and likewise \(G'\). Then \(a=S^3-3G\)
and \(b=(S')^3-3G'\). Cube the congruence for \(S'\) modulo nine
and cancel three in the coordinate ring over \(\mathbb Z_{(3)}\),
which is torsion-free by monicity. In the reduction
\[
       R=\mathbb F_3[x,y,H]/(H^3),\qquad H=S-1,
\]
this gives \(G'=(1-b)/3\) for \(S'\equiv1\), or
\(G'=G+(a-b)/3\) for \(S'\equiv S\).

The first is impossible. At \(H=0\) no output pair sum is a nonzero
constant, by the existence of a bounded zero. Moreover no pair sum is
zero in \(R\). If one were, the complementary output would be
\(1\bmod3\) on every bounded point, meaning its difference from one
has valuation at least one. Two distinct roots of \(T^3-b\) differ
by valuation \(1/2\), and every root occurs at a bounded point.
This is a contradiction.

Thus \(G'\) cannot be a nonzero constant in \(R\), by its value as
a polynomial at \(H=0\). If it were zero, some factor would vanish
identically at \(H=0\). Two such factors would force the third to be
the constant two there, since the pair sums add to \(2S'\). So only
one factor can be divisible by \(H\), and it must be divisible by
\(H^3\), contradicting its degree bound and nonvanishing in \(R\).
[Product argument](Dec29BallNormNil.lean)

This proves \(3\nmid Dm\) and leaves \(S'\equiv S\). At the
\(\mathbb F_3\)-points of \(S=1\), the range of \(G\) is exactly
\(\{0,1\}\), so its translate by \((a-b)/3\) must equal the same
set. Hence \(a\equiv b\bmod9\) and \(G'=G\) in \(R\).

## Recovering the permutation

Equation (3) and the reductions give in \(R\)
\[
\begin{aligned}
 P'&=P+a_0+a_1 S+a_2 S^2+Q(e_0+e_1 S),\\
 Q'&=\epsilon Q+u_0+u_1 S,\qquad \epsilon=\pm1.
\end{aligned}
\]
In detail, the two other possible terms of weight zero for \(P'\)
are \(P,Q^2\). The former has coefficient one by \(A(0,0)=1\),
and the latter does not occur since \(uA\) is divisible by \(u\).
For \(Q'\), the weight-zero \(Q\) term has the coefficient of \(v\)
in \(V(0,v)\). Here the ratios of normalizing cube roots all have
residue one.

We have \(G=P^3-SP^2+PS^2-PQ^2\). In \(G'=G\) compare the
coefficients of \(PQ,P\) over \(\mathbb F_3[S]/(S^3-1)\), obtaining
\[
 \begin{aligned}
 S(e_0+e_1 S)+\epsilon(u_0+u_1 S)&=0,\\
 S(a_0+a_1 S+a_2 S^2)-(u_0+u_1 S)^2&=0.
 \end{aligned}
\]
The first gives \(u_0=e_1=0,\ e_0=-\epsilon u_1\). The second gives
\(a_0=a_2=0,\ a_1=u_1^2\). The six choices
\[
        P'=P+u_1^2 S-\epsilon u_1 Q,\qquad Q'=\epsilon Q+u_1 S
\]
are precisely the six permutations. These equalities hold as
polynomials in \(P,Q,S\) of \(S\)-degree at most two, since reduction
introduces no further relation at that degree.
[Comparison](Dec29BallNormCompare.lean) · [Recovery](Dec29BallNormPlane.lean) ·
[Permutation](Dec29BallNormPermute.lean)

## The bounded contribution is one

Relabel the outputs to make the permutation the identity. Apply the
generic plane argument to the first pair, choosing any root \(\beta\).
This time normalize by the **target** unit \(\beta\), writing
\(X=x/\beta,\ Z=z/\beta\). Boundedness is unchanged. On the bounded
factors we have \(f_1+f_2=0,\ f_3=\beta\). Since \(f_1+f_2\)
and \(f_3\) agree with \(x+y,z\) modulo three as polynomials, and
\(1+\tau\) is a unit, both
\[
                     r=X/3,\qquad v=(Z-1)/3
\]
are integral at every residue point. Put \(c=(a/b-1)/9\in O\).
In the bounded algebra the equations give
\[
\begin{aligned}
 (1+\tau)r + A(3r,1+3v)&=0,\\
 v + 3(v^2+v^3+(1+\tau^3)r^3)&=c,
\end{aligned}
\]
where \(A(X,Z)\in O[X,Z]\) comes from
\((f_1+f_2-x-y)/(3\beta)\) on the plane.

The integral model \(O[r,v]\) is finite free of rank the dimension of
the bounded algebra. Indeed, multiplication by each generator has
integral eigenvalues, giving integrality by Cayley–Hamilton, and
\(r,v\) generate over \(L\). On reduction modulo the maximal ideal
both generators are scalars, since the equations become
\((1+\tau)r+A(0,1)=0,\ v=c\). Thus the entire reduction has
dimension at most one, including any multiplicity. By nonemptiness
it has dimension one. The unbounded contribution was divisible by
three, so \(D\equiv1\bmod3\), proving (1). Now (2) gives
\(b/a\in\mathbb Q^{\times3}\) in every case.
[Scalar generators](Dec29BallNormThin.lean) · [Count](Dec29BallNormCount.lean)

## Verification scope

The theorem is a paper proof. The linked Lean modules verify the
algebraic statements under their explicit hypotheses. The geometry of
the regular map, the valued fields and passage to the finite free
models, and the extraction of coefficient data from the two coordinate
systems are paper steps. The theorem gives no implication from local
solubility to an integral point on \(U_b\).
