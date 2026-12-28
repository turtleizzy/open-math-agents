# Primitive untwisted lifts with prime denominators

Throughout \(n\) is cube-free and \(v_3(n)=1\). Use the notation of
[the primitive construction](Dec27CRNormPrimitive.md).

**Theorem on paper.** The primitive integral data (1) there can be chosen
with \(\gcd(d,M)=1\) for any prescribed nonzero integer \(M\), and
\(\gcd(q_i,d)=1\) for each \(q_i=s-NA_i/c_i\). Moreover \(d\) can be
chosen to be an arbitrarily large positive prime, still with these
conditions. The prime assertion uses a theorem on binary cubics.
It does not give \(d=1\).

## The family and its image

Use \(T=(P*Q(u))*Q(w)\) and its polynomials \(D_i\) from the primitive
construction. Fix \(X\) as there, with an additional condition below
when \(n\) is even. The map \(T\) to the projective surface is dominant.
Indeed on \(w=u\) its image contains the Ryley curve by (5) there.
This curve has degree nine. Its polynomials in \(r\), homogenized to
degree nine, have no common root even at infinity since \(NA_1\) has
degree nine, and \(r=HS\) is recovered from its affine coordinates.
For fixed generic \(r,u\), the map in \(w\) is nonconstant of degree
at most six in the parameter. Applying the secant with \(R=P*Q(u)\)
twice gives \(R*(R*Q(w))=-(R^2Q(w))^3 Q(w)\). The polar coefficient
\(R^2Q(w)\) is nonzero for generic parameters. Otherwise the
tangent plane at \(R\) would contain the cubic \(Q(w)\), so would
equal the tangent plane at \(X\). This fixes the ratios of the four
squared coordinates of \(R\) and leaves only finitely many possible
points. At \(r=0\), however, the image of \(R\) contains a dense
subset of a permuted copy of that same cubic. Consequently the image in \(w\) cannot
lie on the Ryley curve, since a nonconstant map onto that curve has
degree at least nine in the parameter. This proves dominance.

It follows that the image of any open ball of the parameters at a prime
contains a nonempty open set of the local surface. In characteristic
zero, dominance gives a nonzero Jacobian minor of rank two. Indeed two
algebraically independent coordinate functions extend to a transcendence
basis and their differentials stay independent under finite separable
extension. Such a minor is nonzero somewhere in every open ball, since
a nonzero polynomial cannot vanish on the whole ball. Fix the remaining
parameters and invert in the two independent coordinates. For this
local inverse, translate to the point, compose with the inverse linear
part and restrict to a sufficiently small ball so the remaining higher
terms have Lipschitz constant below 1. Solving by successive substitution
gives every point in a smaller ball. The remaining affine coordinate is
determined locally by the equation where its derivative is nonzero.

Now take
\[
                         V=(T_1*T_2)*T_3,                               \tag{7}
\]
where the parameter blocks are independent copies of the preceding
family. It has a polynomial lift by (3) in the primitive construction
with \(\lambda_i=1\). The identities do not require the second and
third points to lie on the same curve. The family \(V\) is again
dominant. For fixed generic first input the secant is a birational
involution on the surface by the double-secant formula.

For either secant in (7), the common zero set of the denominator and
any one numerator has codimension at least two over an algebraic closure.
Such a zero is either a basepoint or has projective image a fixed one
of the nine flexes on \(d=0\). A divisor projecting to a proper subset
of either parameter block leaves the other block unrestricted.
For a fixed defined point the secant with a generic second point is
defined and nonconstant. A basepoint of an input already costs codimension
two by the primitive construction or the first secant step. On a divisor
dominant over both blocks, the two inputs are generic individually.
They cannot both lie on a line on the surface. Equality of the two points,
or equality of their secant with a fixed flex, requires one point to equal
a specific generic point determined by the other. Indeed the involution
at a flex is a coordinate swap with cube root of unity factors. This costs
codimension two, since over the generic point of the surface the fiber
of a dominant map from dimension \(m\) has dimension \(m-2\), by
transcendence degree.

The line avoidance argument in the primitive construction now applies
to the union of the three bad loci. In \(m\) parameters the projection
from the chosen base vector has dimension at most \(m-2\) in the
space of directions of dimension \(m-1\). Outside a sufficiently large
fixed finite set of primes a nonzero denominator modulo the prime is
available by the degree bound. Thus one can choose the direction to
give a nonzero denominator at parameter value 1 at each prime where any
bad pair occurs at 0. On the line use the three univariate Bézout
identities. At every prime of the fixed finite set we will impose a
unit denominator after scaling.

## Local choices except at 2 for even \(n\)

Write \(h_p(Y)\) for the minimum valuation of the four homogeneous
entries. We need \(h_p(V)\) divisible by 3, with last coordinate
attaining the minimum, and each lift integral in the power basis after
division by \(p^{h_p(V)/3}\).

At \(p>3\), choose \(T_1\) by the primitive construction, and \(T_2=T_3\)
locally with \(T_1T_2^2\ne0\). By (5) the new point is \(T_1\)
times a rational cube, and the lifts are multiplied by the rational
cube root. All conditions persist in a neighborhood. At 2 for odd
\(n\) do the same using \(r\equiv3\bmod4\) in \(P\) for \(T_1\).
Then \(v_2(a)=1\), all \(A_i\) are divisible by 2, and \(v_2(d_P)=3\).
The affine Ryley point has \(H,S,J\) odd and thus two even coordinates.
We retain this parity at 2.

At 3 take the open set of parameters given by the primitive construction.
Choose affine points \(Y_1,Y_2\) in an open set of its image with
\(Y_2-Y_1=3^h L,\ h\ge2,\ L\equiv(1,1,1)\bmod3\).
For example vary the first two coordinates by the same small power of
3 and solve for the third nearby by the local inverse. The quotient
of the third variation by that power tends to the tangent slope
\(-((Y_1)_1^2+(Y_1)_2^2)/(Y_1)_3^2\equiv1\bmod3\).
Take \(T_1,T_2\) lifting these points, and \(T_3=T_1\) locally.
The difference gives \(v_3(F(L))=1\) and
\(Y_1^2L\equiv0\bmod9\) by expansion of \(F(Y_2)\).
As in (6) in the [common twist calculation](Dec27CRThreeNorm.md),
\(Y_1L^2\equiv-3\epsilon\bmod9\) where the entries of \(Y_1\)
are \(\epsilon\bmod3\). The affine secant
\[
           Y_1-(3^h+3Y_1L^2/F(L))L
\]
is integral and differs from \(Y_1\) by \(3\epsilon(1,1,1)\bmod9\).
Its secant with \(Y_1\) is again integral by the same formula with
difference of order 1. The two secants add \(3h\) and 3, respectively,
to twice the sum of the input scales \(h_3\), as follows from the
fourth coordinate \(F(Y_1-Y_2)/3\) for affine inputs. All scales
are therefore multiples of 3. The integral norm identities give
integral lifts after rescaling by the Eisenstein property at 3.

## Choosing \(X\) for even \(n\)

We will use a rational affine \(X=(a,b,c)\) satisfying the original
conditions at 3 and in addition
\[
                   a,b\in\mathbb Z_2^\times,\qquad c\in8\mathbb Z_2.
\]
Here is a direct choice from the
[sextic identity](Dec27IDScale.lean). Choose \(N=\pm n\) congruent
to \(3,12,21\bmod27\), respectively. Take \(w\) odd and congruent
to \(7,1,4\bmod729\), respectively, and \(k=(N+2-(w+1)^3)/3\).
In the notation of that identity, substitute \((1,w,k)\) and use
the point \((P,B,C)/F\), with signs reversed if \(N=-n\).
The following residue check uses only the displayed polynomials there.

```text
for (m,w) in [(3,7),(12,1),(21,4)]
    for j in 0,...,26
        N=m+27j
        k=(N+2-(w+1)^3)/3
        evaluate P,B,C,F at (1,w,k)
        P,B,C,F are divisible by 27 and F is not divisible by 81
        (P,B,C)/F mod 9 is respectively (1,1,1), (4,4,7), (7,7,4)
```

This suffices since \(k\bmod243\) is determined by \(N,w\bmod729\).
At 2, \(k\) is even, \(R\equiv k\bmod4\) and \(E,F,P,B\) are odd
by substitution. If \(v_2(n)=1\) then \(4\mid k\), and if \(v_2(n)=2\)
then \(2\mid k\), so \(C=3Nw^2R\) is divisible by 8. We can take
\(a\ne b\) since \(P-B\) after substitution is a nonzero polynomial
in \(w\) with a nonzero degree-eighteen term.

## Two local branches at 2

Assume \(e=v_2(n)=1\) or 2. In this section a valuation without
subscript is at 2. We track \(h_2\) modulo 3. Call an affine point of
type \(Y\) one having first two coordinates odd, third divisible by
\(2^e\). Its first two coordinates have sum of valuation \(e\) since
the sum of the two odd cubes has that valuation. Their difference has
valuation \(l\ge3-e\), and \(l=1\) if \(e=2\). A point of type \(L_k\)
has affine coordinates
\[
       (u,-u+j,z),\qquad v(u)=-k<0,\quad v(j)=e+2k,\quad v(z)\ge3 .
\]

For the secant of \(Y=(a_0,b_0,c_0)\) with \(L_k\), the formula
\[
 Y+\lambda(L_k-Y),\qquad
 \lambda=\frac{n-Y^2 L_k}{Y L_k^2-Y^2 L_k}
\]
uses the three-coordinate polar forms. The denominator has valuation
\(e-2k\) by the unique leading term \((a_0+b_0)u^2\).
Indeed \(Y^2L_k=(a_0^2-b_0^2)u+b_0^2j+c_0^2z\).
Hence \(v(\lambda)\ge k+\min(k,l)\), with an extra factor of two
when \(k=l\) by equal leading valuations in the numerator.
The output is of type \(Y\) and its third entry is congruent to
\(c_0\bmod 2^{e+1}\), remaining divisible by 8 if \(c_0\) is.
Its first two entries agree modulo 4 with \(a_0,b_0\) whenever
\(k=1,\ e=2\) or \(k\ge2,\ e=1\).
The homogeneous scale \(h_2\) of the output is twice the sum of the
two input scales plus \(e\), since the affine denominator just computed
has valuation \(e-2k\) and normalizing the pole contributes \(2k\).

The Ryley point \(P\) supplies type \(L_K\) with \(K\) arbitrarily large
by taking \(r\to0\). It also supplies type \(L_1\) for \(e=2\) and
\(L_2\) for \(e=1\), by taking \(v(r)=2\). Its homogeneous scale in
each case is zero modulo 3 since \(NA_1\) is a cube and the first
pair sum of a primitive representative is a unit.

For \(Q\) use the three tangent directions
\[
 v_\infty=(1,-a^2/b^2,0),\qquad
 v_A=(1,-(a^2+c^2/A)/b^2,1/A)\quad(A=1,2).
\]
All are obtained by parameters integral at 2 in the original \(v_u\)
chart. For \(v_\infty\) the valuation of \(F(v_\infty)\) is
\(e+k\), \(k=v(a-b)\), while \(Xv_\infty^2\) has valuation \(e\)
by \(a^3+b^3=n-c^3\). The affine point \(Q_\infty\) is of type \(L_k\)
with third coordinate \(c\), and the homogeneous scale is \(e\).
For \(A=1,2\), the integral direction \(A v_A\) has \(F\) odd.
The polar value \(X(A v_A)^2\) is congruent to \(A^2(a+b)\bmod8\),
by \(c\in8\mathbb Z_2\) and the odd squares modulo 8.
Thus \(Q_1,Q_2\) are of type \(Y\), with third coordinates of
valuation \(e\) and at least 3, respectively. Both scales vanish
modulo 3 since the change of direction by a scalar changes the lift
of the projective point by a cube. For \(e=2\) both first pairs agree
with \(a,b\bmod4\).

The following are therefore nonempty open branches of the family \(T\).
For the first take \(P\) of type \(L_K\) with \(K\) sufficiently large,
and set \(T=(P*Q_\infty)*Q_2\). The normalized first secant tends to
the transposition of \(Q_\infty\) since \(P\) tends to the flex.
Its scale is twice the input scales plus \(e+3k\). In fact at the
limiting primitive flex \((1,-1,0,0)\) the secant with the primitive
pole is the transposition times a scalar of valuation \(e+3k\),
the valuation of the sum of its first two homogeneous entries.
Thus the first secant is of type \(L_k\), and
\[
 h_2(T)\equiv e\bmod3,\qquad
 T_{\mathrm{aff}}\text{ has third coordinate divisible by }8.            \tag{8}
\]
For the second branch take \(v(r)=2\) and \(T=(P*Q_1)*Q_\infty\).
Both secants are of type \(Y\), and
\[
 h_2(T)\equiv2e\bmod3,\qquad
 T_{\mathrm{aff}}\text{ has third coordinate of valuation }e.            \tag{9}
\]
In both branches the first two affine entries are congruent to
\(a,b\bmod4\) when \(e=2\), by the secant estimates.

Use (8) for \(T_1,T_2\), choosing nearby affine points in an open set
of its image with difference \(2^h D\), \(h\) large and
\(D\equiv(0,0,1)\bmod8\). This is possible by fixing the second entry,
changing the third by \(2^h\), and solving for the first. The limiting
first derivative is the negative ratio of the third and first squares,
zero modulo 8. Thus \(F(D)\) is odd, and the affine secant agrees with
the first point modulo 8 by the affine secant formula.
Use (9) for \(T_3\). Its difference with the preceding affine secant
is divisible by \(2^e\), and after division the third entry is odd.
The sum of the first two divided differences is even since both sums
of the odd pairs are \(n\bmod8\). Hence this direction also has \(F\)
odd, and the resulting affine \(V\) is integral.
Its third entry is even, since for \(D'\) this last direction,
\(Y(D')^2\) is even at the preceding point \(Y\).
The two secant scales acquire only multiples of 3 in addition to
twice the input scales, as \(F\) is odd on the divided differences.
Thus \(h_2(V)\equiv2(2(e+e)+2e)=0\bmod3\), attained at the last
homogeneous entry.

## Power basis at 2

For \(e=1\) the integral norms after rescaling suffice by Eisenstein.
Suppose \(e=2\), and use \(\pi=\theta^2/2\), so that
\(\pi^2=(n/4)\theta\) and \(\pi^3=2(n/4)^2\).
This gives an Eisenstein basis \(1,\pi,\pi^2\). Define the additive
character \(\psi\) on the multiplicative group of the local field by
writing each element as a power of \(\pi\) times a unit and taking the
coefficient of \(\pi\) of the unit modulo 2. This is multiplicative
to the additive group \(\mathbb F_2\) by reduction modulo \(\pi^2\).
It vanishes on rational scalars and on \(\theta\). For a nonzero
\(a'+b'\theta\) with rational coefficients its value is zero unless
\(v(a')=v(b')+1\), by comparing valuations \(3v(a'),3v(b')+2\).

We need vanishing on the first two final factors since their normalized
norms are odd. For the third, the normalized norm has valuation at
least 2 since the first two odd entries have sum of valuation 2.
All elements of \(\pi^2\mathbb Z_2[\pi]\) already lie in
\(\mathbb Z_2[\theta]\).

For \(i=1,2\) the Ryley lifts \(A_i\) have character zero at the parameters
used above. For \(A_2\) compare \(6r^2\theta^2=12r^2\pi\) and \(n^2+3r^3\)
with \(v(r)\ge2\). The tangent lifts \(B_i\) have character \(\psi(b_i)\)
for all three local choices. Indeed the additional factor
\(t-W_X(t-v_i)/(s_X-x_i)\) for the tangent direction is a linear
combination of \(1,\theta\). For the ordinary points \(Q_A\) its norm
valuation is a multiple of 3 by the tangent norm formula, excluding the
exceptional case above. For the pole direction \(v_\infty\), \(t\)
is divisible by 8 and \(s_X\) by 4, whereas \(t-v_i\) and \(s_X-x_i\)
are odd.

It remains to check the character of \(H_i\) in (2) of the primitive
construction at each secant. Up to a rational scalar this element
is the difference of \(W/m_i\) at the two inputs. In affine coordinates
of type \(Y\), \(m_i\) is odd and \(s\) divisible by 4, so the coefficient
of \(\theta\) in this ratio is a unit and its scalar coefficient divisible
by 4. At \(L_k\) the two valuations are \(k\) and at least \(k+3\),
respectively. Thus the character vanishes for \(Y,L_k\), and also for
two \(L\) inputs of distinct depths. These cover (8) and (9).
For the two final secants of ordinary points, (2) gives norm valuation
a multiple of 3 by the scale calculation on divided differences.
Hence the character vanishes there too.
The quotient formulas following (3) of the primitive construction
cancel the common \(\psi(b_i)\) in each copy of \(T\), giving character
zero first for the \(T\) lifts and then the final lifts. This completes
the integral local choices at 2.

Combining with the line argument proves the first assertion of the
theorem. The finite set of prescribed places may always include every
prime dividing \(6nM\). The output at 2 has at least one even spatial
coordinate.

## Three tangent moves and prime values

We can keep the spatial entries \(q_i\) pairwise distinct initially
by dominance, avoiding the finitely many equality conditions in the
line argument. For a primitive point \(Q=(q,d)\) obtained above, use
the lattice of \((U,-h)\) with \(q^2 U=-nd^2h\), modulo \(\mathbb Z Q\).
It is free of rank two. The defining row \((q_i^2,-nd^2)\) is primitive,
since a prime dividing all the \(q_i\) would divide \(d\) by cube-freeness.
Thus the tangent equation and quotient reduce to the full corresponding
spaces modulo every prime. The projective tangent map
\[
 \mathcal T(U,h)=(F(U)+nh^3)Q-3(qU^2-ndh^2)(U,-h)
\]
is unchanged on adding a multiple of \(Q\) to the direction.
Its denominator \(G\) is a binary cubic on this lattice.
The irreducible binary cubic in the prime argument is \(G/3\).

Here are the local and global checks.
At 3 all spatial entries of \(Q\) are units, so the tangent relation
gives \(\sum U_i=0\bmod3\). Consequently \(G=0\bmod3\) coefficientwise
by Frobenius. A direction with \(h=0,\ U\equiv(1,1,1)\bmod3\)
exists locally, giving \(v_3(G)=1\). Every direction with \(3\nmid G/3\)
gives a primitive point \(\mathcal T/3\) at 3, since the three spatial
entries are divisible by 3. At 2 take \(h=0\) and \(U\) reducing to the
coordinate vector of an even entry, so \(G\) is odd.
The new point still has at least one even spatial entry where needed:
for this chosen direction \(qU^2=0\bmod2\), so the output modulo 2 is
unchanged.

For \(p>3,\ p\nmid d\), take \(h=0\) and a direction on the reduction
of the tangent plane with \(F(U)\ne0\bmod p\). Such a direction exists
since the smooth Fermat cubic contains no line and \(p+1>3\).
If \(p>3,\ p\mid d\), none of the \(q_i\) vanish modulo \(p\).
Then \(h=1,\ U=(q_2^2,-q_1^2,0)\bmod p\) gives
\(qU^2\equiv-q_1q_2q_3^3\ne0\bmod p\), so again \(G\) is a unit.

The tangent plane at \(Q\) contains no geometric flex on \(d=0\)
in characteristic zero since this would make a ratio of two spatial
squares a cube root of unity. The squares are distinct by the choice
of point and the fact that \(n\) is a noncube. This also proves
irreducibility of \(G\) over \(\mathbb Q\). Indeed on replacing any
rational direction by its representative \(h=0\), a rational zero is
a rational point of the Fermat boundary in the plane, hence a flex by
Fermat for exponent three. The four output polynomials have no common
projective zero over an algebraic closure, as that would give a line on
the surface through \(Q\). Thus the denominator and each spatial
numerator have no common projective zero over that closure. Homogeneous
Bézout identities on two charts show that only finitely many primes
allow a common zero on a nonzero residue direction.

For the first tangent move, choose a primitive lattice direction by CRT
with denominator \(G/3\) a unit at those finitely many exceptional primes
and at \(2,3\), preserving an even entry at 2. More explicitly, choose
the two lattice coordinates in the specified congruence classes, where
each pair is primitive modulo the prescribed primes. Fix a nonzero first
coordinate, then choose the second coprime to the first by imposing
a unit condition at its additional prime factors. This still leaves
infinitely many directions. Avoid output coordinate equalities since
the tangent cubic is an irreducible plane cubic in a plane not through
the affine origin. The point \(\mathcal T/3\) again meets all conditions
for another such move, in particular each entry is coprime to its
denominator. Repeat for the second tangent move.

At the third move the integral binary form \(G/3\) has no fixed prime
divisor, hence is primitive and irreducible over the integers.
[Heath-Brown and Moroz, *Primes represented by binary cubic forms*,
Theorem 1.1](https://ora.ox.ac.uk/objects/uuid%3Ae1fc87e1-42f5-4827-9b1e-acbc13c8bc99/files/m55653d0698350e03b318cdbb5ef1eccc#page=1)
gives infinitely many positive prime values. Choose one larger than
the exceptional primes and all primes dividing \(6nM\).
The direction is automatically primitive by homogeneity. Thus the
prime denominator still divides none of the spatial coordinates.

For the accompanying norm lifts, apply the
[linear formulas](Dec27CRNormLinear.md) on the unscaled output
\(\mathcal T\) at each step, postponing division of the points by 3.
This is legitimate because the map is homogeneous of degree one in
the center for fixed direction. The lift is integral away from 3 after
each step by the same local proof, since the center is primitive there.
At 3 the norm identities imply power-basis integrality by Eisenstein.
After the three moves the unscaled point is \(27\) times the desired
primitive point, so all three final norms are divisible by 27. Divide
the three lifts by 3 to finish.
