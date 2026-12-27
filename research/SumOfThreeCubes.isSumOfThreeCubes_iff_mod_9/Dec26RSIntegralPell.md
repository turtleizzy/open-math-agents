# Two independent integral points on the twisted companion

Let \(n\) be any admissible noncube integer and \(k\) any positive
odd integer. For infinitely many integer \(z\) both statements hold.

* The pair equation \(x^3+y^3=n-z^3\) is soluble over every
  \(\mathbb Z_p\) and over the reals.
* The elliptic curve
  \[
       E_z^{(k)}:\quad Y^2=X^3-27k^2nzX-27k^3n(n+z^3)
  \]
  has two integral points independent in \(E_z^{(k)}(\mathbb Q)\).

This is the ordinary Weierstrass model of the
[twisted total test](Dec26RSCover.md) with \(\kappa=k\).
The two conclusions hold on a single Pell orbit, where the two
sections are given explicitly. In fact the first conclusion only
uses the residues modulo 63. The [Lean file](Dec26RSIntegralPell.lean)
checks the transformation, the seed construction and the norm product.
The independence and local arguments are on paper.

## Moving any integral point by Pell units

Take an integral point \((X,Y)\) on this curve and put
\[
 D=n-z^3,\qquad d=X+3kz^2,\qquad L=X^2-9k^2nz.
\]
Suppose \(d>0\) is nonsquare and let \(A^2-d B^2=1\). Put
\[
 \begin{aligned}
 z'&=z-3kD B^2,\\
 X'&=XA^2+2YAB+LB^2,\\
 Y'&=YA^3+3LA^2B+3YXAB^2+Y^2B^3 .
 \end{aligned}                                                       \tag{1}
\]
Then \((X',Y')\) is integral on \(E_{z'}^{(k)}\). In addition
\[
       n-(z')^3=D(A^6-3X A^4 B^2+3L A^2 B^4-Y^2 B^6).
\]
In the notation \(K=\mathbb Q(\theta),\ \theta^3=n,\ r_z=\theta^2+z\theta\)
of the total test, write \(U=X-3kr_z\). Its norm is \(Y^2\).
For \(Y\ne0\), the reason for (1) is the identity
\[
           X'-3kr_{z'}=U\left(A+B Y/U\right)^2 .                     \tag{2}
\]
Indeed \(Y^2/U\) is the adjugate \(U^\#\) in this cubic field,
with coefficients \(L,\,9k^2n+3kXz,\,3kd\).
Also \(N(A^2-U B^2)=N(1+3k\delta_z B^2)\) is exactly the sextic
factor in the product above. In particular the two-descent class
in \(K^\times/K^{\times2}\) stays fixed through this transformation,
even as the elliptic curve changes.

If the initial point has infinite order, the sections obtained
from \(B\) and \(-B\) are independent over the Pell conic. Indeed
the sum specializes to twice the initial point at \((A,B)=(1,0)\).
The difference specializes to the identity there, but it is not
identically zero since the abscissas differ by \(4YAB\).
No nonzero torsion section can specialize to zero at this smooth
characteristic-zero fiber. For example the formal parameter of
a nonzero element of this kernel has strictly positive order in
the local ring, and multiplication by a nonzero integer preserves
that order by its linear term. The sum and difference are thus
both nontorsion. The involution \(B\mapsto-B\) proves independence
by adding and subtracting a putative relation.

The \(j\)-invariant \(-6912n(z')^3/(n-(z')^3)^2\) is nonconstant.
In particular the constant trace is zero. By
[Silverman's specialization theorem, Corollary 9.6](https://swc-math.github.io/aws/2024/2024SilvermanNotes.pdf#page=61),
the two specializations remain independent away from finitely many
rational parameters. We may require \(B\equiv0\bmod M\) for any
fixed positive integer \(M\), by taking powers of a Pell unit
congruent to one modulo \(M\). Their \(z'\)'s are unbounded since
\(D\ne0\).

## Constructing the initial point

For any odd \(t\in\mathbb Z\), put
\[
 \begin{aligned}
 a&=-(1+3k t^2)/2,\qquad b=3kt,\qquad c=3k,\\
 z&=t(1+3k t^2)-3kn,\qquad X=a^2+2nbc,\qquad
 Y=a^3+nb^3+n^2c^3-3nabc .
 \end{aligned}
\]
Indeed \(X-3kr_z=(a+b\theta+c\theta^2)^2\), proving the equation
by norms. These seeds lie in the trivial class of (2).

For all sufficiently large \(t>0\), the initial point has infinite
order. The doubling slope satisfies
\[
  \frac{3X^2-27k^2nz}{2Y}
     =-\frac{3(3kt^2+1)}4+
       \frac{81k^2 n(9kt^2+1)(6kn+3kt^3+t)}{8Y} .
\]
The first term has denominator dividing four and the second tends
to zero without vanishing. Thus the slope is nonintegral and the
double has nonintegral abscissa. Apply
[Nagell–Lutz](https://math.mit.edu/~poonen/papers/elliptic.pdf#page=11).

Furthermore
\[
 d(t)=\tfrac14(1+3kt^2)^2(1+12kt^2)-54 k^3n t^3+27k^3n^2
\]
is positive nonsquare for arbitrarily large \(t\) in any fixed odd
arithmetic progression. It is not a polynomial square even over the
reals. In a cubic square root the quadratic coefficient would be zero,
and the linear term and the constant term would both be nonzero by
degrees four and three of \(d\). This contradicts the missing linear
term of \(d\). If all sufficiently large terms on a progression were
squares, their positive square roots would be a cubic polynomial
in the progression index plus \(O(1/t)\), by expansion at infinity.
The fourth forward differences would be integers tending to zero,
hence eventually zero. The square roots would then agree with a cubic
on that whole tail, a contradiction.

## Local pair test

Every integer is the sum of two integral cubes over \(\mathbb Z_2\),
since odd units are cubes and an even integer is a sum of two odd
units. At three, any integer of residue \(0,\pm1,\pm2\bmod9\)
is the sum of two cubes. Indeed every unit congruent to \(\pm1\)
modulo nine is a cube, by lifting \((\pm1+3a)^3\) after subtracting
the constant term and dividing by nine. Subtract \(0\) or \(\pm1\)
first as necessary. For admissible \(n\), choose \(z\bmod9\)
so \(n-z^3\) is in that list. The seed formula for \(z\) attains
any such residue by lifting in \(t\), since it reduces to \(t\)
and has derivative one modulo three.

At seven the allowed pair residues are \(0,\pm1,\pm2\); each
has a solution with a unit entry and so lifts. For every \(k,n\bmod7\)
we can choose \(t\bmod7\) to keep \(n-z^3\) in that list.
For a direct check, the table gives one choice for the columns
\(n=0,1,2,3\). Negate \(n,t\) together for the remaining columns.

| \(k\bmod7\) | 0 | 1 | 2 | 3 |
|---|---|---|---|---|
| 0 | 0 | 0 | 0 | 1 |
| 1 | 0 | 0 | 0 | 1 |
| 2 | 0 | 0 | 0 | 2 |
| 3 | 0 | 0 | 2 | 0 |
| 4 | 0 | 0 | 0 | 3 |
| 5 | 0 | 0 | 1 | 0 |
| 6 | 0 | 0 | 0 | 0 |

At the remaining primes \(p\ge5\) all values work. For zero
modulo \(p\) take \((1,-1)\), and for \(p\equiv2\bmod3\)
use bijectivity of cubing. Otherwise \(p\ge13\) and the Hasse
bound for a smooth cubic gives more than the three possible
points at infinity. Each affine solution is smooth when the
target is nonzero modulo \(p\), so lifts. The real test is immediate.
Choose a common progression by CRT, take an initial point as above,
and use Pell units with \(B\) divisible by 63. This proves the theorem.

For example \(n=3,\ k=1,\ t=1\) give \(z=-5,\ X=58,\ Y=478\),
\(d=133\). The slope is nonintegral, and the first positive
Pell unit has coordinates \(2588599,224460\). Taking suitable powers
preserves the local conditions.

## What remains in the three-cube problem

For an actual triple of total \(S\) with
\(-(x+z)(y+z)=k q^2\), the corresponding ordinary abscissa must
have \(d=3k(x^2-xy+y^2)\), and \(3kD/d=S-z\) must be integral.
In addition \(v^2=(S+z)^2+4kq^2\) must satisfy the square and
parity test of [the twisted criterion](Dec26RSCover.md).
The seeds displayed here even have \(X\) a unit at three, a property
preserved in our subsequence, so their own abscissas cannot directly
be those of exact triples. Formula (1) itself also applies to
initial points in other classes. The two independent integral points
on a companion curve do not establish an integral solution on the
corresponding two-cube fiber.
