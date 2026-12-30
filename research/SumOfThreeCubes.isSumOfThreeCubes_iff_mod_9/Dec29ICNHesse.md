# Two coprime denominators and a companion of odd rank at every level

Write \(E_j\) for the Fermat cubic \(x^3+y^3=j\).
Fix any nonzero signed integer \(n\not\equiv4,5\bmod9\).
For positive \(m\) consider the two cubics
\[
              D_m:\ u^3+m v^3=n,\qquad E_m:\ x^3+y^3=m.
\]
We use their smooth projective models to speak about ranks.
A pair of affine points gives a triple
\[
                         (u,vx,vy) .                              \tag{1}
\]

**Theorem on paper.** There are absolute constants \(c_0>0,\ C>0\)
such that for all large \(H\), at least
\[
                          \gg_n H^{1/4}/(\log H)^C
\]
distinct positive cube-free \(m\le H\) have all the following
properties.

* \(D_m\) has rational rank at least two. Two explicit rational
  affine points on it have **coprime exact common denominators**
  of order \(H^{1/3}\) each. The hyperplane class minus three
  times the first point and the difference of the points are
  independent on the rational Jacobian.
* \(E_m\) has positive odd rational rank.
* Both equations have integral solutions at every prime, with
  \(v\) a unit for \(D_m\). In particular even a **rational**
  affine point of \(D_m\) is available integral at each prime,
  using just the two displayed points below, without the extra
  unit condition.
* We have \((m,3n)=1\). If \(9\nmid n\), all primes of \(m\) exceed
  \(H^{c_0}\), are \(1\bmod3\), and admit a cube root of \(n\)
  modulo the prime. Thus they split completely in
  \(\mathbf Q(\omega,\sqrt[3]n)\) where \(\omega\) is a primitive
  cube root of unity. If \(9\mid n\), there is one exception,
  a fixed \(\ell>17\) with \(\ell\equiv2\bmod9\) and
  \(\ell\parallel m\). This prime also admits a cube root of \(n\).
  In all cases at least one of the large split primes is present.

If \(3\parallel n\) and the cube-free representative of \(|n|\)
has an odd number of distinct prime factors \(2\bmod3\), the rank
of \(D_m\) is odd and at least three.

Compare [the rank-three construction](Dec29ICNRankThree.md), with
a stronger rank on the companion at the levels treated there.
Here the coprime rational denominators, the simultaneous local
conditions for the two curves, the split prime support and the
count come from a different parametrization. The proof uses the
same external [rank theorem over the rationals](https://math.mit.edu/~drew/openai-bsd/)
for parity. The construction of two independent rational classes on
\(D_m\) and the count of coefficients giving such classes need no
rank parity theorem.

One may take \(n>0\) throughout, changing \((u,v)\) to
\((-u,-v)\) for the other sign. Formula (1) would give an
integer solution if one could find integers \(u,v\) on \(D_m\)
with \(v\) divisible by the common denominator of a rational pair
on \(E_m\). No such common choice is established here.

## A circulant determinant and the two marks

Take integers \(a,b,c\), and put
\[
\begin{aligned}
 D&=a^2-ab+b^2,\\
 X&=nD^2+(2a-b)c^3,&Y&=nD^2-(a-2b)c^3,&Z&=nD^2-(a+b)c^3,\\
 A&=c\big(nD(a-2b)-c^3\big),&
 B&=c\big(nD(a+b)-c^3\big).
\end{aligned}
\]
The identities underlying the choice are
\[
\begin{aligned}
 X^3+Y^3+Z^3-3XYZ&=n(3Dc^2)^3,\\
 XZ-Y^2&=3Dc^2 A,& XY-Z^2&=3Dc^2 B.
\end{aligned}
\]
In particular \(X+Y+Z=3nD^2\) and
\(X^2+Y^2+Z^2-XY-XZ-YZ=9D c^6\). The coefficient to use is
\[
 \begin{aligned}
       M&=nZ^3-A^3=nY^3-B^3,\\
       3Dc^2 M&=(AY)^2+AYBZ+(BZ)^2 .                              \tag{2}
 \end{aligned}
\]
These are polynomial identities by expansion.
[Lean verification](Dec29ICNHesse.lean)

Use \(M>0\), writing \(M=m r^3\) with \(m\) positive cube-free,
\(r\) a positive integer. Our marks on \(D_m\) are
\[
               (A/Z,r/Z),\qquad (B/Y,r/Y).                         \tag{3}
\]

Suppose a prime \(p\nmid3n\) divides \(M\) and does not divide
both \(Y,Z\). Then \(p\nmid YZAB\). Indeed if \(p\mid Z\) then
\(p\mid A\), hence \(p\mid Y\) by the first minor identity,
and interchange the marks for the other case. Now \(A/Z,B/Y\)
are different cube roots of \(n\bmod p\). Equality would give
\(3(BZ)^2=0\bmod p\) by (2). Thus \(p\equiv1\bmod3\).
[Lean labels and sieve conditions](Dec29ICNHesseLabel.lean)

## Congruences and sifting

Let \(l=1\) for \(9\nmid n\), and \(l=\ell\) otherwise.
For the latter case choose any prime \(\ell\equiv2\bmod9\),
larger than 17, not dividing \(n\). We will have
\[
       (Y,Z)=l,\qquad v_\ell(M)=4\text{ if }l=\ell,\qquad
       M\equiv\begin{cases}-2\bmod9&l=1,\\1\bmod9&l=\ell .\end{cases}
                                                                    \tag{4}
\]

The small-prime instructions below are simultaneous by CRT.

* Modulo two take \(a=c=1\), \(b=n\). Then \(M=1\) and at
  least one of \(Y,Z\) is nonzero.
* Modulo nine take \(b=0\) and use the table with \(s=\pm1\).
  The identity for \(b=0\) is
  \(M=(n a^3-c^3)^4,\ Y=Z=a(n a^3-c^3)\).
  This gives the third assertion in (4), with \(Y,Z,D\) units
  at three.

  | \(n\bmod9\) | \(a\) | \(c\) |
  |---|---|---|
  | \(0\) | 1 | 1 |
  | \(s\) | \(-s\) | 1 |
  | \(2s\) | 1 | 0 |
  | \(3s\) | \(s\) | 1 |

* For \(5\le p\le17\) and at the primes \(p\ge5\) dividing
  \(n\), take \(b=0,c=1,a=\pm1\bmod p\) with \(n a^3\ne1\bmod p\).
  At seven one can choose the sign with \(M=1\) or \(2\bmod7\),
  checked in [Lean](Dec29ICNHesseSmall.lean). The tests give
  \(p\nmid MYZD\).
* In the exceptional case choose \(c=1\bmod\ell^2\),
  \(b=\ell\bmod\ell^2\), and \(n a^3=1\bmod\ell\).
  All these choices are possible since cubing is bijective at
  \(\ell\). Then \(Y,Z=0\bmod\ell\), and both have derivative
  \(4na^3-1=3\bmod\ell\) with respect to \(a\). Pick the lift
  of \(a\bmod\ell^2\) giving both valuation one. Since
  \(X=3a\bmod\ell\), the minor identities show that \(A,B\)
  also have valuation one. After division by \(\ell^2\),
  the two products \(AY,BZ\) are units equal modulo \(\ell\).
  Thus the norm on the right of (2) has valuation four, as
  required. The [small-prime file](Dec29ICNHesseSmall.lean)
  checks the field calculation after division.

Take a large real \(T\), and use the ranges
\[
          T\le a,b\le2T,\qquad T/100\le c\le T/50 .
\]
They give \(T^2\le D\le4T^2\) and
\[
                 Y,Z\asymp_n T^4,\quad M\asymp_n T^{12}.          \tag{5}
\]
In fact \(Y,Z\ge nD^2/2\), and
\(|A|,|B|\le nD^2/4\) by the displayed bounds, so \(M>0\).
Choose \(b,c\) freely in their fixed classes.

For \(a\) impose the following further conditions at primes
outside the fixed modulus.

* At every prime \(p\le T^\eta\), exclude the at most twelve
  roots of \(M\) as a polynomial in \(a\). Its degree is twelve
  with leading coefficient \(n^4\).
* At the prime divisors of \(c\), exclude \(D=0\bmod p\).
* At the prime divisors of \(b\), exclude
  \(a(n a^3-c^3)=0\bmod p\).

The remaining choice of \(a\) always satisfies \((D,c)=1\).
At a prime dividing \(c\) outside the fixed modulus, \(Y,Z\)
reduce to \(nD^2\ne0\). If a prime divides \(b\), use the
identity at \(b=0\). The other primes outside the fixed modulus
cannot divide \(Y,Z\) together since \(Y-Z=3bc^3\).
Thus (4) holds. With sufficiently small absolute \(\eta>0\),
[the elementary sieve](Dec29AGIUniform.md#an-elementary-sieve)
gives \(\gg_n T/(\log T)^C\) choices of \(a\) for each such pair.
Indeed there are at most \(T^\eta+O(\log T)\) additional primes,
each at least 19 and excluding at most 18 classes.
We get
\[
                         \gg_n T^3/(\log T)^C                    \tag{6}
\]
parameter triples.

All primes of \(M\) except the possible \(\ell\) exceed \(T^\eta\)
and split as above. In the exceptional case \(\ell\) occurs to
exponent one in \(m\). In both cases \(m\) has at least one of
the large split primes. For \(l=1\) it cannot equal one by its
cube class at three, since \(m\equiv\pm2\bmod9\).
For \(l=\ell\) it cannot equal \(\ell\) since \(m\equiv\pm1\bmod9\)
and \(\ell\equiv2\bmod9\). The number of prime divisors of \(m\)
is bounded independently of \(T\) by (5) and the support restriction.

## Denominators, independence and the companion

Put \(A'=A/l,\ B'=B/l,\ Y'=Y/l,\ Z'=Z/l\). We have
\[
           (A',Z')=(B',Y')=(Y',Z')=1 .
\]
This follows from the minor identities at primes outside \(l\)
and the exact valuations at the possible \(\ell\).
Since \(l\mid r\), the rational marks (3) have exact common
denominators \(Z',Y'\), respectively.

Here are details of the independence test, included to cover
valuations two of \(m\). Fix a large split prime \(p\mid m\).
In primitive coordinates \([u:v:d]\) for a rational point of
\(D_m\), both \(u,d\) are units at \(p\). Otherwise both would
be divisible by \(p\), impossible since \(v_p(m)=1\) or 2.
Give the point the label \(u/d\bmod p\).
Three collinear rational points counted with multiplicity have
label product \(n\bmod p\). If two labels differ, write the
line \(v=\alpha u+\beta d\) with \(p\)-integral coefficients
by solving with those points. The resulting cubic in \(u/d\)
reduces to \(T^3-n\), proving the product rule.
When all labels agree, cube the common label.

With the first mark \(P\) as origin, the ratio of the label
to that of \(P\) gives a character of the rational Jacobian into
the cube roots of unity modulo \(p\). This follows from the
chord rule for addition, taking the residual point twice.
The character kills \(\mathcal H-3[P]\) for the hyperplane
class \(\mathcal H\), by the product rule, and detects
\([Q]-[P]\) with \(Q\) the second mark by (2).

When \(n\) is a noncube, no flex is rational. Indeed a flex
has one coordinate zero by the Hessian determinant. At \(v=0\)
this requires \(n\) a cube, and the other cases are excluded
by \(v_p(m)\). Thus \(\mathcal H-3[P]\) is not three times
a rational class. Otherwise one third plus \([P]\) would be a
rational degree-one class and thus give a rational flex by
Riemann–Roch. There is also no rational three-torsion. Translation
by a point of order three would extend to an order-three projective
automorphism, since translation preserves the hyperplane class.
This automorphism would preserve the Hessian triangle and be
monomial. A diagonal one is projectively trivial over the rationals.
For a three-cycle the successive ratios of coefficients in
\((1,m,-n)\) would agree modulo cubes, impossible at \(p\).
It follows by the [mod-three descent](Dec29ICNLineRank.lean)
that the displayed classes are independent.

For cube \(n\) there is a rational flex. We give an independent
height proof which also works for noncubes. Map \(D_m\) over
the algebraic closure to the fixed Fermat cubic \(x^3+y^3=z^3\)
by \([u:v:d]\mapsto[u:\sqrt[3]m v:\sqrt[3]n d]\), and use
a flex as origin there. For any of the images with \(d\ne0\),
its canonical height is
\[
                     \tfrac13 h(u/d)+O_n(1)
\]
for the logarithmic absolute height \(h\), as in
[the preceding height argument](Dec29ICNRankThree.md#independence-by-heights).
Thus the first two images have canonical height
\((4\log T)/3+O_n(1)\), by their exact denominators.

For clarity put \(S=2a-b,\ g=n^2D^3-c^6,\ I=nD S c^3-c^6-n^2D^3\).
On the line with \(v=r\) we have \(c^2 u=nD d+I\).
The third intersection is
\[
 \begin{aligned}
 d&=J/g,& J&=n^3D^5-2n^2D^3 S c^3+5nD^2 c^6-S c^9,\\
 u&=L/g,& L&=-n^3D^4 S c+5n^2D^3 c^4-2nD S c^7+c^{10}.
 \end{aligned}
\]
Indeed substitution yields a cubic of leading coefficient \(ng\)
after clearing denominators, and the sum of its roots in \(d\)
is \(-3nD^2 I/g\). The two given roots are distinct since \(b c\ne0\).
We have \(J,g>0\) by the size ranges. Both \(J,L\) have
size \(O_n(T^{10})\). For the image of this third point the
canonical height is at most \((10\log T)/3+O_n(1)\).
It is also \(\gg_n\log T\). Indeed the normalized second
coordinate has cube \((m/n)(r/d)^3\), a nonzero rational
with nonzero valuation at a prime \(p\mid m,\ p>T^\eta\).
Its logarithmic height is at least \(\log p\), giving the
lower bound by the fixed-curve comparison.

The three images sum to zero. If the first two were dependent
modulo torsion, the square root of the height of the third
would be the sum or the absolute difference of the square roots
of their heights. The former would give a third height
\((16\log T)/3+O_n(1)\), the latter \(o(1)\). Both are impossible.
This proves the independence also in the cube case.

The rational map
\[
       [u:v:d]\longmapsto (n u d/v^2,\ n u^3/v^3)
                \quad\text{to}\quad W_{nm}:y(y+nm)=x^3            \tag{7}
\]
extends to a nonconstant morphism. Its degree is at most three,
as one sees by setting \(v=1\) over the algebraic closure and
recovering \(u\), then \(d\). Hence the rational Jacobian of
\(D_m\) is isogenous to \(W_{nm}\), which in turn is isogenous
to \(E_{nm}\).

For the companion \(E_m\), the [root number formula](Dec29ICNRankThree.md#choosing-the-fixed-coordinate)
gives sign \(-1\). When \(l=1\), the inert count and the indicator
for the exceptional classes at three are both zero. When \(l=\ell\)
they both equal one. Thus \(E_m\) has positive odd rank. When
\(3\parallel n\) and the specified inert count for \(n\) is odd,
the sign of \(E_{nm}\) is also negative by \((m,n)=1\) and \(l=1\).
It already has rank at least two, giving the asserted improvement.

## Integral local points

For \(D_m\), one of (3) is integral at each prime. It has unit
\(v\) if \(p\nmid r/l\). If \(p\mid r/l\), this is a large split
prime of \(M\). For \(p\mid m\), take \(v=1\) and lift a cube root
of \(n-m\) by (2). For \(p\nmid m\) the smooth plane cubic has more
than six points over the residue field by the Hasse bound. Exclude
at most three at infinity and three with \(v=0\), and lift.

For \(E_m\), primes dividing \(m\) are different from three, so
one lifts the simple residue solution \((1,-1)\). At three the
classes \(\pm1,\pm2\bmod9\) give representations by a unit cube
and another cube, since every unit congruent to \(\pm1\bmod9\)
is a cube. At seven the coefficient \(M\) is 1 or 2 modulo seven
and \(r\) is a unit. So \(m\equiv\pm1,\pm2\bmod7\), giving
nonsingular residue solutions. At all inert primes with \(m\)
a unit, use \(m\) itself as a local cube. The remaining primes
are at least 13 and the Hasse bound again gives a point to lift.

## Bounded multiplicity of the cube class

We prove that the count (6) loses only a bounded factor on
passing to distinct \(m\). The first ingredient is bounded
rank of \(W_N\) for \(N=nm\) here. We recall the short
three-descent argument. Work over \(L=\mathbf Q(\omega)\),
and take the automorphism \(\tau(x,y)=(\omega x,y)\).
The isogeny \(\phi=1-\tau\) has kernel the origin and the
two points with \(x=0\). This cyclic kernel of order three
is rational, so the Kummer homomorphism gives an injection
\[
                  W_N(L)/\phi W_N(L)\hookrightarrow
                             L^\times/L^{\times3}.
\]
Outside primes of \(3N\) its image has valuations divisible
by three. Indeed the model has discriminant \(-27N^4\) and
the isogeny is étale at these good primes, so the preimages
of a local point are unramified. Equivalently solve first
over the algebraic closure of the residue field, then lift
by the invertible tangent map over an unramified extension.
A Kummer class of nonzero valuation modulo three would require
ramification. Since the Eisenstein integers are principal
with finite units, the dimension of the Kummer image over
\(\mathbf F_3\) is bounded by a constant plus twice the
number of rational prime divisors of \(3N\). This is bounded
by the support estimate after (6). As
\(\phi^2=-3\tau\), the dimension of \(W_N(L)/3W_N(L)\)
is at most twice the preceding bound. Finite generation now
gives a uniform bound on the rational rank.

The second ingredient is separation by height. Identify
\(W_N\) with the fixed \(W_1\) over the algebraic closure by
\[
                        (x,y)\mapsto(x/N^{2/3},y/N).
\]
For rational \(x\ne0\), the rational number \(x^3/N^2\)
has nonzero valuation at any large prime \(p\mid m\), since
\(v_p(m)=1\) or 2 and \(p\nmid n\). Thus its logarithmic
height is at least \(\log p\), and the fixed-curve height
comparison gives
\[
                 \widehat h(x,y)\ \ge\ (\log p)/6-O(1)
                            \ \gg\ \log T .
\]
Consequently all nonzero classes modulo torsion are separated
in canonical norm by \(\gg\sqrt{\log T}\).
The rational torsion has size at most three for large \(T\),
since only the origin and the two points with \(x=0\) can
avoid this estimate.

For the images of (3) under (7), the canonical heights are
\(O_n(\log T)\). This follows directly by the size bounds on
\(A,B,Y,Z,r,m\) in the displayed map followed by the fixed-curve
identification. In the Euclidean space obtained from the
Mordell–Weil group modulo torsion, the resulting balls of radius
\(O_n(\sqrt{\log T})\) contain \(O_n(1)\) classes. Indeed use
disjoint balls of half the separation radius and compare volumes
in the bounded dimension. Since (7) has bounded degree, the
number of possible ordered pairs of points (3) for this \(m\)
is \(O_n(1)\).

Finally each ordered pair determines the input. The first
coordinates recover \(A',Z',B',Y'\) since the denominators
are positive and the fractions reduced. Thus \(A,Z,B,Y\)
are known, and
\[
                        \frac{B-A}{n(Y-Z)}=\frac{D}{c^2}.
\]
The right side is reduced by \((D,c)=1\), so gives both
\(D\) and \(c>0\). The formulas for \(Y,Z\) then give
\(a-2b\) and \(a+b\), hence \(a,b\).
This proves bounded multiplicity.

Choose \(T\) a sufficiently small fixed positive multiple
depending on \(n\) of \(H^{1/12}\), to have \(M\le H\)
by (5). For large \(H\) we may take \(c_0=\eta/13\).
Estimate (6) proves the theorem.

## Verification scope

The Lean files check the parametrization, cofactors, two marks,
Eisenstein norm, field labels, congruence conditions, the numerical
small cases and the elementary inverse identities. The independence
argument uses the earlier abstract character lemma at noncube
levels. The sieve, geometry, height theory, rank and parity arguments,
lifting and asymptotic counts are on paper.
