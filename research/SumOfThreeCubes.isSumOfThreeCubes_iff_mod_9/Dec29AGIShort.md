# A degree-eleven common denominator prime to three

**Theorem.** For every integer \(k\) with \(3\nmid k\) there exist
integers \(X,Y,Z,D\) with
\[
 X^3+Y^3+Z^3=3kD^3,\qquad
 3\nmid D,\quad 4\nmid D,\quad (k\not\equiv2\pmod4\ \Longrightarrow\ 2\nmid D),
\]
\[
 \max(|D|,|Z|)\le 10^{17}|k|^{11},\qquad
 \max(|X|,|Y|)\le 10^{17}|k|^{12}.
\]
In particular one can
take a positive common denominator prime to three by changing all four
signs if needed.

[Dec29AGIShort.lean](Dec29AGIShort.lean) proves this as
**ThreeCubesResearch.AGI.Short.short**. It improves the
[earlier exponent 23](bounded_three_return.md) for this denominator
and adds odd denominators at multiples of four. The new construction
changes the diagonal scale of the quadratic point before taking its
conjugate chord. No elliptic multiplication is needed.

## A quadratic scale

Write \(\delta^2=-6\). For \(a\in\mathbf Q(\delta)^\times\) put
\(q=k/a^3-1\). The following point is \(a\) times the
[quadratic point from tripling](cubic_trace_quadratic_return.md)
with \(e=1\) and that note's level parameter \(k\) replaced by
\(k/a^3\). Define
\[
 x=\frac{q^3+9q^2+24q+24}{q^2+24},\quad
 y=\frac{q(q^2-72)}{6(q^2+24)},\quad
 z=x-\frac{2q(q^2+12q+24)}{q^2+24},\qquad
 Q=a(x+\delta y,x-\delta y,z).
\]
Expanding gives \(2x^3-36xy^2+z^3=3(q+1)\), so \(F(Q)=3k\)
for \(F(X,Y,Z)=X^3+Y^3+Z^3\).

Suppose \(k\equiv1\bmod3\) and \(a=(u+\delta v)/w\) with
\(u,v,w\in\mathbf Z,\ 3\nmid uvw,\ u\equiv w\bmod3\).
Then \(a\) is a unit of \(\mathbf Z_3[\delta]\) satisfying
\(a^3\equiv1\bmod3\). Thus \(q\in3\mathbf Z_3[\delta]\).
In this ring \(q^2+24\) is three times a unit. Both \(x-1,z-1\)
are divisible by three, as is \(y\), using
\(q^2-72\in9\mathbf Z_3[\delta]\). Consequently
\[
 Q=A+\delta B,\quad A,B\in\mathbf Z_3^3\cap\mathbf Q^3,\qquad
 B_i\equiv v/w\ne0\bmod3\quad(1\le i\le3).
\]
Now \(F(B)\equiv\pm3\bmod9\). The two roots \(\delta,-\delta\)
of \(F(A+tB)-3k\) give the rational third point
\[
               A-3\frac{\sum A_i B_i^2}{F(B)}B.
\]
It is integral at three. The nonreal scale is important. For a
real \(a\), the original conjugates simply exchange the first two
coordinates, giving no such third affine point.

## Homogeneous formulas

The following integer operations also work at parameters where some
affine expression above is undefined, provided the final denominator
is nonzero. Take \(b=u+v\delta,\ H=b^3,\ d=kw^3-H\), and define
\[
\begin{aligned}
 L&=6b(d^3+9Hd^2+24H^2d+24H^3),\\
 J&=\delta b d(d^2-72H^2),\\
 M&=L-12bd(d^2+12Hd+24H^2),\\
 N&=6wH(d^2+24H^2).
\end{aligned}
\]
Write \((L+J,L-J,M,N)=A+\delta B\) with \(A,B\in\mathbf Z^4\),
using these letters now for homogeneous vectors. Set
\[
 F_k(P)=P_1^3+P_2^3+P_3^3-3kP_4^3,\qquad
 T_k(P,P,R)=\sum_{i=1}^3 P_i^2 R_i-3kP_4^2R_4 .
\]
Then the row
\[
      (X,Y,Z,D)=F_k(B)A-3T_k(B,B,A)B                         \tag{1}
\]
satisfies \(F_k(X,Y,Z,D)=0\) identically, by the same third-root
calculation in homogeneous form. Each numerator has degree at most
twelve in \(k\), and \(D\) has degree at most eleven. Indeed \(A_4,B_4\)
have degree at most two, so both multipliers in (1) have degree at
most nine. The coefficient of \(k^{12}\) in \(Z\) vanishes too on
the charts below, as checked by the lists.

## Four integer charts

Negation reduces to \(k\equiv1\bmod3\). Use \(k=r+mt\) and the
following parameters in (1), taking the first applicable row. Divide
all four polynomials by the positive gcd of all their coefficients.

| \(r\) | \(m\) | \((u,v,w)\) | common content | reduced denominator |
|---:|---:|:---:|---:|:---|
| \(1\) | \(6\) | \((2,1,2)\) | \(33022594252800\) | \(5\bmod6\) |
| \(4\) | \(24\) | \((-2,1,1)\) | \(16511297126400\) | \(5\bmod6\) |
| \(-8\) | \(24\) | \((-2,1,1)\) | \(16511297126400\) | \(5\bmod6\) |
| \(-2\) | \(6\) | \((2,1,2)\) | \(16511297126400\) | \(10\bmod12\) |

The first row covers odd \(k\), the next two cover \(4\mid k\), and
the last covers the remaining \(k\equiv2\bmod4\). Each of the four
lists on each row has sum of absolute coefficients below \(10^{17}\).
The degree bounds are \(12,12,11,11\) respectively, and
\(1+|t|\le |k|\) on each selected progression. This gives the theorem.

## Reproduction and scope

[Dec29AGIShort.py](Dec29AGIShort.py) uses integer arithmetic to
interpolate (1) at the thirteen inputs \(0\le t\le12\) and compares
the resulting lists with the Lean file. The geometric derivation
and the identification of (1) with these lists are on paper and in
the script. The Lean proof directly checks the polynomial identities
by kernel computation on the coefficients, using the evaluation lemmas
of [BoundedThreeReturnPolynomial.lean](BoundedThreeReturnPolynomial.lean).
It checks the congruences, progression selection and size bounds.
The axiom report for the final theorem lists only propext,
Classical.choice and Quot.sound. The resulting denominator can
have prime factors away from three. This construction does not give
integer triples at arbitrary admissible levels.
