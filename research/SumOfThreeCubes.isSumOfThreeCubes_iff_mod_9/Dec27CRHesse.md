# The next diagonal plane and its full integral lattice

Write \(F(X)=\sum_i X_i^3\), \([X^2,Y]=\sum_i X_i^2Y_i\).
Let \(D\) be rational. A point \(A=(a,b,c)\) on the Hesse cubic
\[
 K=F(A)+D^2 abc=0
\]
has a partner
\[
 B=(X,Y,Z)=(ac-Db^2,\ bc+Da^2,\ D^2ab+c^2).
\]
Both mixed terms vanish and \(B\) lies on the same cubic. Direct
expansion gives \([A^2,B]=cK,\ [B^2,A]=ZK\), and
\[
 F(B)+D^2 XYZ=(Da-Db+c)
 \big(D^2(a^2+ab+b^2)-Dac+Dbc+c^2\big)K .
\]
The construction can be repeated at any nonzero partner.

This condition also arises from general diagonalization.
Suppose \(A,B\) are independent, \([A^2,B]=[B^2,A]=0\) and
\((aX,bY,cZ)\ne0\). Since \((aX,bY,cZ)\) is perpendicular to both,
\(A\times B\) is a nonzero rational multiple \(D\) of that vector.
The determinant of the map \(P\mapsto A\times P-D\operatorname{diag}(A)P\)
is \(-D(F(A)+D^2abc)\) and it kills \(B\). Interchanging \(A,B\)
gives the other Hesse equation.

Starting at \((D,1,-1)\) gives the diagonal directions of the
[sixth-power construction](Dec28Six.md), up to scaling and order.
One more step gives a new diagonal plane. Take coprime integers
\(a,b\ne0\) and \(D=a/b\). Clear denominators on the new pair to get
\[
\begin{aligned}
 A&=(-2ab^2,\ a^3-b^3,\ a^3+b^3),\\
 B&=(-a(a^6+3b^6),\ b(a^6+4a^3b^3-b^6),\
 b(-a^6+4a^3b^3+b^6)).
\end{aligned}
\]
In this notation
\[
 U=a^6-b^6,\quad V=a^6+3b^6,\quad H=a^{12}-18a^6 b^6+b^{12},
 \qquad F(A)=2a^3 U,\quad F(B)=-a^3 V H.
\]

## Saturation

Take \(e=2\) when \(a,b\) are both odd, and \(e=1\) otherwise.
Then \(A'=A/e,\ B'=B/e^2\) have integral coordinates. Every integral
point of their rational plane is uniquely of the form
\[
 T=\frac{X A'+Y B'}{a},\qquad X,Y\in\mathbb Z,\qquad
                    e X+b^4 Y\equiv0\pmod a.
\]
Its value is
\[
                 F(T)=\frac{2U}{e^3}X^3-\frac{VH}{e^6}Y^3 .             \tag{1}
\]
For \(e=2\), \(8\mid U,\ 4\parallel V,\ 16\parallel H\), so these
coefficients are integral.

Indeed \(A\times B=-aN\) where
\[
 N=(2a^2 b V,\ (a^3-b^3)(a^6+4a^3 b^3-b^6),\
       (a^3+b^3)(-a^6+4a^3 b^3+b^6)).
\]
An odd common prime of \(N\) could not divide \(ab\), by the second
coordinate. It would divide \(V\). With \(u=a^3/b^3\) modulo it, this
would give \(u^2=-3\), and the last two coordinates divided by \(b^9\)
would be \(4(u-1)^2,4(u+1)^2\), impossible.
For opposite parities the second coordinate is odd. For two odd inputs
the first coordinate is divisible exactly by eight and both others
are divisible by eight. Therefore the gcd of the minors of \(A',B'\)
is \(|a|\). Applying the two-coordinate determinant formula to any
integral point in the plane gives \(X,Y\) integral after multiplication
by \(a\). The remaining divisibility follows from
\(B\equiv b^4 A\bmod a\) and the unit second coordinate of \(A\bmod a\).
Conversely it suffices coordinatewise.
For any integer \(c\) with \(ec\equiv b^4\bmod a\), write \(X=a r-cY\).
Then primitivity of \(T\) is equivalent to \(\gcd(r,Y)=1\):
the displayed parametrization gives a basis of the full integral plane,
so division by any common prime would stay in that lattice.

## The marked places

The relation
\[
          -VH=(5 b^6-a^6)^3+128 b^{12} U                              \tag{2}
\]
means that at every odd prime away from \(ab\) where one coefficient
of (1) vanishes, the other is a nonzero cube. This follows at \(U=0\)
by direct evaluation, and at \(VH=0\) by dividing (2) by \((4b^4)^3\).
At any odd prime dividing \(a\), (1) and the lattice congruence give
\(F(T)\equiv-(b^6Y/e^2)^3\).
Thus an exact solution requires \(n\) to be a cube modulo all odd primes
dividing \(aUVH\).

There is also a useful restriction at three. If \(3\nmid b\) and
\(3\nmid a\), then \(U\equiv0\bmod9\) and \(-VH\equiv64b^{18}\bmod9\).
If \(3\nmid b\) and \(3\mid a\), the congruence on \(X\) gives
\(X^3\equiv-(b^4Y/e)^3\bmod9\) and the conclusion at \(a\) still holds
modulo nine. Hence levels \(\pm2,\pm3\bmod9\) force \(3\mid b\).
When \(3\mid b\), reduction gives \(2X^3-Y^3\bmod9\), which permits
all seven admissible classes.

This is a paper derivation of a larger coefficient family and its lattice.
The simultaneous choice of all marked residues and the exact value
problem are open in this argument.
