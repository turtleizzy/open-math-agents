# Moving the pair sum past the leading term

Let \(n\ne0\) be outside \(4,5\bmod9\). Suppose \(9\nmid n\) and \(13\nmid n\). This includes every level with exactly one factor of three and no factor of thirteen. Put \(F=x^3+y^3+z^3\).

**Theorem.** For every \(M\ge2\) and each prescribed sign there are integer polynomials \(x,y,z,F-n\) of respective degrees \(25,25,18,8\). Every specialization is primitive. The pair sum \(d=x+y\) has degree four and \(F-n\) has a simple root in \(\mathbb Z_p\) for every \(p\mid M\). For all sufficiently large \(j\) these give integer triples of height \(H=\max(|x|,|y|,|z|)\asymp M^{25j}\) with
\[
     M^j\mid F-n,\qquad 0<\pm(F-n)\asymp H^{8/25},\qquad
                        |F-n|/M^j\asymp H^{7/25}.
\]
The constants may depend on \(n,M\) and the chosen path. Use CRT on the local roots and take the argument between \(M^j\) and \(2M^j\). The sign is chosen in constructing the path.

The identities and two exact families below are [checked in Lean](Dec26MAMovingSum.lean). The local argument and the construction of the path from local inputs are on paper. The result does not supply an exact zero of \(F-n\) for a prescribed \(n\).

## The identities

Use
\[
\begin{aligned}
 P(u)&=2u^4+12u^3+42u^2+70u+63,\\
 Q(u)&=u^3+4u^2+10u+6,\qquad f(u)=4u^2+13u+32.
\end{aligned}
\]
These satisfy \(uP^2-4Q^3=-27 f\). In particular substituting \(u=v^2\) gives a Davenport pair of degrees nine and six, with error degree four. Over the rationals use
\[
 u=\frac{3ds^2}{c^3},\quad
 x+y=d,\quad x-y=sP(u),\quad z=-cQ(u).
\]
Thus
\[
                       4F=d^3-27c^3 f(u).                             \tag{1}
\]
Take \(c=3a,\ s=a^2t,\ d=36a^5t^4+h\) with nonzero \(a,h\), so that \(9u=adt^2\). The term involving \(u^2\) cancels the leading part of \(d^3\), giving
\[
          4F=h d^2-1053 a^4 d t^2-23328 a^3 .                         \tag{2}
\]
The first term has degree eight, of leading sign that of \(h\). The leading terms of \(sP(u)\) and \(z\) give the claimed degrees.

## Local parameters

We find \(d,c,s\) in \(\mathbb Q_p\) with \(c\ne0\) making \(x,y,z\) integral, one a unit, and \(F=n\).

At two for odd \(n\), use \(d=2,\ s=0\) and choose \(-6c\) a cube root of \(n-2\). For even \(n\) put \(d=c=1\) and \(s^2=1+8v\) with \(v\in\mathbb Z_2\). Then \(u=3+24v\). Both \(d,sP(u)\) are odd and \(z\) is integral. The polynomial
\[
              F/2=(1-27 f(3+24v))/8
\]
has integral coefficients and reduces to an affine linear polynomial of unit slope modulo two. Thus it attains \(n/2\), and the required square root exists.

At three use \(d=2r,\ s=0\), giving \(F=2r^3+z^3\) with \(z=-6c\). At \(n\equiv1,3\bmod9\) take \(r=1\) and a unit cube root of \(n-2\). At \(n\equiv2\bmod9\) take \(z=3\) and \(r^3=(n-27)/2\). Negate \(r,z\) for the corresponding negative classes.

At every \(p\ge5\) with \(n\) a unit, use the same \(s=0\) equation. For \(p\equiv2\bmod3\) one can take \(r=0\). At seven the sums of \(0,\pm2\) and \(0,\pm1\) give all residues. For the other primes \(p\ge13\), the smooth projective cubic \(2r^3+z^3=n v^3\) has at least \(p+1-2\sqrt p>3\) points, hence an affine point. In each case lift a nonzero coordinate. A zero \(z\) can be perturbed to a nonzero value while adjusting \(r\).

At \(p\ge5\) dividing \(n\), write \(c=1,\ d=3r,\ s=b/3\). Then \(u=rb^2\) and \(4F=27(r^3-f(u))\). It suffices to find nonzero \(u,b\) modulo \(p\) with
\[
                              b^6 f(u)=u^3 .                           \tag{3}
\]
Indeed lift \(u\) arbitrarily, then lift \(r=u/b^2\) to \(r^3=f(u)+4n/27\), and finally lift \(b\) to \(b^2=u/r\). The resulting pair sum is a unit.

If \(p\equiv2\bmod3\), use \(u=1,\ b^3=1/7\). For the remaining primes below 79, apart from thirteen, use these witnesses.

| \(p\) | 7 | 19 | 31 | 37 | 43 | 61 | 67 | 73 |
|---|---|---|---|---|---|---|---|---|
| \(u\) | 4 | 1 | 9 | 18 | 29 | 18 | 4 | 1 |
| \(b\) | 1 | 2 | 2 | 3 | 4 | 1 | 12 | 5 |

For \(p\ge79\) take the smooth projective model of \(b^6=u^3/f(u)\). The orders of the rational function at zero, the two roots of \(f\), and infinity are \(3,-1,-1,-1\). The roots are distinct since the discriminant is \(-343\). A simple pole gives geometric irreducibility. The tame ramification contributions are \(3,5,5,5\), so Riemann–Hurwitz gives \(2g-2=-12+18=6\). The [Hasse–Weil bound and Kummer cover criterion](https://alco.centre-mersenne.org/item/10.5802/alco.377.pdf#page=4) give at least \(p+1-8\sqrt p>6\) rational places. At most six geometric places lie above the four indicated points, proving (3).

## Constructing the polynomials

In the coordinates \(a,h,t\) of (2), we may require \(\partial F/\partial t\ne0\) and \(ah\ne0\) at every local input. Indeed perturb in all three parameters to avoid the zero sets of those nonzero polynomials. Then act by
\[
           (a,h,t)\longmapsto(\mu a,\mu h,t/\mu),\qquad
                          \mu=(n/F)^{1/3}
\]
using the root near one. This multiplies \(d,c,s\) by \(\mu\), so \(u\) is unchanged, the level is exact, and the derivative scales by \(\mu^4\). All required local integral and unit conditions are open in the local field.

Take the primes \(S\) dividing \(6M\). Using CRT after clearing denominators, choose a nonzero rational \(a\) with denominator supported on \(S\), close to its local values at every prime in \(S\). Choose \(h\) in the same way, of the prescribed real sign, with the extra requirement that \(h\) be a unit at every prime outside \(S\) dividing \(a\). These are only finitely many congruences, and an arithmetic progression is unbounded in both directions. Sufficiently close choices retain the simple local roots in \(t\) by the local implicit function theorem.

Replace \(t\) by \(\tau+BT\) for a nonzero integer \(B\) divisible by sufficiently large powers of the primes in \(S\), and \(\tau\) a rational with denominator supported on \(S\) chosen by CRT. At each \(p\in S\) put the chosen root in \(\tau+B\mathbb Z_p\). Expansion about the root gives integral coefficients of \(x,y,z\) as polynomials in \(T\) for sufficiently large local valuations of \(B\), with each positive degree coefficient divisible by \(p\). At least one constant is a unit. Translation by an element of \(\mathbb Z_p\) preserves these properties. Away from \(S\), the formulas have no denominators since \(2,3\) are units. Moreover a prime there dividing all three coordinates would divide \(d\), hence \(u\), and therefore divide \(18a\) from \(z\). The formula for \(d\) then forces it to divide \(h\) too, a contradiction.

## Why thirteen occurs

If \(v_{13}(n)\) is one or two, (1) cannot give an integral triple even over \(\mathbb Q_{13}\). Write \(v=v_{13}\). If \(v(u)<0\), integrality of \(z\) gives \(v(c)+3v(u)\ge0\), hence \(3v(c)+v(f(u))\ge-7v(u)>3\). This is impossible in (1). For integral \(u\), the value \(f(u)\) is a unit since its discriminant is nonsquare modulo thirteen. Thus \(d\) and \(c\) must both be units, because both terms in (1) have valuations divisible by three.

Then \(r=d/(3c)\), \(b=3s/c\) are integral and \(r\) is a unit. They satisfy \(r^3=f(u),\ u=rb^2\bmod13\). Now \(f(0)=32\) is a noncube, and the only residues with \(f(u)\) a nonzero cube are four and nine. For these, \(u^3/f(u)\) is respectively five and eight, outside the sixth powers \(\{1,-1\}\). Thus (3) cannot hold there. This restriction concerns only the parametrization.

## Two exact families

At each integer \(v\) the Lean theorem `family` gives
\[
 F=6656v^6+1,\qquad x+y=-2(4v)^4,\qquad
              \deg x=\deg y=25,\quad \deg z=18 .
\]
This uses \(h=0\) in (2), followed by rescaling. In particular when \(3\nmid v\) the target is six modulo nine. The height is of order \(|v|^{25}\), so the level is of order \(H^{6/25}\). For the second example, `shifted` gives
\[
 F=1312(12v)^6+4394,\qquad x+y=32(12v)^6+26,\qquad
             \deg x=\deg y=27,\quad \deg z=20 .
\]
The level is now of order \(H^{2/9}\). Both identities hold for every integer argument.

They can be seen from another normalization \(4F=d^3-b^6 f(d)\) with \(x-y=b^3 P(d)/9,\ z=-b^2 Q(d)/3\), followed by scaling. The identity
\[
              41d+416-64F=(16b^6-4d+13) f(d)
\]
explains the choice \(d=4b^6+13/4\) in the second family. At integral \(b,d\), the factor \(16b^6-4d+13\) is a nonzero integer. Thus at fixed \(F=n\), this particular unscaled integral parametrization has \(|d|\ll1+\sqrt{|n|}\). General rational parameters, such as those in the local construction, are a separate question.
