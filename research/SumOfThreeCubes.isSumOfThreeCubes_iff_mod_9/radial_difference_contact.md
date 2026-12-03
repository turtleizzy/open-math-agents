# When a radial multiple removes an old denominator prime

Fix an integer \(n\ne0\), a rational affine point \(P\) on \(x^3+y^3+z^3=n\), and the smooth radial plane through it and the flex \([1:-1:0:0]\). Use that flex as the group origin. Write \(P=(A,B,C)/d\) primitively, assume \(A+B\ne0\), and put \(g=\gcd(A+B,C)>0\), \(J=(A+B)/g\), \(I=C/g\). All denominators below are common affine denominators in lowest terms. We consider nontorsion \(P\) so that every nonzero multiple is affine. The local arguments also apply to the stated affine multiples of torsion points.

## A prime occurring to the first power

Suppose \(p>3\), \(p\nmid n g\), and \(v_p(d)=1\). Put \(r=v_p(A-B)\), including infinity if the coordinates coincide. For every nonzero integer \(k\), the precise local test is

| Contact | When \(kP\) is integral at \(p\) |
| --- | --- |
| \(r=0\) | No index |
| \(r=1\) | \(3\mid k\) and \(p\nmid k\) |
| \(r=2\) | \(2\mid k\) and \(p\nmid k\) |
| \(r\ge3\) | No index |

Indeed \(A+B\) is a unit, for otherwise \(C\) vanishes modulo \(p\) by the surface equation, contradicting the assumption on \(g\). The identity
\[
 g^3(J^3+4I^3)=4n d^3-3(A+B)(A-B)^2
\]
gives \(s=v_p(J^3+4I^3)\) equal to \(0,2,3\) for \(r=0,1,\ge2\), respectively. At \(r=0\) the original saturated plane has smooth reduction with boundary a closed subgroup. Reduction of \(P\) is in that subgroup, so every multiple stays there.

For \(s>0\) use the good twist \(Y^2=X^3+1\) over a finite extension by dividing the short-model coordinates by \(t^2,t^3\), where \(t^6=-432J^3n^2(J^3+4I^3)\). Normalize the valuation by \(v(p)=1\). The original short coordinates are \(12Jnd/g\) and \(36J^2n(A-B)/g\), hence \(v(X)=1-s/3\), \(v(Y)=r-s/2\). The local integral locus is the formal annulus of exact depth \(s/6\), by the two inverse coordinate inequalities with \(v_p(n)=v_p(J)=0\). Multiplication by a \(p\)-unit preserves any finite formal depth, and multiplication by \(p\) increases it strictly; this follows directly from the integral formal multiplication series. [Good-twist coordinates and annulus](radial_smooth_descent.md)

When \(r=1\), the reduction is \((0,\pm1)\), of order three. Its difference from that same lifted three-torsion point has depth \(v(X)=1/3=s/6\). When \(r\ge2\) the reduction instead has order two, and the double has depth \(v(Y)=r-3/2\). Indeed the numerator of the duplication formula \(X(2P)=(X^4-8X)/(4Y^2)\) is a unit at the reduced root of \(X^3=-1\). The prescribed depth is \(1/2\), attained exactly at \(r=2\). If the double is the origin its depth is infinite and the same exclusion applies.

## A positive result on each prescribed level

Let \(n\ne0\) be admissible and fix any finite set of sufficiently large primes \(p\nmid 6n\) at which \(-2\) is a cube. Write \(m\) for their squarefree product. There are arbitrarily large primes \(q\) and rational triples of exact denominator \(mq\) such that **the single multiple \(3P\) clears every prime dividing \(m\)**. One may require \(q\) in a fixed invertible progression with modulus prime to \(m\) after increasing the threshold on the prescribed primes. This uses the prescribed-boundary prime theorem and its translated prime-values input. [Boundary theorem and analytic hypotheses](prescribed_boundary_prime_companions.md)

At \(p\mid m\) specify the boundary point \([1:1:c_p:0]\), where \(c_p^3=-2\). On the transverse tangent chart produced there, the normalization functions for the last coordinate and the difference of the first two coordinates both have a simple zero modulo \(p\) at this parameter. For the difference work in the chart \(X=1\). A tangent vector with zero derivative of \(Y-1\) has zero derivative of \(Z\) by the smooth Fermat equation and \(c_p\ne0\). The tangent plane of the affine center has a unit last coefficient, giving zero derivative of the last coordinate as well. This contradicts the nonzero tangent vector on the smooth curve. At most two first lifts modulo \(p^2\) give a second zero for either coordinate, so choose another. In the translated-prime construction the first parameter residue is a free variable after the simple-root substitution; an additional fixed residue class modulo \(p\) on that variable is admissible because the divided cubic is a unit there. Equivalently refine on the parameter pair modulo \(p^2\) before the final prime-values theorem. The original normalization content is a unit at \(p\). The table now applies simultaneously with \(r=1\).

On each fixed rational tangent chart used this way, the residual prime \(q\) persists in all multiples for sufficiently large \(q\). The irreducible boundary orbit cannot meet \(X=Y\) in characteristic zero: the tangent equation there would give the irrational value \(\sqrt[3]{2}\) as a rational ratio of squares, if its third center coordinate is nonzero. If that coordinate vanishes, the sum of the squares of the other two cannot vanish at a nonzero rational center. The irreducible transverse chart also avoids the rational flex \([1:-1:0:0]\) which could make \(q\mid g\). Resultants exclude either incidence for all sufficiently large residual \(q\). The first row of the table applies. Thus this construction produces a common successful multiplier at every prescribed prime of \(m\) and identifies an obstruction at the extra prime.

## An integral coordinate difference

Now fix a nonzero integer \(c\) and impose \(x-y=c\). Put \(S=x+y\), and in lowest terms write
\[
        r=1-S c^2/n=a/b,\qquad b>0,\qquad
        D=b^3+3ab^2-a^3, \qquad L=(2a+b)(a^3+6ab^2+2b^3).
\]
For nontorsion \(P\), \(aD\ne0\). Indeed \(D=0\) is impossible for a rational root of the irreducible cubic, and \(r=0\) would give a pole at the triple. Write \(S_0\) for the primes dividing \(6nc\). At **every** \(p\notin S_0\), including primes occurring to higher powers, there are exact equalities
\[
        v_p d(P)=v_p(b),\qquad v_p d(3P)=v_p(aD).
\]
In particular these two cyclically related points have coprime denominator parts outside \(S_0\).

For the first equality use \(S=n(1-r)/c^2\) and \(4z^3=4n-S^3-3Sc^2\). If \(p\mid b\) then \(S,z\) have valuation \(-v_p(b)\); otherwise both are integral. The radial tripling formulas, up to interchanging the first two output coordinates, are
\[
 S_3=\frac{3a^2 b}{D}S,\qquad z_3=\frac{3a^2 b}{D}z,\qquad W_3=x_3-y_3=\frac{L}{3aD}c .
\]
The numerator \(L\) is a unit at any \(p\notin S_0\) dividing \(aD\). In fact \(a^3+6ab^2+2b^3=3a^3+2D\) and \(8D+3b^3=(2a+b)(-4a^2+2ab+11b^2)\). Also \(D\) is coprime to both \(a,b\). At \(p\mid b\), the factor \(b\) in the first two formulas removes the old denominator; at \(p\mid aD\) the third formula gives the claimed depth and the first two give no larger one. At all other primes outside \(S_0\) everything is integral. [Checked tripling identities](RadialThirdParameter.lean) · [Checked disjointness in residue characteristic greater than three](RadialDifferenceTripling.lean)

At every old prime \(p\mid b\) outside \(S_0\), putting \(e=v_p(b)\) gives \(v_p(A-B)=e\), since \(A-B=dc\). Primitivity forces \(A,B,C,A+B\) all to be units at \(p\). The discriminant identity gives \(s=2e\). On the good twist \(v(X)=e-2e/3=e/3\) and \(P\) reduces to nonzero three-torsion. The required formal depth is \(s/6=e/3\), attained by the triple. Hence \(kP\) is integral exactly when \(3\mid k\) and \(p\nmid k\).

At any fresh prime \(p\mid aD\) outside \(S_0\), the radial plane has good reduction. Indeed \(r\) is integral, with \(r=0\) or \(1+3r-r^3=0\) modulo \(p\). In either case \(1-r\) and \(1+3r\) are units (at \(r=1\) the cubic equals 3). Then \(S\) and \(S^3+4z^3=n(1+3r)\) are units, so \(J\) and \(J^3+4I^3\) are units. Since \(3P\) reduces to the closed boundary subgroup, every multiple of \(3P\) fails at this prime.

Consequently, if \(b\) has a prime outside \(S_0\), *some multiple of \(P\) is integral outside \(S_0\) if and only if \(aD\) is supported on \(S_0\)*, and the triple itself suffices whenever this holds. For fixed \(n,c\), all points in this branch that could give a globally integral multiple are therefore effectively enumerable. Solve the binary Thue–Mahler equation that \(D\) is supported on \(S_0\). Its cubic is irreducible by the rational-root test. Keep only solutions with \(a\) supported on \(S_0\), reconstruct \(S=n(1-a/b)/c^2\), then test whether \((4n-S^3-3Sc^2)/4\) is a rational cube. The remaining finitely many local primes can be handled by the fixed-subgroup integral sieve. If \(b\) itself is supported on \(S_0\), the original point is already integral away from \(S_0\); there are only finitely many such points on each difference plane by Siegel's theorem. Indeed \(S^3+3Sc^2+4z^3=4n\) is a smooth plane cubic for these real nonzero \(c,n\). At a geometric affine singularity \(z=0, S^2=-c^2\) would force \(4n=\pm2ic^3\), and the three boundary points are smooth. The argument needs a supply of different integral differences, or a passing candidate from one of the finite lists, for a prescribed unresolved target. [Effective Thue–Mahler theorem of Tzanakis and de Weger](https://research.tue.nl/en/publications/how-to-explicitly-solve-a-thue-mahler-equation/) · [Fixed-subgroup integral sieve](cyclic_flex_integral_sieve.md)

For a cubefree target, local cancellation at an old contact-one prime can never produce a globally integral multiple on this same plane. Every admissible local index is divisible by three, whereas no nontorsion integral radial mark on such a level has a rational third. The stronger global theorem applies to any coordinate difference. [Global nondivisibility](radial_integral_triple_exclusion.md)
