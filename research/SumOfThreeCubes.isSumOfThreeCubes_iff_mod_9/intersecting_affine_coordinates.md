# Three coprime rational pairs on one integral coordinate fiber

For every nonzero integer \(u\), the level \(9u\) has rational triples with third coordinates \(u-1\) and \(u+1\), whose positive common denominators are coprime. There is also a family on which three choices of the affine formula have the **same** integral third coordinate. On this family the three rational pairs have pairwise coprime denominators, sum to the identity under the elliptic group law, and generate a group of rank two for all sufficiently large primitive parameter heights. At \(n=-1296\) their common third coordinate is \(-13\). Each pair is rational and the fiber has no integer pair.

## Two different coordinates at every multiple of nine

Put \(H(u)=u^2+u+1\). The classical binary cubic identity gives
\[
 x=3-3/H(u),\qquad y=1-u+3u/H(u),\qquad z=u-1,\qquad x^3+y^3+z^3=9u.
\]
This is Corollary 1.2(1) of Jha, Majumdar and Sury at \((X,Y)=(z+1,-1)\), with overall negation and exchange of the pair. The classification of affine-coordinate formulas and their integral specializations was already established in the repository. [Jha, Majumdar and Sury, identity (3)](https://www.isibang.ac.in/~sury/jms.pdf#page=4) · [Affine-coordinate classification](affine_target_sections.md)

For integral \(u\), a positive integer \(d\) clears both coordinates exactly when \(H(u)\mid3d\), as follows from \(dx=3d-3d/H(u)\). Negate the triple at \(-u\) to obtain the other one. Both \(H(u)\) and \(H(-u)\) are odd and prime to \(u\). A prime common to them would divide their difference \(2u\). This proves coprimality of the exact denominators. For arbitrary rational \(u=a/b\) in lowest terms with \(b>0\), the respective exact denominators of the full triples are
\[
 b\frac{a^2\pm ab+b^2}{\gcd(3,a^2\pm ab+b^2)}.
\]
Indeed the third coordinate has denominator \(b\), and the first has denominator \((a^2+ab+b^2)/\gcd(3,a^2+ab+b^2)\), since this form is coprime to \(b\). Their least common multiple clears the second coordinate as well. The two extra factors are coprime to each other. Every one of their prime divisors is \(1\bmod3\), since a divisor other than three gives a primitive cube root of unity via \(\pm a/b\) modulo that prime, and the form has 3-adic valuation at most one. Thus at \(u=n/9\) the exact gcd of the triple denominators is the denominator of \(n/9\). [Lean proof of the paired identity and coprimality](AffineThirdCoordinate.lean)

## When affine choices intersect

At rational scale \(e\ne0\), set \(k=n/(9e^2)\), \(z=k-e\). Define
\[
 D=e^2+ek+k^2,\qquad A=3ek(e+k),\qquad B=(e-k)D+3ke^2.
\]
Then \(A^3+B^3=(9e^2k-(k-e)^3)D^3\). A mark on \(x^3+y^3=n-z^3\) is \((A/D,B/D)\). If two distinct scales produce the same \(n,z\), they are roots of \(e^3+ze^2-n/9=0\). Its third root is rational, and the sum of the three pairwise products of the roots is zero. Conversely the three roots of any such cubic provide all three marked pairs whenever the scales are distinct and nonzero.

Choose coprime positive integers \(a,b\), put \(c=-a-b\), \(h=a^2+ab+b^2\) and \(r=ab(a+b)\). The three choices \((e,k)=(-ab,-c^2),(-bc,-a^2),(-ca,-b^2)\) give
\[
 n=-9r^2,\qquad z=-h,\qquad d=n-z^3=h^3-9r^2
  =(a^3-3ab^2-b^3)(a^3+3a^2b-b^3).
\]
The coordinates \(e,k\) are coprime in each choice. Since \(D\) is coprime to \(ek(e+k)\), the first numerator clears precisely the denominator \(D/\gcd(D,3)\), which also clears the second. For two of the marks the quartics \(D\) are
\[
 L(a,b)=a^4+2a^3b-ab^3+b^4,\qquad L(b,a).
\]
Their difference is \(3ab(a-b)(a+b)\). A common prime cannot divide \(ab(a+b)\) by primitivity. If it divides \(a-b\), substitution gives \(3a^4\). The only common candidate is three, which disappears in the reduced denominators because the 3-adic valuation of a primitive norm \(e^2+ek+k^2\) is at most one. Permuting \(a,b,c\) gives the other pairs. This also gives integral local points at every prime, using one of the three listed global points at each place. [Lean identities and exclusion of common roots away from three](IntersectingAffineCoordinates.lean)

## Rank and number of levels

On \(Y^2=X^3-432d^2\), the marks have \(X=12D\), \(Y=36(A-B)\) because \(A+B=d\). All three lie on
\[
 Y=-6hX+36(h^3-3r^2).
\]
They are generically distinct and sum to the identity. Permuting \(a,b,c\) cycles the three sections of the curve over \(\mathbb Q(a,b)\) while fixing \(d\). Each section has infinite order. After the cubic extension adjoining \(d^{1/3}\) the curve becomes constant, and the normalized abscissa has cube \(12^3D^3/d^2\), which is nonconstant. For example, at \((a,b)=(1,2)\) and \((1,3)\) the choice \(e=-ca\) gives \((D,d)=(13,19),(61,901)\). Torsion on a constant elliptic curve has constant coordinates. The rational span of the three sections is therefore a nonzero quotient of the two-dimensional sum-zero representation of the three-cycle, which is irreducible over \(\mathbb Q\). It has dimension two.

Dividing the Fermat coordinates by \(b^2\) puts the sections over the single parameter \(a/b\). The right-hand side \(d(a/b,1)\) has a simple zero, since its two cubic factors are separable, irreducible and distinct. The resulting cubic twist thus has zero geometric constant trace. More explicitly, over the cubic cover it is a constant elliptic curve, and a homomorphism from a constant abelian variety to it must have image fixed by a nonidentity deck automorphism. The fixed subgroup of that elliptic automorphism is finite. The specialization theorem now gives independence of any two marks for all rational parameters of sufficiently large height. Positive homogeneity returns the conclusion to primitive integral \((a,b)\). [Silverman, *Heights and the specialization map*](https://doi.org/10.1515/crll.1983.342.197)

There are \(\gg_\epsilon X^{1/3-\epsilon}\) distinct positive cube-free levels \(|n|\le X\) with these properties, obtained by negating all the original coordinates. Both \(|n|\) and the binary twist \(|d|\) may be taken cube-free simultaneously. Impose \(a\equiv b\equiv1\bmod12\), giving \(v_2(r)=1\), \(3\nmid r\), and valuation one at three for each of the two cubic factors of \(d\). Indeed the two cubes are each \(1\bmod9\) and the mixed term is \(\pm3\bmod9\). The two cubic factors are odd. Outside two and three apply the binary squarefree sieve to \(ab(a+b)d\), a form with five distinct irreducible factors of degrees at most three. No other prime is fixed since the value at \((1,1)\) is \(-18\). The sieve in a fixed congruence class with these local exceptions supplies \(\gg H^2\) pairs \(0<a,b\le H\) with all remaining valuations at most one, hence primitive pairs. The multiplicity of any positive \(r\) is at most its ternary divisor function. Taking \(H\) a sufficiently small constant times \(X^{1/6}\) proves the count. [Stewart and Top, binary squarefree sieve with congruences and exceptional primes](https://www.numdam.org/item/CM_1995__99_1_33_0.pdf#page=4)

## An explicit fiber with no integral pair

At \((a,b)=(1,3)\) the three pairs are \((540,361)/61\), \((-396,1297)/133\), and \((-2736,3637)/313\). Each has cube sum 901. An integer pair \(x,y\) at this twist would have \(s=x+y>0\), \(s\mid901\), and \(s^3\le3604\). These force \(s=1\), and then \((x-y)^2=1201\), strictly between two consecutive squares. This excludes an integer pair anywhere on this fiber. The three explicit affine pairs and the integer exclusion are Lean theorems. The group rank and the asymptotic count above use the cited paper results. At a prescribed admissible level, obtaining an integral pair on some third-coordinate fiber remains open. [Lean certificate](IntersectingAffineCoordinates.lean)
