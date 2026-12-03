# A quadratic family of levels congruent to three modulo nine

For every integer \(v\), put
\[
 n=11232v^2+40014v+23925,\qquad z=27v^2+114v+76.
\]
Then \(n\equiv3\pmod9\), and there are explicit rational \(x,y\) with \(x^3+y^3+z^3=n\). Negation gives levels congruent to six. Among \(0<n\le X\) this quadratic family gives \(\gg X^{1/2}\) **squarefree** levels with an integer coordinate. There is also a fixed cubic rescaling, prime to three, that gives two distinct integer coordinates at the same hard level, with coprime common denominators for the two different pairs. [Checked identities, residues, and Bézout certificate](HardQuadraticCoordinate.lean)

## The rational pairs and their exact denominator

Set \(t=18v+13\). The formulas before expansion are
\[
 \begin{split}
 n&=(104t^2+3965t+2654)/3,\qquad z=(t^2+50t+93)/12,\\
 x&=-\frac{t^4+50t^3+96t^2-426t-105}{12(t^2+3)},\qquad
 y=-\frac{t^3+22t^2-5t-22}{t^2+3}.
 \end{split}
\]
For their derivation let \(s^2=-3, \zeta=(-1+s)/2\) and form
\[
 L=\frac{(t+s)^3(t+44+3s)}{t^2+3}=x_0+\zeta y_0 .
\]
Conjugation gives \(L\bar L=(t^2+3)((t+44)^2+27)\). Substitution into \((x_0+y_0)L\bar L=x_0^3+y_0^3\) and addition of \((-t^2-50t-93)^3\) leaves precisely \(-576(104t^2+3965t+2654)\). Multiplication of all three coordinates by \(-1/12\) gives the displayed pair. For \(v=0\) it is \((-3104,-1457)/43\) at \(z=76\), \(n=23925\). For \(v=1\), the level \(75171=3\cdot25057\) is squarefree.

The positive integer \(e=(t^2+3)/4=81v^2+117v+43\) clears both denominators. Since \(x^3+y^3=n-z^3\in\mathbb Z\), a negative valuation of either companion equals the valuation of the other. Thus the exact common denominator is \(e/\gcd(e,ey)\). Division of the cubic shows \(ey=-(t+22)e+2(t+11)\). Since \(e\) is odd and \(4e=(t+11)(t-11)+124\), the gcd divides 31. It equals 31 precisely when \(t\equiv-11\pmod{31}\), or \(v\equiv9\pmod{31}\). In particular these marked denominators grow proportionally to \(n\).

The squarefree assertion uses the classical squarefree-value theorem for quadratics. The primitive quadratic \(n/3=3744v^2+13338v+7975\) has nonzero discriminant, is odd and is \(1\bmod3\) throughout. At every other prime at least one residue gives a nonzero value, since the quadratic is primitive and that prime exceeds its degree. The squarefree values therefore have positive density among positive \(v\); the levels increase strictly there. Restricting first to \(v\equiv0\pmod7\) preserves positive density and ensures the same fiber has an affine integral point over every completion. At \(2,3,7\) the marked companions themselves are integral because \(e\) is prime to these primes on that progression. At \(p\ge11\) a unit right-hand side has an affine smooth point by Hasse's bound and a zero residue has the smooth point \((1,-1)\). At five the cube map on the residue field is bijective, and again nonzero smooth pairs can be chosen. These local and sieve arguments are outside this Lean module. [Hooley's squarefree-value method](https://doi.org/10.1515/crll.1968.229.147) · [Local Fermat-fiber lifting](uniform_fermat_slices.md)

## Two coordinates with coprime denominators

The second root of the equation \(n(v')=n(v)\) is \(v'=-v-57/16\). On multiplying the triple at either \(v\) or \(v'\) by 256, both third coordinates are integers. Their difference is \(285(32v+57)\), which never vanishes for integral \(v\). The new common level \(256^3 n(v)\) remains \(3\bmod9\). The first reduced denominator divides \(e(v)\), the second divides
\[
 E(v)=256e(v')=20736v^2+117792v+167473 .
\]
The integral scaled second numerators can be read off by clearing the powers of 16 from the degree-four and degree-three numerator polynomials at \(v'\). The pair identity is checked separately in Lean.

Let \(C=28606865=5\cdot7\cdot61\cdot13399\). The polynomial identity
\[
 (73728v+287488)e(v)+(97-288v)E(v)=C
\]
gives \(\gcd(e(v),E(v))=1\) whenever \(v\equiv0\pmod C\), since \(e(0)=43\) is coprime to \(C\). In particular the two reduced common denominators are coprime. The two marked points belong to different two-cube fibers. Their existence gives no integer pair on either one.

## A quadratic coordinate for a variable target

There is a separate genuine quadratic section with a variable target \(9k\). Put \(P=1+k-k^2, A=k^2-k+2, B=k-1, H=A^2+3AB+3B^2>0\). Then \(9k-P^3=A^3-9AB^2-9B^3\) and the two rational companions are
\[
 -3B+3B^3/H,\qquad A-3B^2(A+B)/H.
\]
On scaling by any \(r\in\mathbb Q^\times\) the target is \(N=9r^3k\) and the coordinate is \(Z=r(1+k-k^2)\). If \(N,Z\in\mathbb Z\), then \(9\mid N\). Indeed when \(v_3(k)\ne0\), \(v_3(1+k-k^2)=\min(0,2v_3(k))\); combine \(v_3(Z)\ge0\) with \(v_3(N)=2+3v_3(r)+v_3(k)\). When \(v_3(k)=0\), nonnegativity of the last expression forces \(v_3(r)\ge0\). The zero cases are immediate. Both the section and this restriction are [kernel checked](QuadraticMixedCoordinate.lean).

The hard-level family above uses a genuinely quadratic target. Its value set has density zero among the integers. The construction leaves the arbitrary prescribed hard level open.
