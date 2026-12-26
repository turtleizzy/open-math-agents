# Fixed cofactors on the three-cubes surface

Fix an integer \(n\ne0\) and rational numbers \(s,e,j\), with \(e\ne0\). Let \(K\) be **any field of characteristic zero**. Consider \(x,y,z\) in \(K(T)\) and write

\[
 d=y+z,\quad w=y-z,\qquad h=x+sd.
\]

Suppose \(d\ne0\), \(h\) is nonconstant, and the two identities

\[
 h^3-n=ed,\qquad x^3+y^3+z^3=n+3dj
\]

hold as rational functions. Then at least one of the following alternatives holds.

* \(s\) is zero or one, and \(3j=e\).
* \(s=-1/2\), \(n=2b^3\) for some integer \(b\), and \(3j\) equals \(e\) or \(-2e\).

In particular **no such family can attain the exact level identically**, even after a field extension, any increase of degree or a change of pole locations. The [Lean proof](Dec26PellReturn.lean) gives these statements as `fixed_cofactor` and `exact_fixed` in `ThreeCubesResearch.PellReturn`. The first theorem uses \(4x^3+d^3+3d(w^2-4j)=4n\). The second starts directly from \(x^3+y^3+z^3=n\). Both use a reduced quotient \(u/v\) for \(h\) with \(\max(\deg u,\deg v)>0\).

A Laurent polynomial in a Pell unit is a rational function over the quadratic field. Thus an identity at infinitely many distinct powers with the same coefficients and the same \(j\) is subject to this restriction. It does not exclude an isolated specialization or an identity with varying \(e\) or \(s\). An individual integral solution is outside the nonconstancy hypothesis.

## The double cover

Put
\[
 D=(4s^3-1)/3,\quad L=-2s^2e/D,\quad B=4se^2/D-L^2,
 \quad G=e^2(12j-4e)/(3D),\quad c=e^2/D .
\]
Here \(D\ne0\) since \(s^{-1}\) cannot be a rational cube root of 4. The [substitution](Dec26PellChart.lean) gives
\[
 F(h)=cw^2,\qquad F(H)=(H^3+LH-n)^2+BH^2+G,\qquad
 3BD^2=4s(s^3-1)e^2 .
\]
Upon clearing denominators the square root \(v^3w\) is polynomial by integral closure.

### A degree bound including cancellation at infinity

Write \(F=A^2Q\) with \(A,Q\) monic and \(Q\) squarefree. The [square extraction](Dec26PellCurve.lean) reduces the problem to
\[
 P=v^m Q(u/v)=cW^2,\qquad m=\deg Q .
\]
Set \(J=u'v-uv'\) and \(R=v^m Q'(u/v)\). By [homogeneous differentiation](Dec26PellBinary.lean),
\[
 JR=v^2 P'-mvv'P.
\]
Coprimality of \(Q,Q'\) gives coprimality of \(P,R\) by homogenizing Bézout and using \(\gcd(P,v)=1\). Therefore \(W\mid J\), and \(J\ne0\) with \(\deg J<2H\) for \(H=\max(\deg u,\deg v)\). In particular \(\deg P\le 2\deg J<4H\).

If \(\deg u>\deg v\), then \(\deg P=mH\). Otherwise homogenizing Bézout to a common degree \(k\) in the two multipliers gives
\(v^{m+k}=A_1 P+A_2 R\), with each multiplier of degree at most \(kH\). Thus [at least one of \(P,R\)](Dec26PellRegular.lean) has degree at least \(mH\). If \(m\ge4\), it must be \(R\). But the derivative identity then gives
\[
 \deg J + 4H\le 2H+\deg P\le 2H+2\deg J,
\]
a contradiction. Hence \(m<4\) in all cases.

### The coefficients

If \(B=G=0\), the first alternative follows. Otherwise \(F\) cannot be a square. Indeed the difference of the squares of two distinct monic cubics has degree at least three. The [sextic argument](Dec26PellSextic.lean) leaves quadratics \(A=H^2+aH+b_0\), \(Q=H^2-2aH+f\). The [coefficient comparisons](Dec26PellTail.lean) give \(B\ne0\) and
\[
 n=-2a^3,\quad 4B=3(a^2-f)^2,\quad 2L=3(f-3a^2),
 \quad G+n^2=(f-3a^2)^2 f .
\]
Since \(B+L^2=4se^2/D\ne0\),
\[
 a^2=\frac{27n^2-8L^3+24LB}{36(B+L^2)}\in\mathbb Q.
\]
The rational number \(n/a^2\) has cube \(4n\), so it is an even integer by [clearing denominators](Dec26PellIntegral.lean). Also \(3B=(3a^2+L)^2\). It follows that \(s(s^3-1)\) is a rational square.

## The slope

The [rational points calculation](Dec26PellSlope.lean) for \(y^2=t^3+1\) gives exactly the abscissas \(-1,0,2\). Taking \(t=-1/s\) rules out every remaining slope except \(s=-1/2\). Here \(D=-1/2,L=e,B=3L^2\). Consequently \(a^2-f=\pm2L\), so the constant coefficient forces \(G=0\) or \(8L^3\). This yields the asserted values of \(j\), both nonzero.

For completeness, here is the elementary descent behind that calculation. Put \(X=t+1\). If \(X\ne0\), it is positive and \(Y=y/X\) satisfies \(XY^2=X^2-3X+3\). For this curve and the companion \(U Z^2=U^2+6U-3\), every positive abscissa is a [square or three times a square](Dec26PellClasses.lean) by writing abscissa and ordinate as reduced fractions. On the companion the latter possibility \(U=3w^2\) forces \((wZ)^2=3w^4+6w^2-1\), [impossible modulo 3 and 9](Dec26PellSecond.lean).

On the first curve the involution \(X\mapsto3/X\) preserves \(Y\) and allows us to choose \(X=u^2\). One of \(2X-3\pm2uY\) is positive since their product is \(-3\). Call it \(U\). It lies on the companion with \(Z=2u\), hence \(U=w^2\). The two roots of \(q^2-(U+3)q+3=0\) are positive rational numbers because the discriminant is \(4u^2w^2\). Choose the [square abscissa](Dec26PellDescent.lean) \(x\) among them. We have
\[
 xw^2=x^2-3x+3,\qquad 4Xx(x^2-3x+3)=(x^2-3)^2.
\]

If \(X\ne1\), then \(x\ne1\) and the reduced denominator strictly decreases. To see this, write \(x=a/b\), \(X=m/k\) in lowest terms with positive denominators. Then
\[
 4mabD_0=kS^2,\qquad D_0=a^2-3ab+3b^2,\quad S=a^2-3b^2.
\]
Coprimality gives \(b\mid k\). If \(k\le b\), then \(b=k\), so \(4aD_0\mid S^2\). Since \(D_0\) is coprime to \(b(a-2b)\) and \(S-D_0=3b(a-2b)\), we get \(D_0\mid9\). Now \(a\le6\), \(b\le3\). The [finite check](Dec26PellHeight.lean) forces \(x=1\) or \(3\), both giving \(X=1\). Thus descent terminates only at \(1\). Undoing the choice between \(X\) and \(3/X\) completes the argument.
