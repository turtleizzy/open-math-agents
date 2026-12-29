# Linear common denominators and pair sums

Let \(K\in\mathbf Q^\times\) and \(P,Q,R\in\mathbf Q[t]\) be primitive, meaning they have no nonconstant common divisor. Suppose
\[
 P^3+Q^3+R^3=Kt(t-1)^3.
\]
This is precisely the identity for a rational section at level \(Kt\) with reduced common denominator \(t-1\). A nonzero rational root of any linear denominator can be brought to \(1\) by rescaling the parameter. The case of a linear denominator vanishing at the origin has a [separate bound](Dec29AGIMonomial.md).

**Claim.** Put \(d=\max(\deg P,\deg Q,\deg R)\). After permutation, \(S=P+Q\) has degree \(s<d\). Then \(s\ge2\), \(d=s+3k\) with \(1\le k\le 3s-2\), and \(\deg R=s+2k\). In particular every pair sum has degree at least two and \(d\ge5\).

## Aligning the endpoints

We have \(d\ge2\). The leading vector of coefficients of degree \(d\) and the constant vector have the form of a permutation of \((c,-c,0)\) for nonzero rational \(c\) by Fermat's theorem for exponent three. The same holds for the vector at \(1\) by primitivity. To align the endpoints, use the [norm argument](polynomial_flex_alignment.md) for \(B=P^2-PQ+Q^2\). This has degree \(2d\) and is nonzero at \(0\) and \(1\). In the quotient by \(B\),
\[
 Kt=(R/(t-1))^3.
\]
Taking the norm gives \(K^{2d}B(0)/\operatorname{lc}(B)\) a rational cube. The same is true for every pair. Distinct zero coordinates in the leading and constant vectors would force two of these cubes to be in ratio nine, a contradiction.

After permutation \(R(0)=0,\ \deg R<d,\ D=P-Q\) has degree \(d\) and \(D(0)\ne0\). Thus \(S=P+Q\) has degree less than \(d\) and has order one at \(0\), since \(SB=Kt(t-1)^3-R^3\) has order one there. The degree \(s+2d\) of \(SB\) is strictly larger than four. Consequently \(s+2d=3\deg R\), giving the claimed degrees with some \(k\ge1\).

## A derivative bound

Set \(A=S/t,\ U=R/t\). The equation becomes
\[
 3A D^2+4t^2U^3=H,\qquad H=4K(t-1)^3-t^2 A^3.
\]
Thus
\[
 D\ \mid\ tU H'-(2U+3tU')H.
\]
Indeed the operator on the right annihilates \(4t^2U^3\), and every term obtained by applying it to \(3AD^2\) is divisible by \(D\). Its output on \(H\) is nonzero of degree \(\deg U+\deg H\) since the leading coefficient is multiplied by \(\operatorname{lc}(U)(\deg H-2-3\deg U)\ne0\). For \(s\ge2\), \(\deg H=3s-1,\ \deg U=s+2k-1\), giving \(k\le 3s-2\). For \(s=1\) one has \(\deg H=3,\ \deg U=2k\), giving \(k\le2\).

## Excluding \(s=1\)

After dividing the three numerators by the nonzero constant \(A\) and adjusting \(K\), take \(A=1\). Since the leading terms satisfy \(3\operatorname{lc}(D)^2+4\operatorname{lc}(U)^3=0\), write \(D=6q^3 W,\ U=-3q^2 V\) with \(W,V\) monic and \(q\in\mathbf Q^\times\), for instance \(q=-\operatorname{lc}(D)/(2\operatorname{lc}(U))\). Now
\[
 108q^6(W^2-t^2 V^3)=4K(t-1)^3-t^2.
\]
Here \(\deg W=3k+1,\ \deg V=2k\). There is at most one monic \(W\) with \(\deg(W^2-t^2V^3)<\deg W\), since the difference of two such squares is divisible by the sum of the two monic polynomials. In each case we can therefore determine \(W\) by directly checking a candidate.

For \(k=1\), put \(V=(t+a)^2+b\). Then \(8W=8t(t+a)^3+12bt(t+a)+3b^2\), since substitution gives
\[
 64(W^2-t^2V^3)=b^2(48at^3+(96a^2+8b)t^2+(48a^3+72ab)t+9b^2).
\]
We must have \(b\ne0\). Comparing the constant, cubic and linear coefficients gives
\[
 a=-3b^2/16,\qquad 16a^3+24ab+9b^2=0.
\]
Eliminating \(a\) gives \((b+4)(3b^3-12b^2+48b-64)=0\). The second factor would imply \(((4-b)/b)^3=2\), impossible by the valuation at two. In the first case \(b=-4,\ a=-3\). The ratio of the quadratic coefficient to the constant is \(52/9\), while the required ratio is \(3+1/(4K)<3\) since the constant term is positive.

For \(k=2\), write \(V=L^2+B\) with \(L=t^2+at+b,\ B=xt+y\), determined by its top three coefficients. Put \(C=x^2t+2xy-ax^2\). Then \(8W=8tL^3+12tLB+3C\), since
\[
 \begin{aligned}
 64(W^2-t^2 V^3)&=(48tL^2+72tB)(LC-tB^2)+8t^2 B^3+9 C^2,\\
 LC-tB^2&=(bx^2-(y-ax)^2)t+r,\qquad r=b(2xy-ax^2).
 \end{aligned}
\]
This has degree at most six. For degree at most three the coefficients of degrees six, five and four successively require
\[
 bx^2=(y-ax)^2,\qquad 6r+x^3=0,\qquad 4ar+x^2y=0.
\]
If \(x=0\) we get \(y=0\) and the remainder is zero. Otherwise the last two equations give \(y=2ax/3\), and the first gives \(b=a^2/9\). Then \(x=-2a^3/9\). Writing \(u=-a/3\), the remainder is
\[
 64(W^2-t^2V^3)=432u^{11}(4t^3-17ut^2+14u^2t+27u^3).
\]
The constant and cubic coefficients must be opposite, forcing \((-3u)^3=4\), again impossible over the rationals. This proves the claim.

[The Lean file](Dec29AGILinear.lean) checks the derivative identity for \(A=1\), the square remainders, coefficient deductions and both contradictions over the rationals. The norm and degree arguments and the passage from polynomials to the coefficient equations are on paper. Higher-degree pair sums remain possible by these tests. No general integral construction follows.
