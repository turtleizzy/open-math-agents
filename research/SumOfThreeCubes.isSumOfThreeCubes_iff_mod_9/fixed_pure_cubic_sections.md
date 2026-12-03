# Integral points on the tangent over the cube root of two

Put \(\theta=\sqrt[3]2\), \(K=\mathbb Q(\theta)\). On every level \(3k\) there is a triple of algebraic integers in the single field \(K\), lying on the boundary tangent plane \(\theta(x+y)+2z=0\). For \(k=2j\) one can take \((j+1,j-1,-\theta j)\). For \(k=2j+1\) take \(((j+1)\theta^2,j\theta^2,-k)\). Lean proves both cases in any characteristic-zero integral domain containing a cube root of two. Every point of the plane on a nonzero level generates \(K\) when its coordinates lie in \(K\), since \(\theta=-2z/(x+y)\). The boundary point is \((1:1:-\theta:0)\). [Uniform existence and field recovery](FixedPureCubicSections.lean) · [Degree required at three](fixed_quadratic_tangent.md)

## All the integral points on the plane

Write \(x=a+b,\ y=a-b,\ z=-\theta a\). The identity \(x^3+y^3+z^3=6ab^2\) reduces the problem on the plane to \(2ab^2=k\). The ring of integers is \(O=\mathbb Z[\theta]\). The power-basis discriminant is \(-108\), and \(\theta,\theta+1\) are Eisenstein generators at two and three respectively. At the unique prime above two normalize \(v(\theta)=1\), so \(v(2)=3\) and the residue field is \(\mathbb F_2\). [Integral basis and local Eisenstein criterion](https://kconrad.math.uconn.edu/blurbs/gradnumthy/totram.pdf)

At every odd prime, integrality of \(x,y\) implies integrality of \(a,b\). At two the coordinate \(z\) requires \(v(a)\ge-1\). If either \(a\) or \(b\) has negative valuation, their valuations agree since \(a+b\) is integral. Consequently the negative case has \(v(a)=v(b)=-1\) and \(v(k)=0\). For nonzero even \(k\) the complete answer is all \(a,b\in O\) satisfying \(ab^2=k/2\). For odd \(k\) the complete answer is \(A=\theta a,\ B=\theta b\) in \(O\) with \(AB^2=k\). In the latter case \(A,B\) are units at two, so both \(A+B\) and \(A-B\) vanish modulo \(\theta\) and all three coordinates are integral.

These descriptions give infinitely many distinct triples at each fixed nonzero level. Take any \(m\ge0\) and \(u=(1+\theta+\theta^2)^m,\ w=(\theta-1)^m\). Then \(uw=1\). For even \(k\) use \(b=u,\ a=(k/2)w^2\). For odd \(k\) use \(B=u,\ A=kw^2\). The difference \(x-y\) grows in the real embedding. At any prime \(p\nmid 2k\) where \(2\) has no cube root modulo \(p\), no reduction of a point on this plane over a residue extension can have all three coordinates in \(\mathbb F_p\). Indeed \(x+y\ne0\) there, and the field-recovery identity recovers a cube root of two from the three reduced coordinates. [Identities for the two unit families](FixedPureCubicSections.lean)

## When a lateral coordinate is a rational integer

Consider \(x=a+b\in\mathbb Z\) with \(b\notin\mathbb Q\). The same classification applies to \(y\) by replacing \(b\) by \(-b\). The equation \(2(x-b)b^2=k\) gives the minimal polynomial
\[
 b^3-xb^2+k/2=0 .
\]
It follows that \(\operatorname{Tr}(b)=x\), the second symmetric function is zero and \(N(b)=-k/2\). For \(b=A+B\theta+C\theta^2\) the latter two invariants are \(3(A^2-2BC)\) and \(A^3+2B^3+4C^3-6ABC\). [Characteristic polynomial](PureCubicMixedTrace.lean)

For even \(k\) the coefficients are integers, so \(A^2=2BC\). On removing the common content, \(B,C\) are coprime up to signs, since a prime dividing both would divide \(A\). The odd prime exponents of \(B,C\) are even. Exactly one of \(B,C\) is even and its exponent at two is odd. This gives
\[
 (A,B,C)=d(2uv,2u^2,v^2)\quad\hbox{or}\quad d(2uv,u^2,2v^2),\qquad (u,v)=1,
\]
with \(d\) signed. The cases \(BC=0\) are obtained on the axes. Substituting in the norm gives respectively
\[
 k=-8d^3(2u^3-v^3)^2,\qquad k=-4d^3(u^3-4v^3)^2 .
\]
Conversely these formulas give integral points with \(x=3A,\ a=x-b\) whenever the selected \(b\) is nonrational and \(k\ne0\).

For odd \(k\), \(\theta b\in O\) is a unit above two. Hence \(b=A+B\theta+(C/2)\theta^2\) for integers \(A,B,C\) with \(C\) odd. Now \(A^2=BC\), so \((A,B,C)=d(uv,u^2,v^2)\), where \(d,v\) are odd and \((u,v)=1\). Here
\[
 k=-d^3(2u^3-v^3)^2.
\]
The converse follows from the same characteristic polynomial. The two numbers \(a=x-b\) and \(b\) have valuation \(-1\) at \(\theta\), and \(\theta a,\theta b\) are integral, which verifies integrality of the full point. All three formulas force \(|k|\) to be powerful, meaning that every prime divisor occurs at least twice. There are \(O(\sqrt X)\) such \(|k|\le X\), by writing a powerful integer as \(r^2s^3\) with \(s\) squarefree. In particular for squarefree odd \(|k|>1\) the whole tangent has no integral point with rational \(x\) or \(y\). Indeed rational \(b\) would have valuation at two divisible by three. [Norm factorizations](PureCubicMixedTrace.lean)

## An ordinary rational point on the mixed-coordinate fiber

In the odd branch with \(d=1\) an algebraic integer triple is
\[
 (3uv,\ uv-2u^2\theta-v^2\theta^2,\ (v-u\theta)^2).
\]
Its level is \(-3(2u^3-v^3)^2\). Set \(a=u^3,\ b=v^3,\ q=13a^2+5ab+b^2,\ D=3u q\). An ordinary rational triple on the same fiber has first coordinate \(3uv\) and the other two coordinates
\[
 Y=-\frac{89a^3+69a^2b+6ab^2-b^3}{D},\qquad
 Z=-\frac{19a^3+66a^2b+21ab^2+b^3}{D}.
\]
One derivation takes the elliptic trace of the three conjugate marks on \(Y^3+Z^3=-3(a+b)(4a+b)\), with the rational flex at infinity as origin. In plane coordinates \(l=Y+Z,\ d'=Y-Z\), use a conic \(A l^2+B l d'+C l+E=0\) through the conjugates and twice through that flex. Its remaining intersection gives the displayed pair up to interchange. Substitution gives the cube-sum identity independently of this derivation. [Mixed point and ordinary identity](PureCubicMixedTrace.lean)

For coprime \(u,v\), \(u\ne0\), \(3\nmid 2u^3-v^3\), **each** of \(Y,Z\) has reduced denominator \(3|u|q\). Modulo \(u\) the unsigned numerators are \(-v^9,v^9\). Modulo \(q\) they reduce to \(27a^2(b-2a)\) and \(-27a^2(b+7a)\). A common prime larger than three would have to divide \(a\) or make \(b=2a,-7a\) respectively. The first case contradicts primitivity and \(q=0\), and in the second \(q=27a^2\) in either case. At three the hard hypothesis makes \(q\) and both numerators units. Also \(q>0\), since \(4q=(2b+5a)^2+27a^2\). Every prime of \(q\) is \(1\bmod3\) under these conditions: \(q\) is odd for primitive \(u,v\), and a prime \(p>3\) dividing \(q\) sees a square root of \(-3\). The first coordinate \(3uv\) itself prevents a 3-integral rational point on this entire hard fiber by reduction modulo nine. [Primitivity and norm certificates](PureCubicMixedTrace.lean)
