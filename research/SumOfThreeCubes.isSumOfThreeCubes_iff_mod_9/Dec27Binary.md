# A two-equation criterion with local lifts

Given an integer \(n\), seek integers \(U,z\) with \(U\mid n-z^3\). Here \(U\) is the proposed sum of the first two coordinates. The remaining conditions are two equations in five rational parameters and one rational square test. These conditions imply a representation of \(n\) by three signed integer cubes. The outstanding question is whether the parameters can be chosen globally for every admissible \(n\).

## The criterion

For \(a,b,c,d,t\in\mathbb Q\) define
\[
\begin{aligned}
 K&=t^3+4,\qquad j=ad-bc,\\
 X(a,b)&=3t^2a+(8-t^3)b,\qquad Y(a,b)=(4-2t^3)a-12tb,\\
 m&=X(a,b)U+Y(a,b)z,\\
 P(a,b)&=(2t^3-1)a^3+9ta^2b+9t^2ab^2+(32-t^3)b^3,\\
 L(a,b)&=(a^3-8b^3-3a^2bt)U+2((a^3-2b^3)t+6ab^2)z,\\
 E&=nK(tc^2+4d^2)-(a-tb)m.
\end{aligned}
\]
Require \(KjE\ne0\), \(3EU\) a square and
\[
  2(P(a,b)+nP(c,d))=3jm,\qquad
  L(a,b)+nL(c,d)=6nj(c+dt).
\]
[Frame.solution](Dec27BinaryRotate.lean) proves sufficiency. Both equations are linear in \(U,z\). As equations in \(t\) the first is cubic and the second is linear. One can use the linear equation to solve for \(t\) whenever its coefficient is nonzero. The criterion also permits a vanishing coefficient.

## Why the test works

Set \((x,y)=(X(a,b),Y(a,b))\), \((p,q)=(X(c,d),Y(c,d))\), \(\delta=py-qx=2K^2j\). Write
\[
 (V,R,T,W)=(x^3+np^3,x^2y+np^2q,xy^2+npq^2,y^3+nq^3).
\]
Define
\[
\begin{aligned}
 G&=(32t^3-16)V+72t^2R+3t(t^3+16)T+4KW,\\
 H&=16tKV+48(t^3+1)R+72t^2T+t(32-t^3)W,\\
 B&=12t(t^3-8)p+24(t^3-2)q,\\
 F&=4V-W,\quad D=-3\delta(xH-yG),\\
 U_0&=-FH-3n\delta^2 y B,\qquad Z_0=FG+3n\delta^2 x B.
\end{aligned}
\]
The key identity is
\[
  U_0^3+4Z_0^3+C^2=4nD^3.
\]
The polynomial \(C\) has degree at most six in \(t\). Its explicit formula is [root](Dec27BinaryFamily.lean), evaluated at \(V,R,T,W,n\delta^3,t\). To keep the proof small, the calculation uses the quadratic relation
\[
  (n\delta^3)^2=(VW-RT)^2-4(VT-R^2)(RW-T^2).
\]
The [split specialization](Dec27BinarySplit.lean) supplies this relation and converts the right side of the general identity to \(4nD^3\).

The two equations give \(F=3\delta(xU+yz)\) and \(GU+Hz=-n\delta B\). Thus \(U_0=DU,\ Z_0=Dz\). The [denominator calculation](Dec27BinaryDelta.lean) gives
\[
  D=9\delta^2\big(n((4p-t^2q)^2+16t(tp+q)^2)-4K(tx+y)m\big)
    =36\delta^2K^2E .
\]
Consequently \(3DU=r^2\) for some rational \(r\). If \(U=0\), divisibility forces \(n=z^3\). Otherwise \(C/(Dr)\) is a rational difference for the pair of sum \(U\), since
\[
     4(n-z^3)=U^3+3U(C/(Dr))^2.
\]
Writing \(q=(n-z^3)/U\in\mathbb Z\), this rational difference \(w\) satisfies \(3w^2=4q-U^2\). Thus its reduced denominator has square dividing three, so \(w\) is integral. The equation modulo four gives \(w\equiv U\pmod2\). Hence \((U+w)/2,(U-w)/2\) are integers. See [pair](Dec27NormSquareTest.lean), [pair_integral](Dec27CurveScale.lean) and [the extraction theorem](Dec27BinarySolution.lean).

## Local lifts at primes dividing the level

Let \(p\ge5\) be prime with \(p\mid n\). Suppose \(U,z,w\) are integers nonzero modulo \(p\) satisfying
\[
   U^3+4z^3+3Uw^2\equiv0\pmod p .
\]
Then for **every** \(l\ge1\) the criterion has a solution over \(\mathbb Z/p^l\mathbb Z\) for the specified \(U,z\), with \(K,j,E\) units. In particular \(U=1,z=-1,w=1\) works for every such prime. The [Lean statement prime_residue](Dec27BinaryPrime.lean) only requires this first congruence. There is no assumption about the later digits of \(U,z\).

Here are the two starting choices for \((a,b,t)\) modulo \(p\). In the first take \(c=0\) and vary \(d\). In the second take \(d=0\) and vary \(c\).

| \((a,b)\) | \(t\) | \(m\) | \(K\) | square root of \(3EU\) |
|---|---|---|---|---|
| \((1,0)\) | \(-U/(2z)\) | \((U^3+4z^3)/z^2\) | \((32z^3-U^3)/(8z^3)\) | \(3Uw/z\) |
| \((0,1)\) | \(-2U/z\) | \(8U(U^3+4z^3)/z^3\) | \((4z^3-8U^3)/z^3\) | \(12U^2w/z^2\) |

The two numerators for \(K\) cannot both vanish. If they do, \(252z^3=0\), leaving only seven among the allowed primes. At seven, \(32\) is not a cube. In each row \(m\), \(P(a,b)\), and the coefficient of \(t\) in \(L(a,b)\) are units.

To lift, scale the second row by \(r\). Solve the linear equation for \(t=T(r)\), then update \(r\) using the cubic equation. In every quotient ring both updates depend on \(r\) through \(nr^2,nr^3\) alone. The denominators are units by the initial conditions. Agreement modulo \(n^i\) therefore implies agreement of the next values modulo \(n^{i+1}\). Some power of \(n\) vanishes, giving an exact fixed point in the finite ring.

The formal proof separates [fixed points and square roots](Dec27BinaryLift.lean), [the two equations](Dec27BinaryFrameLift.lean), [unit and square checks](Dec27BinaryQuality.lean), and [the two initial choices](Dec27BinaryBranches.lean).

## What changed at 59

For \(50681=1^3+3^3+37^3\), the earlier [fixed frame](Dec27NormSquare.md) fails for this triple in every order. The pairs \((U,z,w)\) for the three choices of last coordinate are \((40,1,34),(38,3,36),(4,37,2)\). They satisfy the hypotheses at 59. [lift59](Dec27Binary59.lean) gives the new local criterion in every case at every power of 59.

These local lifts only handle primes dividing \(n\) and only certify the parameter equations in the finite rings. They give no bound on the parameters or on the primes occurring in their denominators globally.
