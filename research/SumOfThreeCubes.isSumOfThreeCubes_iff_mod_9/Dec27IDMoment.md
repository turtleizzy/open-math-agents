# Repeated slopes force a fourth-power divisor

Suppose \(n\in\mathbb Z\) has \(3\parallel n\). In the
[three-coordinate construction](Dec27IDGeneralTransfer.md), allow **all**
shifts and the scale to be rational. Write
\[
 F(P)=n,\qquad F(U)=3[U,U,P]=3[U,P,P]=n(1-d),\qquad Q=U+dP.
\]
Assume \(Q=(x,y,z)\) integral and \(d\ne1\). If \(n\) is
fourth-power-free, then
\[
                         U_1P_2\ne U_2P_1
\]
and likewise for the other two pairs. In particular the three
projective ratios \((U_i:P_i)\) are distinct.
[Lean theorem](Dec27IDMomentDistinct.lean) RationalJet.distinct.
This restricts the form of a possible shift. It gives no obstruction to
integral points themselves.

## Formula at a repeated slope

Write \(U=3V,\ P=V+W,\ G=F(V)\ne0\). The first and second mixed
equations become
\[
                       [V,V,W]=0,\quad [V,W,W]=2G.
\]
At least one of \(V_1,V_2\) is nonzero, since if both vanish the
first relation forces \(W_3=0\), contradicting the second.
If \(U_1P_2=U_2P_1\), write \(W_1=rV_1,\ W_2=rV_2\).
Put \(A=V_1^3+V_2^3,\ B=V_3,\ C=W_3\). Then
\[
 A+B^3=G,\qquad Ar+B^2C=0,\qquad Ar^2+BC^2=2G .
\]
Multiplying the third equation by \(B\) and subtracting \(Br+C\)
times the second gives \(rC=-2B\). Thus \(r\ne0\) and \(r^2A=2B^3\).
Using \(n=A(1+r)^3+(B+C)^3,\ z=3B+d(B+C)\) yields
\[
 r^3n=(r+4)(2r-1)(r^2+2)B^3,\qquad
 (r+4)(2r-1)(1-d)=27r,
\]
\[
 z r(r+4)(2r-1)=B(8r^3-3r^2+24r+8).
\]
Writing \(r=a/b\) in lowest terms gives the
[integer equation](Dec27IDMomentFormula.lean)
\[
 z^3L^4(a^2+2b^2)=n b R^3,\qquad
 L=(a+4b)(2a-b),\quad R=8a^3-3a^2b+24ab^2+8b^3.                 \tag{1}
\]

## Eliminating the exceptional prime

Since the output is integral at this level, \(3\nmid z\).
If \(3\mid L\), write \(a=3c-b\), with \(3\nmid b\). Cancelling
\(3^9\) in (1) gives
\[
 z^3(c+b)^4(2c-b)^4(3c^2-2bc+b^2)=
 n b(8c^3-9bc^2+6b^2c-b^3)^3 .
\]
Reduction modulo three shows \(3\mid c+b\), since the last factor
on the left reduces to \(b(c+b)\). Put \(c=3u-b\). The left side
is divisible by \(3^8\), but the cubic in parentheses on the right
is \(3(-8b^3+48b^2u-99bu^2+72u^3)\), divisible exactly once by
three. The right side is therefore divisible exactly four times by
three, impossible. [Lean proof](Dec27IDMomentResidue.lean).

## Two bounded divisors

If \(n\) is fourth-power-free, \(L^4\mid n(bR)^3\) implies \(L\mid bR\).
Indeed, writing \(bR/L=k/m\) in lowest terms gives \(m\mid L\)
and \(Lm^3\mid nk^3\), so \(m^4\mid n\).
Reducing \(R\) modulo \(a+4b\) gives \(-648b^3\). Reducing \(bR\)
modulo \(2a-b\) gives \(324a^4\). By coprimality,
\[
                     a+4b\mid648,\qquad 2a-b\mid324.
\]
Since \(3\nmid L\), these reduce to divisors of \(8,4\), respectively.
They imply \(|a|,|b|\le2\). None of the resulting pairs has both
entries nonzero and satisfies both divisibilities.
[Lean divisor argument](Dec27IDMomentDivisor.lean) ·
[Lean finite check](Dec27IDMomentBound.lean).
