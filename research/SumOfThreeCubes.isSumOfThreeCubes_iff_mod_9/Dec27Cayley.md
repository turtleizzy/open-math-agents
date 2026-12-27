# Projecting a line on a Cayley cubic

This is a sufficient condition for representing a specified integer and a
description of the planes it tests. The [local construction](Dec27CayleyPlanes.md)
explains what remains difficult even when every local test succeeds.

## A constant symmetric function

Take \(f(t)=t(t-x)(t-y)(t-z)\). At the four labelled roots \(r=0,x,y,z\)
form \(V_r=f'(r)(l-mr)\), and write \(a=V_0=-xyzl\).
Let \(\Delta=(xyz(x-y)(x-z)(y-z))^2\). Then

\[
 e_3(V)=\Delta m^3.
\]

For distinct roots this follows by summing the four reciprocals using
the partial fractions for \(1/f\), then multiplying by the product of
the entries. [Dec27Cayley.lean](Dec27Cayley.lean) proves it by a polynomial
identity including all degeneracies. For fixed \(m\), varying \(l\)
traces a line with constant third elementary symmetric function.

Put \(T=-\sum V_r/2\) and \(U_r=(T+V_r)/2\).
The four cubes sum to \((2T^3+3e_3(V))/8\). Projecting off root zero gives
\((X,Y,Z)=(U_x,U_y,U_z)\) with

\[
 S=X+Y+Z=(T-a)/2,\qquad
 8(X^3+Y^3+Z^3)=2T^3+3\Delta m^3-(T+a)^3.
\]

Thus we can use the last expression to impose level \(8n\). Over the
rationals it suffices in addition to impose integrality of \(S\) and
\(X^2+Y^2+Z^2\), by the [power sum lemma](Dec27FourChords.md). The theorem
`Cayley.sufficient` concludes the original predicate for this \(n\).

## The image for fixed parameters

Set
\[
 A_x=x^2(y+z-x),\qquad B_x=x^2(x-y)(x-z),
 \qquad R_x(A)=A_y+A_z-A_x
\]
and rotate cyclically. Then \(2(Y+Z)=A_xl+B_xm\), so
\(4X=R_x(A)l+R_x(B)m\). The cross product \(R(A)\times R(B)\) is \(2N\) with

\[
 N_x=x^2(z-y)\left((y+z)(x-y-z)^3+
 2yz(2x-y-z)(x-y-z)+2(yz)^2\right).
\]

Whenever \(N\ne0\), the rational image is exactly
\(N_xX+N_yY+N_zZ=0\). For example when \(N_x\ne0\),
\[
 lN_x=2(YR_z(B)-ZR_y(B)),\qquad
 mN_x=2(ZR_y(A)-YR_z(A)).
\]
See [Dec27CayleyNormal.lean](Dec27CayleyNormal.lean).
With integer \(x,y,z\), all three rotations show that both denominators
at an integral image divide the gcd of the three normal entries.
This holds locally as well.

## A restriction on integral points

For integer \(x,y,z\) the difference \(N_y-N_z\) is divisible by \(x^2\).
Consequently if \(d\mid x\) and \((d,N_y)=1\), the plane equation gives
\[
 N_y(Y+Z)=(N_y-N_z)Z-N_xX,\qquad d^2\mid Y+Z.
\]
With the analogous hypotheses for \(e\mid y\) and \(f\mid z\),
\[
 (def)^2\mid S^3-n=3(Y+Z)(Z+X)(X+Y).
\]
[Dec27CayleyDiv.lean](Dec27CayleyDiv.lean) proves this with the coprimality
hypotheses stated for the squares of the divisors. There is no requirement
that \(d,e,f\) be pairwise coprime.

[Dec27CayleyLimit.lean](Dec27CayleyLimit.lean) and
[Dec27CayleyBoundary.lean](Dec27CayleyBoundary.lean) verify the polynomial
expansions, discriminant identity and finite certificates used in the
[argument on paper](Dec27CayleyPlanes.md).
