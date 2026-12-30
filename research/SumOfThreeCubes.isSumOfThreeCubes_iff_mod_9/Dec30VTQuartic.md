# Pell rows with two linear cube tests

This is an auxiliary family for the [toric reduction](Dec30VT.md).
It lowers the height used by the cube detector. The construction of
a progression below is conditional on one gcd at a fundamental Pell
unit. Even with that gcd, a sufficiently small passing point is open.

## The identity

Use a [Chart](Dec30VTForm.lean) at nonzero level \(n\) with integers
\(a,b,s,\ell,k\) satisfying
\[
 a-b=4ns,\quad n\ell=2s(2a+b),\quad nk^3=4s^2(8a+b),
 \quad4s\mid\ell^2,\quad k\mid\ell,\quad k\mid4s,
 \quad\gcd(n,b)=1,\quad |b|,|k|>1.
\]
Define
\[
 P=nU-abV,\quad W=U+4saV,\quad
 Q=U^2-2sbUV+\ell abV^2 .
\]
Then
\[
 A=PU^3,\quad B=b^2VW^3,\quad C=k^3 bP^2V^2,\quad D=kbPVUW
\]
satisfy \(A+B+C=nQ^2,\ ABC=D^3\).
Set \(\Delta=(sb)^2-\ell ab\) and \(U=x+sbV\). The condition
\(Q=1\) is exactly \(x^2-\Delta V^2=1\).
If \(V\ne0\) and \(\gcd(n,V)=1\), then \(D\ne0\) and
\(\gcd(A,B)=1\) by the [factor identities](Dec30VTPrime.lean).
Thus a [single cube condition](Dec30VTRecover.lean) suffices.
\[
 C\text{ is a cube}\quad\Longleftrightarrow\quad
 P,\ b^2V\text{ are both cubes}\quad\Longleftrightarrow\quad
 A/B\in\mathbb Q^{\times3}.
\]

## Exact overlap and fourth-root bound

The [shared gcd](Dec30VTPrice.lean) is
\[
 \gcd(AB,BC,CA)=|bPV|\gcd(|b|,|k^3PV|).
\]
For the product \(R\) of primes with valuation nonzero modulo three
in \(AB^2\), the identity \(AB^2=bPV^2(bUW^2)^3\) gives
\(R\mid |bPV|\). Hence \(|k|^3R^2\le|b C|\).

It costs less to test the two linear factors separately. Let
\(H=\max(|P|,|bV|)\) and \(S=\max(|A|,|B|,|C|)\).
Using \(a^2V=nW-P\), [Chart.price_fourth](Dec30VTFourth.lean) gives
for \(a\ne0\)
\[
 H^4\le\left(8|n|^3+4a^2|b|+8|n|^3b^2+4|b|^3\right)S .
\]
If \(P,b^2V\) are unit cubes at \(t\) successive primes of the
[rapid sequence](Dec30WT.md) after step \(i\), then
\(9\cdot2^i b_0(H)<3^t\) suffices for recovery, where
\(b_0(H)=H(d+1)(d+2)(d+3)\), \(d=\lfloor\log_2H\rfloor\).
See [detect_fourth](Dec30VTDetect.lean).

## Two explicit coefficient families

* [Ordinary](Dec30VTChart.lean). Take \(r\ne0\) and set
  \(a=1+16(rn)^3,\ b=1-128(rn)^3,\ s=36r^3n^2,\)
  \(\ell=72r^3n(2a+b),\ k=36r^2n\).
  Here \(361|r|^3R^2\le|C|\).
* [Ramified](Dec30VTHard.lean). For \(n=3w,\ 3\nmid w\), take
  \(u\equiv2w\bmod9,\ t=(1+(uw)^3)/3\).
  Set \(a=16t-5,\ b=43-128t,\ s=4u^3w^2,\)
  \(\ell=8u^3w(11-32t),\ k=4u^2w\).

Both choices give \(\Delta>0\) and \(a\ell\ne0\)
by [validity](Dec30VTValidity.lean). A square discriminant would
give \(Q=0\) at \(V=1\) and a nondegenerate toric row of level zero,
contradicting Fermat's theorem for exponent three.
Thus a fundamental unit \(e=x_1+Y_1\sqrt{\Delta}\) exists. Since
\(Y_1\mid Y_j\) for every power of this unit, a positive unit
with second coordinate coprime to \(3n\) exists exactly when
\(\gcd(3n,Y_1)=1\). See [Chart.fundamental](Dec30VTFundamental.lean).

Assume this gcd is one. In the ordinary family require \(9\mid r\)
and \(n\equiv0,\pm1,\pm2\bmod9\). In the ramified family use any of
the indicated \(u\). Then [Ordinary.safe and Ramified.safe](Dec30VTStrong.lean)
give an infinite arithmetic progression of positive powers of \(e\)
with \(V\) coprime to \(3n\), \(D\ne0\), \(\gcd(A,B)=1\) and
\(A,B,C\) each a cube modulo every power of \(3n\).

## Additional local primes

On such a progression, for a sufficiently late start in any universal
sequence and any finite length, an entire subprogression has both
\(P,b^2V\) unit cubes at all the specified primes. See
[Chart.Path.block](Dec30VTBlock.lean). In a split reduction write
\(r_0^2=\Delta,\ Z=x+r_0V,\ T=b(ns-a)\). Then
\[
 2r_0 ZP=(nr_0+T)Z^2+(nr_0-T),\qquad
 2r_0 Zb^2V=b^2(Z^2-1).
\]
The coefficients \(nr_0\pm T\) are nonzero away from the fixed
exceptional primes, since \(T^2-n^2\Delta=a^3b\). These binomials
have distinct roots as polynomials in \(Z^2\). A shift \(Z=z w^3\)
keeps the denominator in a fixed cube class, so the [pair
lemma](Dec30VTTarget.lean) and the [long period](Dec30VTPeriod.lean)
give simultaneous tests.

## A warning about ninth powers

For \(b\mid\Delta\) and any Pell unit \(e\) with first coordinate
\(x>1\), the integer \(b^2Y_9\) cannot be a cube. Indeed
\(Y_9=Y_3(2X_3-1)(2X_3+1)\) and one of the last two factors is
coprime to \(3\), the other factor, \(b\) and \(Y_3\).
That factor would have to be a cube. Yet
\(2X_3=(2x)^3-3(2x)\), placing both factors strictly between
\((2x-1)^3\) and \((2x)^3\).
See [ninth and Chart.blocked](Dec30VTNine.lean).
The first ordinary construction for \(n\equiv\pm1\bmod9\)
used exponents divisible by 27. [Switching](Dec30VTSwitch.lean)
to \(P\equiv27\bmod243\) instead permits a second coordinate
coprime to three. A further necessary condition follows from
\(P\equiv nx\bmod b\) and \(x^2\equiv1\bmod b\). If \(P\) is
a cube then \(n\) must be a cube modulo \(b\).

The statements named above are in `ThreeCubesResearch.VT` and
[checked in Lean](Dec30VTFinal.lean) with only the standard axioms.
The last observation about \(n\bmod b\) follows directly on paper.
