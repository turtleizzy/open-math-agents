# Excluding a half-integral minimum in every degree

**Theorem on paper.** Take a nonconstant polynomial triple through a
point integral at three as in [the degree bound](Dec29WildNine.md),
with cube sum \(3(c+\epsilon T)\), \(v_3(c)=0\), and the point at zero.
If \(\rho\ge 1/2\) and \(3\rho\) is a half-integer, the minimum
coordinate valuation at weight \(\rho\) cannot equal \(-1/2\). Here
a half-integer means an element of \(\tfrac12\mathbb Z\).
There is no degree restriction.

This continues the [earlier integral radius](Dec28GRArtin.md),
[outer weight](Dec28GROuter.md) and [multiplicity](Dec28GRMultiplicity.md)
arguments. They obtained divisibility of all root multiplicities by
243 in a particular case. The descent below excludes the residue
equations themselves. For the linear target the earlier bound
[of 66](Dec28GRSixty.md) also precedes the bound of 72.

## The two polynomial equations

Use \(U=x+y,\ D=(x-y)/2,\ S=x+y+z,\ A=x+z,\ B=-y-z\).
The notation and projection estimates are from
[the proof for degree 72](Dec29WildNine.md#projecting-to-degrees-divisible-by-three).
If the minimum is \(-1/2\), permute so \(x,y\) have opposite leading
terms. Then \(D,A,B\) have valuation \(-1/2\) and \(v_\rho(U)>-1/2\).
By the pair norm estimate every leading exponent of \(U\) is divisible
by three. Its valuation is a half-integer, hence zero by the constant
term. The identity
\[
 3 U D^2-3U^3/4+3U^2S-3US^2+S^3=3(c+\epsilon T)                     \tag{1}
\]
gives \(v_\rho(S)=0\), since \(v_\rho(z)>-1/2\) and \(S=U+z\).
More directly, (1) groups the terms other than \(S^3+3UD^2\)
as \(-3U(z+S)^2/4\), of positive valuation.

Put \(\pi^2=3\) and substitute \(T=3^\rho t\) using compatible powers.
The estimates on \(A,B\) give \(v_\rho(D-D^\flat(T^3))\ge0\).
The discarded terms of \(U,S\) have valuation at least \(1/2\),
by (2) in the degree proof and \(A-B=2S-U\). Thus for
\(D_1=\pi D\), the three polynomials \(D_1,U,S\) have reductions
\(M,P,Q\) over \(\mathbb F_3\) and the next terms occur no earlier
than valuation \(1/2\). In particular \(M\ne0,\ M(0)=0\). Reducing (1)
gives
\[
                     M^2P+Q^3=0 .                                \tag{2}
\]
The polynomials \(M,P\) are coprime. Otherwise at an unramified lift
of a common root of the reductions, \(D_1,U,S\) would all have
valuation at least \(1/2\). In (1) every summand on the left would
then have valuation at least \(3/2\), whereas the right has valuation one.

Here is the next congruence, including details to handle any
ramification of the powers of three. By (2) and coprimality
\(M=J^3,\ P=H^3,\ Q=-J^2 H\) for polynomials over \(\mathbb F_3\).
This follows either by differentiation or by unique factorization.
Choose integral polynomial lifts \(J_0,H_0\) and use
\(M_0=J_0^3,\ P_0=H_0^3,\ Q_0=-J_0^2 H_0\), so (2) lifts exactly.
Write \(D_1=M_0+\Delta,\ U=P_0+\eta,\ S=Q_0+\xi\),
where each correction has valuation at least \(1/2\).

At all valuations strictly between zero and one, equation (1)
in these variables gives
\[
                 2M_0P_0\Delta+M_0^2\eta\equiv0\pmod{3}.
\]
In particular, modulo 3 the correction \(\Delta\) is a multiple of
\(M_0\). Indeed cancel the Gauss unit \(M_0\), then use a lift
of Bézout for \(P,M\) modulo 3. Consequently \(D_1^2\) vanishes
modulo the ideal \((M_0,3\pi)\), since even the square of an error of
valuation one vanishes. The same holds for \(S^3\), since \(Q_0^3\)
is divisible by \(M_0\), and for \(3US^2\) since \(M_0\mid Q_0^2\).
Thus reducing (1) modulo this ideal gives, after removing 3,
\[
                     M\mid P^2 Q-(P-\kappa)^3,\qquad
                       \kappa=-\bar c\ne0.                         \tag{3}
\]
For the removal, if \(3f=M_0g+3\pi h\) with integral coefficients,
then \(g\) is divisible by 3 by the Gauss valuation. The same argument
works for fractional powers in the coefficient field.

## Infinite descent in the residue field

The [Lean theorem](Dec29WildStopOuter.lean) proves that (2) and (3)
imply \(\deg M=0\), impossible. The proof starts directly from (2),(3).
In fact (3) already gives coprimality of \(M,P\). Substituting
\(M=J^3,\ P=H^3,\ Q=-J^2H\) yields
\[
           J^3\mid H^7 J^2-(\kappa-H)^9,\qquad (J,H)=1 .           \tag{4}
\]

Assume \(J\) nonconstant. [Differentiate](Dec29WildStopDerivative.lean)
(4) in characteristic three. After cancelling one \(J\) and reducing
modulo \(J\) we get \(J\mid J'\), so \(J'=0\) by degree. Substituting
back gives \(J\mid H'\). Thus the remainder of \(H\) modulo \(J\)
also has derivative divisible by \(J\), forcing that derivative to
vanish. Write
\[
                       J=J_1^3,\qquad H\bmod J=H_1^3.
\]
[Replacing](Dec29WildStopDivision.lean) \(H\) by its remainder
preserves (4), since the seventh power is multiplied by \(J^2\)
and the ninth power is additive. Taking cube roots now gives (4)
for \(J_1,H_1\) with \(\deg J_1=\deg J/3>0\), a contradiction by
[strong induction](Dec29WildStopDescent.lean).

The Lean proofs cover the residue equations and descent. The valuation
arguments giving these equations are on paper. The result makes no
assertion about existence of isolated integer triples or about other
negative minima.
