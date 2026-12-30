# Finite bounded errors at the two-thirds scale

Fix a nonzero integer \(n\) having an odd prime \(p\) with \(3\nmid v_p(n)\). Equivalently \(n\) is outside the three rational cube classes of \(1,2,4\). This includes both classes \(3,-3\bmod9\). Consider
\[
       Y^3-n=(X+Z-e)(X^2-XZ+Z^2).
\]
Zero error \(e=0\) gives \(n=Y^3-X^3-Z^3\).

1. For any positive constants \(A,B\), there are only finitely many integer solutions with \(|e|\le A\) and \(|Z|\le B|Y|^{2/3}\). Thus the bound holds for every fixed width at this scale.
2. For \(X,Y,Z\in\mathbf Q[T]\) and \(e\in\mathbf Q\), the inequality \(3\deg Z\le2\deg Y\) forces all three polynomials to be constant. Here the degree of zero may be taken to be zero. In particular if \(Y\) is nonconstant and has largest degree, then
   \[
       3\mid\deg Y,\qquad \deg Y\ge6,\qquad
       \min(\deg X,\deg Z)>\tfrac23\deg Y.
   \]
   The polynomial statements also hold for rational \(n\) under the same valuation hypothesis.

The second theorem is verified in Lean. The first uses a finiteness theorem outside Lean. Neither assertion rules out the integral triples at the given level.

## The discriminant

Put \(a=X-Y\). As a quadratic in \(Y\) the equation has discriminant
\[
\begin{split}
 H(Z)={}&-4(3a-e)Z^3+3e(4a-e)Z^2-6a^2eZ\\
        &\hspace{2em}{}-3a^4+4a^3e-4(3a-e)n\\
      ={}&\big(2(3a-e)Y+eZ+3a^2-2ae\big)^2 .
\end{split}
\]
Let \(u=3a-e,\ v=a(3a^2-3ae+e^2)\), so \(9v=u^3+e^3\). The cubic discriminant of \(H\) is
\[
               -432u\big(n(u^3-3v+8n)^2-(4n-v)^3\big).
\]
If \(u\ne0\) and this vanishes, \(w=(4n-v)/n\) and \(y=(u^3-3v+8n)/n\) satisfy \(y^2=w^3\). Write \(w=r^2,\ y=r^3\) over \(\mathbf Q\), using \(r=y/w\) or zero. With \(k=(r-2)/3\) one obtains
\[
       (u/3)^3=n k^2(k+1),\qquad
       (-e/3)^3=n k(k+2)^2.
\]
This is impossible at \(p\). Indeed \(k,k+1\) are nonzero. If \(v_p(k)<0\) the first identity alone gives \(3\mid v_p(n)\). For \(v_p(k)=0\), at least one of \(k+1,k+2\) is a unit, so use the corresponding identity. For \(v_p(k)>0\) both shifts are units because \(p\ne2\). Subtracting the two valuation congruences gives \(3\mid v_p(k)\), then \(3\mid v_p(n)\). This shows smoothness without a rational-point computation on an auxiliary elliptic curve.

For the exceptional shift \(u=0\) the original equation simplifies to
\[
           a^3-n=(Z-a)\big(3aY+(Z-a)^2\big).
\]
This is precisely the slice studied in [the integer exchange](Dec29ICN.md). Since \(n\) is not a cube the left side is nonzero, and \(a=0\) would give \(n=(-Z)^3\).

## Integral rows

For a fixed integer pair \(a,e\), when \(3a=e\) the divisor equation above leaves only finitely many choices of \(Z\), and each fixes \(Y\). Otherwise the square identity gives integral points on the nonsingular elliptic curve \(W^2=H(Z)\). There are only finitely many by [Siegel's theorem, Silverman IX.3](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=293). The nonzero coefficient \(2u\) recovers \(Y\).

In the stated region \(|X|\ll_{A,B,n}1+|Y|\) by the equation, since for \(|X|\) much larger than \(|Y|+|Z|+A+|n|+1\) the right side has size comparable to \(|X|^3\). If \(|Y|\ge1\),
\[
  |X-Y|\,(X^2+XY+Y^2)
   = |e(X^2-XZ+Z^2)-Z^3-n| \ll_{A,B,n}|Y|^2 .
\]
The second factor is at least \(3Y^2/4\), proving boundedness of \(a\) and hence finiteness. The cases of bounded \(Y\) already have all variables bounded. The same argument gives finiteness for rational rows of any fixed bounded common denominator by clearing it and scaling \(n\) by a cube.

## Polynomial rows

Let \(m=\max(\deg X,\deg Y)\). The corresponding degree comparison gives \(\deg(X-Y)=0\), since for \(m>0\) the quadratic \(X^2+XY+Y^2\) has degree \(2m\). Now \(a\) is constant. The divisor case \(3a=e\) gives constants as before. Otherwise \(W^2=H(Z)\) gives \(W\mid Z'\) by differentiation and the Bézout identity for \(H,H'\). If \(\deg Z>0\), this contradicts \(2\deg W=3\deg Z\). Thus \(Z\), then \(W,Y,X\), are constant.

Suppose now \(Y\) has largest degree \(m>0\). The factor \(X+Z-e\) has degree \(m\) since the whole right side has degree \(3m\). Every irreducible factor of \(X+Z-e\) has degree divisible by three, since its root field contains a cube root of \(n\). Hence \(3\mid m\). At degree \(3m\) the leading coefficients satisfy the Fermat equation, so at least one of \(X,Z\) has degree less than \(m\). Applying the polynomial conclusion to both orders gives \(\min(\deg X,\deg Z)>2m/3\) and excludes \(m=3\).

## Verification

* [Cusp](Dec30IXCusp.lean) proves the quadratic, discriminant, and rational cusp formulas.
* [CuspOdd](Dec30IXCuspOdd.lean) proves the valuation obstruction at every odd prime.
* [CuspCurve](Dec30IXCuspCurve.lean) verifies the Bézout identity and degree contradiction.
* [CuspShift](Dec30IXCuspShift.lean) proves the full polynomial implication via the constant displacement.
* [CuspBalanced](Dec30IXCuspBalanced.lean) proves the degree and strict two-thirds restrictions using [the cubic norm degree lemma](Dec29MapThreeNorm.lean) and Mathlib's exponent-three Fermat theorem.

These files were checked in Lean 4.33.1. Their printed axioms are subsets of \(\{\mathrm{propext},\mathrm{Classical.choice},\mathrm{Quot.sound}\}\). The integral finiteness argument is on paper.
