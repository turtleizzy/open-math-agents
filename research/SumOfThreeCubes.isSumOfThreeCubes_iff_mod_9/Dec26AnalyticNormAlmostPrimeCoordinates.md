# Almost-prime coordinates with entirely split residual on a prescribed level

Fix an admissible \(n\ne0\). If \(9\nmid n\), choose \(s\in\{\pm1\}\) so that \(m=sn\) has residue modulo nine in \(\{6,7,8\}\). For \(9\mid n\) take \(m=n\) and \(s=1\). Set

\[
        g=4^{[2\nmid n]}3^{[m\equiv7\pmod9]}.
\]

For all sufficiently large \(Y\) there are \(\gg_n\sqrt Y/\log Y\) distinct integer coordinates \(|z|\le Y\) with the following simultaneous properties.

- \(|z|/g\) is a squarefree integer with at most two prime factors. Its prime factors may be required to avoid any prescribed fixed finite set, with the implied constant allowed to depend on that set.
- Every prime factor of \(|n-z^3|\) is \(1\bmod 3\). In particular the full residual and every one of its positive divisors are Eisenstein norms, and their prime factors supply their entire size.
- The equation \(x^3+y^3=n-z^3\) has integral affine companions over every \(\mathbb Z_p\). When \(9\nmid n\) it has odd \(3^\infty\)-Selmer corank and, using the [external finiteness input](Dec26IntegerCoordinateBSD.md), positive odd Mordell–Weil rank.

In the difficult classes \(n\equiv\pm3\bmod9\) the scalar is one for even \(n\) and four for odd \(n\). At multiples of nine the primitive family has positive root number and gives no odd-rank statement. The almost-prime restriction concerns the coordinate, whereas the full split-support restriction concerns its residual. A squarefree residual is not asserted.

## Retaining local units on the quadratic norm construction

Use the [primitive norm seed](uniform_primitive_norm.md) and the [quadratic norm construction](quadratic_primitive_norm.md). These give fixed, arbitrarily large positive \(T\), \(M=T^3+m\) a primitive odd Eisenstein norm prime to \(3m\), \(C=T^4-8mT>0\), and

\[
             Z=\frac{C+3u^2}{4M},\qquad z=-s Z.
\]

On a suitable arithmetic progression of \(u\), \(Z^3+m\) is a primitive odd Eisenstein norm prime to three. The local assumptions and root number in the earlier construction are retained below. We select the local progressions more carefully so the integer polynomial \(Z/g\) itself is admissible for the quadratic almost-prime theorem.

At two, if \(m\) is even, \(T\) is odd. Take \(u\) odd, giving odd \(Z\): one has \(C+3u^2\equiv4\bmod8\). If \(m\) is odd, \(T=2t\) is even. Take \(u=4w\) with \(w\) odd. Then

\[
           M Z=4(t^4-mt+3w^2).
\]

The parenthesis is odd. Thus \(v_2(Z)=2\), and the residual stays odd, as required. The two choices are contained in the original integral parameter classes.

At three \(Z\equiv T\equiv1-m\bmod3\), since \(M\equiv1\bmod3\). Only for \(m\equiv7\bmod9\) is there a fixed factor three. In this case \(3\mid C\), \(3\nmid M\), and choosing \(u\bmod3\) such that \(C/3+u^2\not\equiv0\bmod3\) gives \(v_3(Z)=1\). In all cases \(Z^3+m\) retains the prescribed class modulo nine.

At seven allow the residual zero. The affine pair \((1,-1)\) is a smooth point at zero modulo seven, so Hensel gives integral local points there as well. With \(a=(h^3-m)/3,\ A=2a+h^2+h+1,\ T=a^2-aA+A^2+m(2h+1)\), the following table gives one choice modulo seven. In every row \(u,Z,M\) are units, \(M\not\equiv3,4\bmod7\), and \(Z^3+m\not\equiv3,4\bmod7\).

| \(m\) | \(h\) | \(T\) | \(u\) | \(Z\) |
|---|---|---|---|---|
|0|0|1|1|1|
|1|3|2|1|3|
|2|0|0|1|3|
|3|4|5|2|6|
|4|0|4|1|2|
|5|0|0|1|4|
|6|0|6|1|4|

The seed restriction \(h=0\) when seven divides \(m\) is respected. Requiring \(u\ne0\bmod7\) preserves primitivity even if seven divides the exceptional resultant \(P(0)\) of the earlier construction.

At each \(p^e\parallel M\), \(p\equiv1\bmod3\). In the notation of the earlier construction, a lift \(\theta_0\) of \(-T\) satisfies \(H(\theta_0)^2=C+4M\theta_0\). The selected root of \(H(\theta_0)+u\sqrt{-3}\) has valuation \(3e\). Hence \(4M(Z+\theta_0)=H(\theta_0)^2+3u^2\) is divisible by \(p^{3e}\). In particular \(Z\equiv-\theta_0\equiv T\not\equiv0\bmod p\). At each remaining prime \(p\ge5\) where the parameter needs to be fixed, apart from seven already treated, avoid the at most two roots of \(C+3u^2\bmod p\), and also avoid zero when required for norm primitivity. This removes at most three classes modulo \(p\). The same choice puts any additional finite set of primes outside \(g\) into the fixed period with \(Z\) a unit there.

## The actual almost-prime count

Apply CRT and write \(u=u_0+Lk\) for the choices just described. Enlarge the exponents of primes already in the period so that \(4Mg\mid L\) and the [integral norm-coordinate formula](quadratic_primitive_norm.md) has integer coefficients. Then

\[
             G(k)=\frac{C+3(u_0+Lk)^2}{4Mg}
\]

is integral as a polynomial. Its constant coefficient is integral by the exact local valuations just proved, and its other two coefficients are integral by construction. It is primitive with no fixed prime divisor. Indeed at the primes of \(L\) the period can be taken divisible by one further power past the exponents in \(4Mg\), so \(G(k)\) is identically a unit modulo each such prime. Outside \(L\), the leading coefficient is a unit, and the prime exceeds three, so the polynomial has too few roots to be identically zero on the residue field. The discriminant is negative since \(C>0\), so \(G\) is irreducible over \(\mathbb Q\) and its leading coefficient is positive. It is increasing for all sufficiently large positive \(k\).

Lemke Oliver's Theorem 1 and the positive weighted lower estimate in its proof give \(\gg_G X/\log X\) squarefree \(P_2\)-values with \(1\le k\le X\). Here \(P_2\) allows a prime or a product of two distinct primes. Taking \(X=c_n\sqrt Y\) with sufficiently small fixed \(c_n>0\) proves the asserted count. [Lemke Oliver, *Almost-primes represented by quadratic polynomials*, Theorem 1 and §§2.1, 2.3](https://lemkeoliver.github.io/papers/04-Quadratic.pdf)

All prime divisors of the residual split because the constructed norm is primitive and prime to three. For \(9\nmid n\), both the absolute residual \(|n-z^3|\) and its positive cube-free part are \(7\bmod9\), since all cube factors come from primes \(1\bmod3\). The root number is \(-1\) by the [cubic-twist sign formula and parity argument](Dec26IntegerCoordinateBSD.md); the exceptional twists 1 and 2 cannot occur in this congruence class. Thus the fibers have rational points of infinite order using the finiteness input. Those points need not meet the abscissa \(12q\) for a divisor \(q\mid n-z^3\) required for integer companions. The [project-local elementary checks](Dec26AnalyticNormCoordinateLocal.lean) cover the new seven-selection and the dyadic normalization. The analytic almost-prime count is a paper deduction.

## Odd targets divisible by nine

There is a second choice giving positive odd rank at these levels as well. The signed coordinate itself has squarefree absolute value with at most two prime factors, and its positive residual is four times an integer supported entirely on split primes. The same lower bound \(\gg_n\sqrt Y/\log Y\) holds. Choose \(m=n\), \(s=1\) and \(T=2t\) as before. Take \(u=2w\) with \(w\) odd. The norm construction is still integral at two: \(H=2\theta^2-2T\theta-T^2\) and \(u\sqrt{-3}\) are even in the integral cubic algebra, so their cubic norm is divisible by eight as required. Now

\[
             M Z=4(t^4-mt)+3w^2 .
\]

Modulo eight, \(t^4-mt\) is even, \(w^2=1\) and \(M=m\). Thus \(Z\) is odd and \(Z^3+m\equiv4\bmod8\), so two divides the norm to exponent exactly two. All odd-prime primitivity and the seven conditions persist. There is local integral solubility at two by the smooth reduction \((1,-1)\), and at three \(Z^3+m\equiv1\bmod9\) as before. The positive cube-free residual keeps this class since all removed cube factors are split. Exactly one inert prime occurs, giving root number \(-1\). The normalized quadratic in this variant has \(g=1\), so the same almost-prime argument applies directly to \(|z|\). The maximum divisor supported on split primes is \(|n-z^3|/4\), which exceeds \((|n-z^3|/2)^{2/3}\) for all sufficiently large \(|z|\).
