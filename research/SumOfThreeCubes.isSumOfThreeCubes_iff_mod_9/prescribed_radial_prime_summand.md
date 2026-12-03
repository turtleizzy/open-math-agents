# A fixed prime-denominator summand and an entirely rough multiplier

For every nonzero admissible \(n\), every \(M\ge1\), and either real sign of \(K=1+4\lambda^3\), there are a single integer \(\lambda\), infinitely many primes \(c\) in a fixed reduced progression, and an absolute \(\eta>0\) with the following property. Fix any sufficiently large such \(c\). For all sufficiently large \(X\) there are
\[
                        \gg_{n,M,c} X^{1/3}/(\log X)^4
\]
distinct positive squarefree \(k\le X\), congruent to 1 modulo \(M\), coprime to \(6nMc\), with **every prime factor exceeding \(X^\eta\)**. On level \(nk\) in the single plane \(z=\lambda(x+y)\) there are independent rational points \(P,R\) such that \(Q=P+R\) is an integer triple. The exact common denominator of \(P\) is precisely the prime \(c\). The exact denominator of \(R\) is coprime to \(c\). There is a single prime \(\ell\), independent of \(c,k,X\), such that every nonzero multiple of \(P\) is nonintegral at \(c\) and every nonzero multiple of \(R\) is nonintegral at \(\ell\). In particular \(R\) is nonintegral. The prime \(\ell>7\) can be chosen in advance subject to \(\ell\equiv2\bmod3\) and \(\ell\nmid n\).

This differs from the two-integral-mark construction in that the second mark \(P\) has an exact prime denominator. In exchange the multiplier has no fixed prime divisor. The global level is still \(nk\), and the number of prime factors of \(k\) is absolutely bounded. The local construction, specialization theorem and sieve are paper arguments. The common-level identity and split quadratic formulas follow over \(\mathbb Q\) from the checked polynomial identities or by the products displayed below. [Two-integral-mark construction and sieve estimates](prescribed_radial_independent_multipliers.md) · [Split-factor identities checked in Lean](RadialSplitPrimeSummand.lean)

## Split pair-sum ratio

Choose \(\ell\) as in the theorem. In the preceding construction of an integral local mark \((s,w,\lambda s)\) in pair-sum and pair-difference coordinates at the primes of \(6nM\) and at the primes up to seven, include \(\ell\). At this prime start with the integral triple \((\sqrt[3]n,0,0)\), available because cubing is bijective on \(\mathbb F_\ell\) and \(\ell\nmid3n\). Impose \(\lambda\equiv0\bmod\ell\). Let \(S\) be this fixed prime set together with any further prescribed primes at which an integral target triple with unit pair sum and nonzero pair difference is given. Use the same auxiliary congruence outside \(S\) to ensure \(\delta=-K/3\) is nonsquare, whichever sign was prescribed for \(K\). At each \(p\in S\) we have an integral local mark with pair sum \(s_p\) a unit, pair difference \(w_p\ne0\) and exact level \(n\), on the chosen plane. Without additional prescribed marks these exist for every admissible \(n\). [Construction at every prime](prescribed_radial_independent_multipliers.md#local-levels-and-a-single-global-plane)

Choose a nonzero integer \(A\) sufficiently close to \(2w_p\) at every \(p\in S\), and prime to every factor of \(K\) outside \(S\), by CRT. Take a positive prime \(c>11\) sufficiently close to 1 at all primes of \(6nMKA\) and throughout \(S\). These conditions define a reduced progression, giving infinitely many choices. In particular
\[
                         B=\delta(1-c^6)/A
\]
is an integer, and \(B\) can be made arbitrarily small at each prescribed \(p\)-adic place. For integers \(u,v\) take
\[
 s=uv,\quad w=(Au^2+Bv^2)/2,\qquad
 s'=c^2uv,\quad w'=(Au^2-Bv^2)/(2c).
\]
Use \((s,w)\) for \(Q\) and \((s',w')\) for \(P\), with the third spatial coordinate \(\lambda\) times the respective pair sum. Then
\[
 w^2-c^2w'^2=ABu^2v^2=\delta(1-c^6)s^2,\qquad
 N= (Ks^3+3sw^2)/4=(Ks'^3+3s'w'^2)/4 .
\]
At each \(p\in S\), choosing \(u=1,v=s_p\) makes both spatial triples arbitrarily close to the prescribed local mark as \(A\) is chosen sufficiently close to \(2w_p\) and \(c\) sufficiently close to 1. Impose a sufficiently close fixed primitive residue pair on \(u,v\) at \(p\). Both triples are integral there, and \(N-n\) has valuation at least \(v_p(n)+\max(1,v_p(M))\). This covers the factors of two in the spatial formulas.

At \(p=c\), the coefficients \(A,B,K\) are units. Choose a projective parameter point avoiding both the zeros of the sextic \(N\bmod c\) and of \(Au^2-Bv^2\bmod c\). There are at most eight such forbidden points, since the sextic is nonzero as a polynomial: the \(u^4\) coefficient of its quartic factor is a unit. Hence \(c\nmid N\) and \(w'\) has exact denominator exponent one at \(c\). At every prime outside \(S\cup\{c\}\) the expressions for the spatial coordinates are integral. These statements give global integrality of \(Q\) and exact denominator \(c\) for \(P\).

At any further exceptional \(p>7\), a unit \(N\) can be imposed. If \(K\equiv0\bmod p\), then \(A\not\equiv0\) by construction. Otherwise the quartic factor \(K u^2v^2+3(Au^2+Bv^2)^2/4\) cannot vanish identically unless comparison of the \(u^4,v^4\) terms first gives \(A=B=0\bmod p\), leaving nonzero middle coefficient \(K\). Thus the six-root bound holds. Impose unit values at the finite bad primes by CRT.

## Four rational factors and the count

From the difference of levels the sextic \(N\) factors, up to a nonzero rational constant, as
\[
                  u\cdot v\cdot(w'-c^2w)\cdot(w'+c^2w).
\]
The last two binary quadratics have nonzero \(u^2,v^2\) coefficients since \(c>1,\ AB\ne0\). Their roots lie respectively at the two square roots of
\[
        (u/v)^2=\frac{\delta(1+c^3)^2}{A^2},
        \qquad (u/v)^2=\frac{\delta(1-c^3)^2}{A^2}.
\]
The quantities are distinct and nonzero, and \(\delta\) is nonsquare. Thus the sextic has two distinct rational linear factors and two distinct irreducible quadratic factors with the same root field \(\mathbb Q(\sqrt\delta)\). At all good primes its projective root count is \(4+2\chi_\delta(p)\). Choose a real box of scale \(H\) on the desired side of the simple line \(u=0\), with both \(|u|,|v|\asymp H\), so \(N\) has the sign of \(n\) and \(|N|\asymp H^6\).

The lower-bound sieve has the same absolute dimension bound six and level \(H^{1/3}\) as in the preceding note. Its actual local product has order \((\log H)^{-4}\) by the displayed root count. For sufficiently small absolute \(\theta>0\) this leaves \(\gg H^2/(\log H)^4\) pairs with no prime divisor of \(N/n\) up to \(H^\theta\). Primes in the fixed modulus were handled by exact valuations. The large-square tail is particularly short, since each of the four factors has degree at most two. After removing nonprimitive pairs, each large prime square divides one of the forms, so its prime is \(O(H)\); the projective determinant spacing removes \(O(H+H^{2-\theta})\) primitive pairs. The first mark is integral and \(\lambda\) an integer, so \(s=uv\mid N\). For fixed \(N\), each signed divisor \(s\) has at most \(2\tau(|s|)\) ordered factorizations \(uv=s\). Both \(\tau(|N|)\) and this divisor bound are \(O_n(1)\) on the sifted squarefree \(N/n\), since it is rough and of size \(O_{n,M,c}(H^6)\). This proves the stated lower count at \(X\) with, for example, \(\eta=\theta/7\). [Detailed divisor sieve and multiplicity argument](prescribed_radial_independent_multipliers.md#a-rough-squarefree-cofactor-and-the-number-of-distinct-levels)

## Independence and permanent primes

Normalize the spatial coordinates by \(s\), putting \(h=w/s,\ j=w'/s\). The conic \(h^2-c^2j^2=\delta(1-c^6)\) has the parameter \(h+cj=Au/v\). Over that conic the normalized elliptic twist has level \(N_*=(K+3h^2)/4\); the two sections have normalized pair sums 1 and \(c^2\). Both are nontorsion by their nonconstant short-model invariants \(X^3/C=-4N_*/(K s_{\mathrm{norm}}^3)\), and the involution \(j\mapsto-j\) fixes the first and negates the second. The twist has trace zero since \(N_*\) has a simple zero at \(h=\sqrt\delta,\ j=\pm c^2\sqrt\delta\). Silverman's specialization theorem makes \(P,Q\) independent for all sufficiently large primitive parameter pairs in the box. Consequently \(P\) and \(R=Q-P\) are also independent. [Trace and specialization proof](prescribed_radial_independent_multipliers.md#independence-after-specialization)

At \(c\nmid6K\), on this integer-slope plane the nonintegral affine points are precisely the affine points in the inverse image under the Hessian isogeny of the formal subgroup. This description includes the boundary in its projective subgroup interpretation. Thus the nonintegrality of \(P\) at \(c\) persists under every nonzero multiple. Since \(Q\) is integral at \(c\), \(R=Q-P\) is integral there, giving coprime exact denominators. At \(\ell\nmid6nK\), impose sufficiently close original congruences that \(P,Q\) have the same reduction as their shared local nonsingular affine mark. The curve of level \(N\equiv n\bmod\ell\) has good reduction, so \(R\) is in the formal subgroup and reduces to the marked origin. Its nonzero multiples remain in that subgroup, reduce to the boundary, and are nonintegral at \(\ell\). Independence prevents multiples from vanishing or meeting a boundary torsion point. [Hessian criterion and good-prime formal subgroup](radial_independent_integral_sums.md#prescribing-an-old-prime-on-each-individual-level)

For a fixed plane and \(c\), this sieve uses boxes with \(u,v\) both growing. Both are integer factors of the pair sum dividing \(N=nk\), and each is coprime to the other after the primitive sieve. In these boxes for large \(X\) at least two distinct primes dividing \(k\) are required even by these two factors alone. The construction gives no method to impose \(k=1\).

There is also a finite restriction when the actual level and an integral endpoint are fixed. For a single rational \(Q\) at level \(n\ne0\) on a fixed radial plane, put \(s=x_Q+y_Q\ne0\). Every rational mark with pair sum \(c^2s\), for rational \(c\ne0\), gives a point
\[
                 (c,Y),\qquad Y=cw',\qquad
                 Y^2=\frac{4n}{3s}-\frac{K s^2}{3}c^6.
\]
Both coefficients are nonzero and the sextic is separable, so its smooth completion has genus two. Faltings' theorem gives finitely many rational \(c\) for this *fixed* endpoint. If \(c\) is an integer and \(cw'\) an integer, the list is effectively computable by the integral Mordell equation obtained by clearing denominators and setting \(X\) proportional to \(c^2\). Explicitly write \(Y^2=a c^6+b\), choose \(d>0\) with \(A=d^2a,\ B=d^2b\) integral, and put \(X=A c^2,\ Z=A dY\). Then \(Z^2=X^3+A^2B\). This explains why a family with a varying prime \(c\) on one actual level cannot keep both its plane and integral endpoint fixed. [Fixed-mark identity](RadialSplitPrimeSummand.lean) · [Effective integral-point computation on Mordell curves](https://doi.org/10.1112/TLMS/TLU003)
