# Fixing the exact denominators of both independent summands

Fix a nonzero admissible integer \(n\), \(M\ge1\), and \(R_0\ge2\). There exist an integer slope \(\lambda\) and an integer \(d\) with \(5\mid d,\ 11\nmid d\), such that for infinitely many distinct positive \(k\equiv1\bmod M\) coprime to \(6nM\), every prime factor of \(k\) exceeds \(R_0\), and the level \(nk\) on \(z=\lambda(x+y)\) contains an integral \(Q=P+R\) with \(P,R\) independent and their exact common denominators equal to 11 and \(d\), respectively. Every nonzero scalar multiple of \(P\) still has a pole at 11 and every nonzero scalar multiple of \(R\) a pole at 5. Both \(|\lambda|\) and \(d\) are at most a fixed power of \(C(2+|n|)M(2+R_0)\) for an absolute \(C\). At least one such \(k\) is squarefree, of absolutely bounded prime-factor count, and of polynomial size in these same data. On the other infinitely many levels the proof gives no squarefreeness or bound on prime-factor count. For fixed \(n,M,R_0\) their number up to \(X\) is \(\gg_{n,M,R_0}\log X\) for all sufficiently large \(X\). [Polynomial bound and initial squarefree seed](radial_universal_prime_summand.md#a-uniform-polynomial-bound-for-prescribed-nm-and-a-roughness-cutoff)

Use the seed with \(K=1+4\lambda^3<0\) and \(\delta=-K/3>0\) nonsquare. Its integer parameters \(A,B,u,v\) satisfy \(AB=\delta(1-11^6)\). Write \(s=uv,\ w=(Au^2+Bv^2)/2,\ T=(Au^2-Bv^2)/2\). Thus the coordinates of the integral \(Q\) have pair sum \(s\), difference \(w\); the point \(P\) has pair sum \(121s\), difference \(T/11\). The first uniform polynomial construction ensures \(w,T\) are integers. On the short model \(X=12N/s,\ Y=3Xw\), the other coordinates are \(X'=X/121,\ Y'=3X'T/11\), with \(N=nk\). The ordinary chord slope for \(Q-P\) is
\[
 m=(1331w+T)/440 .
\]
The abscissa of the sum \(R=Q-P\) is \(X_R=m^2-(1+1/121)X\). Eliminating \(Ks^2\) from the two level equations gives
\[
 X=9(T-1331w)(T+1331w)/(1-11^6),\qquad
 L=243T+1353w,\qquad X/X_R=-120(T-1331w)/L .
\]
Indeed cross multiplication gives this equality identically. Neither denominator vanishes for the independent seed since \(Q\) and \(R\) are affine nontorsion, and \(T=1331w\) would give \(X=0\). Write the last ratio as \(D\). The affine pair sum and difference of \(R\) are respectively
\[
             s_R=sD,\qquad w_R=(m/3-w)D-m/3 .
\]
It follows that \(2640|L|\) clears all three spatial coordinates of \(R\). Crucially
\[
                      A L=798(A^2u^2-\delta\,1110^2v^2).
\]
Thus it suffices to hold **one indefinite quadratic norm exactly fixed**. These chord ratios, the norm identity, and the finite rank witness at 7 have Lean certificates. [Exact chord algebra](RadialSplitSummandChord.lean)

Choose \(e=3\) so \(D_0=e^2\delta=-3K\) is a positive nonsquare integer. The element \(\alpha=e A u+1110 v\sqrt{D_0}\) in \(\mathbb Z[\sqrt{D_0}]\) has norm \(e^2 AL/798\ne0\). Let \(\epsilon>1\) be a nontrivial integer Pell unit of norm 1, with positive real conjugate. For any fixed integer \(m_0\), some positive power is \(1\bmod m_0e|A|1110\) in that order, since its residue is a unit in a finite ring. Multiplying \(\alpha\) by all integral powers of that unit gives new integers \(u_j,v_j\) in the same prescribed classes modulo \(m_0\), with \(L_j=L\) exactly.

Include in \(m_0\) sufficiently deep powers of all original local primes, the rank-certificate prime, all primes up to \(R_0\) and all primes dividing \(2640L\). For primes up to \(R_0\) preserve the unit quotient \(N/n\bmod p\) at the initial seed. The points \(P,Q\) retain all their prescribed local properties, as well as independence by the fixed rank certificate and the valuation-one condition at \(t\). At every prime dividing \(2640L\), the pair-coordinate formulas for \(R\) now have a fixed common denominator and polynomial numerators in \(u_j,v_j\) with fixed rational coefficients. Sufficiently close congruences preserve the valuation of their exact coordinate denominator. Outside this finite set \(R\) is automatically integral. Therefore its exact common denominator is the same \(d\) throughout; the polynomial bound on \(d\) holds by the initial seed.

As \(j\to\pm\infty\), both coordinate magnitudes grow exponentially, and \(u_j/v_j\) tends to the two opposite real slopes \(\pm1110\sqrt\delta/A\). These are neither zero nor either quadratic root pair \(\pm(1\pm1331)\sqrt\delta/A\). In the explicit four-factor formula the quadratic parts are even in the slope, while the factor \(uv\) changes sign. Hence on one tail \(N_j\) has the sign of \(n\); there it grows like a nonzero constant times a fixed unit to the power \(6|j|\). This gives the logarithmic lower count of positive distinct multipliers. The argument controls fixed local primes and denominators along a Pell sequence. It does not set the multiplier equal to one. [Exact factorization of the level](RadialSplitPrimeSummand.lean)
