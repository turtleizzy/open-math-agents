# Preserving further primes after the cubic trace return

For any integer \(k\) prime to three and any prescribed finite set of primes, there is an **explicit terminating rational computation** of a triple of cube sum \(3k\) integral at those primes. Start with the simultaneous return at two and three. To add any other prime one ordinary chord with a permuted Richmond triple suffices, while preserving all previous primes. The coordinates need not be integers outside the chosen finite set. This proof gives an elementary construction of this weaker approximation consequence of the earlier all-target denominator theorems. [Simultaneous return at two and three](cubic_trace_two_return.md) · [Executable finite-set algorithm](cubic_trace_two_return.gp) · [Earlier denominator results](scaled_denominator_criterion.md)

## Adding any prime with one chord

Let \(A\) be an ordinary rational representation of \(n=3k\) integral at all primes of a finite set \(S\). If \(A\) has a pole at \(p\ge5\), clear its denominator primitively there. The squares \(a_1,a_2,a_3\) of the resulting three numerator residues cannot all be equal: they would all be nonzero squares and the vanishing numerator cube sum would be a sum of three signs times a unit cube, impossible modulo \(p\ge5\).

At nonzero rational \(r\), write \(u=n/(9r^3)\), \(D=u^2-u+1\). The Richmond point is
\[
 B(r)=\frac rD (3u-1-u^3,\ 3u(1-u),\ u^3+1).
\]
For one of \(r_0=1,-1\) the denominator \(D\) is a unit modulo \(p\). Indeed replacing \(r\) by \(-r\) replaces \(u\) by \(-u\), and the difference of denominator values is \(2u\), while \(D(0)=1\). The three numerator coordinates cannot be all equal modulo \(p\). For their first and second differences from the third, \(f=3u-2-2u^3\), \(g=3u(1-u)-u^3-1\), the identity
\[
 (-5u^2-19u+1)f+(10u^2+8u-11)g=9
\]
shows this even when \(p\mid n\). Some coordinate permutation \(\sigma\) of \(B(r_0)\) therefore has \(\sum_i a_i (\sigma B(r_0))_i\ne0\bmod p\). Otherwise, by taking two permutations differing in an interchange at unequal entries, one obtains a product of two nonzero differences equal to zero. This unit is the tangent polar of the old projective point against the new affine point. The homogeneous chord formula then has unit fourth coordinate modulo \(p\): its term containing the old fourth coordinate vanishes, while the other term is a product of units. [Richmond identity](affine_target_sections.md) · [Bézout certificate](CubicTraceTwoReturn.lean) · [Chord formula](CubicPath.lean)

At every \(q\in S\), send \(r\) to infinity in \(\mathbb Q_q\). The same permuted \(B(r)\) tends to a rational infinity flex, the permutation of \([-1:0:1:0]\). Its chord with the fixed affine \(A\) is a permutation of \(A\), up to a scalar given by a complementary pair sum. That pair sum is nonzero, since \(3k\) with \(3\nmid k\) is not a cube. Consequently the chord for all sufficiently large \(|r|_q\) remains in the affine integral neighborhood. Choose \(r\equiv r_0\bmod p\) and large at each \(q\), for instance \(r=r_0+p/(\prod_{q\in S}q)^j\) for increasing integers \(j\) when \(S\ne\varnothing\). This proves the step and the stopping condition for the finite algorithm. One can include all the denominator primes of the initial point in the requested set, though other primes can enter during the process. [Flex chord equals a coordinate interchange](CubicPath.lean)

## Which primes can be kept on the same Mordell-index family?

Fix an odd \(k\ne\pm1\) prime to three, and retain the notation \(j_0=3^a2^o\) from the two-place return. For \(j=j_0(1+6t)\) the same sign \(\sigma\) works in the 3-adic calculation. On the projective Mordell cubic \(E:Y^2W=X^3+2W^3\), the Fermat direction is the linear map
\[
 V=(Y-\sigma\delta W,-\sigma\delta X,-Y-\sigma\delta W).
\]
Using the fixed finite quadratic point \(Q\), put \(H=\sum Q_iV_i^2\), \(J=\sum Q_i^2V_i\) and \(L_i=(Q_iH-JV_i)\bar H\). The common denominator \(T=H\bar H\) and the real and imaginary coefficients \(a_i,b_i\) of \(L_i=a_i+\delta b_i\) are homogeneous of degree four in the coordinates of \(E\). The homogeneous final denominator and numerators are
\[
 B_k=T\sum b_i^3,\qquad
 N_i=a_i\sum b_i^3-3b_i\sum a_m b_m^2 .
\]
Their degrees are sixteen. This description tolerates the identity point on the projective Mordell curve; it does not require dividing by \(X\) or \(Y\) in the residue field. [Linear map certificate](CubicTraceTwoReturn.lean)

At each \(p\nmid6((k-e)^2+24)\), these forms may be reduced modulo \(p\). If \(B_k\) is not identically zero on \(E_{\mathbf F_p}\), at most 48 geometric points of \(E_{\mathbf F_p}\) lie in its zero divisor by Bézout. This condition is decidable by homogeneous polynomial reduction. Only finitely many primes fail it for fixed \(k\): the forms over \(\mathbb Q\) have a nonzero denominator at the index \(j_0\) by the 3-adic calculation. Let \(N_p\) be the order of \([6j_0](-1,1)\) in \(E(\mathbf F_p)\). Varying \(t\) sweeps a coset of size \(N_p\), so at most \(48/N_p\) of the residues of \(t\) lead to a zero of the raw denominator. Thus any prescribed further prime with \(N_p>48\) can be cleared inside this Mordell-index family. A finite set of such primes works simultaneously if \(48\sum_p 1/N_p<1\), by the union bound over one common period. The actual proportion of zeros in each finite coset can replace the upper bound; the periods need not be coprime. For any fixed bound, only finitely many primes have \(N_p\) below it, because the Mordell point has infinite order and a fixed multiple reduces to the identity at only finitely many primes.

At \(k=7\) the index \(j_0=3\) gives a denominator divisible by 1327 once; \(j=21\) removes it while preserving 2- and 3-integrality. At \(p=1009\), \([18](-1,1)\) reduces to the identity, so every index \(3(1+6t)\) gives the same Mordell residue. For the sign used by the program (\(\sigma=-1\)), the reduced tuple \((N_1,N_2,N_3,B_k)\) there is \((0,769,240,0)\). Thus every member of this signed progression has a genuine pole at 1009. The Richmond method above removes this prime as well; the example program requests \(5,7,1009,1327\) together. [Arithmetic replay](cubic_trace_two_return.gp)
