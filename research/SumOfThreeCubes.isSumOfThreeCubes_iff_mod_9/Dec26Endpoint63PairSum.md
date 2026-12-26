# Exact divisibility on pair-sum planes and a local barrier to changing planes

Fix \(n\in\mathbb Z\setminus\{0\}\), let \(P=(x,y,z)\) be a rational triple with cube sum \(n\), and put \(s=x+y\). Suppose \(s(4n-s^3)\ne0\). Use the unique point at infinity as origin of the smooth plane cubic with this fixed pair sum. Write \(D(P)\) for the least positive common denominator and \(d(s)\) for the positive denominator of the sum. Multiplication below is on this plane, and all stated finite marks are required to be affine.

**Local theorem.** At any prime \(p\), assume either \(n\) is a noncube in \(\mathbb Q_p\) or \(v_p(D(P))=v_p(d(s))\). Then for every pair of positive indices \(a,b\),
\[
 v_p(D([\gcd(a,b)]P))
   =\min(v_p(D([a]P)),v_p(D([b]P))).
\]
In particular, if \(n\) is a noncube in \(\mathbb Q_p\), **no finite sequence of forward multiplications can decrease the denominator exponent at \(p\)**, even if the pair of coordinates is changed at every step. At hard levels \(n\equiv\pm3\bmod9\), this applies to three. This rules out removing a denominator-three pole by this particular operation, including repeated changes of the plane. Rational divisions and general chords are different operations.

**Global theorem.** If every prime dividing \(D(P)/d(s)\) is a place where \(n\) is a noncube, then
\[
                 \gcd(D([a]P),D([b]P))=D([\gcd(a,b)]P).
\]
This holds for every primitive denominator-three input at a hard level, on all three pair-sum planes. It also holds on all three planes through the positive prime-denominator points with all three individual denominators equal to the prime. Indeed, cancellation of the prime in a pair sum would force it to divide the third numerator by the level equation. Compare the earlier [pointwise halving result](Dec26ThuePointwiseHalving.md), which used a common multiple of local indices at the bad places. Below we give an infinite family of division chains on each fixed admissible level, ending at an exact prime denominator. The [opposite behavior at odd local cube primes](Dec26Endpoint63LocalCube.md) gives actual forward deletions on the same fixed level.

These are unconditional paper results. Lean checks the [algebraic changes of coordinates, duplication and pole formulas](Dec26Endpoint63Models.lean) and the [subgroup-to-gcd and iteration arguments](Dec26Endpoint63PairSum.lean). The local elliptic filtrations, valuation cases and prime-divisor theorems are used on paper. The theory of good reduction and the formal filtration used here is standard, for instance [Silverman, *The Arithmetic of Elliptic Curves*, Chapters IV and VII](https://www.math.brown.edu/johsilve/AECHome.html).

## Reduction to one valuation

Scale the coordinates by \(d(s)\) and the level by its cube. This is a pointed isomorphism. If \(P'\) denotes a scaled mark, then \(D(P)=d(s) D(P')\) since \(d(s)\mid D(P)\), and the same relation holds for all the multiples. Thus \(s\) is now integral and our hypothesis is either that \(P\) is integral at \(p\) or that \(n\) is a local noncube. We continue to use the original notation for the scaled data.

Put \(w=x-y,\ \Delta=4n-s^3\), so that \(3s w^2+4z^3=\Delta\). Write \(\nu\) for an extension of \(v_p\), normalized by \(\nu(p)=1\), and \(j=\nu(s),\ g=\nu(\Delta)\). Over a finite extension choose \(\lambda^6=432\Delta\) and set
\[
 A=-12z/\lambda^2,\qquad B=36\sqrt{s}\,w/\lambda^3,\qquad B^2=A^3+1.
\]
All changes of variables below preserve the point at infinity, hence multiplication. We use a good integral model with coordinates \(U,V\). Let \(a(Q)\) be zero off the formal subgroup, and the positive formal depth otherwise. For a positive depth \(a\) the coordinates have valuations \(-2a,-3a\). The sets of points of depth at least any fixed positive value, including the identity, are subgroups. Consequently,
\[
 a([\gcd(i,k)]P)=\min\big(a([i]P),a([k]P)\big)
\]
by Bézout. Multiplication by a local unit preserves positive depth. Thus every nondecreasing function of the depth has the same minimum property. A second useful case is a nonnegative nondecreasing function of depth for even indices and zero for all odd indices. The minimum property holds here as well.

## Odd primes

At \(p\ge5\) use \(U=A,V=B\). At three choose \(\pi^4=3\), take \(A=\pi^2U-1,\ B=\pi^3 V\), obtaining
\[
                 V^2=U^3-\pi^2 U^2+U
\]
with good reduction. Put
\[
 (b,\theta)=
 \begin{cases}
 (g/3,(j-g)/2),&p\ge5,\\
 (g/3+1/2,(2j-2g-1)/4),&p=3.
 \end{cases}
\]
The inverse change gives \(\nu(V)=\nu(w)+\theta\). The pole order of \(z\) is \(\max(0,2a-b)\). At three the subtraction of one in \(A\) cannot affect this positive pole order. At all positive depths the denominator exponent of the triple therefore equals
\[
                   H(a)=\max(0,2a-b,3a+\theta).
\]
At depth zero \(z\) is integral and the same formula applies if \(\theta\le0\) or \(\nu(V)=0\).

The only remaining possibility is \(\theta>0,\ a=0,\ \nu(V)>0\), giving reduction to a nonzero point of order two. This requires \(n\) to be a local cube. Indeed \(j\ge g+1\). When \(p\ge5\), \(B^2=3s w^2/\Delta\) has positive valuation. At three its valuation is strictly greater than \(3/2\), hence at least two since \(B^2\) is rational. From \(4z^3=\Delta(1-B^2)\) we obtain
\[
                \frac{n}{z^3}=\frac{1+s^3/\Delta}{1-B^2}.
\]
The right side is a unit congruent to one modulo \(p\) for \(p\ge5\) and modulo nine for \(p=3\). These are local cubes.

This finishes the noncube case. If instead \(P\) is integral and \(\theta>0\), it must be in the remaining case. Every odd multiple has the same order-two reduction and every even multiple belongs to the formal subgroup. On either good equation \(V^2=f(U)\), a point \(Q\) with this order-two reduction satisfies
\[
                         a([2]Q)=\nu(V(Q))
\]
when the double is affine. Indeed \(f'(U)\) is a unit, so the tangent slope \(f'(U)/(2V)\) has valuation \(-\nu(V)\), and its square dominates the integral correction in the doubling formula. Applying the depth inequality to the double shows \(\nu(V([k]P))\ge\nu(V(P))\) for odd \(k\). A double equal to the origin causes no difficulty, since its half has \(V=0\). Thus all odd multiples are integral. The minimum property now follows from the even-index version above.

## Two

Choose \(\tau^3=2\). With \(A=\tau^2 U,\ B=1+2V\) the good model is \(V^2+V=U^3\). Put \(\theta=(j-g)/2\). Now
\[
             \nu(U)=\nu(z)-g/3,\qquad
             \nu(B)=\nu(w)+\theta .
\]
When \(j=0\), also \(g=0\). At depth zero \(w\) is then an odd unit, so \(x,y\) are integral. A positive depth satisfies \(2a=-\nu(z)\in\mathbb Z_{\ge1}\). Thus \(\nu(w)=1-3a<0\) and the denominator exponent is \(3a\).

Suppose \(j\ge1\), hence \(g\ge2\). The exponent from the pair is \(\max(0,1-\nu(w))\) because \(s\) is even. At any depth other than \(1/3\), \(\nu(B)=\min(0,1-3a)\). The total exponent is then
\[
                  H(a)=\max(0,2a-g/3,1+\theta,3a+\theta).
\]
At depth \(1/3\) the same holds if \(\nu(B)=0\) or \(1+\theta\le0\). Otherwise \(3j>g\) since \(j\ge g-1\) and \(g\ge2\), and \(\nu(z)=(g-2)/3\) is an integer. We obtain \(\nu(n)=g-2\), divisible by three. Every odd 2-adic unit is a cube, so \(n\) is a local cube.

This finishes the noncube case. For integral \(P\) and \(1+\theta>0\), necessarily \(a(P)=1/3,\ \nu(B(P))\ge1+\theta>0\). Duplication on \(B^2=A^3+1\) gives
\[
                   B([2]Q)=\frac{B^4+18B^2-27}{8B^3}.
\]
At depth \(1/3\) with \(\nu(B)>0\), the numerator is a unit, giving \(a([2]Q)=4/3+\nu(B)\). When \(\nu(B)=0\) the doubled depth is at most \(4/3\). Every odd multiple of \(P\) has the same depth as \(P\), and its double the same depth as \([2]P\). It therefore has the same value of \(\nu(B)\), and is integral. When \([2]P\) is the identity this follows directly. Every affine even multiple has depth greater than \(1/3\). The even-index minimum property proves the assertion.

## Infinite division chains on each fixed level

Let \(n\ne0\) be admissible. Fix any reduced prime progression and choose an arbitrarily large prime \(q\) in it with a positive rational mark \(P\) of level \(|n|\), having three distinct coordinates of exact denominator \(q\). Negate for negative \(n\). The [prime-denominator supply](positive_prime_denominator_near_axis.md) and [nontorsion argument](Dec26ThuePointwiseHalving.md) give these marks with infinite order on each pair-sum plane. Fix one such plane.

For every \(\epsilon>0\) there is an infinite set of primes \(\mathcal L\) with the following properties. Write \(\mathcal M\) for all finite products of arbitrary nonnegative powers of primes from \(\mathcal L\), including one. For every \(m\in\mathcal M\),
\[
                      D([m]P)=q B_m^3,\qquad (B_m,q)=1.
\]
The integers \(B_m\) preserve gcd, and \(B_i\mid B_k\) holds **if and only if** \(i\mid k\). The union of their prime factors has reciprocal sum less than \(\epsilon\). Each \(m>1\) has a prime factor \(p\) of \(B_m\) for which \(p\equiv\pm1\bmod 3m\) and, for every \(k\in\mathcal M\), \(p\mid B_k\) if and only if \(m\mid k\). Thus the division \([m]P\mapsto[m/\ell]P\) for \(\ell\mid m\) is strict at every step down to \(P\). Other marks in these chains may have mixed signs.

To prove this, use an integral short Weierstrass model obtained by scaling \(X=-12s z,\ Y=36s^2 w,\ Y^2=X^3+432s^3\Delta\). Put \(q\) and all exceptional primes in a finite set \(S\), so that elsewhere we have good reduction, \(s\) is a unit, and the denominator exponent of each triple is three times the formal depth. At the finite set, choose a common positive integer \(H\) so that every multiple with index congruent to \(1\) or \(-1\bmod H\) has exactly the original denominator exponent there. Indeed the affine denominator exponents are locally constant around both \(P\) and \(-P\), these points have the same exponents, and arbitrarily small open subgroups have finite index in the compact local groups.

Choose \(\mathcal L\) among large primes \(-1\bmod 3H\). Then every \(m\in\mathcal M\) is \(1\) or \(-1\bmod H\). The formula for \(D([m]P)\) follows, and gcd preservation holds by the global theorem. At each good \(p\notin S\), put \(r_p=\operatorname{ord}(P\bmod p)\). Such a prime divides \(B_m\) precisely when \(r_p\mid m\), and \(r_p>1\). By [Silverman's primitive divisor theorem for elliptic divisibility sequences](https://doi.org/10.1112/blms.13135), every sufficiently large index \(m\) has a prime that divides the denominator of the Weierstrass abscissa for the first time at \(m\). Each fixed exceptional prime can occur for the first time only once. Taking every generator above a fixed bound therefore gives some \(p\notin S\) with \(r_p=m\) for every \(m>1\) in the monoid. This gives the reverse implication for divisibility.

For \(r=r_p\in\mathcal M\) we have \(p\equiv\pm1\bmod 3r\). For \(p=2\bmod3\) this follows from the group order \(p+1\). For \(p=1\bmod3\) the rational CM automorphism \(\sigma(X,Y)=(\zeta_3 X,Y)\) acts over the residue field. Here \(p\nmid r\), since all primes of \(r\) are inert. For each \(\ell^e\Vert r\), let \(T\) be a multiple of the reduced point of order \(\ell^e\). The two points \([\ell^{e-1}]T\) and its \(\sigma\)-image are independent, since \(t^2+t+1\) is irreducible modulo \(\ell\). Consequently \(T,\sigma T\) give a basis of full \(\ell^e\)-torsion. The Weil pairing gives \(p=1\bmod\ell^e\). These are the [prime-index arguments](Dec26DescentSparseCoordinate.md) applied at all powers.

Finally \(\log B_r\ll_P r^2\) by the canonical height bound on the Weierstrass abscissa. Thus there are \(O_P(r^2)\) possible primes with \(r_p=r\). Summing reciprocal integers in the two classes \(\pm1\bmod 3r\), starting at \(3r-1\), bounds their total by \(O_P((1+\log r)/r)\). The series
\[
 \sum_{1\ne r\in\mathcal M}\frac{1+\log r}{r}
   =\left(\prod_{\ell\in\mathcal L}(1-1/\ell)^{-1}\right)
          \left(1+\sum_{\ell\in\mathcal L}\frac{\log\ell}{\ell-1}\right)-1
\]
can be made arbitrarily small by selecting the generators sufficiently rapidly increasing. This proves the claimed sparseness. The common prime \(q\) persists throughout.
