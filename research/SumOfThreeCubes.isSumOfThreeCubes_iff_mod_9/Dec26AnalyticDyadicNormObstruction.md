# Fixed hard levels with infinitely many dyadically obstructed coordinates

Call an odd prime \(p\) a witness if \(p\equiv1\bmod3\) and 2 is not a cube modulo \(p\). For odd \(D\equiv\pm2\bmod9\), the [Jacobi obstruction](Dec26CubicTwo.lean) proves that a rational solution of \(x^3+y^3=D\) integral at two requires a witness divisor of \(D\). Gauss's full criterion identifies the complementary split primes as those represented by \(u^2+27v^2\). The implication used in the obstruction is kernel-checked. [Berndt and Evans, Gauss and Jacobi sums, §3](https://math.ucsd.edu/~revans/GaussJacobi1979.pdf#page=10)

* The example \(D=16+27k^6\), \(k\) odd, passes this audit. The exhibited pair is \((4+3k^3)/2,(4-3k^3)/2\). At every split divisor \(p\) of \(D=(3k^2)^3+2\cdot2^3\) one has \((-3k^2/2)^3=2\bmod p\). Both denominators of every rational solution are consequently even.
* It suffices that every witness have valuation divisible by three in \(D\). Remove the corresponding odd rational cube factors. The normalized residual is still odd and in the two signed classes, and scaling by an odd cube preserves integrality at two of rational coordinates. In particular this condition holds if \(D\) is a rational norm from \(K=\mathbb Q(\beta)\), \(\beta^3=2\). A witness is unramified and inert in \(K\), so its valuation on a rational norm is a multiple of three.
* At the ordinary fixed levels \(n=30,-30\) there are infinitely many distinct integer coordinates \(z\) such that \(D=n-z^3\) is odd, \(D\equiv\pm2\bmod9\), and **both denominators of every rational companion pair are even**. There are also such sequences at an explicit infinite set of hard levels in pairwise different rational cube classes. When a slice lacks rational points the assertion about all its rational pairs is vacuous; rational points at each of these slices are not asserted.

## The cubic polynomial giving the fixed level 30

Let \(\alpha^3=-30\) and \(\gamma=5+\alpha+\alpha^2\). Then \(\gamma^3=95-465\alpha\). Put

\[
       t=465k-185,\qquad Z=\frac{95-2t^3}{465},\qquad z=-Z.
\]

These \(Z\) are odd integers congruent to \(-1\bmod3\) for all \(k\in\mathbb Z\), and \(D=30+Z^3\equiv2\bmod9\). The polynomial \(Z\) is cubic with nonzero leading coefficient, so the coordinates have unbounded magnitude. If \(p\equiv1\bmod3\) divides \(D\), then

\[
       (Z^2+Z+5)^3 \equiv 95-465Z=2t^3\pmod p .
\]

If \(p\mid t\), it would divide the resultant of \(X^3+30\) and \(X^2+X+5\), which is \(1445=5\cdot17^2\). Neither divisor is split. Thus \(t\) is invertible modulo \(p\) and 2 is a cube there. The Jacobi obstruction applies on every slice. Negating all three coordinates gives level \(-30\). The [pinned Lean proof](Dec26AnalyticDyadicThirty.lean) includes the Bézout identity and the conclusion for arbitrary rational companions at every integer parameter.

## Infinitely many different cube classes

For each prime \(e\equiv5\bmod18\) put

\[
 n_0=-e(e+1),\qquad U=e(e^2+e+1),\qquad N=U^3n_0 .
\]

With \(\alpha^3=n_0\), set \(\gamma=e+\alpha+\alpha^2\). Expanding gives

\[
 \gamma^3=A-3U\alpha,\qquad A=e^3+n_0+n_0^2+6en_0 .
\]

For each integer \(t\equiv1\bmod3\) take \(z=(A-2t^3)/3\). This is odd with \(z\equiv1\bmod3\), since \(A\equiv5\bmod9\) and \(A\) is odd. Also \(N\equiv3\bmod9\), so \(D=N-z^3\equiv2\bmod9\). To verify the norm, write \(L=\mathbb Q(\alpha)\). The fields \(L\) and \(K\) are linearly disjoint: the cube class of \(n_0\) has \(3\)-valuation one, independent of the cube class of 2 even over \(\mathbb Q(\omega)\). Then

\[
  N_{LK/L}(\beta t-\gamma)=2t^3-\gamma^3=-3(z-U\alpha).
\]

Taking the norm to \(\mathbb Q\) shows that \(z^3-N\) is a rational \(K\)-norm, after removing the rational cube \((-3)^3\). Its negative is also a norm. The obstruction after cube normalization excludes dyadically integral rational pairs at each coordinate on this fixed \(N\). Distinct parameters \(e_1<e_2\) give different cube classes because \(e_2\nmid e_1(e_1+1)\) while \(v_{e_2}(n_0)=1\) at \(e_2\). Dirichlet gives infinitely many such primes \(e\). The cube multiplier in \(N\) is material; only the previous specific case has removed it.

## An obstruction to polynomial norm parametrization at odd targets

Let \(n\) be odd and hard, and let \(Z\in\mathbb Q[T]\) be nonconstant with at least one even integer specialization \(Z(t_0)\), \(t_0\in\mathbb Q\). There cannot be a polynomial or rational-function norm identity

\[
                    Z^3-n=N_{K(T)/\mathbb Q(T)}(G).
\]

To see this, extend to \(L=\mathbb Q(\alpha)\), \(\alpha^3=n\), and let \(L'=LK\). The polynomials \(Z-\alpha\) and \(Z^2+\alpha Z+\alpha^2\) are coprime. For each monic irreducible factor \(f\) of \(Z-\alpha\), its exponent in the whole product equals its exponent in that factor. The constant cubic extension from \(L[T]\) to \(L'[T]\) is unramified at all finite polynomial primes. If \(X^3-2\) is irreducible over the residue field of \(f\), its norm valuations are multiples of three. Otherwise \(X^3-2\) has a root there and there is a degree-one prime over \(f\); its monic generator has norm \(f\). Factoring over the polynomial PID thus shows that \((Z-\alpha)/\operatorname{lc}(Z)\) is itself a monic polynomial norm. This reasoning permits rational-function norms in the original statement. Specialization at \(t_0\) gives a norm in \(L\).

Since \(n\) is odd, cubing is bijective on \(\mathbb Z_2^\times\), and \(L\) has a place at two with completion the unramified quadratic field \(\mathbb Q_2(\omega)\). There the reduction of \(\alpha\) is a primitive element of \(\mathbb F_4^\times\). Adjoining \(\beta\) is a totally ramified cubic extension with uniformizer \(\beta\) of norm 2. A unit norm has residue a cube in \(\mathbb F_4^\times\), hence residue one. After removal of its power of two, the rational scalar \(\operatorname{lc}(Z)\) also has residue one. Yet \(Z(t_0)-\alpha\) is a unit with nontrivial residue. This contradiction proves the assertion.

There is a quantitative strengthening even when one seeks only good *values* and makes no functional norm assumption. Suppose \(Z\) takes integer values on the tested progression, and the above even specialization exists. Some monic irreducible factor \(f\) of \(Z^3-n\) over \(\mathbb Q\) whose multiplicity \(j\) is prime to three has a root field which contains no root of \(X^3-2\). Otherwise the same prime-factor argument over \(\mathbb Q[T]\) would make \(Z^3-n\) a norm, since its leading coefficient is a rational cube. Adjoining \(\omega\) to that root field still leaves \(X^3-2\) irreducible: an irreducible cubic cannot acquire a root in an extension of degree at most two. Therefore a positive-density Frobenius class fixes a root of \(f\) and \(\omega\), and moves \(\beta\). At every such good prime \(p\), the polynomial \(f\) has a simple root, no other distinct factor meets it, and \(p\) is a witness. Restricting the parameter to the lifts with \(v_p(f)=1\) then makes \(v_p(Z^3-n)=j\not\equiv0\bmod3\). Each such prime supplies excluded proportion at least \(1/p-1/p^2\).

The ordinary upper sieve gives \(O_{n,Z}(X/(\log X)^\kappa)\) parameters up to \(X\) for which *all* witness valuations are divisible by three, for some \(\kappa>0\) depending on the chosen Frobenius class. Ignore primes in the fixed progression's modulus and the finitely many polynomial exceptions. For squarefree products \(d\) use one chosen simple root at each prime, expanding the indicators of exact valuation one by subtracting the class modulo \(p^2\) from its class modulo \(p\). Ordinary CRT on each resulting term leaves a total counting error \(O(2^{\omega(d)})\). This gives a fixed power level of distribution, and Chebotarev yields the indicated sieve dimension. In particular no polynomial coordinate family at an odd hard level can consist entirely of such obstructed norm values if it has an even integral coordinate. Sparse exceptional subsequences are still possible.

## How typical is the favorable opposite condition?

For **each** fixed hard \(n\), let \(\mathcal P_n\) consist of the good primes \(p\equiv1\bmod3\) where \(n\) is cubic and 2 is noncubic. It has density \(1/9\): over \(\mathbb Q(\omega)\), the Kummer classes of \(n\) and 2 are independent by their valuations at three and two, so precisely two of the 18 elements of the full Galois group act as specified. Each of these primes gives exactly three simple roots of \(z^3=n\bmod p\). The number of \(|z|\le Y\) for which every witness valuation is divisible by three is therefore

\[
                 O_n\big(Y/(\log Y)^{1/3}\big).
\]

For affine prime coordinates \(z=a q+b\) with fixed integers \(a\ne0,b\), \(q\) prime and \(q\le Y\), the upper bound is \(O_{n,a,b}(Y/(\log Y)^{4/3})\). This includes \(z=2q\) when a prime input at an odd target needs an even coordinate. Both estimates allow fixed congruences. Sift the exact-valuation-one classes just used. At primes in \(\mathcal P_n\) their total density is \(3(1-1/p)/p\). For prime inputs, also remove \(q=0\bmod p\) at each good \(p\), disjoint from the valuation-one classes outside the fixed divisors of \(a(b^3-n)\). Since \(n\) is a noncube, \(b^3-n\ne0\). The squarefree divisibility remainder before sifting is \(O(7^{\omega(d)})\) by the same expansion and CRT. The upper-bound sieve at \(Y^\delta\) for small fixed \(\delta>0\) now has dimensions \(1/3\) and \(4/3\), respectively. Discard or count directly the prime inputs \(q\le Y^\delta\). These estimates also show why the favorable prime condition alone is weak: it holds for a relative \(1-o(1)\) of the prime inputs, whereas [the coordinate count](Dec26AnalyticIntegralCoordinateScarcity.md) shows that actual integral pairs occur for a relative \(o(1)\) at every fixed noncube.
