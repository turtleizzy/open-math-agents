# How often the split mixed chord reaches an integer point

For integers \(m,u,k\), let
\[
 L(m,u,k)=m^3+(2u+mk)(u-mk)(u+2mk).
\]
The number of **distinct** positive values of \(L\) up to \(X\) is of order \(X^{2/3}\log X\). This order already occurs among squarefree values in each of the classes \(3,6\pmod9\). In the lower bound each exhibited chord has two nonintegral inputs with coprime reduced denominators tending to infinity and an integral third intersection. Its original plane section at the integer coordinate \(m\) contains no integral point. The upper bound allows arbitrary integer parameters of unbounded size. Its height input is an external theorem of Amoroso, Masser and Zannier from a September 2026 preprint. The lower bound uses published theorems of Heath-Brown and Williams. The counting arguments below are on paper. [Checked chord formulas](MixedSliceHallDescent.lean) · [Checked algebra for these counts](mixed_terminal_global_density.lean)

For every integer in the two classes, the same equation has real and integral local solutions at every prime, even with a single common prescribed integer coordinate selected by the local theorem. For cubefree levels in those classes the integral terminal condition for the split integral resolvent is exactly the condition defining \(L\). Thus almost every squarefree positive integer in either class has a local solution everywhere and cannot be reached by this particular chord construction. The squarefree integers in either class have positive density, for example by the elementary squarefree sieve in a fixed arithmetic progression. This leaves their general integral three-cube representations open. [Everywhere-local theorem](MixedResolventEverywhere.lean) · [Integral terminal criterion](mixed_slice_resolvent_chord.md)

## An upper bound without truncating parameter height

Write \(Q_k(r,m)=r^3-9k^2rm^2+4m^3\). Then \(4L(m,u,k)=Q_k(2u+mk,m)\). It suffices to count the larger image of \(Q_k\), without parity. We may take \(k\ge0\) and use positive \(m\) by also counting the negatives of the values. First impose \(\gcd(r,m)=1\). Write \(Z\ge2\) for the bound on \(0<|Q_k|\). For all large \(k\) the established uniform height bound is
\[
 \max(|r|,|m|)\ll k^C(1+|Q_k|)^c .
\]
The constants are absolute for this pencil. Its proof checks the hypotheses of the external moving-norm theorem, including the finite places over 2. For each of the finitely many smaller \(k\), the discriminant \(2916k^6-432\) is nonzero. The fixed-form value-counting theorem of Stewart and Xiao bounds its contribution by \(O_k(Z^{2/3})\). [Height reduction and Laurent approximants](mixed_resolvent_thue_finiteness.md) · [Amoroso–Masser–Zannier, Theorem 1.5, preprint](https://arxiv.org/html/2609.09995v1#S1.Thmtheorem6) · [Stewart and Xiao, Theorem 1.1](https://arxiv.org/abs/1605.03427)

**Large parameters.** For primitive pairs there is a finite set of nonzero integer values \(\mathcal E\) such that either \(Q_k(r,m)\in\mathcal E\) or \(k\ll\sqrt{|Q_k(r,m)|}\). Every element of \(\mathcal E\) has valuation divisible by three at each odd prime. The implied constant has no numerical evaluation here.

The three real roots \(\xi_i(T)\) of \(Q_T(r,1)\) at positive infinity have mutual separations \(\gg T\) and convergent Laurent series. They are irrational over \(\mathbb Q(T)\). Write \(A_j/B_j\) for their ordinary polynomial-part continued fractions, using relatively prime representatives over \(\mathbb Q[T]\) with integral coefficients. The strictly increasing denominator degrees \(d_j\), starting at zero, give \(\xi_i-A_j/B_j=O(T^{-d_j-d_{j+1}})\). We use only fixed finite prefixes. [Derivation of the continued-fraction bounds](mixed_resolvent_thue_finiteness.md)

Put \(q=Q_k(r,m)\) and suppose \(k\ge\sqrt{|q|}\). The case \(m=0\) gives just \(q=\pm1\). For \(m>0\), the product of the three distances from \(r/m\) to the roots is \(|q|/m^3\), so the nearest-root distance is \(\ll |q|/(k^2m^3)\) at large \(k\). Indeed the other two distances are at least half the minimum root separation. Uniform polynomial height gives \(m\le k^{C'}\) for a fixed \(C'\). Fix on each branch a prefix extending beyond degree \(C'+2\). Choose a fixed large \(A\), and for all \(k>A\) choose the last index with \(k^{d_j}\le Am\). Then
\[
 |rB_j(k)-mA_j(k)|\le C_1\big(A|q|/(k^2m)+1/A\big).
\]
Here \(C_1\) is determined by the preselected finite prefixes. Choose \(A>4C_1\). For \(k>K\sqrt{|q|}\) with \(K\) fixed sufficiently large the displayed integer vanishes. The primitive pair is therefore proportional to the specialized convergent, \((A_j(k),B_j(k))=c_k(r,m)\), where \(c_k\in\mathbb Z\setminus\{0\}\) divides a fixed nonzero polynomial Bézout constant. Zeros of the finitely many denominator polynomials are absorbed into \(K\).

The norm polynomial \(G_j(T)=Q_T(A_j(T),B_j(T))\) belongs to \(\mathbb Q[T^3]\). Indeed for a primitive cube root \(\zeta\), each labelled branch satisfies \(\xi_i(\zeta T)=\zeta\xi_i(T)\). This follows by writing \(\xi_i(T)=T y_i(1/T^3)\), where \(y_i\) is analytic at zero and has value \(0,3\), or \(-3\). Polynomial-part extraction commutes with the substitution \(T\mapsto\zeta T\). Multiplying a Laurent series by \(\zeta\) multiplies its successive partial quotients alternately by \(\zeta\) and \(\zeta^{-1}\), so each convergent transforms by \(\zeta\). Coprimality over \(\mathbb Q(\zeta)[T]\) gives a constant \(\lambda\) with \(A_j(\zeta T)=\zeta\lambda A_j(T)\) and \(B_j(\zeta T)=\lambda B_j(T)\). Three substitutions give \(\lambda^3=1\). Cubic homogeneity and \(Q_{\zeta T}(\zeta r,m)=Q_T(r,m)\) prove the assertion, including the zero convergent.

A nonconstant \(G_j\) now has degree at least three, so \(|G_j(k)|\gg k^3\) on the fixed prefix. This contradicts \(G_j(k)=q c_k^3\) for sufficiently large \(k>K\sqrt{|q|}\). A constant \(G_j\) and bounded \(c_k\) give finitely many \(q\). At every odd prime change variable to \(U=3T\) and clear a common coefficient valuation in the two entries of the convergent. The residual binary norm cannot vanish identically since \(X^3-U^2 X+4\) is irreducible over \(\mathbb F_p(U)\). A rational-function root would be a polynomial dividing 4, and a nonzero constant cannot cancel its \(U^2\) term. Thus a constant norm has valuation divisible by three there. In particular, for \(n\equiv\pm3\pmod9\), every integral solution of \(Q_k(r,m)=4n\) satisfies \(|k|\ll\sqrt{|n|}\), even before reducing \((r,m)\).

**Remaining parameters.** Put \(H=Z^{1/3}\). For each large \(k\ll\sqrt Z\), the part with \(1\le m\le H/k\) has \(|r|\ll H\) from the cubic equation, and contains \(O(H^2/k)\) pairs. In a dyadic interval \(M\le m<2M\) with \(M\gg\max(1,H/k)\), each \(r/m\) is within \(O(Z/(k^2M^3))\) of one of the three roots. Reduced fractions with these denominators are separated by at least \(1/(4M^2)\). Consequently there are \(O(1+Z/(k^2M))\) possible fractions per interval. Polynomial height bounds their number of dyadic intervals by \(O(\log(2Z))\). Summing geometric progressions gives \(O(\log(2Z)+H^2/k)\) points per \(k\), and summing over \(k\) gives \(O(Z^{2/3}\log(2Z))\) distinct primitive values. The exceptional primitive values contribute a bounded number regardless of how often they occur. Finally allow the gcd \(g\ge1\) by replacing \(Z\) with \(Z/g^3\) and summing for \(g\le Z^{1/3}\). The convergence of \(\sum g^{-2}\) proves the claimed upper bound for all values.

## Producing squarefree levels with no integral pair at the starting coordinate

Use \(k=2t\) and \(u=a-mt\). Then \(L=B_t(a,m)=m^3+2a^3-18am^2t^2\). With a large real \(H\), choose
\[
 H^{1/100}\le t\le H^{1/50},\quad 4H<a<5H,\quad H/t<m<1.1H/t.
\]
Throughout these boxes \(B_t\asymp H^3\) is positive. The box area is \(H^2/(10t)\). Choose a sign \(\sigma=\pm1\), require \(a\equiv m\equiv\sigma\pmod9\), and take \(m\) odd. This puts \(B_t\equiv3\sigma\pmod9\) with \(2\nmid B_t\). Write \(D(t)=432t^6-1\). The discriminant in \(m/a\) is \(108D(t)\).

**Small squares.** For fixed \(Y\ge5\), at each prime \(5\le p\le Y\) discard \(p^2\mid B_t\). When \(p\mid a\) this requires \(p\mid m\). For a unit \(a\), the condition is a root modulo \(p^2\) of the monic cubic \(w^3-18t^2 w^2+2\). There are at most three roots if \(p\nmid D(t)\), by simple lifting, and at most \(3p\) in all cases. Thus the excluded fractions are at most \(4/p^2\) or \(1/p^2+3/p\), respectively. The latter is strictly below one for \(p\ge5\). When \(\sum_{p\mid D(t)}1/p\le B\) for fixed \(B\), the combined allowed density in the two coordinates modulo \(Q=18\prod_{5\le p\le Y}p^2\), with the product over primes, is at least \(c_B>0\), independently of \(Y\). This follows by multiplying local densities and using convergence of \(\sum p^{-2}\).

**Two inert primes.** In addition require \(p\mid a\) with \(H^{.55}<p<H^{.60}\) and \(q\mid a+3mt\) with \(H^{.62}<q<H^{.67}\), both primes \(2\pmod3\). Each linear form is nonzero and \(O(H)\), so each hit has a unique prime in its stated interval. For any allowed coordinate class modulo the fixed \(Q\), count \(a\) first in one class modulo \(Qp\), then \(m\) in one class modulo \(Qq\). Here \(q\nmid3tQ\). Summing over the fixed classes and both primes gives the box area times the allowed density times the two sums of prime reciprocals. Each reciprocal sum converges to a positive constant, respectively \(\frac12\log(.60/.55)\) and \(\frac12\log(.67/.62)\). The cumulative rounding error is \(O_Q(H^{1.67}+H^{1.60}/t+H^{1.27})=o(H^2/t)\), uniformly in these boxes; the two reciprocal sums are bounded. Hence the surviving proportion is at least a constant \(c'_B>0\) independent of the fixed cutoff \(Y\), once \(H\) is sufficiently large depending on \(Y\). [Williams, Mertens' theorem in arithmetic progressions](https://doi.org/10.1016/0022-314X(74)90032-8)

**Large squares.** For any prime \(\ell>Y\), first remove the nonprimitive pairs \(\ell\mid(a,m)\). Summing the direct rectangular counts up to \(1.1H/t\) costs \(O(H^2/(tY)+H\log H)\). For primitive pairs, \(\ell^2\mid B_t\) prescribes \(m/a\) modulo \(\ell^2\). In each such slope lattice the number of primitive pairs in the box is \(O(1+H^2/(t\ell^2))\). To see this, order the vectors by angle. No two positive primitive vectors have the same angle. The triangles formed by the origin and consecutive vectors have disjoint interiors, area at least \(\ell^2/2\), and total area \(O(H^2/t)\). Feasible primes have \(\ell\ll H^{3/2}\) since \(0<B_t\ll H^3\). Good primes contribute at most
\[
 O\big(H^{3/2}+H^2/(tY)\big).
\]
The primes \(\ell\mid D(t)\) have at most \(3\ell\) slopes. Their contribution at \(\ell>Y\) is
\[
 O\left(t^6\log(2t)+\frac{H^2}{t}\sum_{\substack{\ell\mid D(t)\\\ell>Y}}\frac1\ell\right).
\]
All error constants here are independent of \(Y,t,H\).

On any dyadic interval \(T\le t<2T\), the mean of \(\sum_{p\mid D(t)}1/p\) is bounded by an absolute constant. The mean for its part at \(p>Y\) is \(O(1/Y+\log T/T)\) for \(T>Y\). Indeed for \(p\le T\) there are at most six roots modulo \(p\) and \(O(T/p+1)\) occurrences per root. For \(p>T\) each \(D(t)\ll T^6\) has at most a bounded number of such prime divisors. Choose first \(B\) large enough that at most a quarter of \(t\) violate the total bound. Next choose the tail allowance \(\eta>0\) sufficiently small in terms of \(c'_B\) and the absolute large-square estimates, and finally choose \(Y\) large enough that at most a quarter of \(t\) violate the tail allowance, and the \(1/Y\) errors are small enough. The other half of the parameters each give \(\gg H^2/t\) pairs surviving both the inert-prime and squarefree conditions. Summing through the dyadic intervals inside the given range yields \(\gg H^2\log H\) triples \((a,m,t)\).

The starting slice has no integral pair on any of these triples. If \(x^3+y^3=B_t-m^3=2a(a-3mt)(a+3mt)\), injectivity of cubing modulo \(p,q\) implies \(pq\mid x+y\). The right-hand side is nonzero and \(\ll H^3\). The identity \(4(x^3+y^3)=(x+y)((x+y)^2+3(x-y)^2)\) implies \(0<|x+y|\ll H\), whereas \(pq>H^{1.17}\).

## Counting distinct levels

For distinct \(s<t\) in the indicated range, \(t\le s^2\) and \(B_s,B_t\) are inequivalent under \(\mathrm{GL}_2(\mathbb Q)\). Indeed equivalence would make \(D(t)/D(s)=(h/j)^6\) in positive relatively prime integers. Then \(j^6\mid D(s)\), so \(j<3s\), and \(hs>jt\) follows by comparing sixth powers. The identity
\[
 (432s^6-1)((hs)^6-(jt)^6)=j^6(t^6-s^6)
\]
gives \(432s^6-1\le jt\), since the positive difference of sixth powers is at least \((jt)^5\). This contradicts \(jt\le3s^3\). [Lean discriminant gap](mixed_terminal_global_density.lean)

The projective surface \(B_t(a,m)=B_s(a',m')\) in \(\mathbb P^3\) is smooth, since both binary discriminants are nonzero. A rational line that attains a nonzero common value projects with rank two onto both binary coordinate spaces. If exactly one projection has rank two, its nonsingular cubic would equal a single cube times a scalar. If both have rank one then the two linear coordinates on the line are independent, and equality of their cubics forces both values to be identically zero. A rank-zero projection also implies zero value. The rank-two case yields the graph of a rational linear isomorphism of forms. Thus rational lines contribute only when \(s=t\), and then at most six partners per original pair, because a rational automorphism permutes the three projective roots and a rational scalar fixing the cubic equals one. The remaining rational points of projective height \(O(H)\) number \(O_\epsilon(H^{52/27+\epsilon})\), uniformly per pair of forms, by Heath-Brown's Theorem 10. Our vectors have relatively prime first two coordinates so each projective point yields at most two integral vectors. Summing over \(s,t\) costs \(O_\epsilon(H^{52/27+2/50+\epsilon})=o(H^2)\) for small enough \(\epsilon\). Discard the inputs in all these nonlinear coincidences. The rest have multiplicity at most six. Taking \(H\) a sufficiently small constant times \(X^{1/3}\) proves the lower bound. [Heath-Brown, Theorem 10](https://ora.ox.ac.uk/objects/uuid%3A61776df1-3232-4fdc-87de-f3c01f6bce3f/files/m59be1594382f3e2554c57fc1628d3c42)

## The actual input denominators

For \(d=a^2+3m^2t^2\) and \(e=2ad-m^3\) the two clearing denominators are coprime, since \(\gcd(a,m)=1\). They have sizes \(\asymp H^2\) and \(\asymp H^3\), respectively. The mixed numerator sum is \(8a^3-6ad\), and \(\gcd(a,d)\mid3t^2\). Thus its reduced denominator is at least \(d/(216t^6)\). For the second mark the third numerator minus \(2me\) is \(mU\), with \(U=m^3-8a^3\). Here \(\gcd(e,m)\mid2\) and \(\gcd(e,a)=1\). The identity
\[
 (e+U)((mt)^4+(mt)^2a^2+a^4)-6a(m^3+8a^3)t^6 U=6a^7(64t^6-1)
\]
shows its reduced denominator is at least \(|e|/(12|64t^6-1|)\). Both lower bounds tend to infinity and coprimality survives reduction. The verified formula for their integral third intersection is
\[
 (a-3mt+48at^3,\quad a+3mt-48at^3,\quad m-24at^2).
\]
The three affine points are distinct by their denominators. The levels are squarefree and divisible by three exactly once, hence noncubes. No line over \(\mathbb Q\) is contained in a noncube three-cube level, so these are ordinary chords. [Lean cubic and chord identities](MixedSliceHallDescent.lean) · [Lean variable-parameter Bézout identity](mixed_terminal_global_density.lean)
