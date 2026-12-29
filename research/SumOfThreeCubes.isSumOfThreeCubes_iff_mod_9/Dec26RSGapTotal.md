# Arbitrary gaps between reciprocal powers

Let \(k,e\) be positive integers with \((k,e)=1,\ 3\nmid e\). Let \(q,l\) be nonzero rationals. We ask for
\[
       x+y+z=1+q v^k,\qquad x^3+y^3+z^3=l/v^e,
                         \qquad x,y,z\in\mathbb Q(v).                  \tag{1}
\]

**Theorem.** For each fixed \(k,e\), only finitely many
\[
                               T=q^e l^k
\]
can give (1). Two choices of \(q,l\) with the same \(T\) are equivalent by rational scaling of \(v\).

For instance for each fixed \(k\ge1\), rational formulas of level \(n\) with total \(A+B/n^k,\ AB\ne0\), can occur for at most finitely many \(B/A^{3k+1}\). Indeed put \(v=1/n\) and divide by \(A\). As in the [consecutive-power theorem](Dec26RSBinomialTotal.md), an example of (1) for **any** pair \(k,e\) would give integer totals on all fixed levels by taking \(v=v_0 m^3\) with \(n_0 v_0^e/l\) a rational cube and multiplying the three entries by a suitable constant times \(m^e\). Whether there is an example remains open. The statement does not address the integrality of the entries themselves.

This also covers arbitrary binomial totals \(A n^j+B n^{j+k}\) of level \(n\) if \(j\ge1\) or \(j+k\le0\), subject to \(\gcd(k,3j-1)=1\). In the first case take \(v=n\) and divide the entries by \(A n^j\), giving \(e=3j-1\). In the second take \(v=1/n\) and divide by \(B n^{j+k}\), giving \(e=1-3(j+k)\).

## 1. Normalization over the rationals

The case \(k=1\) is the [consecutive-power theorem](Dec26RSBinomialTotal.md), so take \(k\ge2\). Choose integers \(r,s\) with \(er+ks=1\). Replacing \(v\) by \(q^{-s}l^r v\) gives \(q=T^r,\ l=T^s\) as claimed. It is important here that the arithmetic base is the **\(T\)-line over \(\mathbb Q\)**.

For the geometric monodromy calculation pull back to \(T=L^k,\ u=L^r v\), giving
\[
          S=1+u^k,\qquad N=L/u^e.
\]
The two-division curves have equation
\[
                 u^e F(X,1+u^k)=L,\qquad d=e+3k,                      \tag{2}
\]
where \(F(X,S)=2X^3+(S-2X)^3\). With \(f(a)=F(a,1)\) put
\[
                   g(u)=u^e(1+u^k)^3,\qquad
                   c=(-e/d)^e(3k/d)^{3k}.
\]
The nonzero critical values of \(g\) are the \(k\) distinct \(k\)-th roots of \(c\), attained at \(u^k=-e/d\). Thus we omit only \(T=0,\infty,c,c/9^k\). At each omitted finite nonzero value there is just one ordinary node on each fiber over that \(T\) after pullback to \(L\), since the nonzero critical values of \(f\) are \(1,1/9\). The two punctures each give one transvection on the \(T\)-line.

The smooth projective models have genus \(d-1\) by simple branching at \(g=L,9L\) and total ramification at zero. The latter follows from \(3\nmid e\). At infinity, \(X/u^k\) tends to one of the three roots of \(f\), giving three smooth points \(P_i\). At zero, \(u\) has order three and \(X\) has pole order \(e\) at the single point \(P_0\). This gives simultaneous normalization over the parameter open. Explicitly substitute \(u=z^3,\ X=z^{-e}Y\) and solve \(F(Y,z^e(1+z^{3k}))=L\) around any one of the three simple roots at \(z=0\). The three choices are exchanged by changing the cube root of \(u\).

The [two-descent proof](Dec26RSBinomialTotal.md#1-a-family-of-trigonal-curves) works verbatim on the rational \(T\)-family, scaling the Weierstrass coordinates by \(v^{-2k},v^{-3k}\) at infinity. In particular (1) forces a nonzero rational two-torsion class. We use the same perpendicular quotient \(\mathcal H\) as in [Section 2 there](Dec26RSBinomialTotal.md#2-the-space-on-which-to-compute-monodromy). Indeed
\[
          \operatorname{div}((1+u^k-\rho_i X)/u^k)=d(P_i-P_0),
 \qquad  \operatorname{div}(1/u)=\sum_i P_i-3P_0 ,
\]
where \(1+u^k-\rho_i X\) are the three linear factors of \(F(X,1+u^k)\). At zero the first function has pole of order \(e+3k\), and at infinity all but the matching factor have nonzero limits after division by \(u^k\). At rational \(T\), \(P_0\) is rational and the \(P_i\) form the same conjugate triple, as seen from \(X/(1+T^r v^k)\). Exact order \(d\) follows by the specialization at infinity below. Thus as before a rational class must have nonzero image in \(\mathcal H\).

## 2. The two families of chords are unchanged

At infinity take \(t^d=1/L\), \(U=tu,\ B=t^k X\). The smooth limit of
\[
                       U^e F(B,U^k+t^k)=1                             \tag{3}
\]
is \(U^d f(a)=1\), with \(a=B/U^k\) there. This is the same cyclic cover used for the chord calculation. The charts at \(U=\infty,0\) work exactly as for (2). In particular the marked sections specialize to the same four branch points. Passing from \(L\) back to \(T\) still gives a generator of the deck group at infinity. Indeed \(U=T^{(3r-s)/d}v,\ B=T^{-1/d}X\), and \(k(3r-s)=dr-1\). So \(a\) is fixed on the central fiber and the multiplier of \(U\) has order \(d\).

We justify why the [chord calculation](Dec26RSBinomialTotal.md#3-vanishing-cycles-as-chords) holds on this cover despite the extra critical points of \(g\). In deforming \(f\) to \(a^3+3a\) we must avoid collisions of the \(k\)-th powers of the critical values. If \(k\) is even, use instead \(a^3+3a+\epsilon\) with a sufficiently small real nonzero \(\epsilon\) avoiding those collisions. More explicitly we may work on the \(L\)-line and transport just two chosen node loops to the unperturbed model even in the even case, as follows.

Choose \(\xi\) with \(\xi^k=-1\). The nonzero critical point \(\xi(e/d)^{1/k}\) of \(g\) has critical value \(c_0=\xi^e(e/d)^{e/k}(3k/d)^3\). For the two critical values \(a_\pm=\epsilon\pm2i\) of the perturbed \(f\), follow \(t^d=\eta/(c_0 a_\pm)\), \(0<\eta\le1\). These are noncolliding node paths for generic \(\epsilon\), and the critical point in \(u\) at their ends is the chosen one. In the \(a\)-plane take the two branches of \(f(a)=a_\pm R\), \(1\le R\le1/\eta\), meeting at the critical point for \(R=1\). They depend continuously on \(\epsilon\) down to zero, since their ray never meets the other critical value. At interior points of these arcs the equation in \(w=u/\xi\) is
\[
              w^e(1-w^k)^3
                 =(e/d)^{e/k}(3k/d)^3/(\eta R).
\]
The critical pair of sheets is independent of \(\epsilon\). At \(R=1/\eta\) it coalesces at \((e/d)^{1/k}\), and for \(R<1/\eta\) the two sheets are conjugate and nonreal. No other critical value lies on that exterior ray. Thus the two lifts collapse to the chosen node, also in the limit \(\epsilon\to0\), where another node might occur at a **different** \(u\). The cycles transported to the smooth fiber at infinity are continuous in \(\epsilon\) through zero by this explicit description.

Their two sheet labels differ by three. Indeed on the upper sheet \(\arg w\) stays in \((0,\pi/k)\), and
\[
                  e\arg w+3\arg(1-w^k)=0
\]
using the argument of \(1-w^k\) between \(-\pi\) and zero. The sheet starts in this sector and cannot meet the upper boundary, where the left side would be \(e\pi/k>0\) by continuity. The lower boundary would require a real root, excluded by the distinct conjugates. As \(\eta\to0\) with \(R\) bounded the argument tends to \(3\pi/d\). The conjugate gives \(-3\pi/d\), proving the assertion. The portions over \(R\to\infty\) tend to the point \(P_0\) by (3). At \(\epsilon=0\) the planar arcs are exactly those in the earlier proof. Therefore the two families of centers (5) of that proof and every shift of them belong to the monodromy of the pulled-back family, and hence of the \(T\)-family. The deformation from the original \(f\) to the perturbed one can be made in the connected open set of complex cubics with distinct roots, simple critical points and distinct nonzero \(k\)-th powers of critical values.

In particular the pairing (6), the dimension (4), the [orbit bound (8)](Dec26RSBinomialTotal.md#5-large-orbits-for-every-dge7) and the two transvection fixed-fraction bounds (10) hold unchanged. Here \(d\ge7\).

## 3. A rotation at zero

As \(L\to0\), the three simple lines of the earlier calculation are replaced by the three rational graphs \(1+u^k=\rho_i X\). Each meets the multiplicity-\(e\) line \(u=0\) transversely in one point, and they meet each other at the \(k\) triple points \(u^k=-1,\ X=0\). There are no other intersections, using the smooth charts over \(u=\infty\). The local descriptions of the [degeneration in Section 6](Dec26RSBinomialTotal.md#6-cycle-counts-at-zero-and-infinity) apply at all these points. At a triple point \(1+u^k\) is a local parameter and \(u^e\) a unit. The capped components thus have the following first homologies.

* The component above \(u=0\) has the cyclic degree-\(e\) action and dimension \(2(e-1)\).
* Each of the \(k\) triple points gives a two-dimensional elliptic contribution of order three with no fixed vector.
* The three graphs give genus-zero components.

The connection graph is the complete bipartite graph with three vertices on one side and \(k+1\) on the other, of cycle rank \(2k\). Its homology and the dual span of the joining circles contribute \(4k\) more dimensions. This follows by the same cutting argument as before, taking a spanning tree and one cycle for each remaining edge. The \(L\)-monodromy fixes the graph pointwise. The resulting dimension \(4k+2k+2(e-1)=2d-2\) accounts for the entire first homology.

Write \(R\) for the \(T\)-monodromy at zero, so that \(R^k\) is the \(L\)-monodromy there. The elliptic contributions constitute the entire order-three primary part for \(R^k\), since \(3\nmid e\). They survive in \(\mathcal H\) because the marked constituents removed are trivial for \(R^k\). Thus \((R^k)^j\) has fixed dimension at most \(n_*-2k\) when \(3\nmid j\).

Write \(M\) as in (8) of the preceding proof and let \(N_0\ge M\) be an orbit size. For \(k\ge3\), counting cycles of \(R^k\) bounds the cycle count of \(R\) from above. By averaging over powers and using \(M\ge2^{n_*-2}\), we get
\[
           c_0/N_0\le 1/3+(2/3)\,2^{2-2k}\le3/8.
\]
Here \(d\ge10\), so the previous infinity bound is below \(0.11\) (use the exact formula for \(d=10,11\), and \(1/d+2^{8-d}\) for \(d\ge13\)). The transvection fixed-fraction bound is at most \(1/2+2^{1-n_*/2}\le 1/2+1/128\). These three bounds sum to less than one.

For \(k=2\), \(e\) is odd and \(n_*=2d-2\ge12\). In this case use the rotation of the connection graph under \(R\). Since \(u=L^r v\) with \(r\) odd, one turn of \(T\) interchanges the two triple points and fixes the other vertices. The fixed dimension for odd powers on graph homology is two. Indeed this homology is the tensor product of the two sum-zero vertex spaces on the two sides, realized as edge matrices with row and column sums zero. On the side containing the two triple points and the distinguished vertex \(u=0\), the sum-zero space is the two-letter permutation space. The same bound of two applies on the dual. The two elliptic pieces are interchanged, so contribute fixed dimension at most two for odd powers. Thus for odd \(j\) the loss of fixed dimension on \(R^j\) is at least six. For even \(j\) not divisible by six the loss is at least four from the elliptic pieces. Averaging yields
\[
             c_0/N_0\le 1/6+(1/3)\,2^{-2}+(1/2)\,2^{-4}.
\]
The preceding infinity bound is at most \(1/7\) here (\(d=7\) or odd \(d\ge11\)), and the transvection bound is at most \(1/2+1/32\). The sum is again less than one.

Consequently the four cycle counts in Riemann–Hurwitz have sum less than \(2N_0\) on the **\(T\)-line**. All compactified geometric components of the cover of nonzero vectors in \(\mathcal H\) have genus greater than one. Faltings' theorem gives finiteness as in [Section 7 of the earlier proof](Dec26RSBinomialTotal.md#7-genus-and-arithmetic-conclusion).
