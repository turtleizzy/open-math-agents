# A logarithmic gain over the covering radius suffices

This is a paper reduction of the full signed three-cubes question.
It uses [Haar](Dec30SCritHaar.md),
[WeakTail](Dec30SCritWeakTail.md), and the rational recovery in
[Sparse](Dec30SCritSparse.md). No Lean verification of this
combined argument is claimed.

Use the notation of [Digits](Dec30SCritDigits.md) for a single
row of level \(n\ne0\), local vectors \(U_\ell\), affine minima
\(M(q)\) and the primitive gradient lines at all primes. Write
\(\lambda(q)\) for the first Euclidean minimum of the
unimodular line lattice \(\Lambda(q)\) of WeakTail. Thus
\(q^{-2/3}\le\lambda(q)\ll1\). Put
\[
 W(q)=M(q)/q^{4/3},\qquad
                       R(q)=\lambda(q) W(q).
\]
Every row has \(R(q)\ll1\), since rounding in a basis of the
dual lattice gives a covering radius \(O(1/\lambda(q))\)
by successive minima, and the normalized affine difference
lattice contains this dual.

**Theorem.** Fix \(\kappa>2\) and
\(0\le\alpha<\min(1/3,1-2/\kappa)\).
Representation of \(n\) by three signed cubes is equivalent to
existence of one row and a constant \(C\) such that
\[
 \#\{q\le X:R(q)>C(1+\log^+(1/\lambda(q)))^{-\kappa}\}
                                              \ll X^\alpha .     \tag{1}
\]
For example \(\kappa=3\) allows every \(\alpha<1/3\).
The growth permitted where the homogeneous lattice has very
short vectors is much larger than a uniform critical bound.
In particular an everywhere bound
\(W(q)\ll\lambda(q)^{-1+\epsilon}\) with any fixed
\(0<\epsilon<1\) suffices.

A constant row for a representation satisfies the assertion
since \(W(q)=O(q^{-4/3})\). For the converse assume
nonrepresentation and call the moduli counted in (1) bad.

## An observation with a very short normal

Choose constants
\[
        (1-\alpha)^{-1}<A<\kappa/2,\qquad
  0<\delta<1/4,\qquad 2A<(1-\delta)\kappa,\qquad T=\log X.
\]
Put
\[
 K=T^{1-\delta},\qquad Y=T^A,\qquad
                  L_X=\lfloor\exp(T^{1-\delta/2})\rfloor.
\]
We claim that for all sufficiently large \(X\) and
\(X^{1/2}\le B\le X\), if **no** \(Bm\) with \(m\le L_X\)
is bad, there is
\[
            q=Bd,\qquad d\le L_X/Y,\qquad
                     \lambda(q)\le e^{-K/1000}.                  \tag{2}
\]

Suppose the contrary along a sequence tending to infinity.
Use the fair bits and one extra prime of
[WeakTail](Dec30SCritWeakTail.md#large-initial-thresholds-at-sublinear-cost)
and an independent multiplier \(u\) as in
[Digits](Dec30SCritDigits.md#recovering-an-observation-on-a-common-squarefree-modulus).
Thus \(u\) includes a fixed factor saturating the primes of
\(3n\), and its law is asymptotically invariant under each
fixed prime multiplication. Its log size is \(o(\log T)\).
The product of these multipliers has log size
\(O(K^{1+\delta/4}\log K)=o(T^{1-\delta/2})\), even at its
largest possible value. Every sampled \(q\), including the
parent before the extra prime, has \(\lambda(q)>e^{-K/1000}\).
The successive-minima estimates of
[Tail](Dec30SCritTail.md#statement-for-arbitrary-congruence-lines)
give \(G(q)\le K/10\). Hence WeakTail gives tight normalized
linear lattices and an affine lower tail tending to zero.

Use the same normalized adelic point at \(q\) as in
[Digits](Dec30SCritDigits.md#the-product-limit).
For a fixed integer \(D\ge1\) depending on the row, its real
affine minimum is \(D^{1/3} W(q)\) and its linear lattice is
\(D^{1/3}\) times the normalized difference lattice. Its
real dual first minimum \(\lambda'\) satisfies
\[
             D^{-1/3}\lambda(q)\le\lambda'\le D^{2/3}\lambda(q)
\]
by the index \(D\) in the difference-lattice inclusion.
Use Euclidean norms for this dual test, and maximum norm for
the affine one. The laws are asymptotically invariant under
each \(T_s\), since multiplication of \(q\) by \(s^3\) acts
by \(T_s\). By [Haar](Dec30SCritHaar.md#orbit-averages) these
laws tend to normalized affine Haar.

This is impossible. On a nonempty open set the product of the
real dual first minimum and affine minimum exceeds \(1/4\),
with \(\lambda'\) arbitrarily small. Take the linear basis
\(\operatorname{diag}(a^{-1},a^{1/2},a^{1/2})\) and affine
shift \((a^{-1}/2,0,0)\) for \(a>0\) sufficiently small.
The sampled points all avoid one such open set by (1) and
the comparisons just given. It has positive Haar measure.
This proves (2).

## Transporting a charge

At \(q\) in (2) choose \(v\ne0\) shortest in the unnormalized
line lattice. Let \(Z_t\) denote a minimizing representative
at \(t\), and put \(a=v\cdot Z_q\). At \(t=qj\) for
\(1\le j\le Y\) the inclusions of the line lattices give
\[
               j^{-2/3}\lambda(q)\le\lambda(t)
                                \le j^{1/3}\lambda(q).
\]
The upper bound uses \(jv\) at \(t\). Thus
\(1+\log^+(1/\lambda(t))\gg K\).
Since \(t\) is good, we obtain
\[
       |v\cdot Z_t|\ll \lambda(q) q^{2/3}
                      \frac{t^{4/3}}{\lambda(t)K^\kappa}
                    \le O(q^2 Y^2/K^\kappa)=o(q^2).               \tag{3}
\]
Let \(d_*\) be the product of the local contents of the
gradients as in [Finite](Dec30SCritFinite.md#uniformity-of-the-observation-step).
Then \(d_* v\) is on the original gradient line at \(q\).
Taylor expansion gives \(q^2\mid 3d_*v\cdot(Z_t-Z_q)\).
By (3) the integer on the right is zero for all these \(j\).
In particular
\[
                    a\equiv v\cdot U_\ell\pmod\ell
                                   \qquad(\ell\le Y\text{ prime}). \tag{4}
\]
Here \(|a|\le X^{2+o(1)}\) and \(\|v\|\le X^{2/3+o(1)}\).

## Recovering the rational center

Choose \(\rho\) with \(\alpha+1/A<\rho<1\).
Use the [disjoint prime pools](Dec30SCritSparse.md#obtaining-the-data-on-any-sufficiently-large-pool-of-primes)
at \(Y\), with \(\rho\) in place of the exponent denoted there
by \(\delta\). In detail split the good primes up to \(Y/2\)
in \([Y/4,Y/2]\) into \(N>400c_0\) disjoint sets of comparable
size, where \(c_0\) is the constant from the
[finite recovery result](Dec30SCritSparse.md#recovering-one-rational-point-from-bounded-data).
Here good primes mean primes away from \(3n\), and there are
\(\gg Y/\log Y\) by the elementary dyadic count.
In each set choose squarefree products of
\(\lfloor T/\log(Y/2)\rfloor\) primes. They have
\(B=X^{1-o(1)}\), \(B\le X\), and there are at least
\(X^{\rho-1/A-o(1)}\) choices. At most
\(L_X O((XL_X)^\alpha)=X^{\alpha+o(1)}\) bases are excluded
by a bad multiple. Thus each set supplies (2) and (4).

The subset of primes of that \(B\) where \(v\) survives
has product at least \(B/\|v\|\ge X^{1/3-o(1)}\).
At each of them \(J(U_\ell)\) is in the span of \(v\bmod\ell\).
Take the union over the sets to form a prime set of product
\(>X^{100c_0}\). All the normals and charges satisfy (4)
there. The finite recovery result gives a rational point
of level \(n\) agreeing modulo these primes except at a subset
of product at most \(X^{c_0}\).
Apply the same result to the union at consecutive dyadic
\(X,2X\), using \((\log(2X))^A/2\le Y\).
The [overlap comparison](Dec30SCritSparse.md#stabilization)
makes the recovered point a fixed \(P=U/D_0\), reduced with
\(D_0>0\), for all sufficiently large dyadic \(X\). Thus at
each such \(X\) there is a squarefree \(G\) on primes up to
\(Y\) away from \(3nD_0\), with
\[
       G>X^{90c_0},\qquad U\equiv D_0 U_\ell\pmod\ell
                                                   \quad(\ell\mid G). \tag{5}
\]
This \(D_0\) is the denominator of \(P\), independent of the
earlier lattice index \(D\).

## Two contacts at a pole

As \(n\) is unrepresented there is \(p\mid D_0\).
For each large dyadic \(X\), at most \(Y^\rho\) primes
\(\ell\le Y\), \(\ell\nmid3n\), can divide \(D_0\) or fail
\(U\equiv D_0U_\ell\bmod\ell\).
Otherwise take these as a new pool,
discarding those below \(Y^{\rho/2}\), and select a dyadic band
with at least \(Y^{\rho-o(1)}\) members. The count in the cited
prime pool proof again exceeds the excluded-base count.
The normals obtained from this pool satisfy (4) on both old
and new sets, so the same comparison forces their recovered
point to be \(P\). This contradicts the defining failure on
the new set. This is the same-scale argument of Sparse.

Fix any \(B=p^e\). Form \(G'\) as products of
\(\lfloor T/\log Y\rfloor\) distinct primes in \([Y/2,Y]\)
satisfying the congruence in (5) and avoiding \(3npD_0\).
There are at least \(X^{\rho-1/A-o(1)}\) choices, with
\(G'=X^{1-o(1)}\), \(G'\le X\).
By (1) some \(BG'\) is good. At this modulus
\(M(BG')=o((G')^2)\) for fixed \(B\), uniformly as \(X\to\infty\).
Indeed if \(\lambda(t)\ge t^{-1/3}\) the upper bound at \(t\)
is \(O(t^{5/3})\), and otherwise use
\(\lambda(t)\ge t^{-2/3}\) and the logarithmic gain.
For \(Z=Z_{BG'}\) expansion at \(U\) gives
\[
                    (G')^2\mid3J(U)\cdot(D_0 Z-U).
\]
The right side is \(o((G')^2)\), hence zero. Reduce modulo \(B\)
and let \(e\to\infty\) to get \(J(P)\cdot U_p=n\).

Conversely choose \(\alpha<\tau<1/3\).
At each large dyadic \(X\), choose a power \(Q\) of \(p\)
between \(X^{1-\tau}/(4p)\) and \(X^{1-\tau}/4\).
Some base \(B=Qg\), \(X^\tau\le g\le2X^\tau\), has no bad
multiple by \(m\le L_X\), by the same count as before.
Apply (2) and (4). The congruences in (5) give
\[
                          G\mid D_0a-v\cdot U.
\]
Thus \(D_0a=v\cdot U\), by the height bounds.
With \(P_p\) the primitive local gradient at \(p\) we have
\(v\equiv cP_p\bmod Q\) for some integer \(c\), so
\[
                  Q\mid cP_p\cdot(D_0U_p-U).
\]
Since \(\gcd(Q,c)\le\|v\|\le X^{2/3+o(1)}\) and
\(1-\tau>2/3\), the remaining power of \(p\) tends to infinity.
This yields \(J(U_p)\cdot P=n\).
The two contacts force the line through \(P,U_p\) into the
cubic by expansion, or directly give a contradiction via the
[fifth-power identity](Dec29BlockEliminate.lean). For the latter,
choose \(i\) with \(p\nmid U_i\). At every \(p^e\) the identity
forces divisibility of
\[
   F(U)(F(U)-U_{i+1}^3)(F(U)-U_{i+2}^3)(U_i-D_0 U_{p,i})^5
\]
with cyclic indices. The last factor is a unit and the first
three are nonzero since \(n\) is a noncube. This is impossible,
proving the theorem.
