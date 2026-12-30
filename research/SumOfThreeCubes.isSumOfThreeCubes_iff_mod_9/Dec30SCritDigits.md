# Agreement modulo primes alone suffices in the finite list criterion

This paper proof uses the
[finite-product affine obstruction](Dec30SCritProduct.md),
hence its dynamical inputs. The notation for rows and their minima
\(M_i(q)\) is that of [Common](Dec30SCritCommon.md).
Write \(M_*(q)=\min_i M_i(q)\) and
\(E_{*,C}(X)=\#\{q\le X:M_*(q)>Cq^{4/3}\}\).
Use maximum norms.

**Theorem.** Representation of a signed integer \(n\) as a sum of
three integer cubes is equivalent to the existence of a nonempty
finite list of rows of level \(n\), constants \(C>0\), and a set
\(S\) of primes with
\[
 \begin{gathered}
 \sum_{\ell\in S}1/\ell<\infty,\qquad
 U_{i,\ell}\equiv U_{j,\ell}\pmod\ell
                   \quad(\ell\notin S,\ \text{all }i,j),\\
 E_{*,C}(X)=o(X^{1/3}),\qquad
 \#\{q\le X:M_i(q)>\epsilon q^2\}=o(X)
                      \quad(\epsilon>0,\ \text{each }i).           \tag{1}
 \end{gathered}
\]
**All higher digits can vary independently between the rows.**
The single sequence of logarithmic lists in Common already
agrees modulo every prime. At the one prime of variation use
the same residue ball in the local chart, on which the formulas
for \(U(t)\) have integral Taylor coefficients. It is finiteness
of the list that is missing there.

More generally, suppose \(n\) is unrepresented, the first line of
(1) holds and \(E_{*,C}(X)\ll X^\alpha\) with \(\alpha<1\).
Then there is a rational point \(P=A/D\) of level \(n\),
reduced with \(D>1\), agreeing modulo the prime with **every**
row outside a set of primes of convergent reciprocal sum.
At every prime \(p\), each row satisfying the last condition of
(1) has
\[
                              J(P)\cdot U_{i,p}=n .                 \tag{2}
\]
If in addition \(E_{*,C}(X)=o(X^{1/3})\), then at each pole
some row has \(J(U_{i,p})\cdot P=n\), and that row has genuine
quadratic growth on a positive-density set of moduli. This rules
out (1). A constant row gives the converse.

## Recovering an observation on a common squarefree modulus

Assume nonrepresentation. Write
\[
 \mathcal P=\{\ell\notin S:\ell\text{ prime},\ \ell\nmid3n\},
 \qquad T=\log X,\quad Y=T^A,\quad L_X=\lfloor\exp(\sqrt T)\rfloor
\]
for a fixed \(A>1\). Here \(A\) is the logarithmic exponent only
in this argument. Fix \(0<\delta<1\). We use squarefree
\(X^{1/2}\le B\le X\) with prime factors in \(\mathcal P\)
between \(Y^{\delta/2}\) and \(Y\). Suppose
\[
               M_*(Bm)\le C(Bm)^{4/3}\qquad(1\le m\le L_X).       \tag{3}
\]
For all large \(X\) there is a squarefree \(d\le L_X/Y\)
supported on \(\mathcal P\) and coprime to \(B\), such that
\(b=Bd\) has an observation
\[
 \begin{split}
     0\ne v\in\mathbb Z^3,\qquad
     v\equiv c J(U_{i,\ell})\pmod\ell\quad(\ell\mid b),\qquad
                  \|v\|\le Y^{-2} b^{2/3}.                        \tag{4}
 \end{split}
\]
The congruence holds for all \(i\), with any one integer \(c\)
witnessing it by CRT.

We give the sampling argument, since an observation at an
arbitrary multiple of \(B\) would not suffice. At each prime use
the primitive line of the local gradient of row \(i\), obtained
by removing the content at that prime. Write \(\Lambda_i(q)\)
for the line lattice of integral vectors normalized by
\(q^{-2/3}\). If (4) fails then
\(\lambda_1(\Lambda_i(b))\ge Y^{-2}\) at every indicated \(b\)
for **every** row. At \(q=bu\) with \(u\le Y\), by inclusion
the minimum is at least \(Y^{-2}u^{-2/3}\ge Y^{-3}\).
Consequently the dual minimum is \(\gg Y^{-6}\), and both
logarithmic gaps are \(O(\log Y)\).

Use the following independent multipliers, with
\(D_0=100(A+1)\), \(K=32 D_0\log T\).

* Take \(u\) equal to a fixed integer \(u_0\) times a product
  of prime powers. Let
  \[
       u_0=\prod_{\ell\mid 3n}
              \ell^{1+2v_\ell(3n)}.
  \]
  For every prime up to \(\lfloor(\log T)^{1/4}\rfloor\),
  independently choose its exponent uniformly from zero through
  \(\lfloor(\log T)^{1/4}\rfloor\) in the product.
  Thus \(\log u=o(\log T)\) uniformly and \(u\le Y\) for large
  \(X\). This law is asymptotically invariant under multiplication
  by each fixed prime, including those in \(S\) or dividing \(3n\).
* Form \(d\) from independent fair bits on all primes of
  \(\mathcal P\) up to \(2\exp(2\sqrt K)\) and one independent
  final prime in \(\mathcal P\) chosen uniformly in a dyadic
  band with lower endpoint between \(T^{8D_0}\) and \(T^{16D_0}\).
  Choose the band with \(\gg Z/\log Z\) such primes for its lower
  endpoint \(Z\). Existence and the analogous bit-band counts are
  explained in [Common](Dec30SCritCommon.md#the-common-rational-point-forced-in-the-finite-case).
  The fair bits are eventually smaller than \(Y^{\delta/2}\)
  and the final prime exceeds \(Y\). Thus \(Bd\) is squarefree,
  even if some factors of \(u\) repeat those of \(d\).
  The cost is \(\log d=T^{o(1)}\), so \(d\le L_X/Y\).

For each row the gap bound is below \(K\) throughout the fair
cube, before and after the final prime. The same proof as
[the homogeneous estimate](Dec30SCritTail.md) gives tightness
of the normalized minima away from zero and the truncated
counting bound in its (4). At primes dividing \(3n\) one uses
the primitive lines just described. The true normalized
difference lattice contains the primitive dual lattice with
bounded index, and the actual label count uses boundedly many
translates, as proved in
[Finite](Dec30SCritFinite.md#uniformity-of-the-observation-step).
All constants can depend on \(n\) and the list size.

Apply [the affine tail](Dec30LCAffine.md#one-extra-prime-starts-the-estimate)
to each row. Its starting comparison is still valid with the
dual minimum \(\gg Y^{-6}\), since
\[
                  e^{-K}(2T^{16D_0})^{4/3}=o(Y^{-6}).
\]
One does **not** need a critical bound on each individual row
for this step. Every minimizer at modulus \(q'\) has size
\(O((q')^2)\) by CRT, so the nonzero discrepancy has logarithmic
size \(O(T)\) at the parent of the extra prime as required.
The other affine steps use only counts of possible labels,
their compatibility, and the homogeneous bound. Consequently
for every sufficiently large fixed \(h\), at \(q=Bdu\) each row
satisfies
\[
               \Pr\{M_i(q)<e^{-h}q^{4/3}\}\le e^{-h/16}
\]
for large \(X\). For both tails use the dyadic bands selected in
Common, with bit logarithm in \([\sqrt h,2\sqrt h]\).

## The product limit

For row \(i\), let \(a_{i,\ell}\) be the valuation of the
content of \(3J(U_{i,\ell})\). It is at most
\(v_\ell(3)+2\lfloor v_\ell(n)/3\rfloor\).
Put \(D_i=\prod_\ell\ell^{a_{i,\ell}}\), so \(D_i\mid u_0\).
The determinant of the affine difference lattice at \(q=Bdu\)
is \(q^4/D_i\), by (4)–(5) of
[AffineRigid](Dec29FXAffineRigid.md).
Its normalized affine point \(x_{i,q}\) is defined as in
[the construction of (9) there](Dec29FXAffineRigid.md#applying-the-result-to-the-integer-cosets),
using **all** finite places. In that formula the three diagonal
entries of \(R_{q,\ell}\) have valuations
\[
          -2v_\ell(q)+a_{i,\ell},\quad -v_\ell(q),\quad -v_\ell(q),
\]
so the finite representatives are integral also at primes of
\(3n\). Since \(D_i\) is already stable, we have
\(x_{i,qs^3}=T_s x_{i,q}\) for every prime \(s\).

If the local claim were false along a sequence \(X\to\infty\),
take the laws of the tuples \((x_{i,q})_i\) along it. Tightness
of every underlying real linear shape follows from the homogeneous
bounds and the lattice compactness criterion. The projection to
these shapes is proper, hence there is a subsequential probability
limit. It is invariant under every simultaneous \(T_s\), by the
law of \(u\) and the displayed equivariance. The affine observable
at \(x_{i,q}\) is \(D_i^{1/3} M_i(q)/q^{4/3}\), so (3) puts the
limit on the closed set
\[
                  \min_i f_{{\rm aff},i}
                             \le C\max_i D_i^{1/3}.
\]
For each row the open sets \(f_{{\rm aff},i}<e^{-h}\) have limit
measure at most \(e^{-h/16}\) by the affine estimate. Thus every
zero section has measure zero. This contradicts the
[product theorem](Dec30SCritProduct.md) and proves (4).

## Common digits and the poles

For the squarefree modulus \(b\) of (4), the minimizing problem
is identical for all rows. Use one minimizer \(Z_b\) and set
\(a=v\cdot Z_b\). For every \(\ell\le Y\) in \(\mathcal P\),
\[
                        a\equiv v\cdot U_{i,\ell}\pmod\ell
                                          \qquad(\text{all }i).    \tag{5}
\]
At \(\ell\mid b\) this is immediate. Otherwise \(b\ell\) is
again common and squarefree. By (3) both \(Z_b\) and \(Z_{b\ell}\)
are critical, and Taylor expansion gives
\[
                  b^2\mid3v\cdot(Z_{b\ell}-Z_b).
\]
The right side has size \(O_C(Y^{-2/3}b^2)\), hence vanishes.
This proves (5), without any claim about the other digits.

Now use the disjoint pools of primes in
[Sparse](Dec30SCritSparse.md#obtaining-the-data-on-any-sufficiently-large-pool-of-primes).
For \(\alpha<\delta<1\) and \(A\) large with
\(\delta-1/A>\alpha\), each pool of size \(\ge Y^\delta\)
provides enough squarefree \(B\)'s in the stated range. At most
\(X^{\alpha+o(1)}\) can fail (3), by charging to a bad multiple
and its multiplier. For a selected \(B=X^{1-o(1)}\), the primes
of \(B\) where \(v\) survives have product at least
\(B/\|v\|\ge X^{1/3-o(1)}\). At those primes the common gradient
belongs to the span of \(v\). The finite recovery and stabilization
arguments of Sparse now apply verbatim to the common first digits,
using (5) on the allowed prime set. As in Common the initial
standard pool is large enough, and we obtain a rational \(P=A/D\)
agreeing at all primes of \(\mathcal P\) up to \(Y\) except at
most \(O(Y^\delta)\). Adding the omitted primes proves the claimed
convergent reciprocal sum of exceptions.

Fix any prime \(p\) and let \(G\) range over squarefree multipliers
avoiding the exceptions and the primes of \(3npD\). They have
positive density with approximation by finite periodic conditions,
as in [Sparse, (10)](Dec30SCritSparse.md#from-prime-agreement-to-the-lower-bound).
For each fixed \(B=p^e\) and each row, all its representatives
\(Z\) at \(BG\) satisfy
\[
             G\mid DZ-A,\qquad G^2\mid3J(A)\cdot(DZ-A).
\]
If (2) fails, one fixed \(B\) ensures that the last integer is
nonzero modulo \(B\), forcing \(M_i(BG)\gg G^2\) on that
positive-density set, contrary to the last hypothesis of (1).

Finally at a pole of \(P\) the tests (4)–(10) of
[Pair](Dec30SCritPair.md#the-reverse-contact) use only the
displayed congruences at \(G\), the local points at \(p\), and
the cubic lifting congruences. The simultaneous Bohr-set and
inverse-sum counts hold on these multipliers by finite periodic
approximation. Thus absence of the reverse contact for every
row would imply \(E_{*,C}(X)\gg X^{1/3}\). A reverse contact
at a pole cannot be a forward one, by the no-line argument for
noncubes. This proves all assertions.
