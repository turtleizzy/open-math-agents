# A sharp exceptional-set criterion for the critical height

This is a paper argument. Its dynamical input is the
[affine density argument](Dec29FXAffineRigid.md), including the
finite-place entropy step used there. We use the two tail estimates
of [SCritTail](Dec30SCritTail.md) and [LCAffine](Dec30LCAffine.md)
on good sets of moduli. We describe the localization explicitly.
The conclusion below depends on these paper inputs. There is
no Lean verification of the combined implication.

For a signed integer \(n\) write \(F(X)=\sum_i X_i^3\),
\(J(X)=(X_i^2)_i\), with the maximum norm. A row consists of triples
\(T(q)\in\mathbb Z^3\) for every positive \(q\), satisfying
\[
          F(T(q))\equiv n\bmod q^2,\qquad
          T(q)\equiv T(b)\bmod b\quad(b\mid q).
\]
It determines \(U_\ell=\lim_{j\to\infty}T(\ell^j)\in\mathbb Z_\ell^3\)
with \(F(U_\ell)=n\) at every prime. Put
\[
 M(q)=\min_{\substack{Z\in\mathbb Z^3,\ Z\equiv T(q)\bmod q\\
                         F(Z)\equiv n\bmod q^2}}\|Z\|,\qquad
 E_C(X)=\#\{q\le X:M(q)>Cq^{4/3}\}.
\]
Choosing a minimizer at each modulus preserves the row conditions.

**Exceptional-set criterion.** Representation of \(n\) by three
signed integer cubes is equivalent to existence of a row and some
fixed \(C>0\) with
\[
                              E_C(X)=o(X^{1/3}).                   \tag{1}
\]
In fact if \(n\) has no representation, every row with
\(E_C(X)\ll X^\alpha\) for some \(\alpha<1\) satisfies
\[
                              E_C(X)\gg X^{1/3}                   \tag{2}
\]
for **all** sufficiently large \(X\). The converse in (1) uses the
constant row at a representation.

The order \(O(X^{1/3})\) in place of little-oh in (1) is already
available at every admissible \(n\), by the
[planar construction](Dec30BAAnchor.md) with a single prime
denominator, or by [the simultaneous construction](Dec30SCritJet.md).
For a noncube, a nonintegral center makes that order sharp even if
the level has other integral representations, by
[the lower bound for a center](Dec30SCritDensity.md). Thus (1)
is a reduction of the conjecture. Its little-oh input has not been
constructed at every admissible level.

We prove the following stronger description on the way to (2).
Under nonrepresentation and \(E_C(X)\ll X^\alpha\),
\(0\le\alpha<1\), there is a fixed rational triple \(P=A/D\) of
level \(n\), written with \(D>0\) and
\(\gcd(D,A_0,A_1,A_2)=1\), such that
\[
 \begin{split}
  \#\{\ell\le Y:\ell\text{ prime},\ \ell\mid D\text{ or }
                  U_\ell\not\equiv P\bmod\ell\}
           &\ll_\epsilon Y^{\alpha+\epsilon}
                           \quad\text{for every }\epsilon>0,       \tag{3}\\
                  J(A)\cdot U_\ell&=nD^2
                           \quad\text{at every prime }\ell .       \tag{4}
 \end{split}
\]
The congruence comparison in (3) is made only at \(\ell\nmid D\).

## A local consequence of the affine argument

Assume nonrepresentation throughout, so \(n\) is a noncube and
\(n\ne0\). Take \(T\) minimizing, and put
\(\mathcal P=\{\ell:\ell\nmid3n\}\). For moduli supported there,
let \(\Lambda(q)\) be \(q^{-2/3}\) times the lattice of integer
vectors on the line \(J(T(q))\bmod q\). This lattice is
unimodular after normalization. Set
\[
       L_X=\lfloor\exp(\sqrt{\log X})\rfloor,\qquad
       Y=(\log X)^A
\]
for any fixed \(A>1\). Only in the arguments with these scales
does \(A\) denote a real exponent, distinct from the numerator of
a rational point.

**Local assertion.** At all sufficiently large \(X\), if \(B\)
is supported on \(\mathcal P\),
\(X^{1/2}\le B\le X\), and
\[
                     M(Bm)\le C(Bm)^{4/3}\qquad(1\le m\le L_X),     \tag{5}
\]
then for some \(m\le L_X/Y\) supported on \(\mathcal P\), at
\(q=Bm\) there is a nonzero integer vector \(v\) with
\[
       v\equiv tJ(T(q))\bmod q,\qquad \|v\|\le Y^{-2}q^{2/3}.
                                                                    \tag{6}
\]
Here \(t\) is any integer scalar witnessing the congruence.

For precision, suppose otherwise along \(X\to\infty\).
On all indicated \(Bm\) the first minimum of \(\Lambda(Bm)\)
is at least \(Y^{-2}\). Its dual minimum is
\(\gg Y^{-4}\) by the successive minimum estimates in
[SCritTail, (1)](Dec30SCritTail.md). Write \(T_0=\log X\).
Choose \(D_0=100(A+1)\), \(K=32D_0\log T_0\). Use the sampling
of [LCAffine](Dec30LCAffine.md#sampling-the-moduli), replacing
its first step by the fixed starting modulus \(B\).

* Take independent exponents uniform from zero through
  \(\lfloor\log T_0\rfloor\) for the primes of \(\mathcal P\)
  up to \(\log T_0\).
* Add the independent fair bits at primes of \(\mathcal P\)
  up to \(2\exp(\sqrt K)\).
* Add one prime chosen uniformly in
  \([T_0^{8D_0},2T_0^{8D_0}]\cap\mathcal P\).

The product of all these extra factors has logarithm
\(T_0^{o(1)}\), so all vertices before and after the last choice
are in the asserted range. The first random step gives asymptotic
invariance in total variation under multiplication by every fixed
prime of \(\mathcal P\), even after convolution with the other
choices. The larger logarithmic gap of the primal and dual
lattices is \(\le K\) everywhere by the two minimum bounds.
Consequently the [homogeneous tail](Dec30SCritTail.md) gives
tightness away from zero for the dual minimum and the truncated
first moment bound in its (4), including every conditioning on
the other choices outside the fair bits.

The [extra-prime and affine counting steps](Dec30LCAffine.md#one-extra-prime-starts-the-estimate)
apply unchanged. In detail, the factor before the extra prime
has a minimizing label of log size \(O(T_0)\) by (5).
A label at the final modulus of normalized size below \(e^{-K}\)
would equal that earlier minimizer by the lower bound
\(\gg Y^{-4}\) on the dual minimum. The extra prime must then
divide the nonzero cubic discrepancy of that label. This gives
the starting bound \(\ll T_0^{1-8D_0}\). All moves in the count
are inside the fair-bit cube, and the iteration therefore gives
\[
            \Pr\{M(q)\le e^{-h}q^{4/3}\}\le e^{-h/16}
\]
at every sufficiently large fixed \(h\) for all large \(X\).

Finally the use of the [affine density theorem, (2)](Dec29FXAffineRigid.md#applying-the-result-to-the-integer-cosets)
requires the height bound only on the sampled support. Indeed
the equivariance \(x_{qs^3}=T_s x_q\) in its proof is an
unconditional identity of the coherent cosets, hence every vague
limit of these samples is invariant. Each sampled point already has
normalized affine minimum at most \(C\), so the support bound on
the limit follows directly. The compact-set conclusion of that
proof says that the probability of both the normalized affine
minimum and normalized difference minimum exceeding any fixed
positive number tends to zero. The difference minimum here is
precisely that of \(\Lambda(q)^*\) in maximum norm. This
contradicts the two tail bounds and proves the local assertion.
In particular the single-prime window theorem is unnecessary here.

## What the observations record

Use a modulus \(B\) as above with (5), now squarefree and supported
on \(\ell\le Y\) in \(\mathcal P\). For (6) put \(a=v\cdot T(q)\).
For every \(1\le j\le Y\), the row congruences and Taylor expansion
give
\[
                 q^2\mid3v\cdot(T(qj)-T(q)).
\]
The absolute value on the right is at most
\(18C Y^{-2}Y^{4/3}q^2<q^2\) for large \(X\), by (5).
It follows in particular that
\[
              v\cdot U_\ell\equiv a\bmod\ell
                            \qquad(\ell\le Y,\ \ell\text{ prime}). \tag{7}
\]
The coordinates of \(v\) and \(a\) are bounded by \(X^3\) for
large \(X\), since \(q\le X^{1+o(1)}\).

Let \(S_B\) be the primes dividing \(B\) at which \(v\not\equiv0\).
At each such prime \(J(U_\ell)\) lies in the span of \(v\bmod\ell\),
by (6). If \(B=X^{1-o(1)}\), then
\[
            \prod_{\ell\in S_B}\ell
                  \ \ge\ B/\|v\|\ \ge\ X^{1/3-o(1)}.               \tag{8}
\]
Indeed the product of discarded primes divides every coordinate
of \(v\), and at least one coordinate is nonzero.

## Recovering one rational point from bounded data

Here is an elementary finite statement. There is a fixed \(c_0>1\)
depending only on \(n\) with the following property for all large
\(X\). Take finitely many pairs \((v,a)\) of integral vectors and
integers with \(v\ne0\) and all entries of size \(\le X^4\).
Let \(S\) consist of primes in \(\mathcal P\) at which (7)
holds for all pairs and \(J(U_\ell)\) is in the span of all their
normals \(v\bmod\ell\). If
\[
                            \prod_{\ell\in S}\ell>X^{c_0},
\]
there is a rational point \(P\) of level \(n\) of height at most
\(X^{c_0}\) agreeing with \(U_\ell\bmod\ell\) for every \(\ell\in S\)
except a subset of product at most \(X^{c_0}\). Height means the
maximum norm of a reduced common-denominator presentation, including
the denominator. One may use any finite set \(S\) with the conditions.

Choose a maximal independent subset of the normals over the rationals
and one nonzero minor \(\Delta\) witnessing its rank \(r\).
Off primes dividing \(\Delta\), this subset still spans every normal
modulo the prime, by the vanishing of larger minors. We work only
with these at most three selected pairs. All integers excluded below
are nonzero of size \(X^{O_n(1)}\), with only a bounded number of
them. All rational calculations use fixed degrees and boundedly
many operations, so the exponents are independent of the number
of pairs. Choose \(c_0\) large enough to absorb the products of the
exclusions and each comparison of a product of primes with a
polynomial-size numerator.

**Rank three.** The three affine equations have a rational solution
\(P\) by Cramer's rule, reducing to \(U_\ell\) at the indicated
primes. The numerator of \(F(P)-n\) is zero by the product of primes.

**Rank two.** The equations cut out a rational affine line
\(Z(t)=Z_0+tW\) with one coordinate equal to \(t\), by solving
with the selected two-by-two minor. For
\(f(t)=F(Z(t))-n\), the remaining primes have
\[
                      f(t_\ell)=f'(t_\ell)=0\bmod\ell
\]
at the coordinate \(t_\ell\) of \(U_\ell\). The derivative equality
uses \(W\cdot J(U_\ell)=0\bmod\ell\).

The polynomial \(f\) cannot vanish identically. Otherwise group the
nonzero \(W_i\) by the distinct ratios \(Z_{0,i}/W_i\).
The three coefficients of positive degree give a Vandermonde system
forcing the sum of \(W_i^3\) in each group to be zero. Each group
uses at least two coordinates and contributes zero to \(F(Z_0)\).
This would make \(n\) a rational cube, impossible. A nonzero constant
\(f\) is excluded by the product of primes. For positive degree,
the resultant with the derivative vanishes by the same product,
after clearing denominators. In degree at most three a repeated
root is unique and rational. More explicitly the gcd with the
derivative is a power of a rational linear polynomial, by factoring
over \(\mathbb Q\) and using the degree. The root \(t_*\) has
polynomial height by the rational root test, treating zero separately.
Except at primes dividing denominators, leading coefficients or
the difference of distinct roots, the common root of the reductions
is unique too. Any remaining simple root of this polynomial is
rational because the repeated root is rational. Thus \(P=Z(t_*)\)
has all the required properties.

**Rank one.** For the selected \((v,a)\) we have
\[
                  a U_{\ell,i}^2\equiv n v_i\bmod\ell
\]
by proportionality to the gradient and (7). Thus \(a\ne0\)
by the prime product. Put \(b_i=n v_i/a\) and take algebraic square
roots \(s_i^2=b_i\). The product
\[
             \prod_{\sigma\in\{\pm1\}^3}
                \left(n-\sum_i \sigma_i s_i^3\right)
\]
is a rational polynomial expression in \(n,b_0,b_1,b_2\), by
independent sign symmetry. It vanishes modulo all the primes
under consideration outside those dividing \(a\), since \(U_\ell\)
provides square roots and a signed sum. Hence it vanishes over
\(\mathbb Q\). This gives a triple \(P\) of algebraic numbers
with \(P_i^2=b_i\) and \(F(P)=n\).

That triple is unique. Two different ones would give a nonempty
set of nonzero coordinates whose cubes sum to zero. A singleton
is impossible, and all three would give \(n=0\). Two would force
the remaining coordinate's cube to be \(n\), hence its rational
square \(b_k\) to satisfy \(b_k^3=n^2\). Then \(n=(n/b_k)^3\),
again impossible. Uniqueness under Galois conjugation makes the
triple rational. Its height is polynomial by the prescribed squares.
After excluding primes dividing denominators and the numerators
of the nonzero signed-sum differences, the same sign test forces
\(U_\ell\equiv P\bmod\ell\). This proves the finite statement.

## Obtaining the data on any sufficiently large pool of primes

Fix \(0\le\alpha<1\) and assume \(E_C(X)\ll X^\alpha\).
Take any \(\delta\) with \(\alpha<\delta<1\) and then any
\(A>1\) large enough that
\(\delta-1/A>\alpha\). Recall \(Y=(\log X)^A\). We claim that
from any pool of at least \(Y^\delta\) primes of \(\mathcal P\)
up to \(Y\), we can obtain a family of observations satisfying (7)
at all primes up to \(Y\), and a subset \(S\) of the pool with
\[
                        \prod_{\ell\in S}\ell>X^{100c_0}           \tag{9}
\]
on which the gradient span condition holds.

Discard primes below \(Y^{\delta/2}\). In one dyadic band
\([Z,2Z]\) there remain at least \(Y^{\delta-o(1)}\) primes.
Split them into a fixed number \(N>400c_0\) of disjoint pools
of comparable size. In each form all squarefree products of
\[
                     k=\left\lfloor\frac{\log X}{\log(2Z)}
                                                \right\rfloor
\]
distinct primes. They give \(B=X^{1-o(1)}\) with \(B\le X\).
For a pool of size \(b\), the number of choices is at least
\[
            \binom bk\ge(b/k)^k\ge X^{\delta-1/A-o(1)}.
\]
Indeed \(\log b\ge(\delta-o(1))\log Y\),
\(\log k\le(1/A+o(1))\log Y\), and
\(\log(2Z)\le(1+o(1))\log Y\).
Among all \(B\le X\) at most
\[
                   L_X E_C(XL_X)\ll X^{\alpha+o(1)}
\]
can fail (5), by charging to a bad multiple and its multiplier.
Thus each pool supplies at least one \(B\) passing (5). Use the
local assertion and take the union of the \(S_B\). These sets
are disjoint, and (8) gives (9).

## Stabilization

Fix first one pair \(\delta,A\) as above. At each sufficiently
large dyadic \(X\) take the standard pool of all primes of
\(\mathcal P\) up to \(Y/2\), which suffices by the prime number
theorem. Apply the preceding argument and the finite recovery
statement to obtain \(P_X\).

Take the union of the observations at \(X,2X\). Every observation
has size at most \(X^4\) for large \(X\), and (7) holds on the union
of the two selected prime sets, since
\((\log(2X))^A/2\le(\log X)^A\). Each selected prime still satisfies
the gradient span condition. Finite recovery on this union gives
a rational triple which must coincide with both \(P_X\) and
\(P_{2X}\). For instance on the set from \(2X\), the product of
primes at which both recovered points agree modulo the prime is
at least \((2X)^{100c_0}/((2X)^{c_0}X^{c_0})\).
A nonzero cross-multiplied coordinate difference of these two
points is much smaller and would be divisible by that product.

Hence for large dyadic \(X\) the point is a fixed \(P\).
To check that increasing the precision gives the same point,
denote the initial exponent by \(A_0\), with
\(1-1/A_0>\alpha\), and consider any \(A\ge A_0\).
For any such \(A\), apply the local assertion with this exponent
to the **same pool** of primes up to \((\log X)^{A_0}/2\) used
for \(A_0\). There are enough products by the count at \(A_0\),
since (5) is independent of \(A\). The resulting observations
have the stronger precision. Comparing first to the standard ones at
\(A_0\) uses their original prime sets, both inside
\((\log X)^{A_0}\). Comparing then to those at \(A\) uses the
stronger precision of both, on their two prime sets. This proves
the asserted independence for all \(A\ge A_0\), which suffices.

Now fix any \(\epsilon>0\) with \(\alpha+\epsilon<1\).
Choose \(\delta\in(\alpha,\alpha+\epsilon)\) and \(A\ge A_0\)
with \(\delta-1/A>\alpha\). If for arbitrarily large dyadic
\(X\) at least \(Y^\delta\) primes of \(\mathcal P\) up to \(Y\)
omitted \(P\) modulo the prime, use those primes as a new pool.
The same comparison with the standard pool of exponent \(A\)
forces its recovered point to equal \(P\), although every prime
of the new pool omits that point. This contradicts (9) and
the bound on excluded primes in finite recovery. Thus the number
of omitted primes up to \(Y\) is \(O(Y^\delta)\). The successive
values \((\log(2^j))^A\) have ratio tending to one, so the bound
extends to arbitrary large real \(Y\). Adding the finitely many
primes outside \(\mathcal P\) proves (3).

## From prime agreement to the lower bound

Write \(P=A/D\) in reduced form as in (3). Let \(\mathcal E\)
contain the exceptional primes of (3) and the primes dividing
\(3nD\). It has
\(\sum_{\ell\in\mathcal E}1/\ell<\infty\) by (3), on taking
\(\epsilon<1-\alpha\) and summing in dyadic bands. Use the set
\(\mathcal G\) of squarefree positive integers divisible by no
prime of \(\mathcal E\). It has positive density
\[
            \kappa=\prod_{\ell\in\mathcal E}(1-1/\ell)
                \prod_{\ell\notin\mathcal E}(1-1/\ell^2).
\]
Indeed one may truncate the restrictions at any finite bound
\(H\), apply CRT and bound the proportion lost from the tail by
\[
            \sum_{\ell\in\mathcal E,\ \ell>H}1/\ell+
                         \sum_{\ell>H}1/\ell^2=o_H(1).             \tag{10}
\]
For every \(G\in\mathcal G\), \(DT(G)\equiv A\bmod G\).

Fix any prime \(p\), temporarily adding it to \(\mathcal E\).
For \(B=p^e\) and \(G\in\mathcal G\), write \(Z=T(BG)\). We have
\[
                 G^2\mid3J(A)\cdot(DZ-A)
\]
by expansion. For fixed \(B\) there are arbitrarily large such
\(G\) satisfying \(M(BG)\le C(BG)^{4/3}\), since the number of
failures up to \(X\) is \(O(X^\alpha)\) with \(\alpha<1\).
The divisibility gives exact equality to zero for these large
\(G\). Reducing modulo \(B\) for every \(e\) proves (4).

Since \(n\) has no representation, \(D>1\). Fix \(p\mid D\).
The [lower bound for a center](Dec30SCritDensity.md) now applies
with \(G\in\mathcal G\). For clarity we verify the only changes.
The proof of its (3) through (7) uses just the congruence for
these \(G\) and the pole at \(p\). In its inverse sum (2) we can
insert any fixed periodic restriction on \(G\) together with
\(p\nmid G\). Split the progressions further by the fixed period,
absorbing its prime-to-\(p\) part into \(L\) and noting that
\(p^a\) already contains the fixed \(p\)-part for large \(e\).
The same cancellation follows, uniformly in the linear twist.
Thus it holds on \(\mathcal G\) by the finite truncations and (10).
The positive-weight lower bound in the nonresonant case follows
by the same argument, using geometric summation on each fixed
residue class before taking the truncation to infinity. In the
resonant case use the positive density of \(\mathcal G\) directly.
Consequently the conclusion there gives (2), and this proves (1).

The forcing of a rational point in this proof uses only products
of many small primes and the affine input on their good multiples.
The pole argument then uses just first-digit agreement at a
positive-density set of squarefree multipliers specified by (10).
