# Which coefficients admit arbitrary pair-sum congruences?

Use the notation and theorems of [FixedOne](Dec29FXFixedOne.md).
For integers \(n\) and \(h\ne0\), let \(\mathcal A_n(h)\) mean
that for every \(m\ge1\) there are integers \(z,x,y\) with
\[
       n=z^3+hQ(X),\quad X=x+\omega y,\quad F(X)\equiv h\bmod m.
                                                                    \tag{1}
\]
The integral triple in (1) may depend on \(m\).

**Theorem.** For \(n\ne0\) there is a modulus \(M\) supported
precisely on the primes of \(6n\), and a set of residues
\(\mathcal R\subset\mathbf Z/M\), such that
\[
 \mathcal A_n(h)\quad\Longleftrightarrow\quad
 h\bmod M\in\mathcal R
 \quad\text{and}\quad
 \forall p\mid h,\ p\nmid M\ \Longrightarrow\
                         n\text{ is a cube modulo }p.              \tag{2}
\]
The set \(\mathcal R\) is described by a finite-place criterion
below. It is nonempty exactly for the admissible levels
\(n\not\equiv4,5\bmod9\). In that case it contains \(1\) or
\(-1\). Every \(h\) admitted by (2) gives (1) with
\[
          |z|\ll_{n,h,\epsilon}m^{4+\epsilon}\operatorname{rad}(m)^3,
    \qquad |x|+|y|\ll_{n,h,\epsilon}
                  m^{6+\epsilon}\operatorname{rad}(m)^{9/2}.        \tag{3}
\]

For each admissible noncube \(n\), the number of \(h\) with
\(1\le h\le H\) satisfying (1) for every modulus has order
\[
                         \asymp_n H/(\log H)^{1/3}.                 \tag{4}
\]
The same order holds restricted to squarefree \(h\), and also
for negative \(h\) with \(1\le |h|\le H\). For nonzero cubes
the condition is periodic, and the corresponding orders are
\(\asymp_n H\). For zero every \(h\) works with
\((z,x,y)=(-h,h,0)\).

This counts candidates for an exact pair sum. The condition
\(F(X)=h\) over the integers is stronger. Intersecting the
sets of allowed coefficients over all finite congruences still
leaves the order in (4).

## Exact finite-place description

Set \(S=\{p:p\mid 6n\}\), \(E=\mathbf Q(\omega)\),
\(K=E(\sqrt[3]n)\). For \(p\in S\) let
\(\rho_p:E_p^\times\to\operatorname{Gal}(K/E)\) denote the
product of local Artin maps over \(p\). If \(n\) is a cube
in \(\mathbf Q_p\), the map is trivial, and we extend its
value to 1 even on elements outside \(E_p^\times\).
For \(u\in\mathbf Z_p\), let \(B_p(u)\) be the set of
\(\rho_p(X)\) from \(x,z\in\mathbf Z_p\) satisfying
\[
     X=x+\omega(u-x),\qquad n=z^3+uQ(X).
\]
If \(Q(X)=0\), then \(n=z^3\) and the convention applies.
Define the local product condition on \(h\) to be
\[
                         1\in\prod_{p\in S} B_p(h).                 \tag{5}
\]

First, \(\mathcal A_n(h)\) implies (5). Use a sequence of
moduli tending to zero at every \(p\in S\), and take a
subsequence of the resulting triples convergent at each of
these primes. The limits have the desired exact pair sums.
For every \(p\mid h\) outside \(S\), reduction of the norm
equation gives \(n=z^3\bmod p\), so \(n\) is a local cube.
At all \(p\notin S\) every integral solution of (1) has trivial
local Artin value. This is immediate at the primes of \(h\)
just discussed. Elsewhere it follows because \(X\) is a unit
or \(n\) is a cube modulo \(p\), and the extension is
unramified there. For a global row with \(Q(X)\ne0\) the
product over \(S\) is therefore 1 by reciprocity. If
\(Q(X)=0\) on a global row then \(n\) is a rational cube and
the assertion is trivial. Passing to the limits proves (5)
by continuity.

Conversely suppose (5) and the prime condition in (2) hold.
For every \(p\notin S\) there is an integral local point with
\(F(X)=h\). At a prime of \(h\), take \(x=1\) and lift a
simple cube root of \(n\bmod p\) in \(z\). At the other primes
the equation is
\[
                    z^3+3h(x-h/2)^2=n-h^3/4.                      \tag{6}
\]
If the right side is zero modulo \(p\), the choice
\(x=h/2+3h,\ z=-3h\) is a smooth point modulo \(p\).
Otherwise the smooth projective cubic has one point at
infinity and at least \(p-2\sqrt p>0\) affine points by
[Hasse–Weil](https://www.mathe2.uni-bayreuth.de/stoll/teaching/ArithHypKurven-SS2019/Skript-ArithHypCurves-pub-screen.pdf#page=15).
Lift a smooth point. All these points have trivial Artin
value by the preceding argument. We may use the approximation
theorem of [FixedOne](Dec29FXFixedOne.md) on the primes of
\(6nhm\). It allows perturbations where \(Q(X)=0\). This
proves (1).

For completeness, membership of a fixed group element in
\(B_p(u)\) is both closed and open as a condition on
\(u\in\mathbf Z_p\). Closedness follows by compactness and
continuity. At points with \(Q(X)=0\), the Artin condition
is identically trivial for this \(p\). For openness take a
local witness \(x,z\). When either partial derivative of
\[
                  z^3+u(3x^2-3ux+u^2)-n
\]
in \(x,z\) is nonzero over \(\mathbf Q_p\), the simple-root
property persists on a sufficiently small neighborhood,
preserving integrality and the Artin value. Otherwise
\(z=0,\ u\ne0,\ x=u/2,\ 4n=u^3\). Perturb the witness at
this fixed \(u\) by
\[
              z=-3u t^2,\qquad x=u/2+3u t^3
\]
for a sufficiently small nonzero \(t\in\mathbf Z_p\).
This lies on the same curve, preserves the Artin value
and gives a nonzero derivative. Thus the condition is open
also at the exceptional parameter. By compactness and the
finite Artin group each \(B_p(u)\) depends on \(u\) modulo a
fixed power of \(p\), which proves (2) by CRT.

If \(n\) is admissible, [FixedOne](Dec29FXFixedOne.md)
supplies \(h=1\) or \(-1\). If \(n\equiv4,5\bmod9\), already
the exact local pair sum at \(p=3\) in (5) is impossible.

## Polynomial bounds for all the coefficients

If \(4n=h^3\), then \(h\) is even and \(z=0,\ x=y=h/2\)
solve the exact equation. Otherwise choose the local witnesses
of (5) and (6). We can take \(zQ(X)\ne0\) in every witness,
by perturbing on a smooth local arc if needed. The singular
case has been excluded by \(4n\ne h^3\). There are only
finitely many points on (6) with \(zQ(X)=0\).

Here are the details of the changes needed in the height
proof of [FixedOne](Dec29FXFixedOne.md). Include the prime
divisors of \(6nh(4n-h^3)\) in its initial set \(S_0\).
Use Theorem 2 there to fix an approximation \(a,X_0\), with
\[
        e=-h X_0/(1-\omega),\qquad k=Q(e)/h,\qquad n-3k=a^3 .
\]
Use the same polynomials (4), (5), (7) of that note, with
level \(n\), and test \(H=F(X)-h\). The seed derivative is
\(-z_p^3 h/k_p\ne0\), where \(k_p=hQ(X_p)/3\). At the
further primes of \(k\), for \(T=\bar e R\) equation (8)
of that note reads
\[
       z=u+v-hQ(R),\qquad X=-\omega(z+P_0)R-(1-\omega)e/h .
\]
In the split case with one unit component the simple linear
equation still has nonzero slope. If both components of \(e\)
vanish modulo \(p\), the cubic part is \(hQ(R)F(\omega R)\),
again with a simple rational root at infinity. Projection
to \(b\) is nonconstant by exactly the derivative argument
using \(4n-h^3=4z^3+3h(2x-h)^2\).

For the large-prime calculation retain \(L(V)=F(-\omega eV)\).
Then \(F(X)=L(C_0)/(hk^2)\). The only change in (9) of
[FixedOne](Dec29FXFixedOne.md) is replacing
\(L(2+\omega)+1\) by \(L(2+\omega)+h^2\). All arguments
there hold for any constant in this position, including
zero. The pole test uses \(D+3k=n\ne0\bmod p\) as before.
The same completion and lifting estimates therefore give (3).

## Counting admissible coefficients

Suppose first that \(n\ne0\) is not a cube. Let \(\mathcal P\)
be the set of primes outside \(S\) for which \(n\) is a cube
modulo \(p\). Then
\[
 \sum_{\substack{p\le X\\p\in\mathcal P}}\frac{\log p}{p}
                   =\frac23\log X+O_n(1),\qquad
 \sum_{\substack{p\le X\\p\in\mathcal P}}\frac1p
                   =\frac23\log\log X+O_n(1).                     \tag{7}
\]
Indeed, outside \(S\) let \(r_p\) be the number of roots of
\(T^3-n\) modulo \(p\). The discriminant is \(-27n^2\), so
\(r_p\) counts the degree-one prime ideals over \(p\) in
\(\mathbf Q(\sqrt[3]n)\). Also
\(3\,1_{\mathcal P}(p)=r_p+2\,1_{p\equiv2\bmod3}\).
The degree-one count for \(\mathbf Q(\omega)\) is
\(2\,1_{p\equiv1\bmod3}\). Apply the two Mertens sums over
these fields and over \(\mathbf Q\), omitting the absolutely
summable terms from higher-degree prime ideals. See
[Garcia and Lee, Theorem 1, (A1) and (B1)](https://arxiv.org/pdf/2007.10313#page=2).

For the upper bound let \(f\) be the indicator of integers with
all prime factors in \(\mathcal P\cup S\). Then
\[
  \sum_{r\le H}\frac{f(r)}r\ll_n(\log H)^{2/3}
\]
by the finite Euler product and (7). Hence
\[
  \sum_{t\le H} f(t)\log t
      \le \sum_{r\le H} f(r)\sum_{p^j\le H/r,\ j\ge1}\log p
      \ll H\sum_{r\le H} f(r)/r .
\]
The elementary Chebyshev bound for the inner sum suffices.
Separating \(t\le\sqrt H\) proves the upper bound in (4).

For the lower bound we may delete any fixed finite set of
primes from \(\mathcal P\). Write \(\mathcal P'\) for the
remaining set. For all large \(Y\) it contains
\(\gg Y/\log Y\) primes in \([\eta Y,Y]\), with a sufficiently
small fixed \(\eta>0\), by subtraction in the first formula
of (7). The sum of \(1/r\) over squarefree \(r\) supported on
\(\mathcal P'\) and at most \(X^{1/4}\) is
\(\gg(\log X)^{2/3}\). To see this, first take all products
of distinct such primes up to \(X^{1/16}\). Their total
reciprocal mass is \(\asymp(\log X)^{2/3}\) by (7). Under
these weights the mean of \(\log r\) is
\[
       \sum_{\substack{p\in\mathcal P'\\p\le X^{1/16}}}
                         \frac{\log p}{p+1}
                 =\frac1{24}\log X+O(1).
\]
Thus at least half the mass has \(r\le X^{1/4}\) for large
\(X\). Multiply each such \(r\) by a prime of \(\mathcal P'\)
between \(\eta X/r\) and \(X/r\). This prime is uniquely the
largest prime factor. We obtain
\(\gg X/(\log X)^{1/3}\) distinct squarefree products up
to \(X\).

Finally these products can be put into either unit class
\(1,-1\bmod M\), with a bounded cost. In fact every unit
class modulo \(M\) is a product of one or two classes
congruent to \(2\bmod3\), because \(3\mid M\). Each such
factor class contains infinitely many primes by Dirichlet's
theorem, all but finitely many in \(\mathcal P\) since
cubing is bijective for these primes. Choose once and for
all a squarefree positive representative \(c_g\), supported
on \(\mathcal P\), of every unit class \(g\). Use the
preceding construction deleting their finitely many prime
factors and taking \(X=H/\max_g c_g\). Multiply each
result by whichever \(c_g\) gives the desired unit class.
Squarefreeness is preserved, and the multiplicity is bounded
by the number of \(g\)'s. Choose the class (or its negative
for negative \(h\)) supplied by the signed result of
[FixedOne](Dec29FXFixedOne.md). This proves (4).
For a nonzero cube take all primes outside \(S\), replacing
\(2/3\) by 1 throughout the count. This also proves the
squarefree and signed versions for cubes.


## Formal scope

[FixedCoefficient](Dec29FXFixedCoefficient.lean) checks the
coefficient-dependent polynomial identities, singular-point
perturbation, cleared seed calculation, and elementary
divisibility implications. It imports the three modules of
[FixedOne](Dec29FXFixedOne.md). All four modules compiled
with the printed axioms within \(\mathrm{propext}\),
\(\mathrm{Classical.choice}\) and \(\mathrm{Quot.sound}\).
The finite-place, global and counting theorems are paper
proofs, with no claim that the local fields, reciprocity,
curve estimates or analytic arguments have been formalized.
