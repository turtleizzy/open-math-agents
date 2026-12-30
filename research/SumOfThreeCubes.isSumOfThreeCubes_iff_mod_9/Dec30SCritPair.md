# Critical representatives with a choice at one prime

This paper result concerns the integer level \(n\),
\(F(Z)=\sum_{i=0}^2 Z_i^3\), \(J(Z)=(Z_i^2)_i\) and the maximum
norm. A row may be specified by \(U_\ell\in\mathbb Z_\ell^3\)
with \(F(U_\ell)=n\) for every prime. Write \(M(q)\) for the
least norm of any integer triple \(Z\) with
\[
                Z\equiv U\bmod q,\qquad F(Z)\equiv n\bmod q^2 .
\]
Here \(U\) means the collection of local residues. Choosing
minimizers independently gives one family compatible under
reduction modulo every divisor.

**Construction.** At any noncube \(n\not\equiv4,5\bmod9\) we can
choose a prime \(p\) outside any prescribed finite set, a rational
point \(P=A/p\) of level \(n\) with a genuine pole there, and two
rows with local data identical to \(P\) everywhere except at \(p\).
If \(B=p^{v_p(q)},\ G=q/B\), then
\[
                    M_1(q)\ll q\sqrt B,\qquad M_2(q)\ll qG.
\]
Consequently
\[
                       \min(M_1(q),M_2(q))\ll q^{4/3} .            \tag{1}
\]
The first row may simultaneously have all the bounds of
[the jet construction](Dec30SCritJet.md), or those of
[the moment construction](Dec30SCritMoment.md). Thus the second
row need be called on only \(O(X^{1/3})\) times up to \(X\), and
never on prime powers. The decision can always be made using
just \(B,G\) and whether \(q\) is a prime power.
At cubes a single constant row works.

**Sharpness and necessary contacts.** Suppose \(n\) is a noncube,
\(P=A/D\) is a rational point on \(F=n\), and \(p\mid D\) misses
at least one entry of \(A\). Fix finitely many rows equal to
\(P\) outside a finite set \(E\) of primes, including those of \(D\).
Write \(U_i\) for their local points at \(p\), and
\(M_*=\min_i M_i\). Then for some \(c>0\), for all sufficiently
large \(X\),
\[
               \#\{q\le X:M_*(q)>c q^{4/3}\}\gg X^{1/3}.         \tag{2}
\]
If the estimate \(M_*(q)\ll q^{4/3}\) holds at all \(q\), then
for some **distinct** indices \(i,j\),
\[
                    J(P)\cdot U_i=n,\qquad J(U_j)\cdot P=n .      \tag{3}
\]
In fact if the second contact is absent, (2) holds for every
\(c>0\). If the first is absent, there are \(\gg X\) violations
for every \(c>0\).

This quantifies the benefit of keeping both orders of tangency
available. The [earlier pair with exponent \(5/4\)](Dec30BAAnchor.md)
uses two different centers and has no restriction to one exceptional
prime of disagreement. The new pair still leaves open the construction
of a single critical row, hence the representation problem.

## The complementary pair

Use the prime-denominator corollary in
[Critical](Dec29FXCritical.md), which invokes
[Heath-Brown and Moroz on binary cubic forms](https://www.cambridge.org/core/journals/proceedings-of-the-london-mathematical-society/article/abs/primes-represented-by-binary-cubic-forms/A92ABF8E3B88DC25288DC435E311803B).
Retain the rational base point \(Q\) of the tangent pencil providing
the primitive binary cubic. Every finite value \(P\) of the pencil
is in the plane \(J(Q)\cdot Z=n\). Indeed its homogeneous vector
is proportional to a linear combination of the vector of \(Q\)
and a tangent direction there. The two initial directions satisfy
the same homogeneous linear equation, as in
[complete_directions](PrimeDenominatorForms.lean) and
[the normalized pencil](TangentPencil.lean).
Enlarge the excluded set to include the primes of the denominator
of \(Q\). Thus we have a prime \(p\) and a point \(P=A/p\) with
\[
 (p,6nA_0A_1A_2)=1,\quad F(P)=F(Q)=n,\quad
             Q\in\mathbb Z_p^3,\quad J(Q)\cdot P=n .
\]

Take the first row at \(P\) as in [Anchor](Dec30BAAnchor.md),
which only requires a rational point with the stated coprimalities
for the planar rounding argument. For the optional extra bounds use
the jet or moment construction with this same \(P\). The local
point \(U_1\) lies on \(J(P)\cdot Z=n\).

For the second row use \(Q\) at \(p\). Write \(J(Q)\cdot Z=n\)
as \(C\cdot Z=b\), with \(C\) primitive integral. Here
\(b\in\mathbb Z\), since it is rational, integral at \(p\) by
using \(Q\), and integral elsewhere by using \(P\). The plane has
an integral origin and an integral basis for its difference
lattice by Bézout. These coordinates work over every
\(\mathbb Z_\ell\), since the basis extends to a unimodular basis
of \(\mathbb Z^3\). Impose in these two coordinates
\[
                       Z\equiv Q\bmod B,\qquad
                       Z\equiv P\bmod G^2.
\]
Taking least residues gives \(\|Z\|\ll BG^2=qG\). The equation of
the plane kills the linear term of \(F(Z)-F(Q)\), so the value is
zero modulo \(B^2\). This gives the second bound. Choose the first
row if \(G\ge\sqrt B\), the second otherwise, with the optional
override for prime powers. This proves (1).

## Two necessary tests

Write \(W=J(A)\), \(a=DU-A\) and \(\beta=3W\cdot a\) for one of
the local points \(U\). Enlarge \(E\) to include the primes of
\(3n\), and use \(E\) also for the product of its primes. As in
[the density argument](Dec30SCritDensity.md#the-center-and-the-pole),
take \(q=BG,\ B=p^e,\ (G,E)=1\). Every representative \(Z\)
satisfies
\[
 G\mid DZ-A,\qquad G^2\mid3W\cdot(DZ-A),\qquad
             3J(U)\cdot(Z-U)\equiv0\bmod B^2 .                    \tag{4}
\]
If \(\beta\ne0\) for all rows, fix \(B\) so large that none of
these values vanishes modulo \(B\). For all large \(G\), a
representative of size \(\le c(BG)^{4/3}\) would have
\(W\cdot(DZ-A)=0\), a contradiction. This gives the first contact
in (3) and the asserted positive density. Both contacts at once
would force \(F(P+t(U-P))\equiv n\), impossible at a noncube
by [the line argument](Dec30SCritDensity.md#the-center-and-the-pole).

Put \(N=\sqrt B\). To prove (2) for small \(c\), restrict to
\(N/2\le G\le N\). For a row with \(\beta\ne0\), (4) gives
\[
     3W\cdot(DZ-A)/G^2\equiv\beta\overline G^2\bmod B .
\]
The bar denotes a modular inverse. If \(M(q)\le c q^{4/3}\),
we must have
\[
           \|\beta\overline G^2/B\|_{\mathbb R/\mathbb Z}
                                      \ll c+o(1).                \tag{5}
\]
For a row with \(\beta=0\), use (7) of
[Density](Dec30SCritDensity.md#the-two-real-phases) with \(d=1\).
It gives
\[
    \|\alpha\overline G/B^2\|_{\mathbb R/\mathbb Z}\ll c+o(1),
                 \qquad v_p(\alpha)\le e/2+O(1).                  \tag{6}
\]
The implied constants here are independent of \(c\le1\), by
bounding \(DZ-A\) by \(D c q^{4/3}+O(1)\) with \(D>0\).
Both phases are uniformly distributed modulo one as \(e\to\infty\)
in this interval with the coprimality constraint. Indeed (6) uses
[the elementary inverse sum](Dec30SCritDensity.md#an-elementary-inverse-sum).
For (5) the same proof applies to the inverse square, replacing
the coefficient of order \(j\) in the Taylor series by \(j+1\)
times the original coefficient times the inverse base residue, so
the leading coefficient loses at most \(v_p(6)\) powers. The
reduced exponent in (5) is \(e+O(1)\), and this bounded extension
below \(e\) leaves all the margins unchanged. Apply these estimates
to each fixed nonzero Fourier frequency. The union bound over
finitely many rows now gives \(\gg N\) failures for small \(c\).
Taking \(B\) the largest power with \(B^{3/2}\le X\) proves (2).

## The reverse contact

Assume now \(J(U)\cdot a\ne0\) for all rows. Fix \(c>0\).
If \(J(U)\) is proportional to \(W\), we have \(\beta\ne0\), and
the congruence preceding (5) holds modulo \(p^{2e-O(1)}\) by
(4). The inverse-square argument at this larger exponent shows
that \(M(q)\le c q^{4/3}\) occurs only \(o(N)\) times on every
fixed interval \(G/N\in [\eta,2\eta]\subset(0,1]\).

Otherwise, permuting coordinates separately for each row, take
\(p\nmid A_0\) and
\[
 R_i=A_0^2 U_i^2-A_i^2 U_0^2,\quad
 r=v_p(R_1)\le v_p(R_2),\qquad t=R_2/R_1,\quad s=p^r U_0^2/R_1 .
\]
In this calculation the indices of \(U\) denote coordinates.
As in Density choose \(x,y,z\) with
\[
  0<\max(|x|,|y|)\le N,\quad
                y\equiv tx\bmod B,\quad z\equiv sx\bmod B .
\]
In particular \(x\ne0\). Put \(\alpha=3p^r(xa_1+ya_2)\). Then
\[
 \alpha+z\beta\equiv
      \frac{3p^r A_0^2 x}{R_1}\,J(U)\cdot a\bmod B,\qquad
                   v_p(\alpha+z\beta)\le e/2+O(1).               \tag{7}
\]
For a fixed positive integer \(d\), set
\[
    \theta=dz/B,\quad l(G)=\lfloor G\theta\rceil,\quad
    k=dGz-B l(G),\quad V=kW+dG p^r(0,x,y),
\]
using a nearest integer. Then \(V\) is proportional to \(J(U)\)
modulo \(B\). By (4),
\[
 \begin{split}
  3V\cdot(DZ-A)/G^2 &\in\mathbb Z,\\
  3V\cdot(DZ-A)/G^2 &\equiv
   d(\alpha+z\beta)\overline G-B\beta\,l(G)\overline G^2
                                      \pmod {B^2}.
 \end{split}                                                     \tag{8}
\]
Call the right side divided by \(B^2\), modulo one, \(\phi(G)\).
The height bound \(M(q)\le c q^{4/3}\) implies
\[
 \|\phi(G)\|_{\mathbb R/\mathbb Z}
   \le K\left(\|G\theta\|_{\mathbb R/\mathbb Z}+dG/N\right)
                    (N/G)^{2/3},                                  \tag{9}
\]
for a fixed \(K\) valid for all rows and sufficiently large \(e\).
The following argument handles the nearest integer in (8).

### Cancellation with the nearest-integer term

Let \(\boldsymbol\theta\) collect the \(\theta\)'s of all the
nonparallel rows, and let \(w\) be continuous on their torus,
supported where all coordinates have distance \(\le1/8\) to zero.
For \(I\subset(0,1]\) a fixed positive-length closed interval,
every nonparallel row and each fixed integer \(f\ne0\) satisfy
\[
 \sum_{G/N\in I,\ (G,E)=1}
   w(G\boldsymbol\theta)\exp(2\pi i f\phi(G))=o(N).                \tag{10}
\]
Write \(u=v_p(fd(\alpha+z\beta)),\ m=2e-u,\ b_0=\lfloor e/40\rfloor\),
and \(a_0=\lceil(m-b_0)/5\rceil\). By (7),
\(3e/2-O(1)\le m\le2e\). In particular \(4a_0\ge e\),
\(6a_0\ge m\), and \(a_0\le 2e/5\) for large \(e\).

Fix a large integer \(H\). By pigeonhole choose
\[
 h=p^{a_0}(E/p)v,\qquad 1\le v\ll_H1,\qquad
          \|h\theta\|_{\mathbb R/\mathbb Z}\le 1/(100H).
\]
Take four successive differences of the phase with steps
\(j_i h,\ 1\le j_i\le H\). On the support of the product of
shifted weights, \(l(G+jh)=l(G)+j\lfloor h\theta\rceil\)
for all \(0\le j\le4H\). The inverse square at \(G+jh\) is a
polynomial of degree at most three in \(j\) modulo \(B\),
since \(4a_0\ge e\). Multiplication by this affine expression
makes degree at most four. Its fourth difference modulo \(B\)
depends only on the slope \(\lfloor h\theta\rceil\) and the
cubic coefficient of the inverse square, which is
\(-4h^3\overline G^5\). It is constant on each progression
\(G\equiv b\bmod p^{a_0}\), again by \(4a_0\ge e\).

For the first term of (8), expand at \(b\) on
\(G=b+p^{a_0}y\). The inverse modulo \(p^m\) is a polynomial
of degree at most five in \(y\). After the four differences the
phase is linear, with slope modulo one
\[
 -\frac{fd(\alpha+z\beta)}{p^u}\,
   \frac{5!\bar b^6}{p^{m-5a_0}}\,
                 ((E/p)v)^4\prod_i j_i .
\]
Thus the full fourth difference on the support has slope
\(A'\bar b^6/p^r\), with \(A'\) a unit independent of \(b\),
\(r=b_0+O_H(1)\).

The product of shifted weights, conjugated as required, can be
approximated uniformly by a bounded finite sum of linear phases
in \(G\), using a fixed trigonometric polynomial for \(w\) and
its translates. Extend the linear fourth-difference expression
off the support before this approximation. Split \(G\) into
classes modulo \(p^{a_0}(E/p)\) to impose coprimality. For any
one added linear phase, the resulting slopes in the new
progression variable are
\[
              A''\bar b^6/p^r+\xi,\qquad (A'',p)=1,
\]
where \(\xi\) is independent of \(b\). Only \(O_E(p^{a_0-r})\)
classes have slope within \(1/(3p^r)\) of an integer. Indeed a
sixth power of a unit has boundedly many unit preimages modulo
\(p^r\), by dividing into classes modulo \(p^{v_p(6)+1}\)
and expanding the difference of two sixth powers in one class.
All remaining geometric sums have size \(O(p^r)\). Since
\(p^r=o(N/p^{a_0})\), these estimates give \(o(N)\) in total
on taking the approximation error to zero.

Finally the usual shift averaging and Cauchy–Schwarz inequality,
iterated four times, bound the sixteenth power of the normalized
original sum by \(O_w(1/H)+o_H(1)\). Each application averages
shifts \(h,2h,\ldots,Hh\), the diagonal costs \(O_w(1/H)\), and
the lost endpoints cost \(O_H(p^{a_0}/N)=o(1)\). Coprimality is
unchanged by the shifts. Let \(H\) tend to infinity. This proves
(10).

### Simultaneously small linear phases

If the claimed \(\gg N\) failures in \(1\le G\le N\) were false,
take a sequence with \(o(N)\) failures. Let \(\boldsymbol\tau\)
be the tuple of \(z/B\)'s, before the common factor \(d\).
By passing to a subsequence, for every integral frequency \(m'\)
the quantities
\[
                   N\|m'\cdot\boldsymbol\tau\|_{\mathbb R/\mathbb Z}
\]
are bounded or tend to infinity. The bounded frequencies form a
subgroup. By integer diagonalization there is a unimodular matrix
\(L\), an index \(t_0\) and a fixed positive \(d\) such that each
of the first \(t_0\) rows of \(dL\) is a bounded frequency,
and no nonzero combination of the other rows is one.
Use this \(d\) in (8), so \(\boldsymbol\theta=d\boldsymbol\tau\).

On \(G/N\in[\eta,2\eta]\), the first \(t_0\) coordinates of
\(LG\boldsymbol\theta\) have distance \(O(\eta)\) from zero.
The remaining coordinates are uniformly distributed on their
torus over the coprime \(G\), by geometric summation in each
reduced class modulo \(E\). Fix \(\eta>0\) small and take a
continuous weight \(0\le w\le1\) equal to one when the coordinates
of \(L G\boldsymbol\theta\) have distance \(\le\eta^{5/6}\)
from zero, supported where they have distance \(\le2\eta^{5/6}\).
Its total mass is \(\gg_\eta N\), and on its support
\(\|G\theta\|\ll_L\eta^{5/6}\) in every coordinate. Taking
\(\eta\) small enough meets the support restriction of (10)
and makes the right side of (9) smaller than
\(1/(10k)\), where \(k\) is the total number of rows.

By (10), the weighted proportion with
\(\|\phi(G)\|\le1/(10k)\) for any particular nonparallel row is
\(1/(5k)+o(1)\). Parallel rows contribute only \(o(N)\) possible
successes. Thus a positive proportion of all these multipliers
fail simultaneously, a contradiction. When all rows are parallel
one can omit the tuple and use the inverse-square argument alone.
This proves the necessity of the second contact and finishes (2).
