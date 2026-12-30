# Rigidity of a critical bound for congruence lines

This is a paper proof using the multiple recurrence theorem of
Einsiedler and Lindenstrauss. The consequence for the three-cubes
problem concerns a uniform hypothesis on the **homogeneous**
lattices. The inhomogeneous representatives for one choice of local
points are a distinct problem.

Let \(d\ge2\) be fixed. Take a set of primes \(S\) with
\[
     \#\{p\in S:p\le X\}\ \ge X^\delta
                       \quad\text{for all large }X                     \tag{1}
\]
for some \(\delta>0\). At each \(p\in S\) choose a row \(P_p\) of
length \(d\) over \(\mathbb Z_p\) having at least one unit coordinate.
For \(q\) supported on \(S\) put
\[
 L(q)=\{v\in\mathbb Z^d:v\bmod p^h\in
                 (\mathbb Z/p^h)P_p\text{ for }p^h\Vert q\},\qquad
       \lambda(q)=\min_{v\in L(q)\setminus\{0\}}\|v\| .
\]
Norms are maximum norms, and \(\omega(q)\) counts distinct primes.

**Theorem.** The following are equivalent.

1. \(\lambda(q)\gg q^{(d-1)/d}\) for \(\omega(q)\le3\).
2. There is one integral \(d\)-by-\(d\) matrix \(D\) with
   irreducible characteristic polynomial over \(\mathbb Q\) such
   that every \(P_p\) is a left eigenvector of \(D\) over
   \(\mathbb Q_p\).
3. \(\lambda(q)\gg q^{(d-1)/d}\) at all moduli supported on \(S\).

In particular for \(S\) cofinite the liminf of the normalized
minimum is zero, even on moduli with at most three prime factors
counted without multiplicities. Indeed a transitive permutation group
on \(d>1\) letters has an element with no fixed point, by averaging
the number of fixed points. The
[Chebotarev theorem](https://websites.math.leidenuniv.nl/algebra/Lenstra-Chebotarev.pdf)
then gives infinitely many primes where the polynomial in assertion 2
has no root modulo the prime. A local eigenvalue of an integral
matrix would be integral.

For \(d=2\) the criterion describes a common quadratic field and
two conjugate directions. For \(d=3\) it describes a common cubic
field and its three conjugate directions. For example a rational
affine point over a cubic field with independent squared coordinates
yields such directions at every place where it embeds, by expressing
multiplication by an integral generator in the basis of those
squares and clearing fixed denominators. The implications do not
require the \(P_p\)'s to be algebraic in advance.

## Application to a cubic level

Take \(d=3\), \(F(X)=\sum X_i^3\), and \(n\ne0\) integral. Fix a prime
\(\ell\). Suppose a family of distinct profinite solutions \(U\) of
\(F(U)=n\) is identical outside \(\ell\). For each member and each
positive integer \(q\), let \(M_U(q)\) be the minimum size of a triple
of integers \(T\) with
\[
                 T\equiv U\bmod q,\qquad F(T)\equiv n\bmod q^2.
\]
Then the set of \(U_\ell\) for members satisfying
\(M_U(q)\ll_U q^{4/3}\) for all sufficiently large \(q\) with
\(\omega(q)\le4\) lies in one affine plane over \(\mathbb Q_\ell\).

Indeed, suppose four do not lie in a plane. Their three differences
from the first are independent. Choose \(e\) larger than the valuation
of their determinant. Use all primes outside \(3\ell n\) for \(S\),
and take \(P_p=J(U_p)=(U_{p,i}^2)_i\), primitive since \(p\nmid n\).
Take arbitrarily large \(q\) supported there with \(\omega(q)\le3\),
and \(v\in L(q)\setminus\{0\}\) of size \(o(q^{2/3})\) along this
sequence, by the theorem. With \(T_i\) minimizing at \(\ell^e q\)
for the four choices, one has
\[
                          q^2\mid v\cdot(T_i-T_0).                    \tag{2}
\]
This follows by Taylor expansion at the common local point and the
unit property of 3 at each prime of \(q\). All these differences of
scalar products are \(o(q^2)\), so they vanish. The three difference
vectors are independent by reduction modulo \(\ell^e\), a contradiction.

In particular the same conclusion holds if the other primes are
fixed and the local choices at \(\ell\) are allowed to range over an
open surface chart. Those achieving \(O(q^{4/3})\) have measure
zero there, since the cubic level contains no plane and the chart
can be taken with the third coordinate solved as a function of the
other two. A fixed affine equation either cuts out a line in these
two coordinates or gives a nonzero cubic after substitution. A plane
in the level would give a line in the smooth projective Fermat cubic
at infinity. This result uses four simultaneous choices only in the
contradiction. It does not exclude the bound at a single point.

## The easy implications and a dual inequality

Assertion 2 implies 3. For nonzero \(v\in L(q)\), the \(d\) rows
\(vD^i,\ 0\le i<d\), are independent, since any nonzero polynomial
in \(D\) of degree less than \(d\) is invertible. Locally modulo
each prime power in \(q\) the rows all lie on the same primitive
line, as the eigenvalue is integral. The determinant therefore is
divisible by \(q^{d-1}\), and bounded by \(O_D(\|v\|^d)\).
Assertion 3 implies 1 immediately.

Assume 1 for the remainder. At each of the indicated moduli
\([\mathbb Z^d:L(q)]=q^{d-1}\). Choose a positively oriented integral
basis matrix \(B_q\) with these rows satisfying
\[
             \det B_q=q^{d-1},\qquad
                   \|B_q\|\ll q^{(d-1)/d}.                           \tag{3}
\]
This is the usual compactness criterion for unimodular lattices,
applied after normalization by \(q^{-(d-1)/d}\). In particular for
any nonzero integral column \(w\),
\[
 P_p w\equiv0\bmod p^k
                 \quad\Longrightarrow\quad \|w\|\gg p^{k/d}.          \tag{4}
\]
Indeed \(B_{p^k}w\) has a nonzero entry divisible by \(p^k\).

We prove that for each fixed \(p\in S\) the transformed lines in
these bases, with \(q\) a varying prime other than \(p\), occupy only
\(\exp(o(h))\) classes modulo \(p^h\). Two auxiliary places and
their diagonal actions will be used in this step. Then two small
matrices agreeing on such a line to high precision will commute
exactly, by (4).

## A zero entropy assertion

For two different primes \(p,r\), put
\[
 \mathcal G=\mathrm{SL}_d(\mathbb R)\times\mathrm{SL}_d(\mathbb Q_p)
                         \times\mathrm{SL}_d(\mathbb Q_r),\quad
 \mathcal D=\mathrm{SL}_d(\mathbb Z[1/p,1/r]),\quad
                         \mathcal X=\mathcal D\backslash\mathcal G
\]
with diagonal embedding on the left. Write \(a_s\), for \(s=p,r\),
for the diagonal matrix having entries
\((s^{d-1},s^{-1},\ldots,s^{-1})\) at \(s\), and identity elsewhere.
Let \(A=\langle a_p,a_r\rangle\). These are class-\(A'\) actions of
higher rank in the terminology of
[Einsiedler–Lindenstrauss, §1 and §2](https://arxiv.org/pdf/2307.04163#page=2).

**Lemma.** Every \(A\)-invariant ergodic probability measure on
\(\mathcal X\) with compact support has zero entropy for \(a_p\).

Here is the proof, including the use of the external recurrence
theorem. A compact set of points \(\mathcal D g\) admits representatives
in a compact subset of \(\mathcal G\) by local sections. Consequently
there is a uniform lower bound
\[
 \|w g_\infty\|_\infty\ \|w g_p\|_p\ \|w g_r\|_r\gg1                   \tag{5}
\]
on it for all nonzero rational rows \(w\) with entries in
\(\mathbb Z[1/p,1/r]\), and similarly for columns with \(g_v^{-1}w\)
in place of \(w g_v\). The inequality follows by the product formula
on one nonzero coordinate before multiplication by a bounded
representative, and it is independent of that representative by
the arithmetic lattice action.

Suppose \(h_\mu(a_p)=\alpha>0\). Entropy is finite here, for example
by the Lipschitz action on a compact set with finite upper box
dimension in the usual local metrics. Take \(U=\mathcal G^+_{a_p}\),
\(V=\mathcal G^+_{a_r}\), the expanding horospherical groups in the
external theorem's convention. Each consists of just one coarse
Lyapunov group, namely the unipotents in one off-diagonal block for
the splitting \(1+(d-1)\) at the respective place. In particular
\(U\) centralizes \(a_r,V\), and \(U\cap V=\{1\}\). By
[the entropy identities (2.6) and their conditional version](https://arxiv.org/pdf/2307.04163#page=11)
the entropy of \(a_p\) is all on \(U\), and the relative entropy of
\(a_r\) is all on \(V\). The entropy of an invertible transformation
equals that of its inverse, so using right translations for the
two generators does not affect this application.

Apply [Theorem 4.3](https://arxiv.org/pdf/2307.04163#page=21)
with \(a=a_p,\ b=a_r\). The first alternative, positive entropy
of \(b\) relative to the algebra of leafwise measures on \(V\),
would give invariance under a nontrivial unipotent algebraic
subgroup in \(V\), by
[Lemmas 5.4 and 5.5](https://arxiv.org/pdf/2307.04163#page=26).
Theorem 4.3 is stated for general groups in the arithmetic setting,
as explained in its §4.4. We do not apply that paper's classification
theorem for forms of \(\mathrm{SL}_2\).

Such invariance is impossible. The compact support is invariant
under this group and under the two-sided \(A\)-action. If the
unipotents at \(r\) act on rows by
\[
           (z_1,z')\mapsto(z_1+t z' u,z'),\qquad t\in\mathbb Q_r,
                       \quad 0\ne u\in\mathbb Q_r^{d-1},
\]
choose a standard basis row \(w\) such that \(z=w g_r\) has
\(z'u\ne0\), and choose \(t\) to kill the first coordinate.
Negative powers of \(a_r\) then contract the remaining
coordinates, contradicting (5). For the other off-diagonal block
use the inverse action on columns instead.

The second alternative therefore holds for every fixed
\(\kappa\ge1\). For almost every \(x=\mathcal D g\) and every
sufficiently small fixed radius, for all large \(N\) we have at least
\(\exp(\alpha N/4)\) independent \(U\)-returns within
\(a_p^N B^U_1 a_p^{-N}\) to the two-sided \(a_r\)-Bowen ball of
length \(\lfloor\kappa N\rfloor\) about \(x\). In particular we obtain
that many distinct matrices \(\gamma\in\mathcal D\) satisfying
\[
 \begin{gathered}
 \|\gamma\|_\infty\ll 1,\qquad
 \|\gamma\|_p\ll p^{dN},\qquad \|\gamma\|_r\ll 1,\\
 g_r^{-1}\gamma g_r=
 \begin{pmatrix} * & O_r(r^{-d\lfloor\kappa N\rfloor})\\
           O_r(r^{-d\lfloor\kappa N\rfloor}) & *\end{pmatrix}.        \tag{6}
 \end{gathered}
\]
In the last formula the sizes refer to the \(r\)-adic norm.
Indeed a return gives
\(\mathcal D g u^{-1}=\mathcal D g z\) with \(z\) in the
group Bowen ball. Use \(\gamma=g u^{-1}z^{-1}g^{-1}\).
Conjugating \(z\) by both extreme powers of \(a_r\) gives the
off-diagonal estimates, also for \(z^{-1}\) by using a symmetric
small neighborhood. Distinct independent returns give distinct
\(\gamma\)'s by the separation in §4.3 of the cited paper. Equivalently,
even a fixed separation would suffice, since the returns giving one
matrix lie in a single translate of a fixed compact neighborhood in
the abelian group \(U\).

We show that (6) permits only polynomially many matrices for
sufficiently large fixed \(\kappa\). The constants below may depend on
\(g\) and the radius. All exponential rates used to choose \(\kappa\)
depend only on \(p,r,d\).

Write \(m=\lfloor\kappa N\rfloor\). The compactness bound (5), at
\(x a_r^{-m}\), excludes nonzero rows with entries in
\(\mathbb Z[1/p,1/r]\) satisfying, for any fixed sufficiently large
constant \(C_1\),
\[
 \|w\|_\infty\|w\|_p\ll\exp(C_1 N),\quad
      \|w g_r\|_r\ll 1,\quad |(w g_r)_1|_r\ll r^{-dm}.                 \tag{7}
\]
Indeed the last local factor in (5) is then \(O(r^{-m})\).
For columns use \(g_r^{-1}w\) and the bound at \(x a_r^m\). Both
exclusions also hold with \(r^{-dm/2}\) in the last condition, by
using \(\lfloor m/2\rfloor\) in the orbit, provided
\(\kappa\log r>2C_1\).

Take the additive commutator \(L=\gamma\gamma'-\gamma'\gamma\) of
two matrices in (6). The first column of \(g_r^{-1} Lg_r\) is
\(O_r(r^{-dm})\), since the upper left block is one-dimensional.
Thus any nonzero row of \(L\) would satisfy (7), impossible. All the
matrices commute.

Next every matrix \(\gamma\) in (6) is semisimple. Let \(P\) be a
monic irreducible rational factor of its characteristic polynomial,
and put \(L=P(\gamma)\). This is a singular matrix. All eigenvalues
are integral outside \(p,r\) and have absolute values at the three
places bounded by \(O(1),O(p^{dN}),O(1)\), respectively, in every
extension of each absolute value. These follow from the matrix
norms and the eigenvector equation. The same bounds, with the
exponent at \(p\) multiplied by at most \(d\), apply to the
coefficients of \(P\); these are in \(\mathbb Z[1/p,1/r]\).
Consequently \(L\) has entries in that ring, bounds
\(O(1),O(p^{2d^2N}),O(1)\), and the same off-diagonal estimates as
(6). Suppose \(L\ne0\), and put \(E=g_r^{-1} L g_r\).
If \(|E_{11}|_r\le r^{-dm/2}\), a nonzero row of \(L\) violates
the weakened (7). Otherwise take a nonzero column \(w\) in
\(\ker L\) of minors of \(L\). Such a column is obtained by
solving at a maximal nonzero minor with one free coordinate equal
to that minor and all other free coordinates zero. It has bounds
\(O(1),O(p^{2d^3N}),O(1)\). From
\(E(g_r^{-1}w)=0\) the first coordinate of \(g_r^{-1}w\)
has size \(O_r(r^{-dm/2})\), contradicting the column version of
(7). For these uses one can take \(C_1=3d^3\log p\), then choose
\(\kappa\) before using recurrence. This proves \(P(\gamma)=0\),
hence semisimplicity in characteristic zero.

The commuting semisimple matrices admit a common diagonalization,
with all eigenvalues in a single number field of degree at most
\(d!\), allowed to vary with \(N\). Indeed take an integral linear
combination separating the distinct simultaneous characters, by
avoiding finitely many hyperplanes. In the splitting field of its
characteristic polynomial all the common eigenspaces are defined,
and on each one the individual matrices act by scalars in that
field. The eigenvalues are units outside the places over \(p,r\),
by determinant one. Their local logarithms at the remaining places,
including the archimedean ones, are bounded in magnitude by \(O(N)\)
by (6) and determinant one. There are only polynomially many
possible eigenvalues. To check uniformity in the field, partition
these logarithms into intervals of length one. In a fixed tuple of
intervals, the quotient of any two choices has bounded degree,
bounded archimedean conjugates and bounded denominators, since
multiplication by a fixed power of \(pr\) makes it integral.
There are only boundedly many such quotients by counting coefficients
of their minimal polynomials after clearing this factor. The number
of intervals used is polynomial, as the number of places is bounded.
The list of \(d\) eigenvalues in the common basis determines each
matrix. This contradicts the exponential count and proves the lemma.

## Counting transformed lines

Fix \(p,r\in S\) distinct and let \(q\) range over primes of \(S\)
other than these two. For \(s=p,r\) put
\(\eta_{q,s}=[P_s B_q^{-1}]\), a projective line with a primitive
representative over \(\mathbb Z_s\), since \(s\nmid\det B_q\).
We claim
\[
                \#\{\eta_{q,p}\bmod p^h:q\}\le \exp(o(h)).             \tag{8}
\]

Choose \(g_{q,s}\in\mathrm{SL}_d(\mathbb Z_s)\) sending
\(\eta_{q,s}\) to the first coordinate line by multiplication on
the right. Set
\[
      g_{q,\infty}=q^{-(d-1)/d}B_q,\qquad x_q=\mathcal D g_q .
\]
For all \(i,k\ge0\) the points \(x_q a_p^i a_r^k\) lie in one compact
set. To see this use \(b=q p^{di}r^{dk}\) and the integral change
matrix
\[
                 C=B_b B_q^{-1},\qquad
                 \det C=p^{d(d-1)i} r^{d(d-1)k}.
\]
The rows are integral because \(L(b)\subset L(q)\).
Left multiplication by \(p^{-(d-1)i}r^{-(d-1)k}C\in\mathcal D\)
gives a representative with bounded real part by (3), and integral
components at both finite places. Indeed the rows of
\(C g_{q,p}\) have their last \(d-1\) entries divisible by \(p^{di}\);
the same calculation applies at \(r\). Here only moduli having at
most three prime factors were used.

Suppose that (8) fails. Along a sequence \(N\to\infty\) choose at
least \(\exp(cN)\) primes \(q\), one for each of distinct lines
modulo \(p^{dN}\), with \(c>0\). This suffices by rounding \(h/d\)
up to \(N\). Put the uniform measure \(\nu_N\) on this finite list
of \(x_q\)'s, allowing multiplicity. We show that an accumulation
point of the probability measures
\[
       \mu_N=\frac1{(N+1)(K+1)}
                  \sum_{i=0}^N\sum_{k=0}^K (a_p^i a_r^k)_*\nu_N,
                  \qquad K=\lfloor\epsilon N\rfloor,                  \tag{9}
\]
has positive entropy for the right translation by \(a_p\), for a
sufficiently small fixed \(\epsilon>0\). These probabilities are
supported on one compact set and any limit is \(A\)-invariant.

Take a sufficiently fine finite measurable partition of this compact
set with boundaries null for the limit measure, using an extra atom
outside the set. It can be obtained by finite covers by small balls
whose radii avoid the countable exceptional values. At a fixed
\(k\le K\), primes \(q,q'\) which lie in the same partition atoms
through the times \(i=0,\ldots,N\) in (9) satisfy
\[
          g_{q'}a_r^k a_p^i=\gamma\,g_q a_r^k a_p^i h_i
                       \qquad(0\le i\le N)                            \tag{10}
\]
for one \(\gamma\in\mathcal D\) and \(h_i\) in a fixed small
neighborhood of the identity, integral at the finite places.
Indeed on the compact set small diameter gives such a relation
at each time. Uniform injectivity of small right neighborhoods,
from discreteness and compactness, ensures that
\(h_{i+1}=a_p^{-1}h_i a_p\) and \(\gamma\) is unchanged. For this
take the first neighborhood so small that it and its conjugate
by \(a_p^{-1}\) both lie in the injectivity neighborhood.

For fixed \(q,k\) there are at most \(O(\exp(C_2 k))\) possibilities
for \(\gamma\) in (10), with \(C_2\) uniform. Use \(i=0\).
The real matrix is bounded, it is integral at \(p\), and its
\(r\)-adic norm is \(O(r^{dk})\). This gives the claim entry by
entry. The first row of the \(p\)-component of \(h_0\) has last
\(d-1\) entries divisible by \(p^{dN}\), by the relation with
\(h_N\). Thus (10) at time zero gives
\[
             \eta_{q',p}=\eta_{q,p}\gamma^{-1}\bmod p^{dN}.
\]
By distinctness, for any given \(q,k\) there are at most
\(O(\exp(C_2 k))\) choices of \(q'\) with the same partition itinerary.

For clarity, denote this partition by \(\mathcal P\), the right
translation by \(T\), and by \(\mathcal P^l\) the join over
\(0,\ldots,l-1\). Each \((a_r^k)_*\nu_N\) has Shannon entropy on
\(\mathcal P^{N+1}\) at least \(cN-C_2 k-O(1)\), by the largest atom
bound. Require \(C_2\epsilon<c/2\). For any fixed \(l\) use entropy
subadditivity on consecutive blocks of length \(l\), for all \(l\)
choices of starting offset, bounding the two end pieces trivially.
Average also over \(k\). By concavity of entropy,
\[
      l(cN/2-O(1))\le (N+1) H_{\mu_N}(\mathcal P^l)
                                      +2l^2\log|\mathcal P|.
\]
Passing to a weak limit \(\mu\) uses the null boundaries and
invariance, so \(H_\mu(\mathcal P^l)/l\ge c/2\) for every \(l\).
It follows that some ergodic component for \(A\) has positive
\(T\)-entropy. Indeed one may condition the block entropy on the
\(A\)-invariant sigma algebra. For a finite invariant partition
the conditioning costs at most a bounded initial entropy, which
vanishes after normalization on long blocks. By conditional
subadditivity the resulting rate is bounded above by the entropy
of any fixed block divided by its length, with that conditioning.
Approximating the invariant sigma algebra on this block by finite
invariant partitions proves the same upper bound using the full
conditioning. This bound is the average of the corresponding
normalized block entropies in the ergodic components. Letting \(l\)
increase and using bounded convergence proves the assertion.
This contradicts the zero entropy lemma, establishing (8).


## Producing one number field

Fix \(p\in S\). At every sufficiently large dyadic \(X\), choose
two distinct primes \(q,q'\in S\) at most \(X\), away from \(p,r\),
with
\[
                 \eta_{q,p}=\eta_{q',p}\bmod p^{h_X},\qquad
                         h_X/\log X\longrightarrow\infty.            \tag{11}
\]
This uses (1) and (8). More explicitly, each fixed integer multiple
of \(\log X\) works after a sufficiently large fixed threshold,
and one may let the multiple increase by steps. One can impose (11)
at any fixed finite set of places simultaneously, since the bounds
in (8) multiply and finitely many excluded primes do not matter.

Put \(D_X=\operatorname{adj}(B_q)B_{q'}\). It is integral of norm
\(O(X^{d-1})\) with
\[
      \det D_X=q^{(d-1)^2}(q')^{d-1},\qquad
      P_pD_X\equiv t_XP_p\bmod p^{h_X}
                        \quad(t_X\in\mathbb Z_p^\times).              \tag{12}
\]
Two such matrices at \(X\) and \(2X\) commute for all large \(X\).
Indeed \(P_p\) annihilates their additive commutator to at least the
lesser of the two precisions. Any nonzero column of that integral
matrix contradicts (4), since its entries are polynomially bounded
in \(X\). The same argument applies to two choices at the same scale.

The characteristic polynomial of \(D_X\) is irreducible for all
large \(X\). Take any monic irreducible rational factor \(f\).
Its coefficients are integral and polynomially bounded in \(X\),
by Gauss's lemma and the elementary bound for the eigenvalues.
Put \(L=f(D_X)\). It is singular, and
\[
                  P_p L\equiv f(t_X)P_p\bmod p^{h_X}.
\]
If \(p^{\lfloor h_X/2\rfloor}\mid f(t_X)\), every column of \(L\)
is zero by (4). Otherwise a nonzero integral column in the kernel of
\(L\), chosen with polynomial size by the minor construction, is
annihilated by \(P_p\) to precision \(\lfloor h_X/2\rfloor\), again
impossible by (4). Thus \(L=0\), so the characteristic polynomial
is a power \(f^j\) with \(j\mid d\). If \(j>1\), the valuation of
\(\det D_X\) at \(q'\) would be divisible by \(j\), contrary to
(12). This proves irreducibility.

The rational centralizer of \(D_X\) in the matrix algebra is exactly
the degree \(d\) field \(\mathbb Q[D_X]\). For instance the rational
column space is one-dimensional over that field, and a commuting
map is linear over it. By commutation and equal degrees these fields
are identical as matrix algebras at all sufficiently large consecutive
dyadic scales. Fix one of the matrices \(D\) there.

For any \(s\in S\), repeat the selection at \(X\) imposing both
\(p,s\) in (11), and call the new matrix \(E_X\).
It commutes with \(D_X\) and has irreducible characteristic polynomial
by the same proof at \(p\), so \(\mathbb Q[E_X]=\mathbb Q[D]\).
Express \(D\) in the basis
\(I,E_X,\ldots,E_X^{d-1}\) with rational coefficients.
Their common denominator can be taken of size \(X^{O_d(1)}\)
by Cramer's rule. Applying (12) at \(s\) and clearing the denominator
shows that the fixed minors of the two rows \(P_s,P_sD\) vanish
modulo \(s\) to a precision tending to infinity. Hence \(P_s\) is
a left eigenvector, as required. This proves the theorem.

## Scope of the obstruction

The bound in assertion 1 is at the scale of the determinant to
the power \(1/d\). The proof does not exclude an arbitrarily small
power loss. For a single system of local cubic points, a small
homogeneous vector need not entail a large representative. The
scalar in (2) may match at every accessible modulus. The rigidity
statement alone therefore leaves the original three-cubes question
open.

## A uniform consequence at every starting modulus

For every \(\epsilon>0\) there is a finite constant \(B(d,\epsilon)\)
such that for **all** choices of primitive lines at all the primes
and **every** positive integer \(m\), one has
\[
     \lambda(mb)<\epsilon(mb)^{(d-1)/d}
        \quad\text{for some } b\le B(d,\epsilon),\quad \omega(b)\le3.
                                                                    \tag{13}
\]
One can require that \(b\) avoid any fixed finite set of primes, on
allowing dependence on that set. For \(m=1\) this follows from
compactness of the product of projective local spaces and the
cofinite case of the theorem, since the inequality at a fixed
modulus depends on only finitely many digits. At general \(m\)
suppose the claim fails at \(b=1\); by compactness of the normalized
lattice shapes we can use (3) at \(m\) with a constant depending
only on \(d,\epsilon\). At **every** prime \(p\),
\(P'_p=P_p B_m^{-1}\) is integral and primitive. Indeed the row
lattice over \(\mathbb Z_p\) is
\(\mathbb Z_p P_p+p^{v_p(m)}\mathbb Z_p^d\), which contains \(P_p\)
as a primitive row. The local lattice with the exponent increased
by \(k\) is generated by \(P_p\) and \(p^k\) times the previous
lattice. Thus \(L(mb)=L'(b)B_m\) in terms of the new lines. Use
the \(m=1\) case with a smaller fixed constant to obtain (13).

In particular if \(T(q)\) are compatible at every positive modulus,
\(q^2\mid F(T(q))-n\) and \(\|T(q)\|\le C q^{4/3}\) eventually, then
for every fixed \(H\) there is a fixed \(B\) such that for **all**
sufficiently large \(m\) coprime to \(3n\) one can choose a multiplier
\(b\le B\) supported on at most three primes outside \(3n\) so that
\[
                    T(mb),T(2mb),\ldots,T(Hmb)
\]
are coplanar. Apply (13) to the primitive gradients at primes
outside \(3n\), using any primitive rows at the other primes.
Apply (2) with \(q=mb\), comparing each representative with
\(T(mb)\); the absolute scalar difference is at most
\(6\epsilon C H^{4/3}q^2\). Taking \(\epsilon\) so that the coefficient
is below one gives the plane. There is no estimate here controlling
\(B\) relative to \(H\).

## Verification scope

[RigidCore](Dec29FXRigidCore.lean) proves vanishing of the first
column of the additive commutator for the exact block condition
over a commutative ring, integer commutation of two approximate
eigenmaps under a dual separation bound, and exclusion of a singular
map under the corresponding doubled precision and a bounded nonzero
kernel vector. [RigidScale](Dec29FXRigidScale.lean) proves the
three-row determinant divisibility and lower bound, and the scalar
obstruction for four affinely independent short representatives.
Both files compiled with the stated imports, and the printed axiom
dependencies lie within the three standard permitted axioms.

The entropy arguments, counts, bounds on the successive bases,
number-field arguments, topology and asymptotic conclusions are paper
proofs. The external recurrence and invariance theorems are used as
stated in the cited preprint.
