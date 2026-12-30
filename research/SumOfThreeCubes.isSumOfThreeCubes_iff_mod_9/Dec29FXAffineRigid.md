# Density of small or degenerate families of representatives

We give a paper proof for a **single** system of local points. It
uses [a finite-place entropy lemma](Dec29FXAffineFinite.md) and
the approach of
[Einsiedler–Lindenstrauss, §8](https://arxiv.org/pdf/2307.04163#page=37)
to excluding zero entropy for sufficiently many adelic translations.
The real lattice need not stay in a compact set. We treat escape
from such sets separately.

Let \(F(T)=T_1^3+T_2^3+T_3^3\), \(n\ne0\), and choose
\(U_p\in\mathbb Z_p^3\) of level \(n\) at each prime. For \(q>0\)
use the lattice coset
\[
 \mathcal C(q)=\{T\in\mathbb Z^3:T\equiv U\bmod q,\quad
                                      F(T)\equiv n\bmod q^2\}.
\]
Let \(M(q)\) be the least maximum norm in this coset and choose
\(T(q)\) attaining it, breaking ties arbitrarily. Write \(\lambda(q)\)
for the least norm of a nonzero difference of two elements of the
coset, so **the full factor \(q\) is included** in this definition.

Given a cofinite set \(\mathcal P\) of primes outside \(3n\), use
any sequence of probabilities \(\pi_i\) on the positive integers
satisfying
\[
                \|(q\mapsto s^3 q)_*\pi_i-\pi_i\|_{\rm TV}\to0
                                 \qquad(s\in\mathcal P).             \tag{1}
\]
For instance one may average over translated boxes of prime
exponents, allowing the primes in the boxes to exhaust
\(\mathcal P\) and the length in each fixed prime to tend to infinity.
The starting modulus is arbitrary and may depend on the box.
Ordinary multiplicative Følner averages meet (1).

**Theorem.** Assume \(M(q)\le C q^{4/3}\) at all sufficiently large
\(q\). For every \(\epsilon>0\),
\[
 \pi_i\{q:\ \min(M(q),\lambda(q))\ge\epsilon q^{4/3}\}\to0.           \tag{2}
\]
For every fixed positive integer \(H\),
\[
 \pi_i\{q:\ T(q),T(2q),\ldots,T(Hq)
                            \text{ are not coplanar}\}\to0.          \tag{3}
\]
The conclusions are uniform over the system of local points, for
fixed \(n,C\) and fixed threshold from which the bound is assumed.
The convergence in (3) includes the case of arbitrary choices of
minimizers. The theorem gives no explicit rate. In particular it
does not imply that every sufficiently large cell is coplanar,
as would be useful in [the small-constant converse](Dec29FXMeshConverse.md).

To see the structure of the coset, write
\(3(U_{p,j}^2)_j=d_p P_p\), where \(P_p\) is a primitive column
and \(d_p=p^{\ell_p}\). Here \(0\le \ell_p\le
v_p(3)+2\lfloor v_p(n)/3\rfloor\). At \(e=v_p(q)\) the two local
conditions are
\[
 T-U_p\in p^e\mathbb Z_p^3,\qquad
 (T-U_p)P_p\in p^{2e-\min(e,\ell_p)}\mathbb Z_p.                      \tag{4}
\]
This follows by Taylor expansion. The Chinese remainder theorem
shows the coset is nonempty. Its difference lattice has index
\[
                  b(q)=q^4/D(q),\qquad
            D(q)=\prod_p p^{\min(v_p(q),\ell_p)}\ll_n1.             \tag{5}
\]
The only use of the cubic level in the proof is the description
(4)–(5).

## The adelic spaces and a zero-entropy exclusion

Use the spaces and transformations \(X_S,X_S^0,Z_S,T_s,D_s^0\) of
[the finite-place lemma](Dec29FXAffineFinite.md). Pass to all
\(s\in\mathcal P\) by the restricted product with respect to the
integral groups, taking the diagonal quotient by the group over
\(\mathbb Z[1/\mathcal P]\), whose elements use finitely many
denominators. Write \(X,X^0,Z\) for the resulting affine space,
linear space and zero section, respectively. These are the inverse
limits over finite \(S\subset\mathcal P\). To project to \(S\)
make the remaining components integral by a rational basis change
and translation, then omit them. Equivalently use representatives
integral at every finite place, which exist by the elementary
argument in the finite-place lemma, and take the diagonal left
quotient by the group over \(\mathbb Z\). In these models the
ambiguity is the same at each stage, and after fixing a real
representative of the affine point there is no remaining ambiguity
in the finite components. This also gives second countability,
local compactness, continuity of \(\rho\) and properness of the
projection to the real linear lattice. The zero section is the
intersection of the inverse images of \(Z_S\). Indeed in integral
representatives the candidate \(w=-y_\infty g_\infty^{-1}\) is
unique and must be integral if it works at any finite stage.
The projection to \(S\) intertwines the actions at primes of \(S\).

We claim that there is **no** probability \(\sigma\) on \(X^0\)
invariant under all \(D_s^0\) with zero entropy for even one fixed
\(D_p^0\), \(p\in\mathcal P\). We give details because the cited
adelic classification in EL is formulated for rank two matrices,
and the \(1+2\) block at \(p\) here has a noncommutative centralizer.

First, for \(\sigma\)-almost every point represented by
\(g=(g_v)_v\), the analogue of (2) in the finite-place lemma holds
at times \(\pm m\) for \(D_p^0\), for all nonzero integral rows
or columns. Use its proof on the projection to \(\{\infty,p\}\)
with representatives integral away from \(p\). In particular if
integral rows \(w_N\ne0\) of size at most \(e^{C_0 N}\) have
\[
                |(w_N g_p)_1|_p\ll p^{-3m/2},
                         \qquad m=\lfloor\kappa N\rfloor,           \tag{6}
\]
then \(\kappa\log p>2C_0\) is impossible along any infinite
subsequence. The remaining coordinates are bounded at \(p\);
use time \(\lfloor m/2\rfloor\) in the product lower bound. For
columns use the first coordinate of \(g_p^{-1}w_N\) and the
opposite time.

A second consequence for almost every such point is the lower
bound
\[
            \sigma(x\mathcal D_m)\ge e^{-o(m)},\qquad
 \mathcal D_m=\bigcap_{|j|\le m}(D_p^0)^j\mathcal B(D_p^0)^{-j},       \tag{7}
\]
where \(\mathcal B\) is a bounded identity neighborhood in the
real and \(p\)-adic factors, with all integral factors elsewhere.
It suffices to work on the \(\{\infty,p\}\)-projection since the
displayed sets there pull back to the indicated sets. To explain
the entropy fact in (7), for any compact \(K_0\) and small radius
there is a countable finite entropy partition whose two-sided join
up to time \(m\), at points of \(K_0\), lies inside the corresponding
group Bowen balls. This is the partition property used in
[EL, proof of Theorem 4.3, page 23](https://arxiv.org/pdf/2307.04163#page=23).
The two-sided Shannon–McMillan–Breiman theorem for zero entropy
then gives (7), using compact exhaustion. Alternatively construct
such a partition on \(K_0\) by first return gaps, as follows.

Let \(T\) be the given translation on the finite-place projection.
On \(K_0\) partition by the forward and backward first return
times \(l_+,l_-\), ignoring null exceptional sets. Their integrals
over \(K_0\) are finite by the return time formula, hence these
integer random variables have finite Shannon entropy, for instance
by comparison with a geometric law. Refine on \(K_0\) into atoms of
diameter \(\delta\exp[-c(l_++l_-)]\) in local group charts, using
one atom off \(K_0\). This costs finite entropy by finite-dimensional
covering bounds on compact subsets. Take \(\delta\) below a uniform
injectivity radius on \(K_0\) and \(c\) larger than the logarithmic
distortion of conjugation by either time step. Points in the same
atom at a visit have a right group difference that remains in a
fixed small neighborhood throughout the two adjacent gaps. At the
next visited time in the join, the right difference is the same
conjugated difference by injectivity there. Iterating in both
directions proves the asserted inclusion. Thus (7) does not require
a uniform injectivity radius on the noncompact space.

Fix a point obeying (6)–(7), with integral finite components.
For all large \(N\) take primes \(s\) of \(\mathcal P\) in
\([e^N/2,e^N]\) and the translates \(x\mathcal D_m D_s^0\).
Their measures are equal. For fixed \(\kappa\), (7) and the prime
number theorem give an overlap for two distinct primes \(s,t\).
The same argument works after restricting to primes inert in
**any given cubic field**, by
[Chebotarev](https://websites.math.leidenuniv.nl/algebra/Lenstra-Chebotarev.pdf),
since a transitive group on three letters contains a 3-cycle.
The overlap gives a rational matrix
\[
 B=g z_1 D_s^0(D_t^0)^{-1} z_2^{-1}g^{-1}\in\mathrm{SL}_3(\mathbb Q),
                 \qquad z_1,z_2\in\mathcal D_m.                       \tag{8}
\]
It is bounded at infinity, integral at every finite place except
\(s,t\), and has respective elementary divisors with exponents
\((-2,1,1)\) and \((-1,-1,2)\) there. Thus
\(E=s^2t^2 B\) is integral, of norm \(O_g(e^{4N})\), and nonscalar.
At \(p\), \(g_p^{-1} E g_p\) has off-diagonal blocks for \(1+2\)
of norm \(O_g(p^{-3m})\), by the two extreme times in (7).

Take \(\kappa\log p>40\). Any two such integral matrices, including
choices at adjacent \(N\), commute for all large \(N\). A nonzero
row of their additive commutator, of size \(O_g(e^{8N})\), would
satisfy (6) by the one-dimensional first block. Each \(E\) has
irreducible characteristic polynomial. Otherwise it has an integral
eigenvalue \(\lambda\) of size \(O_g(e^{4N})\). If the upper left
entry of \(g_p^{-1}(E-\lambda\mathrm{Id})g_p\) is at most
\(p^{-3m/2}\) in norm, any nonzero row of \(E-\lambda\mathrm{Id}\)
violates (6). Otherwise a nonzero integral kernel column of size
\(O_g(e^{8N})\), constructed by minors, violates its column version.
This is the same argument as in (3) of the finite-place proof.

Since the centralizer of each \(E\) is its cubic field, one
initial choice for every large \(N\) gives a single cubic field
\(K\subset M_3(\mathbb Q)\) containing every such \(B\) from
then on. Now repeat (8) restricting to primes inert in \(K\).
For every large inert \(s\), an element of this field of determinant
one is integral as a matrix at \(s\). Indeed its determinant is its
field norm because the rational column space is one-dimensional
over \(K\). At the unique place above \(s\) it is therefore a unit,
and the matrices of a fixed integral basis of \(K\) are integral
outside finitely many primes. This contradicts the elementary
divisors at \(s\). The claim follows.

## Support of invariant measures with a bounded affine minimum

We claim that every probability \(\nu\) on \(X\) invariant under the
\(T_s\) for \(s\in\mathcal P\) and supported on \(\rho\le C_1\)
for some fixed finite \(C_1\) is supported on \(Z\). Otherwise
normalize the restriction to \(X\setminus Z\), an invariant set,
and keep the notation \(\nu\) for this new probability.
Its mass \(\epsilon_S\) projecting into \(Z_S\) tends to zero as
\(S\) exhausts \(\mathcal P\). For each \(S\) of size at least
two, the part of the projection outside \(Z_S\) is invariant for
the \(S\)-action. If nonzero, normalize that part and apply
[the finite-place theorem](Dec29FXAffineFinite.md). Thus on the
linear projection the entropy of \(T_p\) for any fixed finite
partition pulled back from \(X_{S_0}^0\), \(p\in S_0\subset S\),
is at most \(\epsilon_S\) times the logarithm of the number of its
atoms. This follows by conditioning the blocks on the two parts,
at a cost of at most \(\log 2\) per block. Let \(S\) increase.
All such entropies vanish. The sigma algebras of the finite
projections generate the full one. Equivalently, every finite
partition can be approximated in conditional entropy by partitions
from finite stages, and subadditivity bounds the difference in
rates. Hence the linear projection has zero entropy, contradicting
the preceding exclusion. This proves the claim.

## Applying the result to the integer cosets

For each \(q\), choose a positively oriented row basis matrix \(B_q\)
of the difference lattice of (4), and choose \(t_q\in\mathcal C(q)\).
Let \(q=d a^3\) with \(d\) cube-free, \(a>0\). For each
\(p\in\mathcal P\) let \(G_p\in\mathrm{SL}_3(\mathbb Z_p)\)
have first column \(P_p\). Define
\[
 R_{q,p}=
     \operatorname{diag}(D(q)d^{-2},d^{-1},d^{-1})\,a^{-4}
          \operatorname{diag}(p^{-2v_p(a)},p^{v_p(a)},p^{v_p(a)}).
\]
Its determinant is \(1/b(q)\). At \(p\) its three diagonal entries
have valuations \(-2e,-e,-e\), where \(e=v_p(q)\), since
\(p\nmid 3n\). Take \(x_q\in X\) represented by
\[
 \begin{array}{ll}
 g_\infty=b(q)^{-1/3} B_q,&y_\infty=b(q)^{-1/3}t_q,\\[2mm]
 g_p=B_q G_p R_{q,p},&y_p=(t_q-U_p)G_p R_{q,p}
                                           \quad(p\in\mathcal P).
 \end{array}
\]
These finite components are integral by (4) and determinant one
for the linear blocks. In particular the real lattice and coset
are precisely the original ones scaled by \(b(q)^{-1/3}\). The point
does not depend on basis or representative choices by the left
integral affine action.

We have the exact relation
\[
                           x_{q s^3}=T_s x_q
                                        \qquad(s\in\mathcal P).       \tag{9}
\]
Indeed \(D(qs^3)=D(q)\) and \(R_{q s^3,p}=s^{-4}R_{q,p}D_{s,p}^0\).
After the transformation of the original components one uses the
left rational affine matrix
\[
       \left(s^{-4} B_{q s^3} B_q^{-1},\
             s^{-4}(t_{q s^3}-t_q)B_q^{-1}\right).
\]
Its two displayed parts before multiplication by \(s^{-4}\)
are integral by inclusion of the cosets, and the determinant of the
linear block after scaling is one. Direct multiplication gives
exactly the components above. The use of \(D(q)\) in \(R_{q,p}\)
retains arbitrary factors of bad primes in the starting modulus.

Push the probabilities in (1) to \(X\) by \(q\mapsto x_q\), using
even different coherent local systems at different indices \(i\)
if desired. Along every subsequence there is a further vague limit,
of total mass at most one, by local compactness, second countability
and a diagonal argument on compactly supported continuous functions.
By (1) and (9) the limit is invariant. The mass of each fixed finite
set of integers tends to zero by (1), using any fixed \(s\) and a
large fixed iterate. Hence the limit is supported on
\(\rho\le C_1\) with \(C_1=C\sup_q D(q)^{1/3}\), by (5). If nonzero
it is supported on \(Z\) by the claim after normalization.
But the event in (2) maps into the **compact** set where \(\rho\)
and the underlying real linear minimum are both at least
\(\epsilon\). Compactness follows from the lattice compactness
criterion and properness of the real linear projection. The set
is disjoint from \(Z\). Vague convergence gives the upper bound zero
for its limiting mass, proving (2).

Finally if \(T(q),\ldots,T(Hq)\) are not coplanar, there are three
independent differences from the first point of norm at most
\(2CH^{4/3}q^{4/3}\) in the difference lattice of \(\mathcal C(q)\).
Its determinant is \(b(q)\gg_n q^4\). For each \(1\le j\le H\)
the difference lattice of \(\mathcal C(jq)\) is a sublattice, so
each nonzero vector in it, together with two of the three
differences, has nonzero determinant divisible by \(b(q)\).
Here the two are chosen to give independence. It follows that
\(\lambda(jq)\gg_{n,C,H}q^{4/3}\) for every \(j\). Also some
\(M(jq)\gg_{n,C,H}q^{4/3}\) by taking a nonzero difference of two
representatives. Apply (2) to the finitely many probabilities obtained
by the shifts \(q\mapsto jq\), which again satisfy (1). This proves
(3).

## Limitations

The theorem allows escape of all mass. Even in the part that stays
in compact shape sets, sparse exceptional cells may span dimension
three. Zero density alone gives no subdivision of a prescribed
simplex on which all labels have dimension at most two. We do not
obtain existence of a family with the hypothesis, or an integral
solution from an arbitrary constant \(C\).

## Verification scope

[AffineCocycle](Dec29FXAffineCocycle.lean) checks the two matrix
identities of the affine basis change for (9), taking \(c=s^{-4}\),
and the graph calculation of the finite-place lemma.
[AffineCell](Dec29FXAffineCell.lean) checks the finite determinant
argument for (3). If the determinant of each triple of lattice
vectors is divisible by \(B\), four points of norm at most \(R\)
with three independent lattice differences force
\(B\le24R^2\|v\|\) for each nonzero lattice vector \(v\) and
\(B\le48R^2\) times the larger norm of the first two points.
Both files compiled with printed dependencies within
«propext», «Classical.choice» and «Quot.sound». The adelic,
asymptotic and entropy arguments are paper proofs.
