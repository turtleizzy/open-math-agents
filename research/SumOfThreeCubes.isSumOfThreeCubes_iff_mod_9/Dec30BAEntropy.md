# An entropy argument using compact groups at individual primes

This paper argument proves the finite-place entropy results needed for
[the adelic density theorem](Dec29FXAffineRigid.md). It treats both
the linear and the affine space in dimension three. It uses the two
local statements of [Local shears and bounded affine minima](Dec30BAAffine.md#a-local-statement).
The proof below of the preceding recurrence and invariance steps uses
compact orbit partitions. In this way the finite-place arguments can
be made independent of the measure classification, leafwise entropy
and multiple recurrence theorems used in the original proofs.

The strategy of using many returns in one unipotent group to a long
Bowen ball for another action is due to
[Einsiedler and Lindenstrauss](https://arxiv.org/pdf/2307.04163).
The matrix count is the dimension-three argument of
[the finite-place proof](Dec29FXAffineFinite.md). We give the needed
estimates here so the dependencies are explicit. We use ordinary
probability theory on standard Borel spaces, including disintegration,
Lusin's theorem, recurrence and the pointwise ergodic theorem.
These are paper proofs throughout.

## Spaces and conclusions

Fix a finite set \(S\) of at least two primes. Write
\(V=S\cup\{\infty\}\), \(R=\mathbb Z[1/S]\),
\(Q_V=\prod_{v\in V}\mathbb Q_v\). Use either the linear group
\(\mathrm{SL}_3\) or the affine group
\[
      P=\left\{(g,y)=\begin{pmatrix}g&0\\y&1\end{pmatrix}:
                      g\in\mathrm{SL}_3,\ y\text{ a row}\right\}.
\]
Call the chosen group \(G\) and put
\(X=G(R)\backslash G(Q_V)\), with the arithmetic group on the left
embedded diagonally. The group is locally compact and second countable.
The diagonal arithmetic group is discrete by the product formula,
so the quotient has local sections. We freely use compatible metrics,
and use entrywise maximum norms at individual places.

For \(s\in S\) put \(D_s^0=\operatorname{diag}(s^{-2},s,s)\) at \(s\)
and identity elsewhere. The commuting invertible transformations are
\[
       T_s(g)=gD_s^0,\qquad T_s(g,y)=(gD_s^0,s^{-4}yD_s^0)
\]
in the two cases. The same formulas define maps on representatives.
In the affine case use
\[
 \rho(g,y)=\min\{\|w g_\infty+y_\infty\|_\infty:
                w\in R^3,\ w g_s+y_s\in\mathbb Z_s^3\ (s\in S)\}.
\]
The zero section \(Z_S\) means \(y_v=Wg_v\) for one row \(W\in R^3\)
and every \(v\in V\). We use the elementary topology at the start of
[the finite-place proof](Dec29FXAffineFinite.md), in particular the
continuity of \(\rho\) and the closedness of \(Z_S\).

**Theorem.** Suppose \(\mu\) is a probability on \(X\) invariant under
every \(T_s\).

* In the linear case, compact support implies zero entropy for every
  \(T_p\).
* In the affine case, support on \(\rho\le C\) for fixed finite \(C\)
  and \(\mu(Z_S)=0\) imply zero entropy for every \(T_p\) on the
  projection to the linear space.

Suppose one of these conclusions fails and fix \(p\) with positive
entropy on the indicated space. We can assume ergodicity for the
whole action. Here is the reduction. Choose a finite partition
\(\eta\) of positive rate, pulled back from the linear projection
in the affine case. For any finite partition into invariant sets,
conditioning a length-\(N\) name costs at most the entropy of that
invariant partition. Hence by conditional subadditivity the original
rate is at most the conditional entropy of a block of any fixed
length \(l\) divided by \(l\). Approximate the invariant sigma algebra
on this fixed block by finite invariant partitions. The resulting
upper bound is the integral of normalized block entropies in the
ergodic components. Letting \(l\) tend to infinity, bounded convergence
gives a component with positive rate. The support and null set
requirements hold in almost all components. We henceforth use such
an ergodic \(\mu\). In both cases \(T_p\) has positive entropy on \(X\).

## The expanding groups

The transformation of a right displacement is given by an automorphism
\(\alpha_s\) of \(G(Q_V)\). On representatives as well as on \(X\)
we have
\[
                T_s(xh)=T_s(x)\alpha_s(h).
\]
For the linear action this is conjugation by \((D_s^0)^{-1}\).
For the affine action the same conjugation acts on linear blocks, and
the row of a displacement is sent to \(s^{-4}yD_s^0\). At \(s\)
the affine automorphism is conjugation by
\(\operatorname{diag}(s^3,1,1,s^{-3})\). At other finite places it
preserves congruence neighborhoods and distances, and at infinity it
leaves the linear block unchanged and contracts the translation.

Let \(U_s\) act at \(s\) alone. It consists of the matrices
\[
       \begin{pmatrix}1&0\\ \beta&I_2\end{pmatrix}
       \quad\text{or}\quad
       \begin{pmatrix}1&0&0\\ \beta&I_2&0\\ z&\gamma&1\end{pmatrix}
\]
over \(\mathbb Q_s\), respectively. Put
\[
       U_{s,0}=U_s(\mathbb Z_s),\qquad
       U_{s,j}=\alpha_s^j(U_{s,0})\quad(j\in\mathbb Z),
\]
where \(U_s(\mathbb Z_s)\) means the integral matrices of the indicated
form. The action of \(\alpha_s\) on \(\beta,\gamma\) is multiplication
by \(s^{-3}\), and on \(z\) by \(s^{-6}\). Thus these are increasing
compact open subgroups of \(U_s\), exhausting it as \(j\to\infty\)
and shrinking to the identity as \(j\to-\infty\). Each consecutive
index is the same finite integer. For \(t\ne s\), \(\alpha_t\)
preserves every subgroup in this sequence and is isometric there.
The action of \(U_s\) on \(X\) is free, since any arithmetic element
witnessing a stabilizer would have identity real component.

Write \(\pi_{s,j}:X\to X/U_{s,j}\) for the orbit map and
\(\mathcal H_{s,j}\) for its sigma algebra. As \(j\) increases these
sigma algebras decrease. The quotient by each compact group is again
locally compact, metrizable and second countable. The orbit map is
open. A Borel section can for instance be chosen by successively
selecting nested relatively compact basis neighborhoods of decreasing
diameter meeting each closed orbit.

For now fix \(s\) and abbreviate \(T=T_s,\ U_j=U_{s,j}\),
\(\pi=\pi_{s,0},\ \mathcal H_j=\mathcal H_{s,j}\). Let
\(\sigma:X/U_0\to X\) be a Borel section. Fix representatives of the
\(D=[U_0:U_{-1}]\) cosets \(u_i U_{-1}\) in \(U_0\). Define the finite
label \(\iota(x)=i\) by
\[
                       x\in \sigma(\pi x)u_i U_{-1}.
\]
It is measurable by compactness and freeness. The label and \(\pi\)
together specify precisely the \(U_{-1}\)-orbit.

## Coding between compact orbits

Let \(\mathcal C\) be an invariant factor for \(T\) described by a
measurable map \(\psi\) to a standard Borel space, with
\(\psi(Tx)=\tau(\psi(x))\) almost everywhere for an invertible
measurable action on that space. Write \(H\) for Shannon entropy with
natural logarithms. We claim
\[
       H_\mu(\iota\mid\mathcal H_0\vee\mathcal C)=0
       \quad\Longrightarrow\quad h_\mu(T\mid\mathcal C)=0.         \tag{1}
\]
Here the right side means that every finite partition has zero
conditional entropy rate given \(\mathcal C\). The trivial factor is
allowed.

Under the hypothesis, \(\iota(x)=f(\pi x,\psi(x))\) almost surely.
Take a finite partition \(\eta\) of \(X/U_0\) with \(M\) atoms. Fix
\(0<\epsilon<1/2\). Choose a compact \(K\subset X\) of measure
greater than \(1-\epsilon\) on which the following conditions hold.
The equality with \(f\) holds, \(\psi\) is continuous, \(\sigma\) and
the \(\eta\)-label are continuous on \(\pi(K)\), and \(f\) is
continuous on the compact image of \(K\) under \((\pi,\psi)\).
These choices follow by Lusin's theorem for the respective image
probabilities and compact restriction. Give the standard Borel target
a compatible Polish realization. We can also restrict to a conull set
where the factor rule holds for every iterate.

Take small product neighborhoods \(B\) of the group identity, using
at each finite place the principal congruence subgroups, with depth
\(n\ge6\) at \(s\). At infinity take an entrywise neighborhood of the
identity. We use the relation between **lifts** \(g,g'\in G(Q_V)\)
\[
                     g^{-1}g'\in B U_0.                           \tag{2}
\]
Suppose \(g^{-1}g'=k u\), \(k\in B\), \(u\in U_0\). If \(u\in U_{-1}\)
then the lifts \(T(g),T(g')\) satisfy (2) as well. In fact outside
\(s\) the neighborhood is preserved or contracted by \(\alpha_s\).
At \(s\) factor \(k_s=h v\) where \(v\) lies in \(U_0\) and is
identity modulo \(s^n\), while \(h\) is block upper triangular of
type \(1+2\) on the linear block, has zero translation in the affine case,
and is identity modulo \(s^n\). For the linear block
\(\begin{pmatrix}a&b\\c&d\end{pmatrix}\), the lower entry of \(v\)
is \(d^{-1}c\). Give \(v\) the translation of \(k_s\) in the affine
case. Then \(\alpha_s(h)\) remains identity modulo \(s^n\), and
\(v\in U_{-1}\) since \(n\ge6\), proving the assertion.

For sufficiently small \(B\), if the projected points \(x,x'\)
of a pair in (2) both lie in \(K\) and \(\psi(x)=\psi(x')\), then
their \(\eta\)-labels agree and \(u\in U_{-1}\). Indeed otherwise
take \(k\to1\) along a sequence of failures and pass to limits of
\(x,x'\) in \(K\) and \(u\) in \(U_0\). The limiting points have
the same \(\pi\) and the same \(\psi\), since \(x'=x k u\).
By continuity both the \(\eta\)-labels and the \(\iota\)-labels
agree eventually on the pairs. In the limit the common
\(\iota\)-label puts the two points in the same coset relative to
the same section value. By freeness the limiting \(u\) belongs
to \(U_{-1}\), an open subgroup in \(U_0\). This proves the claim.

There is a useful bound even at times when points are outside \(K\).
Given a collection of lifts satisfying (2) pairwise, it can be
divided into at most \(D\) parts within each of which the next
lifts still satisfy (2) pairwise. Fix one lift \(g_*\) and write
the others \(g_* k_i u'_i\) as in (2), including \(g_*\) itself.
Group them by the coset \(u'_i U_{-1}\). For a pair in a common
part, the \(s\)-component of its difference of lifts belongs to
the depth \(n\) congruence subgroup times \(U_{-1}\), since \(U_0\)
normalizes that congruence subgroup. Outside \(s\) use the original
pairwise condition (2). The preceding factorization proves the
bound. Keeping the actual lifts from one step to the next avoids
any injectivity assumption in the cusp.

Cover \(K\) by finitely many local charts small enough to give
pairwise (2) for the chosen initial lifts within each chart.
Record the initial chart, using a separate symbol outside \(K\).
Also record the length-\(N\) word specifying visits to \(K\). In
each fiber of \(\psi\), for a given chart in the cover and visit
word with \(b\) times outside \(K\), at most
\((D M)^b\) different length-\(N\) names of \(\eta\) occur.
Indeed keep the initial lifts and apply \(T\) to them. At a visit
to \(K\), the factor values still agree, the current label is
determined, and the full collection keeps property (2) for the
next step. At other times split into at most \(D\) parts as above
and record the current label with at most \(M\) choices. This
argument counts possible names, so the intermediate divisions
need no measurable choice.

The visit word has entropy at most \(N H_2(\epsilon)\) by invariance
and subadditivity, with \(H_2\) binary entropy. The mean of \(b\) is
at most \(\epsilon N\). Starts outside \(K\) cost at most \(N\log M\)
on that part. Thus, apart from the fixed initial chart cost, the
conditional name entropy is at most
\[
      N H_2(\epsilon)+\epsilon N\log(D M)+\epsilon N\log M .
\]
Let \(N\) tend to infinity and then \(\epsilon\) to zero. This proves
zero rate for partitions from \(\mathcal H_0\), hence also from
\(T^{-j}\mathcal H_0=\mathcal H_{-j}\) for every \(j\ge0\).
These increasing sigma algebras generate the Borel sets because the
compact orbits shrink to points. For instance any open set is the
union of the sets of points whose \(U_{-j}\)-orbit lies in it, and
each of those sets is open and saturated. Approximate any finite
partition in conditional entropy by a partition at a finite stage.
The per-step cost is bounded by the one-step approximation error,
by subadditivity. This proves (1). It also yields zero rate for
countable partitions of finite entropy, by truncation.

## Conditional probabilities on compact orbits

Restore the prime indices. Disintegrate \(\mu\) over each
\(\pi_{s,j}\), writing \(\mu_{s,j,x}\) for the probability on
\(xU_{s,j}\), chosen as a function of the orbit. Let
\(\lambda_{s,j,x}\) be its pullback to \(U_{s,j}\) under \(u\mapsto x u\).
These maps to the spaces of probabilities are measurable. The orbit
coordinate of a pair \(x,xu\) in the same compact orbit is continuous
on the relation by compactness and freeness.

We use three facts following directly from disintegration.

* If \(u\in U_{s,j}\) and \(x,xu\) are in the conull set on which
  the coordinates are defined, then
  \(\lambda_{s,j,xu}=(L_{u^{-1}})_*\lambda_{s,j,x}\), where \(L\)
  denotes left translation.
* For \(i\le j\), restriction of \(\lambda_{s,j,x}\) to \(U_{s,i}\)
  and normalization gives \(\lambda_{s,i,x}\) almost surely.
  Indeed the larger compact orbit is partitioned into finitely many
  smaller ones. The atom containing a typical point has positive
  conditional mass.
* For any \(t\in S\),
  \[
    \lambda_{s,j+\mathbf 1_{t=s},T_t x}
                         =(\alpha_t)_*\lambda_{s,j,x}
                                                     \quad\text{a.s.}
  \]
  This follows from invariance and the mapping of one orbit
  partition to the other under \(T_t\).

All countably many almost sure conditions can be imposed at every
iterate simultaneously. We may also require that \(x\) belongs to
the support of \(\mu_{s,j,x}\) and that this conditional support
is contained in \(\operatorname{supp}\mu\), by disintegration.

For the prime \(p\) of positive entropy, form
\[
      J(x)=-\log\mu_{p,0,x}(xU_{p,-1}).
\]
Its integral \(a\) is the entropy of the finite label at \(p\)
conditioned on \(\mathcal H_{p,0}\). In particular \(0<a<\infty\)
by (1) with trivial factor. The function \(J\) is invariant under
every \(T_s\) for \(s\ne p\). The restriction and transformation
rules give
\[
      -\log\mu_{p,N,x}(xU_{p,0})
           =\sum_{j=1}^N J(T_p^{-j}x)=aN+o(N)               \tag{3}
\]
almost surely. The Birkhoff limit is invariant under the entire
action, so ergodicity for that action suffices.

## A factor constant on the other expanding orbits

Fix \(r\in S\) different from \(p\). Use the factor \(\mathcal C\)
given by the map
\[
                     \psi(x)=(\lambda_{r,j,x})_{j\in\mathbb Z}.
\]
The transformation rule makes this an invariant factor with
invertible action on the countable product of the compact spaces
of probabilities. We claim
\[
                   \mathcal C\subseteq\mathcal H_{p,N}
                      \pmod\mu\qquad\text{for every }N.          \tag{4}
\]
For each \(j\) give the probability space on \(U_{r,j}\) its weak
topology, with an isometric action of \((\alpha_p)_*\). For example
use the bounded Lipschitz metric induced by the matrix metric.
The product has a compatible metric with this same isometry property.

Take increasing compact sets of measures tending to one on which
\(\psi\) is continuous, by Lusin's theorem. By Birkhoff for \(T_p^{-1}\)
the limiting visit frequencies of a typical point to these sets
increase to one. The assertion on frequencies follows also in the
nonergodic case by monotone convergence of the conditional
expectations. If \(x,xu\) are any two such typical points with
\(u\in U_p\), choose a common compact set where both limiting
frequencies exceed \(3/4\). At simultaneous visits along a subsequence
of negative times the relative displacement \(\alpha_p^{-n}(u)\)
tends to the identity. Hence the two factor values there approach
each other by continuity on the compact set. By isometry the
initial values agree. This gives (4) by disintegration on the
compact \(U_{p,N}\)-orbits.

## Many returns would be necessary if the conditional rate vanished

Suppose the entropy rate of \(T_r\) relative to \(\mathcal C\) is zero.
Choose a compact \(K\subset X\) of positive measure. For a small
bounded symmetric identity neighborhood \(B\subset G(Q_V)\) write
\[
           \mathcal D_m=\bigcap_{j=-m}^m\alpha_r^j(B).
\]
Take the finite components of \(B\) inside their integral subgroups.
There is a countable partition \(\eta\) of finite entropy such that
at points \(x\in K\), up to a null exceptional set, the atom
\(\eta_{-m}^m(x)\) of the name over \(-m,\ldots,m\) lies in
\(x\mathcal D_m\).

Here are details of the partition as in
[the adelic proof](Dec29FXAffineRigid.md). Shrink \(B\) so that
the right maps \(h\mapsto x h\) are injective on \(B\) for every
\(x\in K\), possible by compactness and discreteness. On \(K\)
partition by the two first return times \(l_+,l_-\) forward and
backward, putting exceptional points in a null atom. Their integrals
over \(K\) are finite by the return time formula, so their entropies
are finite by comparison with geometric laws. Refine using local
charts of diameter at most \(\delta e^{-c(l_++l_-)}\) in the group
coordinates. This uses at most \(\exp(O(1+l_++l_-))\) cells for
each pair of times, by finite-dimensional Euclidean and local
field covering bounds on compact sets. It therefore costs finite
entropy. Use one remaining atom off \(K\). Choose \(c\) above the
logarithmic distortion per step of either \(\alpha_r\) or its inverse
and \(\delta\) small. At a visit, the small right difference of two
points with the same name then stays inside \(B\) through the adjacent
return gaps. At the next visit in the name, injectivity identifies
the conjugated difference with the new small difference. Iterating
both ways proves the inclusion.

Take \(\kappa\ge1\) fixed, \(m=\lfloor\kappa N\rfloor\), and
\[
             E_N=\{x:\mu_{p,N,x}(xU_{p,0})\le e^{-aN/2}\}.
\]
By (3), \(\mu(E_N)\to1\). The conditional entropy of the partition
\[
           \xi_N=\eta_{-m}^m\vee\{E_N,E_N^c\}
\]
given \(\mathcal H_{p,N}\) is \(o(N)\). In fact by (4) it is at most
the entropy conditioned on \(\mathcal C\), which is \(o(N)\) by
the zero rate assumption, invariance and the cost of at most
\(\log 2\) for the extra bit. This argument applies to \(\eta\)
by finite entropy truncation.

The conditional information
\(-\log\mu_{p,N,x}(\xi_N(x))\) is nonnegative with expectation
\(o(N)\). Hence, with probability tending to one, the point is
in \(E_N\) and that mass is at least \(e^{-aN/4}\). Almost every
point has this property for infinitely many \(N\), for example
by taking a subsequence with summable failure probabilities.
Choose such a typical point \(x\in K\). In its compact
\(U_{p,N}\)-orbit the indicated atom meets at least \(e^{aN/4}\)
different \(U_{p,0}\)-orbits. Indeed each smaller orbit meeting the
atom carries conditional mass at most \(e^{-aN/2}\), by the definition
of \(E_N\) and constancy of the disintegration on a larger orbit.
Null exceptional sets may be discarded for these conditional
probabilities as well. Thus for infinitely many \(N\) we have at
least \(e^{aN/4}\) returns
\[
             x u_i=x z_i,\qquad
             u_i\in U_{p,N},\quad z_i\in\mathcal D_m,            \tag{5}
\]
with all \(u_i U_{p,0}\) distinct.

## The matrix count contradicts (5)

For use here, write \(h\) for a representative of \(x\), with
linear block \(g\) in either space. At almost every \(x\), for all
nonzero rows \(w\in R^3\) we have
\[
          \prod_{v\in V}\|w g_v(D_{r,v}^0)^{\pm j}\|_v
                          \ \ge\ e^{-o(j)}\qquad(j\to\infty),   \tag{6}
\]
uniform in the rows. The same assertion holds for inverse matrices
acting on columns. To see this, use compact exhaustion of the
linear projection and Birkhoff as before. In each time direction
almost every point visits some fixed compact set with positive
limiting frequency. Such visit times have gaps \(o(j)\) at time
\(j\), by the existence of the positive frequency. On a compact
set one has a uniform product lower bound by using bounded
representatives and the product formula for a nonzero coordinate.
It is independent of the representative since the arithmetic
change preserves the \(R\)-module. The logarithmic loss per step
is bounded, proving (6).

Choose \(\kappa\log r>40\log p\) before the preceding argument.
Each return produces
\[
                 \gamma_i=h u_i z_i^{-1}h^{-1}\in G(R).
\]
These matrices are distinct. Equality of two gives
\(u_j^{-1}u_i=z_j^{-1}z_i\), whose \(p\)-component is integral,
so they would give the same \(U_{p,0}\)-coset. The matrices have
norm \(O_h(p^{6N})\) at \(p\) and \(O_h(1)\) at all other places
in \(V\). At \(r\) the off-diagonal blocks of
\(h_r^{-1}\gamma_i h_r\) have norm \(O(r^{-3m})\) for block sizes
\(1+2\) in the linear case and \(1+2+1\) in the affine case.
Indeed \(u_i\) is supported at \(p\) and both extreme conjugations
of \(z_i^{-1}\) lie in \(B\).

Write \(B_i\) for the linear blocks. They are in \(\mathrm{SL}_3(R)\)
and have the bounds just stated, with \(g_r^{-1} B_i g_r\)
block diagonal to precision \(O(r^{-3m})\). The additive
commutator of two of them, conjugated in this way, has first
column \(O(r^{-3m})\) because the first block is one-dimensional.
A nonzero row \(w\) of the commutator would therefore have
\(\|w g_r\|_r\ll_h1,\ |(w g_r)_1|_r\ll_h r^{-3m}\), and product of
norms at the other places \(O_h(p^{12N})\). Applying \(D_r^0\)
at time \(m\) gives product \(O_h(p^{12N}r^{-m})\), contrary to
(6). Thus all \(B_i\) commute for large \(N\).

Each \(B_i\) is scalar or has irreducible characteristic polynomial.
Otherwise take a rational eigenvalue \(\lambda\), which exists
by dimension three. It belongs to \(R\), and satisfies the same
local bounds as \(B_i\) by the eigenvector equation. Put
\(E=B_i-\lambda\mathrm{Id}\) and \(F=g_r^{-1}E g_r\).
If \(|F_{11}|_r\le r^{-3m/2}\), the same row argument at time
\(\lfloor m/2\rfloor\) applied to any nonzero row of \(E\) gives
a contradiction. Otherwise choose a nonzero column \(w\) in the
kernel of \(E\) by solving at a maximal nonzero minor with one free
coordinate equal to that minor. Its coordinates use minors of size
at most two, so its product of norms away from \(r\) is
\(O_h(p^{12N})\) and its \(r\)-norm is bounded. From
\(F g_r^{-1}w=0\) we obtain
\(|(g_r^{-1}w)_1|_r\ll_h r^{-3m/2}\). The inverse-column version
of (6) at the opposite time \(-\lfloor m/2\rfloor\) contradicts
this. All estimates have an exponential margin by the choice of
\(\kappa\).

The scalar choices are bounded in number. If one \(B_i\) has
irreducible characteristic polynomial, it has three distinct
eigenvalues over the algebraic closure of each \(\mathbb Q_v\).
Fix an ordered eigenbasis there for each \(v\in V\). All \(B_i\)
are diagonal in each of the respective bases, by commutation.
The logarithms of the absolute values of their diagonal entries
are \(O_h(N)\) by the original matrix bounds, the eigenvector
equation and determinant one. Divide these logarithms into
intervals of length one separately for each place and each of the
three ordered entries. There are polynomially many lists of
intervals.

For one list fix a reference \(B_*\) realizing it. Every ratio
\(B_i B_*^{-1}\) in that list has bounded eigenvalues at each
\(v\in V\), using the common local bases. Hence the coefficients
of its characteristic polynomial lie in \(R\) and are bounded at
every place of \(V\). There are only boundedly many such rational
coefficients, by the denominator and real bounds. Given the
polynomial there are at most six possible matrices, by ordering
its roots in the common complex basis. This proves the polynomial
bound on the linear blocks, uniformly even if the bases vary
with \(N\).

In the affine case two matrices with the same linear block have
translation difference \(O_h(r^{-3m})\) at \(r\), by subtracting
the conjugated matrices and using the last off-diagonal block
estimate. The product formula gives equality. This contradicts
the exponential count in (5) in both cases. Consequently
\[
                   h_\mu(T_r\mid\mathcal C)>0 .                  \tag{7}
\]

## A subgroup inside the support

For this part abbreviate \(U_j=U_{r,j},\ U=U_r,\ \lambda_{j,x}
=\lambda_{r,j,x}\). By (7) and (1) the finite label at \(r\)
has positive entropy conditioned on \(\pi_{r,0}\) and \(\psi\).
Thus on a positive measure set of points \(x\) there exists
\(x'=x u\) with the same \(\psi\)-value and in the same \(U_0\)-orbit
but in a different \(U_{-1}\)-orbit. One may impose all preceding
conull conditions at both points by disintegrating over
\((\pi_{r,0},\psi)\). Whenever \(u\in U_j\), equality of
\(\lambda_{j,x'}\) and \(\lambda_{j,x}\) now implies
\((L_u)_*\lambda_{j,x}=\lambda_{j,x}\).

Define
\[
        I_x=\{u\in U:\ (L_u)_*\lambda_{j,x}=\lambda_{j,x}
                                 \text{ for every }j
                                 \text{ with }u\in U_j\}.
\]
By compatibility under normalized restriction, it suffices that
the equality hold for all sufficiently large \(j\). Thus \(I_x\)
is a subgroup, and it is closed since each \(U_j\) is clopen
in \(U\). The transformation rule gives
\[
             I_{T_s x}=\alpha_s I_x\qquad(s\in S).                \tag{8}
\]
Also \(x I_x\subset\operatorname{supp}\mu\) almost surely. In fact
the identity lies in the support of every \(\lambda_{j,x}\), so
each \(u\in I_x\cap U_j\) lies there too. We will use only this
support inclusion.

Here are measurability details for the subgroup argument. In the
product of the factor space of \(\psi\) and \(U\), the conditions
defining membership in \(I_x\) give a closed set, by continuity of
translation on probabilities on compact groups and clopenness of
the \(U_j\). Testing intersection with any compact ball in \(U\)
therefore gives a measurable event by compact projection. In
particular nontriviality is measurable by a countable family of
such tests. By (8), ergodicity and the positive measure conclusion,
\(I_x\ne\{1\}\) almost surely.

Write \(\mathfrak u\) for the vector space of strictly lower block
matrices in these blocks, and set
\[
                L_x=\operatorname{span}_{\mathbb Q_r}
                                     \{\log u:u\in I_x\}.
\]
The logarithm and exponential are the finite polynomials through
degree two, inverse to one another. The span is a measurable map
to the finite union of the Grassmannians over \(\mathbb Q_r\).
For example, the condition of dimension at least \(k\) is tested
by \(k\) elements in a common \(U_j\) with exterior product of
their logarithms of norm at least \(r^{-l}\), taking a countable
union over \(j,l\). These are again compact projection tests.
On the dimension \(k\) part one can include the closed condition
that the span lie in a prescribed closed set of the Grassmannian,
by continuity on independent tuples.

We claim
\[
                         I_x=\exp L_x\quad\text{a.s.}             \tag{9}
\]
First, for each point under consideration \(I_x\) contains the
exponential of a neighborhood of zero in \(L_x\). Take a basis
\(N_i\) of logarithms of elements of \(I_x\). It contains
\(\exp(zN_i)\) for \(z\in\mathbb Z_r\) by closure and integer
powers. The commutator of \(\exp(N_i),\exp(N_j)\) is
\(\exp([N_i,N_j])\), with central bracket, so all its
\(\mathbb Z_r\)-powers belong as well. In the product of
\(\exp(z_i N_i)\) the logarithm is
\(\sum z_i N_i+\tfrac12\sum_{i<j}z_i z_j[N_i,N_j]\), by direct
multiplication for these block matrices. For \(z_i\in2\mathbb Z_r\)
we may remove the central terms by the indicated powers. This
proves the neighborhood assertion, also for \(r=2\).

For fixed \(l\) the condition
\(\exp(L_x\cap\{\|N\|_r\le r^{-l}\})\subset I_x\) is measurable.
Indeed one can test every smaller compact open basis ball meeting
the subspace for intersection of its exponential image with the
closed subgroup. These events exhaust almost all points as
\(l\to\infty\). Use recurrence for \(T_r^{-1}\) to such an event
containing \(x\). Conjugation \(\alpha_r^{-n}\) on the Lie space
contracts every bounded set to zero. At arbitrarily late returns,
for any \(N\in L_x\), its transform belongs to the corresponding
small ball in \(L_{T_r^{-n}x}\) by (8). Transform back to get
\(\exp N\in I_x\). This proves (9).

## The resulting directions and contradiction

In the linear case \(L_x\) is a nonzero subspace of the
\(\beta\)-space. Equation (8) makes it invariant as a function of
\(x\) under every \(T_s\), since each local action on that space
is scalar. By ergodicity it is constant almost surely. Choose one
fixed nonzero \(\beta\) in it. Thus for typical \(x\), every group
element at \(r\) with lower block \(t\beta\) sends \(x\) into the
compact support. Choose an integral standard row \(w\) such that in
\(w g_r=(b,B)\) one has \(B\beta\ne0\), possible by invertibility.
Choose \(t\) to kill \(b+tB\beta\). The resulting point and all
its \(T_r^j\) iterates are in the support. The product of norms
of the row \(w\) there tends to zero, since its first coordinate
at \(r\) vanishes and the other two contract by \(r^{-j}\).
This contradicts the uniform product lower bound on a compact set.
It proves the linear assertion of the theorem.

In the affine case write the Lie coordinates as \((\beta,\gamma,z)\).
Almost surely \(L_x\) splits into the part in \((\beta,\gamma)\)
and the part in \(z\). Indeed the transformation for \(T_r^{-1}\)
multiplies the former by \(r^3\) and the latter by \(r^6\).
A subspace containing the \(z\)-axis already splits. Any subspace
meeting that axis trivially is a graph over its projection to the
first part, and its iterates under this transformation converge
to that projection. The distribution of the subspace is invariant
on the Grassmannian by (8), so almost every subspace recurs to
itself along a subsequence, by recurrence in a countable base.
This proves splitting.

If the \(z\)-axis occurs on a positive measure set, it occurs almost
surely by (8) and ergodicity. Then we have the pure translations of
statement 1 of [the local argument](Dec30BAAffine.md#a-local-statement)
with row \((1,0,0)\). Otherwise the projection of \(L_x\) to the
\(\beta\)-space is invariant under the whole action and hence is
fixed almost surely, since all the maps act by scalars on that
space. If it is zero, \(L_x\) lies in the \(\gamma\)-space, on which
all maps likewise act by scalars. Choose a fixed nonzero \(\gamma\)
there in the almost surely constant subspace. This gives statement
1 with row \((0,\gamma)\). In either translation case the local
statement implies compact linear support, contradicting positive
linear entropy by the linear result just proved.

In the remaining case choose a fixed nonzero \(\beta\) in the
common projection. For almost every \(x\) there is a row \(\gamma\)
with \((\beta,\gamma,0)\in L_x\). By (9) and the support inclusion,
exponentiating its multiples gives precisely the hypothesis of
statement 2 of the local argument, since \(\rho\le C\) on the support.
This puts \(\mu\) on the zero section against the hypothesis.
The affine assertion follows.

## Scope

Only the elementary local statements at the start of
[Dec30BAAffine](Dec30BAAffine.md) are used here. Their later
application to the original finite-place argument is separate.
The theorem above suffices in place of the finite-place input of
[Dec29FXAffineRigid](Dec29FXAffineRigid.md). The latter proof still
uses other facts, in particular the inert-prime argument for
excluding zero entropy at infinitely many places. These notes do
not construct a system of representatives for the three-cubes
problem.
