# An invariant third moment obstruction

This is an optional strengthening of the
[adelic density argument](Dec29FXAffineRigid.md). It is a paper proof.
The additional ingredient relative to the compact orbit approach of
[Dec30BAEntropy](Dec30BAEntropy.md) is the arithmetic homogeneous
orbit theorem [Einsiedler–Lindenstrauss, Theorem 5.6](https://arxiv.org/pdf/2307.04163#page=27)
(abbreviated EL). The bounded support argument in Dec30BAEntropy
does not need that theorem. We use the stronger input here to obtain
an explicit power in the tail estimate and the distribution of the
real affine lattice.

## Statement

Use a cofinite set \(\mathcal P\) of primes, and the spaces
\(X_S^0,X_S,Z_S,X^0,X,Z\) of the
[adelic argument](Dec29FXAffineRigid.md#the-adelic-spaces-and-a-zero-entropy-exclusion)
for finite \(S\subset\mathcal P\) and in the inverse limit.
For convenience write
\[
  R=\mathbb Z[1/S],\qquad V=S\cup\{\infty\},\qquad
  Q_V=\prod_{v\in V}\mathbb Q_v,\qquad
  P=\left\{(g,y)=\begin{pmatrix}g&0\\y&1\end{pmatrix}:
                     g\in\mathrm{SL}_3,\ y\text{ a row}\right\}.
\]
The linear space is \(\mathrm{SL}_3(R)\backslash\mathrm{SL}_3(Q_V)\)
and the affine space is \(P(R)\backslash P(Q_V)\). The action at \(s\)
is right multiplication by \(D_s^0=\operatorname{diag}(s^{-2},s,s)\)
in the \(s\)-component of the linear space. On the affine space it is
\[
                T_s(g,y)=(gD_s^0,s^{-4}yD_s^0).
\]
In representatives integral at the finite places, the real affine
lattice is \(\mathbb Z^3g_\infty+y_\infty\). Write \(\rho\) for its
distance to the origin in maximum norm. The real linear lattice,
the real affine lattice and \(\rho\) are unchanged by projection
to a smaller set of primes. The zero section means
\(y_v=Wg_v\) everywhere for one arithmetic row \(W\).

Let \(m_\infty\) be the invariant probability on the space of real
unimodular lattices. For \(d\ge1\), define a law \(M_d\) by choosing
\(\Lambda\) according to \(m_\infty\) and then choosing a uniform
point of exact order \(d\) on \(\mathbb R^3/\Lambda\) as the shift.
Thus \(M_1\) is the zero shift. Write \(M_{\rm torus}\) for the same
construction with the continuous Haar probability on the shift torus.

**Theorem.**

1. Every probability on \(X^0\) invariant under all \(D_s^0\),
   \(s\in\mathcal P\), has Haar probability as its projection to
   each finite linear space.
2. For every probability \(\nu\) on \(X\) invariant under all \(T_s\),
   the real affine lattice has distribution
   \[
          a_{\rm torus} M_{\rm torus}
            +\sum_{\substack{d\ge1\\p\mid d\Rightarrow p\notin\mathcal P}}
                    a_d M_d,\qquad
            a_1=\nu(Z).                                         \tag{1}
   \]
   The coefficients are nonnegative and sum to one. When
   \(\mathcal P\) contains every prime, only \(d=1\) occurs in
   the sum.
3. With an absolute \(c>0\), for every \(B\ge1\),
   \[
                \nu\{\rho>B\}\ \ge\
                    c(1-\nu(Z))B^{-3}.                          \tag{2}
   \]
   In particular a finite third moment of \(\rho\) forces support
   on the zero section.

The last section gives an application to families of cubic cosets
with an averaged height hypothesis.

## Unipotent invariance without a support hypothesis

Take a finite \(S\) with \(|S|\ge2\), and let \(\mu\) be an ergodic
probability for the full \(S\)-action on either the linear or affine
space, with positive entropy for \(T_p\) for some \(p\in S\).
On the linear space \(T_p\) here means right translation by \(D_p^0\).
Fix \(r\in S\setminus\{p\}\). We use
[the compact orbit argument through (9)](Dec30BAEntropy.md#a-subgroup-inside-the-support).
Up to that point no compactness of the support or bound on \(\rho\)
was needed. More explicitly, the entropy coding, the coefficient
in (3) there, the conditional returns and their matrix count use
positive entropy for \(p\), invariance and ergodicity. The compact
sets for visits come from compact exhaustion of a probability space.
The recurrence (6) there applies to this \(\mu\).

In the notation there, write \(U_j=U_{r,j}\), expanding compact open
subgroups exhausting the local lower group at \(r\), and write
\(\lambda_{j,x}\) for the conditional orbit probabilities in
coordinates \(u\mapsto xu\) on \(U_j\). The conclusions we need are
\[
 \begin{split}
 I_x&=\{u:(L_u)_*\lambda_{j,x}=\lambda_{j,x}
                              \text{ whenever }u\in U_j\}
             =\exp L_x\ne\{1\},\\
 I_{T_s x}&=\alpha_s I_x \qquad(s\in S)
 \end{split}                                                     \tag{3}
\]
almost surely. Here \(L_u\) is left translation, \(\alpha_s\) is the
transformation of right displacements under \(T_s\), and \(L_x\)
is a vector space of logarithms in the strictly lower block algebra.
In the linear case the coordinates are the two entries \(\beta\)
of the lower \(2\)-by-\(1\) block. In the affine case the Lie
coordinates are
\[
                  N=\begin{pmatrix}
                       0&0&0\\ \beta&0&0\\ z&\gamma&0
                     \end{pmatrix}.
\]
The elementary recurrence on the Grassmannian at the end of
Dec30BAEntropy splits \(L_x\) into the part in \((\beta,\gamma)\)
and the part in \(z\), independently of any support bounds.

In the linear case \(L_x\) is fixed almost surely by ergodicity,
since \(\alpha_s\) acts by scalars on this space. Write \(I\)
for the resulting fixed group. It is abelian, so the conditional
probabilities on \(U_j\) are right invariant under \(I\cap U_j\)
as well. Integrating and using the exhaustion proves \(\mu\)
is invariant under \(I\).

### Removing the affine unit rotations

In the affine case we explain how to get an actual invariant
unipotent group on an extension. Use the group \(K\) and proper
product map of [the finite-place argument](Dec29FXAffineFinite.md#the-compact-unit-factors).
Thus \(K\) is trivial at infinity with factors
\(\Delta_\alpha=\operatorname{diag}(\alpha^{-1}I_3,\alpha^3)\)
for \(\alpha\in\mathbb Z_s^\times\) at each \(s\in S\). The map is
\[
   (x,k)\longmapsto xk\in
   Y=X_S K\subset
        \Gamma\backslash\mathrm{SL}_4(Q_V),\qquad
        \Gamma=\mathrm{SL}_4(R).
\]
The image \(Y\) is closed. The real affine lattice is well defined
on \(Y\) using the \(X_S\)-part. Indeed ambiguity of the unit factors
is multiplication by cube roots of unity at the finite places, which
does not affect integrality of a local row. This real projection
intertwines right real affine actions. Membership in \(Z_S K\)
is likewise unambiguous.

Use the measure \(\mu\) times Haar probability on \(K\). Lift \(T_s\)
by multiplication of the unit coordinates by \(\Delta_s^{-1}\)
at the finite places other than \(s\), leaving the \(s\)-coordinate
alone. The action on \(Y\) is then right multiplication by \(a_s\),
equal to \(\Delta_s\operatorname{diag}(D_s^0,1)\) at \(s,\infty\)
and identity elsewhere. The lifted product probability is invariant.
Choose a typical ergodic component \(\widetilde\mu\) for these
commuting transformations. It projects to \(\mu\), by ergodicity
of \(\mu\).

For clarity, the conditional probabilities on the compact orbits
at \(r\) pass to these components. On the product space the orbits
are \(x U_j\times\{k\}\). A measurable map to the ergodic
decomposition factor is almost surely invariant under the lifted
\(T_r\). On a conull set it takes the same value at any pair
\((x,k),(xu,k)\) in this set with \(u\in\bigcup U_j\).
Indeed the backward iterates have identical compact coordinates
and contracting relative displacement. Use simultaneous visits
to a common Lusin compact set on which the factor map is continuous,
as in [the proof of (4)](Dec30BAEntropy.md#a-factor-constant-on-the-other-expanding-orbits).
Thus the ergodic decomposition factor is contained modulo null
sets in each compact orbit sigma algebra. By nested disintegration,
the conditional orbit probabilities in almost every component
are the original ones, simultaneously at all \(j\).

Give a right displacement at \(r\) on the product space the action
\((x,k)u=(x k u k^{-1},k)\). This intertwines with the right action
on \(Y\). Conjugation by \(k\) preserves \(U_j\). In these
coordinates the conditional probabilities are the images of
\(\lambda_{j,x}\) under \(u\mapsto k^{-1}u k\), and the stabilizer
in (3) becomes
\[
                          \widetilde I_{x,k}=k^{-1} I_x k .
\]
For \(s\ne r\) the unit rotation cancels the action of \(\alpha_s\)
on the local group at \(r\). For \(s=r\), \(\alpha_r\) acts on the
two Lie parts by the separate scalars \(r^{-3}\) and \(r^{-6}\).
By the splitting just recalled, \(\widetilde I_{x,k}\) is therefore
an invariant function of the pair. It is a fixed nontrivial group
\(I\) almost surely in \(\widetilde\mu\). It is a Zariski-connected
unipotent subgroup at \(r\), being the exponential of a linear
space in these polynomial coordinates. It is normalized by every
\(a_s\).

We need right invariance of the conditional measures. For a typical
pair and each \(j\), write \(\lambda\) for its conditional measure
in these new coordinates. At \(\lambda\)-almost every \(v\in U_j\)
the pair displaced by \(v\) has the same fixed stabilizer \(I\).
On the other hand, the stabilizer there is \(v^{-1} I v\), by
changing orbit coordinates by left multiplication by \(v^{-1}\)
at every sufficiently large compact stage. Hence \(\lambda\)
is supported on the normalizer of \(I\) in \(U_j\). The compact
group \(J=I\cap U_j\) acts by left invariance on \(\lambda\)
and is normalized by that support. For \(i\in J\) and any
continuous function \(f\), writing \(m_J\) for Haar probability,
\[
 \int f(v i)\,d\lambda(v)
  =\iint f(h v i)\,dm_J(h)d\lambda(v)
  =\iint f(h v)\,dm_J(h)d\lambda(v)
  =\int f(v)\,d\lambda(v).
\]
The middle equality absorbs \(v i v^{-1}\in J\) on the right of
\(h\). Thus \(\widetilde\mu\) is invariant under the right action
of \(I\) by integration and exhaustion. Its image on \(Y\) is
\(\langle a_s\rangle\)-ergodic and \(I\)-invariant.

## The arithmetic orbit theorem and linear groups

In the linear case put \(A=\langle D_s^0:s\in S\rangle\)
and \(\Gamma=\mathrm{SL}_3(R)\), and in the affine extension put
\(A=\langle a_s:s\in S\rangle\), with the above \(\Gamma\).
These are diagonalizable class-\(A'\) actions. At every finite
place the diagonal entries are powers of that prime, and the
real entries are positive. The ambient groups are connected
rational special linear groups, and the lattices are their
diagonal \(S\)-arithmetic lattices including the real place.
The measures just obtained are invariant and ergodic for the
group generated by \(A\) and \(I\), since they are already ergodic
for \(A\).

Apply [EL Theorem 5.6](https://arxiv.org/pdf/2307.04163#page=27)
with \(H_u=I\). We use exactly the following conclusions. For a
typical \(\Gamma h\) there is a connected rational algebraic
subgroup \(L\) and an open finite-index subgroup
\(L'\subset L(Q_V)\) such that
\[
          I\subset h^{-1} L' h,\qquad
                A\text{ normalizes } h^{-1} L' h.                \tag{4}
\]
The \(I\)-ergodic component is the normalized invariant measure
on the closed orbit \(\Gamma L' h\). In particular this orbit
lies in the support, and the component is invariant by right
multiplication by \(h^{-1} L' h\). A change of representative
conjugates \(L,L'\) by an arithmetic matrix, retaining these
properties. Use \(h=g\) or \(h=(g,y)k\), respectively, with
the finite representatives of \(g,y\) integral. All subsequent
claims can be made on a common conull set.

For these typical points, no proper nonzero rational row subspace
is preserved locally at \(r\) by \(g_r D^0_{r,r} g_r^{-1}\).
Indeed a rational row spanning an invariant line becomes an
eigenrow after multiplication by \(g_r\). In the case of a plane
use its rational annihilator column multiplied by \(g_r^{-1}\).
One choice of time sign gives exponential contraction at \(r\)
while the other places stay fixed. Clearing denominators contradicts
[(6) of the compact orbit proof](Dec30BAEntropy.md#the-matrix-count-contradicts-5).
In the affine extension the linear blocks are those of the
original measure up to local central units, which do not affect
the assertion.

### A Lie algebra calculation

We give the linear calculation in a form useful in both cases.
Suppose a rational Lie subalgebra
\(\mathfrak h\subset\mathfrak{sl}_3(\mathbb Q)\) is normalized
locally at \(r\) by \(g_r D^0_{r,r}g_r^{-1}\), and after conjugation
by \(g_r^{-1}\) on the left and \(g_r\) on the right contains a
nonzero off-diagonal block for the splitting \(1+2\).
The hypothesis here is that some element is nonzero and supported
in a single off-diagonal block. Then
\[
                           \mathfrak h=\mathfrak{sl}_3.           \tag{5}
\]
We provide details to avoid any reductivity assumption about
the projected group.

The trace form \(\operatorname{tr}(XY)\) on \(\mathfrak h\) is
nondegenerate. Otherwise its radical \(\mathfrak t\) is a
nonzero rational ideal preserved by the normalizer. Each
\(X\in\mathfrak t\) has \(\operatorname{tr} X=\operatorname{tr}(X^2)=0\),
so its characteristic polynomial is \(T^3-\det X\). If all these
matrices are singular they are nilpotent. They have a common
nonzero fixed row, meaning a row killed by all of them, by Engel's
theorem. The space of such rows is rational, nonzero, proper and
preserved locally, which is impossible.

If instead some \(X\in\mathfrak t\) is invertible, diagonalize it
over an algebraic closure. Its three eigenvalues are distinct and
nonzero, and their six ordered nontrivial differences are all
distinct. Equality of two different such differences would put one
eigenvalue at the midpoint of the other two and thus at zero by
trace zero. The bracket with \(X\) therefore decomposes
\(\mathfrak h\) into a diagonal part and individual off-diagonal
matrix units. Every such unit occurring lies in the radical since
its bracket with \(X\) is a nonzero multiple of itself. Opposite
units cannot both occur by their trace pairing, and a directed
three-cycle of units would give opposite units by taking brackets.
After permutation the algebra is triangular. Its derived algebra
is nonzero, since otherwise all of \(\mathfrak h\) would centralize
the regular semisimple \(X\), incompatible with its nonzero local
nilpotent element. The derived algebra is now strictly triangular,
so its common fixed rows again form a proper nonzero rational
space preserved locally. The dimension of the common kernel is
unchanged under scalar extension. This proves nondegeneracy.

In the indicated local coordinates the Lie algebra splits into a
block diagonal part and the two off-diagonal spaces by the distinct
weights of the diagonal conjugation. The upper and lower spaces
pair perfectly by the trace form and pair with nothing else, so
have equal positive dimensions. If both dimensions are one, write
the upper generator as a row \(u\) and the lower as a column \(v\)
in the last two coordinates. Since \(uv\ne0\), the line of \(v\)
and the kernel of \(u\) are complementary. The block diagonal
part preserves both lines by the bracket relations, hence is
diagonal in that basis. The derived algebra is then the
\(\mathfrak{sl}_2\) generated by the two off-diagonal directions
and their bracket, acting on the first coordinate and the line
of \(v\). Its fixed rows once again yield a forbidden rational
space. Hence the two spaces each have dimension two. Their brackets
and the spaces themselves span \(\mathfrak{sl}_3\), giving (5).

In the linear case (4) gives exactly the hypotheses of (5) for
\(\mathfrak h=\operatorname{Lie}(L)\), since \(L'\) is open and
\(I\) has a lower direction. Thus \(L=\mathrm{SL}_3\), and in fact
\(L'=\mathrm{SL}_3(Q_V)\). Every finite-index subgroup contains
each elementary one-parameter subgroup at each place, since the
additive fields are divisible and have no proper subgroup of finite
index. The elementary matrices generate the group. Thus the
component and hence the original linear measure equal the invariant
probability, denoted \(m_S\).

We have proved that each finite linear ergodic probability with
positive \(p\)-entropy is Haar, without any compact support restriction.

## Passing to the adelic linear measure

First, the Haar probabilities on the finite spaces are compatible
under projection. Indeed the projection to a smaller set intertwines
the whole right action of the group on that smaller set, so this
follows by uniqueness. Moreover \(m_S\) has a finite partition
of maximal possible rate for its number of atoms. Take the label
\(\iota\) of [the compact orbit proof](Dec30BAEntropy.md#the-expanding-groups)
at \(p\), with \(D=[U_{p,0}:U_{p,-1}]>1\) labels. Under Haar measure
the conditional probabilities on \(U_{p,0}\)-orbits are Haar, by
invariance and disintegration. Thus
\[
                  H_{m_S}(\iota\mid\mathcal H_{p,0})=\log D .
\]
The past labels at negative times are all measurable with respect
to \(\mathcal H_{p,0}\), since \(\iota\) is measurable with respect
to \(\mathcal H_{p,-1}\) and \(T_p^j\mathcal H_{p,-1}
=\mathcal H_{p,j-1}\) for \(j\ge1\). By the entropy chain rule each
new letter conditioned on its predecessors therefore costs at least
\(\log D\), hence exactly \(\log D\). The partition rate is \(\log D\).

Let \(\sigma\) be an invariant probability on \(X^0\). Fix \(p\) and
exhaust \(\mathcal P\) by finite \(S\) of size at least two containing
\(p\). On each such space ergodic decomposition for the whole
\(S\)-action gives
\[
                \sigma_S=c_S m_S+(1-c_S)\sigma_S^{(0)},
              \qquad h_{\sigma_S^{(0)}}(T_p)=0 ,                 \tag{6}
\]
where a zero-weight part can be omitted. Indeed the components with
positive \(p\)-entropy are Haar by (5), and the mixture of zero-rate
components has zero rate by the conditional block argument in
[Dec30BAEntropy](Dec30BAEntropy.md#spaces-and-conclusions) for each
finite partition. To separate the components measurably, it suffices
to use a countable family of finite partitions from an algebra
generating the Borel sets, by conditional entropy approximation.

The weight \(c_S\) is unique in (6), since the rate of the specified
label is \(c_S\log D\). For a mixture of two invariant probabilities
the block entropy differs from the weighted average by at most
\(\log 2\). A zero-entropy measure projects to a zero-entropy measure
for the intertwining transformation, so projecting (6) shows that
\(c_S\) is constant along the exhaustion. If it were less than one,
the remaining probabilities would be compatible and would give
an invariant probability on \(X^0\) by the inverse limit construction.
Its \(p\)-entropy would be zero because the finite projections
generate the Borel sets. This contradicts the
[adelic zero entropy exclusion](Dec29FXAffineRigid.md#the-adelic-spaces-and-a-zero-entropy-exclusion),
which also admits the [elementary prime count](Dec30BAInert.md)
and [block information estimate](Dec30BAAffine.md#an-elementary-information-bound-for-the-adelic-step).
This proves assertion 1.

For the affine adelic measure \(\nu\), fix a finite \(S\) with at
least two places and \(p\in S\). Its linear projection is now
\(m_S\). In almost every ergodic component \(\mu\) of \(\nu_S\)
for the \(S\)-action, the label just used still has rate \(\log D\)
on the linear projection. Indeed the rate of the mixture is at most
the average of the rates by the conditional block argument, and
each rate is at most \(\log D\). Thus the projection of each such
component is itself \(m_S\) by the finite linear result. In
particular \(\mu\) satisfies the positive entropy hypothesis needed
for the affine extension and (4).

## The affine homogeneous components

Take such an affine \(\mu\) and a typical component in the unit
extension as above. Use (4) and the inclusion of the resulting
closed orbits in \(Y\). The group \(L\) is contained in \(P\).
Indeed let a real element of \(L'\) near the identity, with identity
finite components, act on the left of \(h\). The result represents
a point of \(Y\). At every finite place the last column of the
product is a unit multiple of \(e_4\). Consequently the arithmetic
matrix identifying the product with a representative in \(P(Q_V)K\)
sends \(e_4\) to a rational multiple of \(e_4\), an \(S\)-unit with
norm one at each prime of \(S\). It is therefore \(\pm1\), and the
real sign is positive locally. This says the real elements near
the identity fix \(e_4\). Since \(L\) is connected and \(L'\) open,
the algebraic group fixes \(e_4\), giving the claim. Here we use
the usual characteristic-zero fact that a connected algebraic
group with Lie algebra contained in a stabilizer lies in that
stabilizer, by the dimension of the intersection.

Its intersection with the translation group is a rational vector
space of rows. This uses that a characteristic-zero algebraic
subgroup of a vector group is a subspace, also seen by taking
integer multiples and polynomial closure. By (4) the space at \(r\)
is preserved by \(g_r D^0_{r,r}g_r^{-1}\) up to scalar, using
Lie algebras and openness of \(L'\). The rational subspace exclusion
therefore gives either all translations or the trivial intersection.

In the first case \(L'\) contains all real translations with identity
finite components, by openness and connectedness. So does \(h^{-1}L'h\).
The real affine lattice law of the homogeneous component is invariant
under every real translation. Conditional on its real linear
lattice, the shift is Haar on the torus. Indeed one can disintegrate
first for a countable dense group of translations and extend
invariance by continuity.

In the second case the image \(\mathfrak h\) of the rational Lie
algebra under linear projection satisfies the hypotheses of (5).
The linear part of \(I\) has a nonzero lower direction, since
conjugating a pure translation by \(h\) keeps it a pure translation.
Normalization on the linear blocks at \(r\) follows from (4).
Thus \(\operatorname{Lie}(L)\) is the graph of a rational map
\(f:\mathfrak{sl}_3\to\mathbb Q^3\) with
\[
                     f([B,C])=f(B)C-f(C)B .
\]
It has the form \(f(B)=-wB\) for a unique rational row \(w\).
Indeed put \(H=\operatorname{diag}(1,3,-4)\),
\(w=-f(H)H^{-1}\). Subtract this proposed solution. The remainder
\(f_1\) kills \(H\) and satisfies
\(f_1([H,C])=-f_1(C)H\). No difference of diagonal entries of
\(H\), including zero, is a negative diagonal entry of \(H\).
So \(f_1=0\) on an eigenbasis of the bracket with \(H\).
This is also the [affine graph calculation](Dec29FXAffineCocycle.lean).

The group \(L\) therefore fixes the row \((w,1)\), and by dimension
equals the graph
\[
                  \{(B,w-wB):B\in\mathrm{SL}_3\}.
\]
Its Lie algebra has no other fixed rows up to scalar. By (4) the
row \((w,1)h_v\) is a common eigenrow for all \(a_{s,v}\) at
each place \(v\). Its last coordinate is nonzero. At infinity and
at every finite \(v\) one can choose a generator with last diagonal
entry different from all the first three. Hence
\[
                         y_v=-w g_v \qquad(v\in V).             \tag{7}
\]
This relation holds at every representative \(\ell h\) of the
component for \(\ell\in L'\), after removing the same unit factor.
The group \(L'\) contains all real graph elements with identity
finite components by openness and real connectedness. On conjugating
by \(h\) as in (4) they give all right real linear actions, by (7).
The real affine lattice law of this component is consequently
invariant under right \(\mathrm{SL}_3(\mathbb R)\).

To identify the shift order, put
\[
                    d=\min\{k\ge1:k w\in R^3\}.
\]
It has no prime factor in \(S\). Changing a representative on
the left by \((M,b)\in P(R)\) sends the common row \(-w\) in
(7) to \((b-w)M^{-1}\). This preserves its order modulo \(R^3\).
With finite components made integral, the row is integral at all
places of \(S\), so the same \(d\) is its order modulo
\(\mathbb Z^3\) at infinity. Thus the real shifts throughout this
component have exact order \(d\). The component is on \(Z_S K\)
precisely for \(d=1\).

### The torsion laws and the mixture

Right \(\mathrm{SL}_3(\mathbb R)\) acts transitively on unimodular
real lattices with a shift of exact order \(d\). In a basis of the
lattice this follows from transitivity of \(\mathrm{SL}_3(\mathbb Z)\)
on primitive rows modulo \(d\). Here primitive means that the three
coordinates together with \(d\) have greatest common divisor one.
For a direct proof, choose integer lifts of the first two coordinates
with first lift nonzero. At primes dividing their common divisor
and also \(d\), the last coordinate is already a unit. At the
other primes dividing that common divisor choose the final lift
to be nonzero modulo the prime by adding a multiple of \(d\) and
using the Chinese remainder theorem. This produces a primitive
integer row, which can be completed to a unimodular basis.
The case \(d=1\) also follows directly. Thus the real invariant
probability on this orbit is unique, and equals \(M_d\) since
choosing the uniform primitive residue over the Haar linear lattice
is invariant.

For each ergodic component \(\mu\) of the original finite affine
projection under discussion, the whole real linear marginal is
\(m_\infty\) by its linear Haar projection. The unit extension
gives the same real affine law. In the homogeneous decomposition
there the part on shifts of each finite exact order is a multiple
of \(M_d\) by the graph case. Components with real translation
invariance give no mass to torsion shifts, by the nonatomic
conditional Haar measure on each torus. After subtracting all
the torsion laws, the remaining linear marginal is still a
multiple of \(m_\infty\), and its real shifts are conditionally
Haar. Therefore the remainder is that multiple of \(M_{\rm torus}\).
These conclusions pass to the mixture over \(\mu\). In particular
the real zero shift has exactly the mass of \(Z_S\), since \(Z_S\)
always gives zero shift and all the components with real zero
shift of positive mass came from \(d=1\).

The real law is the same at every finite stage. Its weight on
each exact order is determined by that law, so orders divisible by
any prime of \(\mathcal P\) have weight zero by taking a stage
containing that prime. The zero sections pulled back from the finite
stages decrease to \(Z\) along an exhaustion. This proves (1).

## Uniform tail over the torsion orders

Let \(B\ge1\) and let \(E_B\) consist of real unimodular lattices
\(\Lambda\) with a nonzero dual column \(c\) of Euclidean length
less than \(1/(8B)\). Take \(c\) primitive, dividing it in the
dual lattice if needed. For a shift \(y\), if the distance of
\(yc\) to the integers is at least \(1/4\), then every
\(z\in\Lambda+y\) satisfies
\[
         \tfrac14\le |zc|
                     \le\sqrt3\,\|z\|_\infty\|c\|_2,\qquad
                                \|z\|_\infty>B .
\]
Under the continuous Haar shift the displayed distance condition
has probability \(1/2\). Under \(M_d\) with \(d\ge2\) it has
probability at least \(1/12\), uniformly in the lattice and \(d\).
Indeed in an adapted basis \(yc\bmod1\) is the first coordinate
of a uniform primitive row modulo \(d\), divided by \(d\). There
are at least \(\lfloor d/2\rfloor\ge d/3\) possible first entries
in the closed interval \([d/4,3d/4]\). For each, require just that
the other two entries together with \(d\) have greatest common
divisor one. This leaves at least
\[
             d^2\prod_{p\mid d}(1-p^{-2})\ge d^2/4
\]
pairs, by the union bound and \(\sum_{j\ge2}j^{-2}\le3/4\).
There are at most \(d^3\) primitive rows in total. This proves the
uniform probability assertion.

It remains to give the lower bound \(m_\infty(E_B)\gg B^{-3}\).
Here is a direct real volume argument. Duality preserves the Haar
law by the inverse transpose automorphism. Work with the dual
lattice written in row coordinates. For small \(\delta>0\)
consider the matrices
\[
       g=\begin{pmatrix}1&0\\u&I_2\end{pmatrix}
         \begin{pmatrix}t&0\\0&t^{-1/2}D\end{pmatrix} k(\omega),
       \quad \delta/2<t<\delta ,
\]
where \(u\) is in a fixed bounded open box in \(\mathbb R^2\),
\(D\) in a fixed relatively compact open set of
\(\mathrm{SL}_2(\mathbb R)\), and \(k(\omega)\in\mathrm{SO}(3)\)
is a smooth choice with first row \(\omega\) on a small open
spherical cap containing no antipodal pair. These are coordinates
on a patch of \(\mathrm{SL}_3(\mathbb R)\), by taking the length
and direction of the first row and then multiplying by
\(k(\omega)^{-1}\). Haar volume there is a constant times
\[
                   t^3\,du\,\frac{dt}{t}\,dD\,d\omega ,
\]
where \(dD\) denotes Haar measure and \(d\omega\) surface measure.
In fact the subgroup of the first two factors acts on each fiber
of the direction map by left multiplication. Its diagonal blocks
act on \(u\) with determinant \(t^{-3}\), giving the displayed
left Haar density on the fiber. Right rotations make the remaining
direction density rotation invariant. Equivalently the density
along a fixed relatively compact cap is positive and smooth, which
already suffices. The patch volume is therefore \(\gg\delta^3\).

The projection of this patch to the arithmetic quotient has
bounded multiplicity independently of \(\delta\). The first row
is primitive and short. Every integral row combination using the
last two rows nontrivially has orthogonal projection off the first
of length \(\gg t^{-1/2}\), by the bounds on \(D^{-1}\). Thus an
integral change of basis between matrices in the patch must fix
the first row up to sign when \(\delta\) is sufficiently small,
and the cap fixes the sign. Now \(t,\omega\) coincide. The change
of basis has bottom right block \(H\in\mathrm{SL}_2(\mathbb Z)\)
with \(D'=HD\), giving boundedly many \(H\). Its remaining lower
column is \(u'-Hu\), an integral vector with bounded entries.
This proves the multiplicity bound. Taking \(\delta=c_0/B\)
with \(0<c_0\le1/8\) a sufficiently small absolute constant
proves the required lower bound. Combining with (1) proves (2).
Integrating \(3B^2\nu\{\rho>B\}\) shows the third moment diverges
if \(\nu(Z)<1\).

## Averaged cubic representatives

Let \(n\ne0\). Use the coherent local systems, cosets
\(\mathcal C(q)\), minimum \(M(q)\), and shortest nonzero
difference \(\lambda(q)\) of
[Dec29FXAffineRigid](Dec29FXAffineRigid.md). Take a cofinite
\(\mathcal P\) outside \(3n\). The systems may vary with the
index \(i\). For any probabilities \(\pi_i\) asymptotically invariant
in total variation under multiplication by \(s^3\) for each fixed
\(s\in\mathcal P\), suppose
\[
                  \sup_i\mathbb E_{\pi_i}
                            \frac{M(q)^3}{q^4}<\infty.            \tag{8}
\]
Then for every \(\epsilon>0\),
\[
         \pi_i\{\min(M(q),\lambda(q))\ge
                                 \epsilon q^{4/3}\}\longrightarrow0 . \tag{9}
\]
Indeed push \(\pi_i\) to the affine space using the exact action
identity (9) of the adelic argument. There
\(\rho^3=D(q)M(q)^3/q^4\) with \(1\le D(q)\ll_n1\). Every
subsequential vague limit is invariant and has finite third
moment, by testing continuous compactly supported minorants of
\(\rho^3\). It is therefore zero or supported on \(Z\). The event
in (9) maps into the compact set where \(\rho\) and the underlying
linear minimum are both at least \(\epsilon\). This set misses
\(Z\), proving (9).

There is a slightly weaker sufficient hypothesis. One may replace
(8) by
\[
    \liminf_{B\to\infty}
      \frac{1}{\log B}\,
       \limsup_{i\to\infty}
       \mathbb E_{\pi_i}\min\!\left(B^3,\frac{M(q)^3}{q^4}\right)
                  =0 .                                          \tag{10}
\]
Indeed a vague limit of mass \(a\) with mass \(b<a\) on \(Z\)
has truncated \(\rho^3\) integral at least
\(3c(a-b)\log B\) by (2) after normalization. The truncated
integral is bounded by the liminf of the corresponding integrals
along its subsequence by compactly supported testing. The factor
\(D(q)\ll_n1\) still only costs a fixed multiplicative constant.
This contradicts (10).

If the normalized shortest differences are tight away from zero,
(9) gives \(M(q)/q^{4/3}\to0\) in probability. No pointwise upper
bound for the representatives is required for (9). The theorem
does not furnish (8), (10) or tightness for a prescribed system.
In particular it does not extend an averaged height bound to
the one-prime window input of [Dec30LCAffine](Dec30LCAffine.md).
