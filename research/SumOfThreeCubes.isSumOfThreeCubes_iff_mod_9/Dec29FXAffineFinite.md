# Bounded affine minima and entropy at finitely many places

This note supplies the finite-place step of
[an adelic density theorem](Dec29FXAffineRigid.md). It uses the
[Einsiedler–Lindenstrauss preprint on torus actions and unipotent recurrence](https://arxiv.org/pdf/2307.04163)
(abbreviated EL), specifically Theorems 4.3 and 5.6 and the entropy
identities and invariance lemmas there. It also uses
[the compact-support zero entropy lemma for linear lattices](Dec29FXRigid.md).
All proofs here are on paper.

Let \(S\) be a finite set of at least two primes,
\(R=\mathbb Z[1/S]\), and
\(Q_V=\mathbb R\times\prod_{s\in S}\mathbb Q_s\).
Use the group
\[
 P=\left\{(g,y)=\begin{pmatrix}g&0\\y&1\end{pmatrix}:
                         g\in\mathrm{SL}_3,\quad y\text{ a row}\right\}.
\]
On \(X_S=P(R)\backslash P(Q_V)\) write
\[
 \mathcal L(g,y)=\{z g_\infty+y_\infty:z\in R^3,\
                   z g_s+y_s\in\mathbb Z_s^3\ (s\in S)\},\quad
 \rho(g,y)=\min_{u\in\mathcal L(g,y)}\|u\|_\infty.
\]
The norm is the maximum norm. These are an affine real lattice of
covolume one and its distance to the origin. The linear projection
to \(X_S^0=\mathrm{SL}_3(R)\backslash\mathrm{SL}_3(Q_V)\) forgets
\(y\), and the zero section \(Z_S\subset X_S\) means
\(y_v=-w g_v\) at every place for a **single** \(w\in R^3\).
Membership implies \(\rho=0\); the converse need not hold.

For clarity, integral representatives at all finite places always
exist. The module of \(z\) with \(z g_s\) integral at those places is
a rational lattice between \(m\mathbb Z^3\) and \(m^{-1}\mathbb Z^3\)
for some \(S\)-unit integer \(m\), with the indicated local modules
as completions by the Chinese remainder theorem. Its determinant in
absolute value is 1 by the local determinants and integrality outside
\(S\). Use a positive basis and choose a rational translation by the
same approximation. The remaining left ambiguity is \(P(\mathbb Z)\).
Thus \(\mathcal L\) is continuous, as are \(\rho\) and the real linear
lattice. The projection to the real linear lattice is proper by
compactness of the finite integral groups and of the translation
torus in bounded real bases. The zero section is closed.

Define commuting transformations \(T_s\) for \(s\in S\) by
\[
 \Delta_s=\operatorname{diag}(s^{-1},s^{-1},s^{-1},s^3)
 \quad\text{at every place},\qquad
 D_s^0=\operatorname{diag}(s^{-2},s,s)
 \quad\text{at }s,\ \text{identity elsewhere},
\]
\[
 D_s=\operatorname{diag}(D_s^0,1),\qquad
 T_s(h)=\Delta_s^{-1}h\,\Delta_sD_s.
\]
Here the left factor normalizes \(P(R)\). On the linear projection
the action is right translation by \(D_s^0\).

**Finite-place theorem.** Suppose a probability on \(X_S\) is
invariant under all \(T_s\), is supported on \(\rho\le C\) for a
fixed finite \(C\), and gives zero mass to \(Z_S\). Every \(T_p\)
then has zero entropy on the linear projection.

## The compact unit factors

Suppose the contrary and take an ergodic component for the whole
action with positive entropy on the linear projection for some \(p\).
This reduction uses the entropy decomposition argument in
[the proof of (8) for linear lattices](Dec29FXRigid.md), applied to a
finite partition pulled back from the linear factor. Denote the
resulting ergodic probability by \(\mu\).

Inside
\(\mathcal Y=\mathrm{SL}_4(R)\backslash\mathrm{SL}_4(Q_V)\)
use the subset \(Y=X_S K\), with
\[
       K=\prod_{s\in S}\{\Delta_\alpha:\alpha\in\mathbb Z_s^\times\}
\]
at the finite places and identity at infinity. Here \(\Delta_\alpha\)
uses the same diagonal formula as above. The embedding of \(X_S\)
is closed and proper. Indeed if \(\gamma_i h_i\) converge for
\(h_i\in P(Q_V)\) and \(\gamma_i\in\mathrm{SL}_4(R)\), their last
columns are \(\gamma_i e_4\) in the discrete diagonal copy of \(R^4\),
so are eventually constant, and the left ambiguity then lies in
\(P(R)\). By compactness the product map \(X_S\times K\to Y\)
is proper. It is finite-to-one. In an equality of two such products
the rational matrix relating them fixes \(e_4\) at infinity, hence
everywhere; the corresponding local units in \(K\) must then have
equal cubes. In particular \(\rho\) is well defined using the \(X_S\)
part, and so are the real linear lattice and membership in \(Z_S\).
Indeed the residual ambiguity acts by central integral matrices of
\(\mathrm{SL}_3\) at the finite places.

For \(s\in S\), let \(a_s\) be \(\Delta_s D_s\) at \(s,\infty\)
and the identity elsewhere. Right multiplication by \(a_s\) on
\(Y\) is a factor of \(T_s\) on \(X_S\) times a rotation on \(K\)
that multiplies by \(\Delta_s^{-1}\) at every finite place other
than \(s\). This removal of the other unit factors is important for
the class-\(A'\) condition in EL. In fact \(A=\langle a_s:s\in S\rangle\)
has positive real diagonal entries and at each finite place \(s\)
its entries are powers of \(s\).

Take an ergodic component of \(\mu\) times Haar on \(K\) that still
projects to \(\mu\), possible by ergodicity of \(\mu\). Its projection
\(\nu\) to \(Y\) is \(A\)-ergodic and has positive entropy for \(a_p\):
a uniformly finite-to-one factor preserves entropy, since the
conditional entropy of every block of a finite partition over the
whole factor is bounded by the logarithm of the fiber bound. We
have
\[
 \operatorname{supp}\nu\subset Y\cap\{\rho\le C\},
 \qquad \nu(Z_S K)=0.                                                \tag{1}
\]

## Tempered bounds for a typical point

Choose \(r\in S\) different from \(p\). For almost every point
in \(Y\) we may write a representative \(h=(g,y)k\) as above.
For either sign, at times \(m\to\infty\) along the linear projection
\(g(D_r^0)^{\pm m}\), all nonzero rows \(w\in R^3\) satisfy
\[
          \prod_{v\in V}\|w g_v(D^0_{r,v})^{\pm m}\|_v
                                             \ \ge\ e^{-o(m)}.       \tag{2}
\]
The same bound holds for columns with the inverse matrices, and for
the second exterior powers of these actions. Here \(V=S\cup\{\infty\}\);
the bounds are uniform in the nonzero row or column. To prove this,
first use compact exhaustion and the pointwise ergodic theorem for
the linear projection of \(\mu\). Almost every point has forward
visits to one compact set of positive limiting frequency, and
likewise backward, since the conditional expectations of an
increasing exhaustion tend to 1. Successive times of these visits
differ by \(o(m)\) relative to time \(m\). On the compact set the
product formula gives a uniform lower bound for all these products,
using bounded representatives. The logarithmic loss per step is
bounded. This proves (2), which passes to \(Y\) since the ambiguous
local factors are central units. One may replace the upper block of
\(h\) by \(g\) in all local conjugations on linear matrices.

In particular no rational line or plane in the row space is
preserved locally at \(r\) by \(g_rD_{r,r}^0g_r^{-1}\).
Otherwise its rational exterior generator, cleared of denominators
and transformed by \(g_r\), would have eigenweight \(-2\) or \(1\)
on a line, and \(-1\) or \(2\) on a plane. A choice of sign in (2)
would give exponential decay. We use this conclusion for each fixed
typical point, simultaneously for every rational subspace.

## Positive entropy forces unipotent invariance

Use EL's convention that an unstable subgroup is expanded by
conjugation. Take \(a=a_p^{-1}\) and \(b=a_r^{-1}\).
At \(p\), \(a\) is
\(\operatorname{diag}(p^3,1,1,p^{-3})\); the whole expanding
group \(U\) there is the lower unipotent block group of type
\(1+2+1\). Its weights are positive multiples of a single weight on
\(A\), so it is a coarse Lyapunov group. At the real place \(a\)
expands the upper right column group \(W\). This too is one coarse
group, distinct because \(A\) has at least two generators.
There are no other expanding directions. The real \(W\)-leaf
measures are trivial on \(Y\). For a displacement supported only
at infinity to remain in \(Y\), its new last column must agree with
a rational image of an adelic multiple of \(e_4\). At the finite
places this forces the rational image to be proportional to \(e_4\),
so the real displacement is trivial. Equivalently the local plaques
in \(Y\) meet each such real leaf only at its base point.
By [EL (2.6)](https://arxiv.org/pdf/2307.04163#page=11),
\(\alpha=h_\nu(a,U)=h_\nu(a)>0\). Entropy is finite, as also follows
from the entropy bound by the sum of expanding logarithmic weights
with multiplicities.

For \(b\), take \(V_b\) to be its full expanding group, the product
of the corresponding \(r\)-adic group and \(W\). The group \(U\)
centralizes \(V_b\) and \(b\). Apply
[EL Theorem 4.3](https://arxiv.org/pdf/2307.04163#page=21)
with \(V=V_b\). This version applies to general arithmetic linear
groups by §4.4. Its conditional entropy alternative implies by
[EL Lemmas 5.4–5.5](https://arxiv.org/pdf/2307.04163#page=26)
invariance under a nontrivial \(A\)-normalized algebraic unipotent
subgroup \(I\) of \(V_b\), a product of local groups. Indeed relative
entropy for \(b\) is all on \(V_b\). By the real leaf observation,
\(I\) is supported at \(r\).

Here is a verification that the other alternative is impossible for
a sufficiently large fixed \(\kappa\). Set \(m=\lfloor\kappa N\rfloor\).
The multiple recurrence conclusion at a typical \(h\) gives at
least \(e^{\alpha N/4}\) independent \(u\in a^N B_1^U a^{-N}\)
with corresponding
\[
       \gamma=h u^{-1} z^{-1}h^{-1}\in \mathrm{SL}_4(R)
\]
where \(z\) lies in a fixed small two-sided group Bowen ball of
length \(m\) for \(b\). The matrices \(\gamma\) are distinct by
the separation in EL §4.3, upon taking a sufficiently small radius.
Their norms are \(O_h(p^{6N})\) at \(p\) and \(O_h(1)\) elsewhere
in \(V\). At \(r\) the off-diagonal blocks of \(h_r^{-1}\gamma h_r\)
for \(1+2+1\) have norm \(O_h(r^{-3m})\), using the two extreme
conjugations of \(z^{-1}\) by \(b\). In particular the top three
entries of the last column of \(\gamma\) have this bound, since
\(h_r\) is lower block triangular of type \(3+1\). They are zero by
the product formula for large \(\kappa\). The last diagonal entry
is now an \(S\)-unit. It is close to 1 at every finite place in \(S\)
because \(u\) has last diagonal entry 1 and top right zero, and
\(z\) is close to the identity. It is positive at infinity for small
radius, hence it is 1. Thus \(\gamma\in P(R)\).

Write \(B\) for its linear block. All such \(B\in\mathrm{SL}_3(R)\)
obey the bounds
\[
   \|B\|_p\ll p^{6N},\quad\|B\|_v\ll1\ (v\in V,\ v\ne p),\quad
   g_r^{-1}B g_r=\begin{pmatrix}*&O_r(r^{-3m})\\
                                  O_r(r^{-3m})&*\end{pmatrix}.      \tag{3}
\]
As in the proof of [the linear zero entropy lemma](Dec29FXRigid.md),
there are only polynomially many such \(B\). To detail the use of
the weaker hypothesis (2), a nonzero row of a commutator of two
matrices in (3) would have product of norms away from \(r\) at
most \(O_h(p^{12N})\), bounded \(r\)-norm, and transformed first
coordinate \(O_r(r^{-3m})\). At time \(m\) for \(D_r^0\) its local
norm becomes \(O_r(r^{-m})\), contradicting (2). Thus they commute.

If a \(B\) has reducible characteristic polynomial it has a rational
eigenvalue \(\lambda\in R\) with the bounds of \(B\). Put
\(E=B-\lambda\mathrm{Id}\). If the first diagonal entry of
\(g_r^{-1}E g_r\) has norm at most \(r^{-3m/2}\), the same argument
at \(\lfloor m/2\rfloor\) rules out any nonzero row of \(E\).
Otherwise choose a nonzero column in its kernel using minors of
\(E\) of size at most two, by solving at a maximal nonzero minor.
The column has product of norms away from \(r\) at most
\(O_h(p^{12N})\), and its transform by \(g_r^{-1}\) has first
coordinate \(O_r(r^{-3m/2})\). Apply the inverse-column version of
(2) with the opposite time at \(\lfloor m/2\rfloor\).
For all these uses it suffices that
\(\kappa\log r>40\log p\).
Thus every \(B\) is scalar or irreducible, hence semisimple.

If one \(B\) is irreducible all lie in its cubic centralizer.
They diagonalize together in a field of degree at most six, possibly
depending on \(N\), and the entries of the diagonalizations are
units outside \(S\) with local logarithms \(O_h(N)\) at the remaining
places. Their number is polynomial, uniformly in the field:
divide those logarithms into intervals of length one. The ratio of
any two eigenvalues in the same list of intervals has bounded
conjugates and becomes integral upon multiplication by a fixed power
of \(\prod_{s\in S}s\), so only boundedly many ratios occur in
degree at most six. Each ordered triple determines the matrix.
Finally two \(\gamma\)'s with the same \(B\) have translation
difference of norm \(O_h(r^{-3m})\) at \(r\), by the last off-block
condition for the conjugated matrices. The product formula forces
equality. This contradicts the exponential number of returns,
proving the asserted unipotent invariance.

## The possible algebraic components

Apply [EL Theorem 5.6](https://arxiv.org/pdf/2307.04163#page=27)
with \(H_u=I\). The measure is invariant and ergodic for the group
generated by \(A,I\), since it is already ergodic for \(A\). For a
typical point \(\Gamma h\), where \(\Gamma=\mathrm{SL}_4(R)\), we
obtain a connected rational algebraic group \(L\), and an open
finite-index subgroup \(L'\subset L(Q_V)\), with
\[
 \Gamma L'h\subset\operatorname{supp}\nu,\qquad
 I\subset h^{-1}L'h,\qquad A\text{ normalizes }h^{-1}L'h.             \tag{4}
\]
The first inclusion follows from the closed homogeneous orbit for
the \(I\)-component. A change of arithmetic representative of the
point merely conjugates \(L,L'\) by a rational matrix, so take
\(h=(g,y)k\) as above. The group \(L\) is contained in \(P\).
Indeed for real elements of \(L'\) near 1, with identity finite
components, the last column of their product with \(h\) remains
in the rational orbit of the columns allowed by \(Y\). At every
finite place it is already a unit multiple of \(e_4\), so the
rational matrix sends \(e_4\) to an \(S\)-unit multiple of \(e_4\)
of absolute value 1 at all finite places. This is \(\pm e_4\), and
the real sign is positive locally. Thus the real Lie algebra of
\(L\) fixes the last column, proving the assertion by connectedness.

The intersection of \(L\) with translations is a rational vector
space of rows. By normality of the translation group in the lower
block triangular group and (4), this space over \(\mathbb Q_r\)
is preserved by right multiplication by
\(g_rD_{r,r}^0g_r^{-1}\), up to an irrelevant scalar. Here and below
one can pass from \(L'\) to the local algebraic normalizations by
taking Lie algebras and using connectedness. By (2) the intersection
is either the full translation group or trivial.

If it is trivial, let \(L_0\subset\mathrm{SL}_3\) be the linear
projection, with Lie algebra \(\mathfrak l_0\). This is a connected
rational group containing a nontrivial unipotent subgroup locally
at \(r\), by (4). It is reductive. Otherwise its unipotent radical
has a nonzero proper space of fixed rows by triangularization of a
unipotent group, a rational space since the radical is defined
over \(\mathbb Q\) in characteristic zero. This space is again
preserved at \(r\) by \(g_rD_{r,r}^0g_r^{-1}\), an impossibility.

We verify that \(L_0=\mathrm{SL}_3\). Conjugate its Lie algebra at
\(r\) by \(g_r^{-1}\) on the left and \(g_r\) on the right.
The diagonal normalization splits this Lie algebra into block
diagonal matrices and two off-diagonal spaces
\(U_0\subset E^*, W_0\subset E\), for a two-dimensional space \(E\)
and the block sizes \(1+2\). At least one off-diagonal space is
nonzero by \(I\) in (4); both are nonzero and pair perfectly by
the trace form. Here we use the standard nondegeneracy of
\(\operatorname{tr}(XY)\) on the Lie algebra of a reductive group
in a faithful representation in characteristic zero. One way to
see it is to extend the rational Lie algebra to \(\mathbb C\)
and restrict to a compact real form acting by skew-Hermitian matrices
after averaging the Hermitian form; there
\(-\operatorname{tr}(X^2)>0\) for nonzero \(X\).
Nondegeneracy is unchanged by extension to \(\mathbb Q_r\) or
conjugation. The two off-diagonal spaces pair only with each other.

If their dimensions are one, the block diagonal part preserves the
decomposition of \(E\) into \(W_0\) and the kernel of \(U_0\), two
distinct lines. The derived Lie algebra then acts as
\(\mathfrak{sl}_2\) on the first coordinate together with \(W_0\)
and as zero on that kernel. Indeed the two paired off-diagonal
directions and their bracket generate this \(\mathfrak{sl}_2\),
and the block diagonal part is diagonal in the indicated basis.
The fixed rows of the derived Lie algebra before conjugation give a
proper nonzero rational space preserved locally, impossible by (2).
If both dimensions are two, the off-diagonal spaces and their
brackets span \(\mathfrak{sl}_3\), as claimed.

Consequently \(\operatorname{Lie}(L)\) is the graph of a rational
linear map \(f:\mathfrak{sl}_3\to\mathbb Q^3\) obeying
\(f([X,Y])=f(X)Y-f(Y)X\). There is a unique \(w\in\mathbb Q^3\)
such that \(f(X)=-wX\). Indeed take \(H=\operatorname{diag}(1,3,-4)\),
\(w=-f(H)H^{-1}\), and subtract the map \(X\mapsto-wX\).
The remainder \(f_1\) kills \(H\) and satisfies
\(f_1([H,Y])=-f_1(Y)H\). None of the differences of two entries of
\(H\), including zero, is a negative entry of \(H\). On a basis of
eigenvectors for the bracket with \(H\) this proves \(f_1=0\).
Thus the fixed rows of \(L\) are the multiples of \((w,1)\).
By (4) the row \((w,1)h_v\) spans an eigenline for every
\(a_{s,v}\). It has nonzero fourth coordinate. At each place choose
one generator with fourth diagonal entry distinct from the first
three. This shows \(y_v=-w g_v\) everywhere.

At infinity the group \(L'\) contains all real elements
\((B,w-wB)\), \(B\in\mathrm{SL}_3(\mathbb R)\), with identity finite
components, by openness and real connectedness of this group.
They permit arbitrary real linear shape while preserving the shift
by the same \(w\). More explicitly let
\[
 \Lambda_0=\{z\in R^3:z g_s\in\mathbb Z_s^3\ (s\in S)\},
 \qquad z_*\in R^3,\quad(z_*-w)g_s\in\mathbb Z_s^3\ (s\in S).
\]
The latter choice exists by local approximation. Along this real
orbit the real affine lattices after removing \(k\) are
\((z_*-w+\Lambda_0)B g_\infty\). If \(z_*-w\notin\Lambda_0\), in a
basis of \(\Lambda_0\) some coordinate has positive distance from
the integers. Expand that coordinate by an arbitrarily large real
factor and contract another to preserve volume. The boundedness in
(1) is impossible. Thus \(w\in R^3\), putting the original point in
\(Z_S K\), again impossible.

We are left with the full translation group for almost every point.
By (4) all real translates at each such point must have minimum at
most \(C\). Hence the covering radius of its underlying real linear
lattice is at most \(C\). These linear lattices lie in a compact
set: near each of the three vectors \(4(C+1)e_i\) one can choose a
lattice point within \(C+1\), yielding three independent bounded
vectors by strict diagonal dominance. Their integral determinant
in any unimodular basis, together with the existence of two of
them independent of any given nonzero vector, bounds the shortest
nonzero vector below. This proves compactness of the closure by
the lattice compactness criterion. The real linear shape is
unchanged by the finite unit extension. The projection of \(\mu\)
to \(X_S^0\) therefore has compact support.

Finally the compact-support zero entropy lemma in
[the linear argument](Dec29FXRigid.md) applies to this projection.
Its proof for \(p,r\) is unchanged with the extra finite places
retained: the diagonal generators are identity there, the unipotents
are supported only at \(p\) or \(r\), and all returned matrices have
bounded norm at the extra places. One uses (5) there with the product
over \(V\) and includes the fixed extra primes when counting the
eigenvalue ratios. The sign of the linear generators is immaterial,
since their inverses give exactly the generators of that lemma.
This contradicts positive entropy on the linear projection and
proves the finite-place theorem.

## Verification scope

[AffineCocycle](Dec29FXAffineCocycle.lean) checks the affine graph
calculation for a linear map on matrices satisfying the bracket law
on all trace-zero inputs. The rational three-dimensional version
uses exactly \(H=\operatorname{diag}(1,3,-4)\). A map originally
defined only on trace-zero matrices may be precomposed with the
rational trace-zero projection. The calculation of a unique fixed
row for the Lie algebra is the relevant conclusion here. The
entropy, recurrence, algebraic-group and measure arguments are
paper proofs.
