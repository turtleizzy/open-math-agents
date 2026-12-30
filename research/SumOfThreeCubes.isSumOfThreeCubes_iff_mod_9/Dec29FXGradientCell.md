# Counting the parameters with two specified short intervals

Use the single-prime chart of [Seven](Dec29Seven.md#the-local-directions).
Write \(p\ge5\) for the prime, \(t\mapsto g(t)\) for the analytic
function in that chart, and use Haar probability on a fixed
sufficiently small residue disk \(\mathcal B\) of \(t\)'s.
The notation \(D\) in this note denotes a varying power of \(p\),
not the denominator \(D_0\) of the rational center \(A/D_0\).
Put \(R=\sqrt D\) and
\[
  \mathcal P_t=\{(m,j)\in\mathbb Z^2:j\equiv mt\bmod D\},
  \qquad a=g(t)-t g'(t),\qquad b=g'(t).
\]
This note gives a metric bound for a lattice of derivatives, then
uses the [conditional counting theorem](Dec29FXDerivative.md) to
bound the multiplicity of a pair of residues in short intervals.

**Result.** Assume the degree-one empty-boundary Vojta input of
the counting theorem. Fix \(C_0\ge1,\ 0<\epsilon<1\). For every
sufficiently large \(D\), apart from a set of residues
\(t\bmod D\) of probability \(O(D^{-c})\) for some \(c>0\),
the following bound holds uniformly in integers
\(|A_1|,|A_2|\le D^{C_0}\).
The number of remaining residues admitting a basis
\[
                 (m,j),\ (n,l)\quad\text{of }\mathcal P_t,
       \qquad ml-jn=D,\qquad p\nmid mn,
       \qquad \max(|m|,|j|,|n|,|l|)\le R(\log D)^{C_0}
\]
with
\[
 \begin{aligned}
        &m g(t)\equiv A_1+r\bmod D,\qquad
         n g(t)\equiv A_2+s\bmod D,\qquad |r|,|s|\le R
 \end{aligned}                                                            \tag{1}
\]
is \(O(D^\epsilon)\). The exceptional set does not depend on
\(A_1,A_2\). The metric estimates preceding the application of
the counting theorem do not require Vojta.

## Geometry of the chart

We first verify that \(t,g(t)\) satisfy no nonzero polynomial
of total degree at most two, even over \(\overline{\mathbb Q}_p\).
Write \(S=\sum A_i^3\ne0\), using the three coordinates of the
center in this paragraph. We have \(p\mid S\) and none of these
coordinates is divisible by \(p\). The plane cubic
\[
          S^2\sum R_i^3-\left(\sum A_i^2 R_i\right)^3=0
\]
in \([R_1:R_2:R_3]\) has exactly one singular point \([A]\).
Indeed the gradient equations require \(R_i=\pm A_i\) after a
common rescaling, with \(\sum A_i^2R_i=S\). A nonempty proper
subset of the three \(A_i^3\) cannot sum to zero, since a single
term is nonzero, and the remaining term after removing a pair
would be \(S\), contradicting its unit property. At the singular
point the Hessian is proportional to
\(\operatorname{diag}(A_i)-(A_i^2)_i(A_i^2)_i^{\mathsf t}/S\),
of rank two with radial kernel. Thus this is an ordinary node.
The plane cubic is irreducible. A repeated component gives
nonisolated singularities. A line and conic meeting in just
one point would be tangent, and three distinct lines with just
one intersection point give a triple point.

The chord of Seven traces a nonconstant subset of this cubic since
\(t\) is nonconstant. Taking the squares of the three coordinates
and applying the invertible linear change of Seven gives
\([1:t:g(t)]\). A quadratic relation would give a nonzero
homogeneous quartic in the \(R_i\), invariant under independent
sign changes, divisible by the irreducible cubic. Changing the
sign of \(R_1\) yields a distinct cubic factor, as is seen from
the mixed coefficients \(R_1^2R_2,R_1 R_2^2\).
This is impossible by degree. Homogenization also covers
relations of lower degree.

Both \(t,g\) are rational functions over \(\mathbb Q\) of the chord
parameter, with \(dt/ds\) a unit locally (here \(s\) denotes that
parameter). Hence \(g\) is algebraic over \(\mathbb Q(t)\).
Take an integral polynomial relation \(J(t,g)=0\) with
\(J_Y(t,g)\) not identically zero, by separability. Restrict
\(\mathcal B\) once so that the valuation of \(J_Y(t,g)\) is a
fixed integer \(\nu\ge0\) and all rational functions used below
have denominators of constant nonzero absolute value on the
corresponding chord disk. This is possible since \(g'\), too,
is a rational function of the chord parameter.
The parameter change is an isometry between these disks by
the unit derivative and integral Taylor coefficients.

## A five-dimensional lattice

For \(z=(u,v,w,r,s)\in\mathbb Z^5\) write
\[
 \begin{split}
         L_t(z)&=s-tr-a(v-tu)-b(w-tv),\\
         P_t&=(1,t,t^2,g(t),t g(t)).
 \end{split}
\]
At a power \(Q\) of \(p\), consider the congruences
\[
             v-tu,\ w-tv,\ r-g(t)u\equiv0\bmod Q,\qquad
                         L_t(z)\equiv0\bmod Q^2.                            \tag{2}
\]
The lattice has index \(Q^5\) by the triangular form.
For \(0<\xi<1\) we claim
\[
 \Pr_{\mathcal B}[\text{some }z\ne0\text{ in (2) has }|z|<\xi Q]
                            \ll \xi^\alpha                                  \tag{3}
\]
for a fixed \(\alpha>0\), uniformly in \(Q\).

First, \(P_t\) spans five dimensions over \(\mathbb Q_p\) as \(t\)
varies, by the absence of quadratic relations. The \(L_t\)
span the whole dual space as well. Indeed if \(L_t(z)\) vanishes
identically, write \(P=ut^2-2vt+w\). Then
\[
                   (P'/2)g-P g'=tr-s.
\]
For \(uw-v^2\ne0\) an affine polynomial \(g_0\) gives the same
right side, by solving a nonsingular two by two system.
Then \((g-g_0)^2/P\) is constant by differentiation, contradicting
the absence of quadratic relations. Differentiation here can also
be taken in the rational function field of the chord parameter.
If \(P\) is a square times a nonzero scalar, write \(P=u(t-t_0)^2\)
when it has degree two. In this case
\[
               \left(\frac{g}{t-t_0}\right)'
                           =\frac{s-tr}{u(t-t_0)^3}.
\]
Integration gives \(g\) affine plus a constant divided by
\(t-t_0\), again impossible. A constant nonzero \(P\) gives a
quadratic polynomial \(g\). Finally \(P=0\) forces \(r=s=0\).
This proves the spanning claim.

Here is a direct nondivergence argument for (3).
Define the \(p\)-adic matrix
\[
    M_t z=\left(u,\frac{v-tu}{Q},\frac{w-tv}{Q},
                        \frac{r-g(t)u}{Q},\frac{L_t(z)}{Q^2}\right).
\]
For each nonzero rational subspace \(V\subset\mathbb Q^5\) of
dimension \(i\), let \(c_V\) be a primitive integral wedge of
a basis of its saturated lattice. Put
\[
            \psi_V(t)=Q^{-i}\|c_V\|_\infty
                         \|(\wedge^i M_t)c_V\|_p.
\]
Use maximum norms on exterior coordinates. The inverse of \(M_t\)
is integral at \(p\), so the last factor is at least one.
For fixed \(Q\), only finitely many \(V\) can have \(\psi_V\le1\)
anywhere.

The supremum on \(\mathcal B\) of every \(\psi_V\) is bounded
below by a fixed positive constant. In dimension five it is one.
For \(i<5\) work first with \(Q=1\). The last four rows have
kernel spanned by \(P_t\). For every \(i\)-dimensional
\(\mathbb Q_p\)-subspace, some \(t\) has \(P_t\) outside the
subspace and \(L_t\) nonzero on it. Both failures occur only on
proper zero sets of rational functions of the chord parameter.
Consequently one of the \(i\)-row minors on that subspace drawn
from the last four rows and using the last row is nonzero.
For a primitive \(p\)-adic wedge representing the subspace, the
maximum over these minors and \(t\) has a uniform positive lower
bound by compactness of the norm-one decomposable wedges.
For general \(Q\) these minors gain \(Q^{i+1}\) in \(p\)-adic
absolute value. This proves the lower bound.

For every ball \(I\subset\mathcal B\) and \(0<\zeta\le1\),
\[
 \Pr_I(\psi_V<\zeta\sup_I\psi_V)\ll\zeta^\alpha.                           \tag{4}
\]
Choose an exterior coordinate realizing the supremum. It is a
rational function of the chord parameter with bounded numerator
degree and constant absolute value of the denominator.
For a nonzero polynomial of degree \(j>0\) factor over the
algebraic closure. At a point where the product is less than
\(\zeta\) times its supremum, some factor is less than
\(\zeta^{1/j}\) times its own supremum. For one linear factor
the distance to the root is constant, or its supremum is the ball
radius. In the latter case the small values, if nonempty, lie
in a ball of relative measure at most \(\zeta^{1/j}\).
The degree-zero case is immediate.

For clarity we include the finite marking argument passing from
(4) to (3). Order subspaces by inclusion. Choose \(0<\rho<1\)
strictly below the common lower bound on the suprema.
Use \(0<\xi<\rho\). In any subposet with chain length at most \(h\),
call a point marked if there is a chain, possibly empty, whose
members have \(\psi_V\in[\xi,\rho]\), and every other member
of the subposet comparable with all of that chain has
\(\psi_V\ge\rho\). On a ball on which all suprema for the subposet
are strictly above \(\rho\), the unmarked proportion is
\(O_{p,h}((\xi/\rho)^\alpha)\), with the constant in (4) understood.
For \(h=0\) this is immediate. Otherwise take the disjoint maximal
proper subballs on which some supremum is at most \(\rho\).
Off these balls the empty chain works by continuity. On one such
ball choose a corresponding \(V\). Its parent has all suprema
above \(\rho\). On that parent apply induction to the subposet of
members comparable to \(V\), excluding \(V\), and apply (4) to
discard \(\psi_V<\xi\). Restricting back to the ball costs at
most \(p\) in relative measure. At all surviving points append
\(V\) to the marking chain. Summing over the disjoint balls
proves the induction. One can throughout restrict to the finite
list of subspaces ever attaining \(\psi_V\le1\), since the others
cannot affect marking.

At a marked point for the full poset no nonzero \(z\) from (2)
has \(|z|<\xi Q\). Indeed its rational line \(U\) would satisfy
\(\psi_U<\xi\) since \(M_t z\) is integral and replacing \(z\)
by its primitive generator cannot increase the product of the
two norms. Take the largest chain member \(V\) not containing \(U\),
or zero if there is none, with \(\psi_0=1\).
Then \(V+U\) is comparable with the entire chain and
\[
                       \psi_{V+U}\le 5\psi_V\psi_U .
\]
This follows from the exterior product and the same primitivity
observation. With maximum norms the factor 5 can be removed
by using Euclidean norms at infinity, or one can simply choose
\(\rho<1/5\). For \(V=0\) the identity is exact.
Hence \(\psi_{V+U}<\xi\), a contradiction. This proves (3).

## The derivative at a basis

For \(D>p^\nu\) use \(Q=D/p^\nu\). Treat \(D,A_1,A_2\) as
parameters and \((m,j,n,l,r,s)\) as six variables.
Use the exact equation \(ml-jn-D=0\). Write \(d_J=\deg J\)
and use two polynomial congruences modulo \(D\) with left sides
\[
    m^{d_J}J(j/m,(A_1+r)/m),\qquad
    n^{d_J}J(l/n,(A_2+s)/n).
\]
They hold for every basis and pair \(r,s\) as in (1) since
\(m,n\) are units and \(j/m,l/n\equiv t\bmod D\).

Write \(U=(m,n)^{\mathsf t},V=(j,l)^{\mathsf t}\), and
\[
                 X=(dm,dn)^{\mathsf t},\quad
                 Y=(dj,dl)^{\mathsf t},\quad Z=(dr,ds)^{\mathsf t}
\]
for a vector of the derivative lattice. Denote the two-dimensional
determinant by brackets. The exact differential gives
\([V,X]=[U,Y]\). The two differential congruences imply
\[
                           Z-aX-bY\equiv0\bmod Q.
\]
Indeed in the first column computation, after dropping a multiple
of \(J\) and the unit \(m^{d_J-1}\), the expression modulo \(D\) is
\[
           J_t(t,g)(dj-t\,dm)+J_Y(t,g)(dr-g\,dm).
\]
Use \(J_t=-J_Y g'\) and the choice of \(\nu\); the second
congruence is identical with \(n,l,s\) in place of \(m,j,r\).

Define
\[
    (u,v,w,r_*,s_*)=([U,X],[U,Y],[V,Y],[U,Z],[V,Z]).
\]
These five integers vanish simultaneously only for the zero vector
since \([U,V]=D\ne0,\ [V,X]=v\).
They satisfy (2) using \(V-tU\equiv0\bmod D\).
In particular the last congruence follows from the identity
\[
     L_t(u,v,w,r_*,s_*)=[V-tU,Z-aX-bY].
\]
This is the reason for the precision \(Q^2\) in the five-variable
lattice.

Take \(H=2R(\log D)^{C_0}\) and
\(\delta=\epsilon/600\). A nonzero vector violating
\(l(x)\ge H^{1-\delta}\) would give a nonzero vector in (2) of
size at most \(2H^{2-\delta}<Q D^{-\delta/4}\) for large \(D\).
This implication would hold at every \(t\) in the same residue
class modulo \(D\): all the original equations and differential
congruences for the basis and the parameters are fixed there.
Thus (3) with \(\xi=D^{-\delta/4}\) discards only probability
\(O(D^{-\alpha\delta/4})\), even if we discard a residue whenever
there exists any choice of the parameters and basis with such
a short derivative vector. This explains the uniform exceptional
set. We may now apply the [counting theorem](Dec29FXDerivative.md)
with \(d=6\), with \(C\) chosen in terms of \(C_0\), to count all
remaining solutions at fixed \(A_1,A_2\). Each solution gives at
most one residue \(t\bmod D\) by \(j/m\). The resulting
\(O(H^\epsilon)\) is \(O(D^\epsilon)\), as asserted.


## Lean coverage

[DerivativeLattice](Dec29FXDerivativeLattice.lean) verifies the
map from the two columns of a tangent vector and its character
column to (2), with \(g=a+tb\) and integer representatives of
the coefficients. It proves that exclusion at radius \(2HK\)
in (2) excludes a nonzero derivative vector of size at most \(K\)
for every basis with entries of size at most \(H\). It also
checks surjectivity of the change when \(Q=D\).
[DerivativeSlice](Dec29FXDerivativeSlice.lean) checks the scalar
cancellation of \(p^\nu\) from the cleared differential, assuming
the stated value and derivative congruences. The no-conic
property, metric estimate (3), interpretation using local functions,
and conditional multiplicity estimate are on paper.
