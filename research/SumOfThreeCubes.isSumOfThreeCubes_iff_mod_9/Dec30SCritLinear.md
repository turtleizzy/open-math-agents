# Linear marginals at a finite set of primes

Use [Orbits](Dec30SCritOrbits.md) and
[Returns](Dec30SCritReturns.md). All arguments here are on paper.
We give a finite-place rigidity argument with compact unipotent
averages at individual primes. The polynomial shearing idea is
related to the recurrence methods discussed in
[Einsiedler and Lindenstrauss](https://arxiv.org/pdf/2307.04163).
We need no unipotent orbit or measure classification theorem.

**Proposition.** Let \(\lambda\) be an ergodic probability under the
simultaneous \(T_s\) on the single linear space for \(S\),
\(|S|\ge2\). If \(h_\lambda(T_p)>0\) at any \(p\in S\), then
\(\lambda\) is invariant under \(\mathrm{SL}_3(\mathbb Q_r)\)
at every \(r\in S\). In particular
\[
                          h_\lambda(T_r)=6\log r .
\]
The entropy assertion follows from the compact label formula in
Orbits, with the uniform distribution on \(r^6\) cosets.

At \(r\ne p\), apply Returns with \(T_r\) and then \(T_r^{-1}\).
There are a fixed nonzero column \(\beta\) and a fixed nonzero
row \(\alpha\) in dimension two over \(\mathbb Q_r\), such that
the probability is invariant under both groups
\[
    \begin{pmatrix}1&0\\t\beta&I_2\end{pmatrix},\qquad
    \begin{pmatrix}1&t\alpha\\0&I_2\end{pmatrix}
                           \quad(t\in\mathbb Q_r).
\]
Once we prove full local invariance at \(r\), its positive entropy
allows using \(r\) as the auxiliary place for \(p\) itself. Thus
we only have to prove the assertion for \(r\ne p\).

## A pair with nonzero pairing

If \(\alpha\beta\ne0\), use a fixed basis in the last two
coordinates so that these are the elementary root groups
\(21,12\). Together they generate \(\mathrm{SL}_2(\mathbb Q_r)\)
on coordinates one and two by elimination. The same argument
below works whenever this \(\mathrm{SL}_2\) invariance is known.

Replace \(T_r\) by its square followed by the right action of
\(\operatorname{diag}(r^3,r^{-3},1)\) at \(r\). This generator
has linear diagonal \(\operatorname{diag}(r^{-1},r^{-1},r^2)\)
and centralizes the \(\mathrm{SL}_2\) just found. Its action and
those of the remaining primes still preserve \(\lambda\).
They need not be jointly ergodic. Use their joint ergodic
decomposition. Almost every resulting component has positive
\(T_p\) entropy. In fact the original \(T_r\) commutes with
the new generators, permutes the components measure-preservingly
and preserves their \(T_p\) entropies. This entropy function
is therefore constant almost surely by the original ergodicity,
and its mean is positive by entropy decomposition. One may use
a countable generating sequence of finite partitions for its
measurability.

Apply Returns in the new coordinates, putting the singleton
of the new diagonal first and using both signs of time.
For each component measure \(\nu\) consider the whole space
of rows \(v\in\mathbb Q_r^2\) such that \(\nu\) is invariant
under the root group with row \(tv\) in entries \(31,32\),
for every \(t\in\mathbb Q_r\). This is a nonzero subspace for
almost every component. It is measurable in \(\nu\), since
one can test invariance on countable dense sets of parameters
and functions. For example the set of invariant vectors is
closed in the pair of measure and vector, so testing intersection
with a compact ball is measurable. The distribution of these
subspaces is \(\mathrm{SL}_2(\mathbb Q_r)\)-invariant since this
group preserves the original measure and commutes with the
new action. There is no invariant probability on the projective
line. Indeed a diagonal with unequal absolute values forces
support on the two axes by recurrence, and a conjugate diagonal
can have disjoint axes. Thus the subspace is full almost surely.
The same applies to the opposite column group in \(13,23\).
All elementary root groups now preserve the original measure,
giving the claimed local invariance.

We will also use this observation in the affine case. With the
same \(\mathrm{SL}_2\) acting purely linearly, the modified
generator scales translations by \(r^{-8}\) before the local
diagonal. When almost every component in the modified decomposition
has a nonzero space of **pure linear** invariances in \(31,32\),
the argument with the projective line gives this entire group.
If the original probability already has the upper groups
\(12,13\) and the \(\mathrm{SL}_2\), this suffices for all of
\(\mathrm{SL}_3\) by commutators.

## The orthogonal case

Suppose \(\alpha\beta=0\). Choose a basis of the original
two-dimensional block with first vector \(\beta\) and second
one where \(\alpha\) is nonzero. Reorder the three coordinates
as third, first, second. The two groups are now the elementary
groups \(32,21\), so their commutator gives \(31\) as well.
Thus \(\lambda\) is invariant under the entire lower unitriangular
group \(N\) at \(r\).

In this local basis the fixed column \(e_3\) and row \(e_1^{\mathsf T}\)
are eigenvectors of the original local diagonal. By
[the fixed-eigenvector argument](Dec30BAAffine.md#fixed-local-eigenvectors),
at almost every point represented by \(g\), each of
\[
                     g_r e_3,\qquad e_1^{\mathsf T}g_r^{-1}        \tag{1}
\]
has coordinates linearly independent over \(\mathbb Q\).
Here \(g_r\) uses the chosen basis on the right. Equivalently,
before changing bases use the corresponding original eigenvectors.
The assertion is unchanged under rational left basis changes.

Pass to almost any ergodic component \(\nu\) for \(N\).
One may use a countable dense subgroup for the decomposition,
since probability invariance then extends to the full group by
continuity.
This component is \(N\)-invariant and still satisfies (1)
almost surely. We prove that \(\nu\) is invariant under a
regular diagonal at \(r\) expanding the entire \(N\) in one
time direction. We include the averaging details since the
relative sizes of the two simple roots will vary.

## Compact box averages

Let \(N_0=N(\mathbb Z_r)\), and for \(a,b\in\mathbb Z\) put
\[
    D_{a,b}=\operatorname{diag}(r^a,1,r^{-b}),\qquad
    N_{a,b}=D_{a,b}N_0 D_{a,b}^{-1}.
\]
The diagonal here is used just for conjugation. The allowed
entries of \(21,32,31\) range independently over the balls of
radii \(r^a,r^b,r^{a+b}\), with product Haar measure.
For \(f\in L^2(\nu)\), the normalized \(N_{a,b}\) averages
converge to \(\nu(f)\) almost surely as \(\min(a,b)\to\infty\).
In fact their maximal operator for nonnegative functions is
bounded by the composition of three one-coordinate maximal
operators, by writing an element as a product in root groups
\(21,31,32\). Each maximal operator has \(L^2\) norm at most two
by the martingale maximal inequality for the nested compact
orbit sigma algebras. This applies first to a finite range of
radii in reverse order and then to the whole sequence. On the
span of the constants and all bounded differences
\(f-f(\,\cdot\,u)\) for fixed \(u\in N\), convergence holds
because every such difference averages to zero on sufficiently
large boxes. This span is dense in \(L^2(\nu)\), since its
orthogonal complement is invariant under \(N\) and orthogonal
to the constants, hence zero by ergodicity. The maximal bound
and approximation give the asserted pointwise convergence.

We will use the following uniform form. There is a compact set
\(K\) of positive \(\nu\)-measure in one relatively compact local
section chart such that for **each** compact open \(Q\subset N\)
of positive measure and each \(f\in C_c\),
\[
 \int_Q f(x D_{a,b} v D_{a,b}^{-1})\,\frac{dv}{|Q|}
                         \ \longrightarrow\ \nu(f)                \tag{2}
\]
uniformly over \(x\in K\). To see the pointwise assertion first,
write \(Q\) as a finite union of cosets of \(N_{-l,-l}\)
inside \(N_{c,c}\), for fixed \(l,c\ge0\). After scaling these
are cosets of \(N_{a-l,b-l}\) in \(N_{a+c,b+c}\) of fixed
index. Given a tolerance, choose a set of points where all
sufficiently large box averages of \(f\) are within the tolerance,
with complement of measure less than half the reciprocal of
this index. At a typical \(x\), the average of the indicator of
the complement over the larger box tends to that measure.
Thus every indicated coset contains some point of the good set
in its orbit, proving the assertion on each coset since the
smaller group average is constant along that orbit.
Use countably many tolerances and compact open sets, and a
countable uniformly dense test collection, then Egorov's theorem
with summably small losses and compact restriction. This gives
(2), extending to all such tests by uniform approximation.
We can also require (1) throughout \(K\).

## Transversal pairs

Let \(P_{\rm col}\) be the local parabolic preserving the last
column line, and \(P_{\rm row}\) the one preserving the first
row line in the right action. Both contain \(N\).
For either parabolic there are \(x_j,y_j\in K\) with
\[
   y_j=x_j h_j,\qquad h_j\to1,\qquad h_{j,r}\notin P,               \tag{3}
\]
where the relative displacements use the local section at
all places.

Otherwise some positive-measure subset \(K'\subset K\) would
have every pairwise relative displacement at \(r\) in \(P\),
by restricting to a sufficiently small chart. For a typical
\(x\in K'\), a positive proportion of its \(N_{a,a}\)-orbit
returns to \(K'\) for all large \(a\), by the pointwise result
for the indicator. For a return \(y=xu\), with representatives
\(g_x,g_y\) in the chart, let
\[
                      \gamma=g_y u^{-1}g_x^{-1}
                                  \in\mathrm{SL}_3(R).
\]
At \(r\) this matrix preserves the column or row line in (1)
for \(g_x\), since \(g_{x,r}^{-1}g_{y,r},u\in P\).
Each \(\gamma\) accounts for bounded Haar volume of parameters
\(u\), since after translating by the inverse of any one of
them the rest lie in a fixed compact subset of \(N\), by
compactness of the chart of representatives. Thus
\(\gg r^{4a}\) distinct rational matrices occur.

But the rational matrices preserving this fixed line form,
upon allowing all rational matrices sending the line into
itself, a commutative field algebra. Indeed evaluation on
its eigenvector sends the algebra injectively into \(\mathbb Q_r\)
by the independence in (1). The image is a finite-dimensional
unital domain over \(\mathbb Q\), hence a field. Thus all the
return matrices are simultaneously diagonalizable over algebraic
closures, by separability. They have bounded entries at the
places other than \(r\) in \(V\), and entries \(O(r^{2a})\)
at \(r\). Only polynomially many are possible. To recall
[the count](Dec30BAEntropy.md#the-matrix-count-contradicts-5),
put their ordered eigenvalue log norms at all these places into
intervals of length one in common eigenbases. The logs are
\(O(1+a)\) by determinant one. Within a single list the ratio
to a reference matrix has characteristic coefficients in \(R\)
bounded at all places of \(V\). Only boundedly many coefficients
are possible and each polynomial gives at most six ordered
diagonals in the common complex eigenbasis. This contradicts
the return count and proves (3).

## Diagonal elements from Gauss elimination

First use (3) with \(P_{\rm row}\). Write \(h=h_{j,r}\) and use
\(v_r(0)=+\infty\) for the valuation. At least one of
\(h_{12},h_{13}\) is nonzero. Choose \(b_j\to\infty\) so slowly
that \(b_j\) is at most one quarter of every finite valuation
of a strictly upper entry. Take
\[
             a_j=\min(v_r(h_{12}),\,v_r(h_{13})-b_j).
\]
Then \(a_j\to\infty\), and for \(D_j=D_{a_j,b_j}\), after taking
a subsequence,
\[
 D_j^{-1} h_{j,r}D_j\longrightarrow
      H=\begin{pmatrix}1&A&B\\0&1&0\\0&0&1\end{pmatrix},
             \qquad(A,B)\ne(0,0).                                \tag{4}
\]
With \(P_{\rm col}\) instead, take \(a_j\) slowly growing and
\(b_j=\min(v_r(h_{23}),v_r(h_{13})-a_j)\). The resulting upper
limit has possibly nonzero entries \(13,23\), at least one
nonzero.

For either limit \(H\), at any \(v_0\in N\) where the first two
leading principal minors of \(Hv_0\) are nonzero, factor locally
\[
              H v=L(v) A(v) U(v)
\]
as lower unitriangular, diagonal and upper unitriangular.
We claim that the diagonal \(A(v_0)\) at \(r\) preserves \(\nu\).
Use the same decomposition with
\(H_j=D_j^{-1}h_{j,r}D_j\), denoting the factors by a subscript
\(j\). They converge locally uniformly, including derivatives,
since the formulas are rational with nonzero denominators.
The map \(v\mapsto L(v)\) is locally invertible with rational
local inverse obtained by taking the lower factor after left
multiplication by \(H^{-1}\). Indeed the remaining two factors
are upper triangular and disappear in this operation.

For any sufficiently small coordinate ball \(Q\) around \(v_0\)
the pushforward of normalized Haar on \(Q\) by \(L_j\) is,
for all sufficiently large \(j\), uniform on a **fixed** compact
open subset of \(N\). In lower-entry coordinates let \(C\)
be the invertible derivative of \(L\) at \(v_0\). On
\(Q=v_0+r^l\mathbb Z_r^3\), express the output relative to
\(L_j(v_0)\) in coordinates scaled by \(r^l C\).
The resulting function of the unit ball input is identity
plus an error with Lipschitz constant \(<1\), for large \(l\)
and then large \(j\), by the rational power series.
It maps the ball and each subball isometrically onto balls
of the same radius, by the contraction principle. This gives
the measure assertion, since the translated output ball
\(L_j(v_0)+r^l C\mathbb Z_r^3\) is eventually constant for fixed
\(l\), and Haar measure in these coordinates is additive measure.

Use (2) at \(y_j\) on \(Q\), writing the integrand instead
at \(x_j\). At \(r\) the displacement is
\[
     h_{j,r}D_j vD_j^{-1}
         =(D_j L_j(v)D_j^{-1})\,A_j(v)\,(D_j U_j(v)D_j^{-1}).
\]
The final factor tends uniformly to identity, and the
displacements away from \(r\) tend to identity as well.
For \(Q\) small enough the middle factor is uniformly close
to \(A(v_0)\), with an arbitrarily small error in testing any
fixed continuous compactly supported function. Use the
pushforward just proved and (2) at \(x_j\), now on the fixed
output set, for the function right translated by \(A(v_0)\).
Let \(j\to\infty\) and then shrink \(Q\). The equality of the
two limiting integrals proves the claim.

In (4) if \(A\ne0\), choosing \(v_0\) with just entry \(21=x\)
off the diagonal gives
\[
        A(v_0)=\operatorname{diag}(u,u^{-1},1),\qquad u=1+Ax.
\]
Thus every nonzero \(u\) is available. If \(A=0\) choose only
entry \(31=y\) to get \(\operatorname{diag}(u,1,u^{-1})\)
with \(u=1+By\). For the column-parabolic argument, a nonzero
\(23\) entry in the limit likewise gives
\(\operatorname{diag}(1,u,u^{-1})\) by choosing only \(32\) in
\(v_0\). Otherwise one again gets the \(13\) diagonal.
Consequently either this last diagonal group is obtained
directly, or the two simple diagonal groups give it by
multiplication.

## Entropy symmetry finishes the linear case

The component \(\nu\) is invariant under the local right
action of \(\operatorname{diag}(r^{-1},1,r)\). Its expanding
displacements are exactly \(N\), with absolute weights
\(r,r,r^2\). Hence by Orbits its entropy is \(4\log r\).
The inverse has the same entropy and its expanding group is
the opposite upper unitriangular group. There are \(r^4\) cosets
in its compact label. Equality in the entropy bound forces
invariance under the entire opposite group by (2) of Orbits.
Together the two groups generate \(\mathrm{SL}_3(\mathbb Q_r)\).
This holds in almost every \(N\)-ergodic component, proving
the required invariance of \(\lambda\) and completing the
proposition.
