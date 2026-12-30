# An arithmetic bound from the tangent lattice

This is a conditional paper result. The input is the rational-point,
empty-boundary special case of Vojta used in
[Global63Uniform](Dec26Global63Uniform.md#external-inputs-and-scope).
Specifically, on any fixed smooth projective geometrically integral
\(X/\mathbb Q\) with a big line bundle \(A\), for every \(\eta>0\)
we assume
\[
                h_{K_X}(P)\le \eta h_A(P)+O_{X,A,\eta}(1)
\]
for \(P\in X(\mathbb Q)\) outside a proper closed subset.
See the [cited preprint, Theorem A](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L238-L251).
I have not verified that theorem. No uniformity in varieties or bounds
on the exceptional sets are needed below.

## Statement

Fix integral polynomial lists \(E(\lambda,x), F(\lambda,x)\)
in \(b+d\) coordinates, \(d\ge1\). Fix \(C\ge1\).
For an integer vector \(\lambda\), a positive integer \(D\), and
\(H\ge2\), assume
\[
      |\lambda|,D\le H^C,\qquad |x|\le H,\quad x\in\mathbb Z^d,
      \qquad E(\lambda,x)=0,\qquad F(\lambda,x)\equiv0\bmod D.        \tag{1}
\]
Here and below vector size without a subscript denotes the maximum norm.
At each solution put
\[
 \mathcal L_x=
 \{v\in\mathbb Z^d:\ E_x'(\lambda,x)v=0,\
                    F_x'(\lambda,x)v\equiv0\bmod D\}.
\]
The derivatives are with respect to \(x\) alone. Set
\(l(x)=\min\{|v|:0\ne v\in\mathcal L_x\}\), with value \(+\infty\)
for the zero lattice.

**Theorem.** For every \(0<\epsilon<1\), there are
\(O_{E,F,C,\epsilon}(H^\epsilon)\) solutions of (1) satisfying
\[
                         l(x)\ge H^{1-\epsilon/(100d)}.                    \tag{2}
\]
The bound is uniform in \(\lambda,D\). Either list may be empty.
The integral points may belong to singular fibers. In particular
we do not assume that the two lists have generically independent
differentials, even after deleting repetitions.

We prove the theorem using the canonical height of a variety of
tuples. First we explain the differential estimate including its
dependence on the number of parameters and on the tuple length.

## A differential estimate

Take coordinates \((z,x_1,\ldots,x_k)\), with \(k\ge2\),
\(z\) a list of length \(a\) containing \(\lambda,D\), possibly
with additional parameters, and each \(x_i\) a \(d\)-tuple.
Let \(Y/\mathbb Q\) be a fixed geometrically integral affine variety
in these coordinates on which all \(E(\lambda,x_i)\) vanish.
Assume \(D\) and the list of differences \((x_i-x_1)_{2\le i\le k}\)
are generically nonzero. On the smooth open set where the
projection to \(z\) has its generic rank \(c\), write
\[
              r=\dim Y-c,\qquad T=T_yY,\qquad W=\ker(T\to T_z\mathbb A^a).
\]
At a rational point regard \(T,W\) as subspaces of coordinate
space over \(\mathbb Q\), and write \(T_{\mathbb Z},W_{\mathbb Z}\)
for their saturated lattices of integral vectors.

Consider integral \(y\in Y\) satisfying (1) for each \(x_i\),
with \(|z|\le H^C\), \(x_i\equiv x_1\bmod \ell\) for a prime
\(\ell\nmid D\), and at least two distinct \(x_i\).
Assume (2) for all \(i\), writing \(\delta=\epsilon/(100d)\).
We claim that on a fixed smooth projective model \(X\) of \(Y\),
outside a fixed proper closed subset, the lift satisfies
\[
 h_{K_X}(y)
 \ \ge\ (r-d-1)\log\ell
       -\{\delta r+Ca+C+1\}\log H-O_{Y,k,E,F}(1).                         \tag{3}
\]
The constant here can depend on the choice of metrics and model.
Only \(\delta r\) among the losses multiplying \(\log H\) needs to
grow with \(k\) when the number of parameters is fixed.

To construct \(X\), close the graph of the following projective maps
and take a smooth projective resolution.
\[
 \begin{gathered}
 [1:z],\qquad [1:x_1:\cdots:x_k],\\
 [D:F(\lambda,x_1):\cdots:F(\lambda,x_k)],\qquad
 [x_2-x_1:\cdots:x_k-x_1].
 \end{gathered}                                                          \tag{4}
\]
They are all morphisms on the resolution. Work on a fixed open set
where the birational map and its inverse are defined and smooth and
the ranks are as specified above. Use any continuous adelic tangent
norm on \(X\) from a smooth proper model outside finitely many primes,
and the induced determinant norm. Write \(w\) for the wedge of an
integral basis of \(T_{\mathbb Z}\), transported to this tangent
space. The canonical line is dual to the determinant of the tangent
bundle. Thus, with the usual absolute values,
\[
                       h_{K_X}(y)=\sum_v\log\|w\|_v+O(1).                 \tag{5}
\]
Differentials of the projective morphisms (4) are bounded at every
place, with bound one at almost all finite places for the standard
integral norms. Indeed the morphisms and differentials spread out
over the integers after a finite localization. At each remaining
place take a projective coordinate of largest absolute value as
denominator and use compactness on the corresponding closed chart.
This controls derivatives of all coordinate ratios in that chart.

Here are the local estimates. At a finite prime \(v\) write
\(T_v=T_{\mathbb Z}\otimes\mathbb Z_v\) and similarly for \(W_v\).
Differentiating the affine coordinates of the first two maps in
(4) sends the unit tangent lattice into \(T_v\), up to a bounded
factor at the fixed exceptional primes. We quantify the additional
index that comes from the other two maps.

* For \(v\mid D\), the third map permits \(D\) as denominator by
  (1). Thus we can impose on a tangent vector \(u\in T_v\)
  \[
          dF_i(u)-(F_i/D)\,dD(u)\in D\mathbb Z_v,
               \qquad F_i=F(\lambda,x_i).                                 \tag{6}
  \]
  The unit tangent lattice maps into this sublattice up to the same
  type of bounded factor. On \(W_v\) this gives exactly
  \(F'_x(\lambda,x_i)u_i\in D\mathbb Z_v\) for all \(i\).
  The index in \(T_v\) is at least the index of the intersection in
  \(W_v\), by injection on quotients. Multiplying these latter
  indices over \(v\mid D\) gives
  \[
               [W_{\mathbb Z}:W_0],\qquad
               W_0=W_{\mathbb Z}\cap\prod_i\mathcal L_{x_i},             \tag{7}
  \]
  identifying \(W_{\mathbb Z}\) with its last \(kd\) coordinates.
  The exact derivative equations already hold on \(W\) since the
  corresponding polynomial equations hold on \(Y\).
  Formula (7) follows by reduction of a basis modulo \(D\) and CRT.
* At \(\ell\), put \(b_0=(x_i-x_1)_{i>1}\) and choose a nonzero
  component \(b_*\) of largest \(\ell\)-adic absolute value.
  The fourth map gives
  \[
                        db_0(u)-(b_0/b_*)\,db_*(u)
                                   \equiv0\bmod\ell                         \tag{8}
  \]
  since \(b_*\) is divisible by \(\ell\). On \(W_\ell\) the reduction
  of this condition forces the list of differences to lie in a line.
  The subspace of all \(kd\) coordinates allowed by this requirement
  has dimension at most \(d+1\) over \(\mathbb F_\ell\).
  Saturation makes reduction of \(W_\ell/\ell W_\ell\) injective in
  the coordinate space. Thus the index in \(T_\ell\) is at least
  \(\ell^{r-d-1}\).

To see the sign in (5), the wedge of a basis of \(T_v\) has norm
one in the corresponding integral norm. If the image of the
tangent unit ball is inside an integral sublattice of index \(I\),
the norm of this wedge in the original tangent space is at least
\(I\). This follows by taking the determinant of the change of
basis. At the fixed exceptional primes a fixed scaling of the
unit ball suffices, contributing a bounded loss for fixed \(Y,k\).
Hence
\[
                   \prod_{v<\infty}\|w\|_v
             \gg [W_{\mathbb Z}:W_0]\,\ell^{r-d-1}.                       \tag{9}
\]

At infinity use the ordinary Euclidean norm on the coordinate
spaces. For an affine vector \(u\) of size \(\le R\), differentiating
the inverse of the projective chart \([1:u]\) costs \(O(R)\) in
every direction except a single direction of cost \(O(R^2)\).
Here \(R\ge1\). Indeed with normalized coordinates
\((y_0,y')\) in the maximal chart, \(u=y'/y_0\), and
\[
                   du=(dy'-u\,dy_0)/y_0 .
\]
The second summand has rank at most one. For the two groups in
(4) use \(R=H^C,H\). The contribution of basis minors with
exactly \(c\) parameter columns and \(r\) other columns is therefore
bounded above by
\[
                  O\big(H^{C(c+1)+r+1}\|w\|_\infty\big).
\]
At least one such minor in coordinate space is
\(\gg\operatorname{covol}(W_{\mathbb Z})\): extend a basis of
\(W_{\mathbb Z}\) to one of \(T_{\mathbb Z}\), use a nonzero
integral minor of the \(c\) projected rows, and take a largest
minor of the \(r\) kernel rows. The latter comparison is the
Cauchy–Binet formula, including the empty-minor convention.
Consequently
\[
                   \|w\|_\infty
       \gg \operatorname{covol}(W_{\mathbb Z}) H^{-Ca-C-r-1}.              \tag{10}
\]
All covolumes in (10) use Euclidean measure in the real span.
Combining (9) and (10) introduces \(\operatorname{covol}(W_0)\).
Every nonzero vector of \(W_0\) has length at least
\(H^{1-\delta}\) by (2). Disjoint balls in the span of \(W_0\)
with centers in this lattice and radii \(H^{1-\delta}/2\) give
\[
                  \operatorname{covol}(W_0)\gg_r H^{(1-\delta)r}.
\]
This proves (3).

## Choosing a fixed variety

Suppose that the theorem fails, and take a sequence \(H_j\to\infty\)
with more than \(H_j^\epsilon\) solutions of (1), (2).
At each index choose a prime \(\ell_j\) coprime to \(D_j\) in
\([H_j^\theta,2H_j^\theta]\), where \(\theta=\epsilon/(3d)\).
Such a prime exists for large \(j\) by the prime number theorem,
since at most \(C/\theta\) primes this large divide \(D_j\).
In one residue class modulo \(\ell_j\) there is then a set \(S_j\)
of at least \(2^{-d}H_j^{2\epsilon/3}\) solutions.

Here is an explicit way to avoid any uniformity question concerning
Vojta's exceptional subsets. Fix a nonprincipal ultrafilter on the
indices, put \(K=\prod_{\mathcal U}\mathbb Q\), and view \(S=\prod_{\mathcal U}S_j\)
inside \(K^d\). This is uncountable, by encoding initial segments
of infinite binary sequences of lengths tending to infinity in the
sets \(S_j\). Let \(z\) initially be the tuple of parameters
\(\lambda,D\) in \(K\). Adjoin to it finitely many elements of
\(S\) so as to minimize
\[
             e=\max_{x\in S}
                   \operatorname{trdeg}_{\mathbb Q(z)}\mathbb Q(z,x).
\]
The minimum is attained because these maxima are integers from
zero to \(d\). We have \(e\ge1\) by uncountability, as the algebraic
closure of a finitely generated field inside \(K\) is countable.
The number of coordinates \(a\) in the resulting tuple \(z\) is
now fixed. This enlargement retains \(|z_j|\le H_j^C\).

Choose \(k\ge2\) after fixing \(a\). Successively choose
\(x_1,\ldots,x_k\in S\) each adding transcendence degree \(e\)
over all coordinates chosen before it. This is possible by minimality.
The vanishing ideal over \(\mathbb Q\) of \((z,x_1,\ldots,x_k)\)
defines a fixed integral variety \(Y\), with relative dimension
\(r=ke\) over the closure of the parameter image. Its generic
differential ranks are these dimensions by characteristic zero.
It is geometrically integral since \(\mathbb Q\) is algebraically
closed in \(K\): any element of \(K\) satisfying a fixed nonzero
polynomial over \(\mathbb Q\) agrees on an ultrafilter-large set
of indices with one of its finitely many rational roots.
The equations \(E=0\) hold on \(Y\), and the list of differences
and \(D\) are generically nonzero.

For every fixed proper closed subset of \(Y\) the representative
tuples belong to \(Y\) and avoid that subset on an ultrafilter-large
set of indices. Indeed choose finitely many equations of \(Y\)
and one additional equation that does not vanish at the generic
tuple. Closed subsets over an algebraic closure can also be avoided
by adjoining their finitely many conjugates. Thus we can apply
(3) and the assumed height inequality to these rational tuples.
For the latter use the big bundle pulled back from the product
of the first two projective spaces in (4), with degree one on each.
This map is birational onto its image, and \(h_A\le(C+1)\log H_j+O(1)\).
We obtain
\[
             (r-d-1)\theta\le\delta r+Ca+C+1+\eta(C+1)
\]
by dividing by \(\log H_j\) and letting \(j\) tend to infinity
along the ultrafilter. Fix for instance \(\eta=1\).
As \(\theta>\delta\), this is impossible for \(k\) sufficiently
large, chosen after \(a\). This proves the theorem.

No assertion here supplies a lower bound on the number of solutions
of (1). In applications one must separately establish the lower
bound on tangent minima wherever this counting theorem is used.


## Lean coverage

[DerivativeSlice](Dec29FXDerivativeSlice.lean), theorem
\(\texttt{difference_bound}\), verifies the cardinality bound
\(|K|^{d+1}\) over any finite field \(K\) for the allowed differences
in (8), including the reference row. All height inequalities,
p-adic tangent norms, the application of Vojta, and the counting
theorem itself are on paper.
