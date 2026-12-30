# Local shears and bounded affine minima

This paper proof replaces the section on possible algebraic components in
[the finite-place entropy argument](Dec29FXAffineFinite.md). In particular
it removes the use of the homogeneous orbit classification in EL Theorem
5.6. It retains the earlier entropy and recurrence step through the
production of a nontrivial unipotent invariance, using EL Theorem 4.3 and
Lemmas 5.4–5.5. Here EL refers to
[Einsiedler and Lindenstrauss](https://arxiv.org/pdf/2307.04163).
The end of this note gives details on some of the entropy estimates used
there and in [the adelic argument](Dec29FXAffineRigid.md). No assertion in
this note is Lean verified.

## A local statement

Take a finite set \(S\) of primes and \(r\in S\). Write
\(V=S\cup\{\infty\}\), \(R=\mathbb Z[1/S]\),
\(Q_V=\prod_{v\in V}\mathbb Q_v\). Use row translations and the group
\[
 P=\left\{(g,y)=\begin{pmatrix}g&0\\y&1\end{pmatrix}:
                  g\in\mathrm{SL}_3,\ y\text{ a row}\right\}.
\]
Write \(X_S=P(R)\backslash P(Q_V)\), and use the notation
\[
 \begin{split}
 \rho(g,y)&=\min\{\|w g_\infty+y_\infty\|_\infty:
              w\in R^3,\ w g_s+y_s\in\mathbb Z_s^3\ (s\in S)\},\\
 v_j&=y_jg_j^{-1}\qquad(j\in V).
 \end{split}
\]
The zero section \(Z_S\) consists of the points where \(v_j=W\) for
every \(j\in V\), for one row \(W\in R^3\). This uses the sign opposite
to the row called \(w\) in the definition of the zero section in the
finite-place argument.

For \(s\in S\), the matrix \(D_s^0\) has component
\(\operatorname{diag}(s^{-2},s,s)\) at \(s\) and identity elsewhere.
Use the transformations
\[
       T_s(g,y)=(gD_s^0,s^{-4}yD_s^0).
\]
For points \(x\) choose a Borel section \((g,y)\) with all finite
components integral, so \(g_s\in\mathrm{SL}_3(\mathbb Z_s)\) and
\(y_s\in\mathbb Z_s^3\). Such sections exist by the integral
representatives in the finite-place argument and local sections for
the discrete left quotient. The remaining ambiguity in this choice is
left multiplication by \(P(\mathbb Z)\).

Suppose \(\mu\) is a probability on \(X_S\) invariant under every \(T_s\).
All right displacements in the next two statements act at \(r\) alone.
Let \(C\) be fixed and finite.

1. Suppose \(a\ne0\) is a fixed row eigenvector of \(D^0_{r,r}\) over
   \(\mathbb Q_r\), and for \(\mu\)-almost every \(x\)
   \[
                     \rho(x(I,t a))\le C
                          \qquad(t\in\mathbb Q_r).
   \]
   Then the projection of \(\mu\) to the linear quotient
   \(X_S^0=\mathrm{SL}_3(R)\backslash\mathrm{SL}_3(Q_V)\) has compact
   support.
2. Suppose \(\beta\in\mathbb Q_r^2\) is a fixed nonzero column. For
   \(\mu\)-almost every \(x\) suppose some row \(\gamma\in\mathbb Q_r^2\),
   allowed to depend on \(x\), satisfies
   \[
   \begin{split}
       S_t&=\begin{pmatrix}1&0\\ t\beta&I_2\end{pmatrix},\qquad
       y_t^{\,*}=(\tfrac12 t^2\gamma\beta,\ t\gamma),\\
       \rho(x(S_t,y_t^{\,*}))&\le C
                                  \qquad(t\in\mathbb Q_r).
   \end{split}                                                     \tag{1}
   \]
   Then \(\mu(Z_S)=1\).

The second statement uses all parameters in (1) at each such point,
with the same \(\gamma\) throughout. Its proof will force \(\gamma=0\)
and recover the common row \(W\) from scalar congruences.

## Fixed local eigenvectors

For any fixed nonzero column eigenvector \(b\) of \(D^0_{r,r}\),
the coordinates of \(g_r b\) are linearly independent over \(\mathbb Q\)
at almost every point. For a fixed nonzero row eigenvector \(a\),
the same holds for \(a g_r^{-1}\). Only finitely many such assertions,
each for a specified vector, will be needed.

To see the column assertion, let
\[
       V_x=\{z\in\mathbb Q^3:z g_r b=0\}
\]
be a space of rational rows. This is a countable-valued measurable
function. At a time \(m\) for \(T_r\) write the chosen representative
at the new point with a prime. Then for a single \(B_m\in\mathrm{SL}_3(R)\)
\[
     g'_j=B_m g_j(D_{r,j}^0)^m,\qquad
     V_{T_r^m x}=V_x B_m^{-1}.
\]
By recurrence, almost every point has arbitrarily large positive
return times \(m\) with the same rational space and \(g'\) in a fixed
compact set. Indeed, partition by the value of the space and use an
increasing compact exhaustion for the chosen linear representatives.

If \(1\le k=\dim V_x\le2\), take a nonzero rational exterior generator
\(z\in\bigwedge^k V_x\). At these return times
\(z(\bigwedge^k B_m)=c_m z\) with \(c_m\in R^\times\).
Both \(c_m\) and \(c_m^{-1}\) are rational eigenvalues of matrices
over \(R\), so are in \(R\). The product formula gives
\[
 \prod_{j\in V}\|z(\bigwedge^k g'_j)\|_j
   =\prod_{j\in V}\|z(\bigwedge^k(g_j(D_{r,j}^0)^m))\|_j .
\]
The left side stays bounded above and away from zero. On the right
only the \(r\)-factor varies. The exponents of \(r\) on the diagonal
are \(-2,1\) for \(k=1\) and \(-1,2\) for \(k=2\), disregarding
multiplicity. Thus the right side tends to zero or infinity, an
impossibility. This proves the column assertion. For the row assertion
use the rational column annihilator of \(a g_r^{-1}\), which transforms
by \(B_m\) on the left, and the same proof with inverses acting on
columns. In particular, by using \(a=(1,0,0)\), almost surely
\[
                (g_r^{-1}q)_1\ne0
                  \qquad(0\ne q\in\mathbb Z^3).                  \tag{2}
\]

## Pure translations

Scale \(a\) to make it integral at \(r\). At a typical point, for
each \(m\ge1\) choose an integral row \(b_m\equiv a g_r^{-1}\bmod r^m\).
For \(t=j/r^m\), \(j\) integral, the rows allowed in the definition
of \(\rho(x(I,t a))\) are exactly
\(\mathbb Z^3-jb_m/r^m\), by integrality of the finite representatives.
The fractions \(jb_m/r^m\bmod\mathbb Z^3\) become dense in the real
three-torus as \(m\) grows. Indeed for every nonzero integral column
\(q\) we have \(a g_r^{-1}q\ne0\). For large \(m\), the average of
\(\exp(2\pi i j b_m q/r^m)\) over \(0\le j<r^m\) is therefore zero.
Approximation by trigonometric polynomials proves convergence of the
uniform probabilities to Haar measure.

By continuity, every translate of the real linear lattice
\(\mathbb Z^3g_\infty\) has minimum at most \(C\). This implies a
uniform bound below for its shortest nonzero length. In fact choose
lattice points within \(C+1\) of \(4(C+1)e_i\) in maximum norm for the
three coordinate rows \(e_i\). They are independent by strict diagonal
dominance. Any nonzero lattice vector completes two of these bounded
vectors to a triple with nonzero integral determinant. The claimed bound
follows. The lattice compactness criterion and the compact integral
finite factors give compact closure in \(X_S^0\), proving statement 1.

## Small integral columns in prescribed local classes

For statement 2 rescale the parameter so \(\beta\in\mathbb Z_r^2\)
is primitive, rescaling \(\gamma\) by the same factor. Put
\[
       P_*=g_r\binom{0}{\beta},\qquad
       \Lambda_m=\{q\in\mathbb Z^3:q\in\mathbb Z_r P_*+
                                      r^m\mathbb Z_r^3\}.
\]
Work at a point satisfying (1), (2) and the independence assertion
for \(P_*\). The latter uses the fixed eigenvector \((0,\beta)\)
as a column. The lattice \(\Lambda_m\) has determinant \(r^{2m}\)
by primitivity, and its row dual satisfies
\[
        r^m\Lambda_m^*
          =\{z\in\mathbb Z^3:zP_*\in r^m\mathbb Z_r\}.             \tag{3}
\]
This follows by testing \(r^m\mathbb Z^3\) and any integral lift of
\(P_*\bmod r^m\).

By independence, the first minimum of (3) tends to infinity.
Consequently \(\lambda_3(\Lambda_m)=o(r^m)\), using Euclidean
successive minima. Indeed the cross product of vectors at the first
two minima divided by \(\det\Lambda_m\) gives a nonzero dual vector
of length at most \(\lambda_1\lambda_2/\det\Lambda_m\ll1/\lambda_3\)
by Minkowski's second theorem. Rounding in three independent vectors
at the successive minima gives covering radius \(o(r^m)\).

We will also use a basis \(q_i\) with \(\|q_i\|_2\ll\lambda_i\),
so that \(\prod_i\|q_i\|_2\ll\det\Lambda_m\). For this take the flag
of real spans of independent vectors at the successive minima.
At each stage take a generator of the new rank-one quotient of the
intersections of \(\Lambda_m\) with these spans. Its orthogonal component
off the previous span has length at most \(\lambda_i\). Subtract
multiples of the previous basis vectors to bound the remaining
component by half the sum of their lengths. This gives the stated
basis bounds.

## Eliminating the translation part in (1)

Given an integral column \(q\), write
\[
             g_r^{-1}q=\binom{A}{B},\quad
              A\in\mathbb Z_r,\quad B\in\mathbb Z_r^2 .
\]
Suppose a parameter \(t\in\mathbb Q_r\) satisfies
\[
                  A\in r^m\mathbb Z_r,\qquad
                  B-t\beta A\in r^m\mathbb Z_r^2 .                \tag{4}
\]
By (1) choose \(w_t\in R^3\) in the minimum problem at this parameter.
It obeys \(\|w_t\|_\infty\ll_x 1\), since its real image is bounded
and the real components of the representative are fixed. It is
integral outside \(r\), because the other finite components stay
integral. The local condition at \(r\) gives
\[
        (w_tg_r+y_r)S_t+y_t^{\,*}\in\mathbb Z_r^3.
\]
Multiply by \(S_t^{-1}g_r^{-1}q\), which lies in \(r^m\mathbb Z_r^3\)
by (4). We obtain
\[
     (w_t+v_r)q+t\gamma B-\tfrac12 t^2\gamma\beta A
                                     \in r^m\mathbb Z_r.          \tag{5}
\]

Suppose \(\gamma\ne0\). Put \(d=\min_i\operatorname{ord}_r\gamma_i\)
and fix an integer \(D>|d|+3+\operatorname{ord}_r(2)\). Choose
\(b_0\in\mathbb Z_r^2\) with
\(\operatorname{ord}_r(\gamma b_0)=d\) and with reduction outside
the line of \(\beta\). This avoids two proper linear subspaces of
\(\mathbb F_r^2\), possible also at \(r=2\).

For each large \(m\) choose an integral column \(q\) in the local class
\[
      q\in r^m g_r\binom{0}{b_0}+
                         \mathbb Z_r P_*+r^{m+D}\mathbb Z_r^3,
             \qquad \|q\|_2=o(r^m).
\]
The integral members of this class are a nonempty coset of
\(\Lambda_{m+D}\), by reduction modulo \(r^{m+D}\). Its covering
radius gives the bound since \(D\) is fixed. We have \(q\ne0\) by the
choice of \(b_0\), so (2) gives \(A\ne0\). Moreover
\[
         A\in r^{m+D}\mathbb Z_r,\qquad
         B=b\beta+r^m b_0+r^{m+D}b_1
                 \quad (b\in\mathbb Z_r,\ b_1\in\mathbb Z_r^2).
\]
Use \(t=b/A\), \(\delta=r^{-d-1}\) and \(t'=t+\delta\).
Both parameters satisfy (4). The change in the last two terms
of (5) is
\[
       \delta\gamma(B-t\beta A)-\tfrac12\delta^2\gamma\beta A.
\]
The first term has exact order \(m-1\), and the second has order
at least \(m+D-d-2-\operatorname{ord}_r(2)\ge m\).
Subtracting (5) at the two parameters shows
\((w_{t'}-w_t)q\) has exact order \(m-1\). It is integral outside
\(r\), hence is a nonzero integer multiple of \(r^{m-1}\). Its
real size is \(o(r^m)\), a contradiction. This proves \(\gamma=0\).

## Recovering the common rational row

Now for every \(m\) and every nonzero \(q\in\Lambda_m\) we can fulfill
(4) by writing \(B=b\beta\bmod r^m\) and using \(t=b/A\), by (2).
Taking \(\gamma=0\) in (5) yields an integer
\[
        f(q)=-w_t q,\qquad |f(q)|\ll_x\|q\|_2,\qquad
                  f(q)-v_r q\in r^m\mathbb Z_r .
\]
Integrality follows from the congruence and integrality outside \(r\).
There is no need to make the choices additive in \(q\).

Use a basis \(q_1,q_2,q_3\) of \(\Lambda_m\) as above. Define the
rational row \(W_m\) by \(W_m q_i=f(q_i)\) for the three chosen lifts.
By the product bound on basis lengths and Cramer's rule,
\(\|W_m\|_\infty\ll_x1\). The denominator divides \(r^{2m}\).
The congruences give
\[
                   (W_m-v_r)\Lambda_m\subset r^m\mathbb Z_r .
\]
Testing \(r^m\mathbb Z^3\) makes \(W_m-v_r\) integral at \(r\).
Thus \(W_m\) is an integral row. Testing an integral lift of
\(P_*\bmod r^m\) gives \((W_m-v_r)P_*\in r^m\mathbb Z_r\).
There is a constant subsequence, giving a row \(W\in\mathbb Z^3\)
with
\[
                          (W-v_r)P_*=0 .                         \tag{6}
\]
By independence it is unique even among rational rows.

Write this row as \(W(x)\). It is measurable by uniqueness and
countability. Work on a conull set where the assertions hold also
at all translates by the countable action. At \(T_s x\) for any
\(s\in S\), the change to the chosen representative is left
multiplication by some \((B,d')\in P(R)\), giving
\[
    g'_j=B g_jD_{s,j}^0,\qquad
    v'_j=(s^{-4}v_j+d')B^{-1},\qquad
    P'_*=\xi B P_*,\quad \xi\ne0 .
\]
The last equality uses that \((0,\beta)\) is an eigenvector at \(r\).
By (6) and rational uniqueness,
\(W(T_s x)=(s^{-4}W(x)+d')B^{-1}\). Therefore the measurable rows
\(u_j(x)=(v_j-W(x))g_j\) satisfy
\[
                  u_j(T_s x)=s^{-4}u_j(x)D_{s,j}^0 .              \tag{7}
\]
At infinity the map on the right strictly contracts every nonzero
row. At \(j=s\) its diagonal entries are \(s^{-6},s^{-3},s^{-3}\),
all strictly expanding in \(s\)-adic norm. By invariance and
recurrence to annuli the respective rows vanish almost surely.
Using all \(s\in S\) yields \(v_j=W(x)\) at every place. This proves
statement 2.

## Application to the finite-place theorem

Assume \(|S|\ge2\). The finite-place theorem asserts that an invariant
probability supported on \(\rho\le C\) with zero mass on \(Z_S\)
has zero entropy on the linear projection for every \(T_p\).
Suppose it has positive linear entropy for \(p\in S\). Use the
[finite-place proof through unipotent invariance](Dec29FXAffineFinite.md#positive-entropy-forces-unipotent-invariance),
choosing \(r\ne p\). Recall its reduction to an ergodic \(\mu\) with
the same hypotheses and positive linear entropy for \(p\). It gives
an invariant ergodic probability \(\nu\) on the extended space
\(Y=X_S K\) supported on \(\rho\le C\). This is the image under the
product map of a probability on \(X_S\times K\) projecting to \(\mu\).
Here \(K\) has trivial real component, and finite components
\(\operatorname{diag}(\alpha^{-1}I_3,\alpha^3)\) for local units
\(\alpha\).

The resulting invariance of \(\nu\) is under a nontrivial algebraic
unipotent group \(I\) at \(r\) in the lower block group of type
\(1+2+1\), normalized by
\(\operatorname{diag}(r^3,1,1,r^{-3})\). It contains either a pure
translation group as in statement 1 or a group as in (1), possibly
with \(\gamma=0\). To verify this, write a nonidentity element as
\(\exp(N)\), using the finite logarithm and exponential for unipotents,
where
\[
          N=\begin{pmatrix}0&0&0\\ \beta&0&0\\ z&\gamma&0\end{pmatrix}.
\]
The group contains \(\exp(tN)\) for every \(t\in\mathbb Q_r\)
since this holds for all integers and the defining equations are
polynomial. Conjugation by the indicated diagonal multiplies
\((\beta,\gamma)\) by \(r^{-3}\) and \(z\) by \(r^{-6}\). The
\(z\)-part is central. Taking products of the two commuting
one-parameter groups therefore separates the two weights. A nonzero
\(z\)-part gives translations in the first coordinate. With \(z=0\),
\(\beta=0\) gives translations in the last two coordinates, and
\(\beta\ne0\) gives the group (1).

For almost every lifted pair \((x,k)\), \(xk\) is in the support of
\(\nu\), hence its entire \(I\)-orbit is in that support. Writing
\(x k i=x(k i k^{-1})k\) leaves the linear part of \(i\) unchanged
and multiplies the translation by the unit \(\alpha_r^4\). Thus
pure translations still have the same parameter range. For (1) the
column \(\beta\) stays fixed and the row becomes \(\alpha_r^4\gamma\),
which is permitted to depend on the point. Disintegrating over \(x\)
gives the required bounds for \(\mu\)-almost every \(x\).

Statement 2 would contradict \(\mu(Z_S)=0\). Statement 1 gives
compact linear support, contradicting positive entropy by the
[linear zero entropy lemma](Dec29FXRigid.md#a-zero-entropy-assertion)
with the extra finite factors retained as in the finite-place proof.
This completes the replacement.

## Details on the preceding entropy steps

We record three clarifications to the arguments used before the
application above.

* **Finite entropy.** For the one-step translation in the ambient
  quotient one can use a left-invariant metric upstairs with the usual
  real and finite local charts. The induced quotient map for the
  action is Lipschitz with some \(L>1\), by bounded distortion of
  conjugation. Every compact set can be covered by \(O_K(\delta^{-d})\)
  balls of radius \(\delta\) for fixed \(d\), by the local charts.
  For a given finite partition with \(M\) atoms take disjoint compact
  cores leaving mass less than \(\epsilon<1/2\). Cover their union by
  \(O(L^{dN})\) balls of radius \(c L^{-N}\), taking \(2c\) less than
  the distance between different cores. For starts in the union,
  the initial ball index determines the name at every time up to
  \(N-1\) at which the point lies in some core. Record the exceptional
  times and their names. For starts outside, record the entire name.
  By invariance the entropy of the exceptional time indicators is at
  most \(N H_2(\epsilon)\), by subadditivity and the binary entropy
  function. The resulting upper bound for the entropy rate is
  \(d\log L+H_2(\epsilon)+2\epsilon\log M\). Let \(\epsilon\) tend
  to zero before taking the supremum over partitions.
* **Independence of returns.** In EL §4.3 the separation is on
  \(u_i^{-1}\) in a left-invariant metric. If two matrices
  \(h u_i^{-1}z_i^{-1}h^{-1}\) agree, then
  \(u_j u_i^{-1}=z_j^{-1}z_i\). Thus the distance between
  \(u_j^{-1}\) and \(u_i^{-1}\) equals that between \(z_j,z_i\),
  strictly less than twice the return radius. One can use the
  ultrametric in the finite component supporting \(U\).
* **The last diagonal entry.** Once the rational return matrix has
  its top right column zero by the product formula, it is block
  lower triangular of type \(3+1\). So are \(h\) and \(u\), so
  \(z^{-1}\) must be block lower triangular too. The last diagonal
  entry of the return matrix is then exactly \((z^{-1})_{44}\).
  In particular the large possible \(p\)-adic entries of \(u^{-1}\)
  create no error here. This rational entry is an \(S\)-unit, is
  positive at infinity and has norm one at each prime in \(S\),
  so equals one.

## An elementary information bound for the adelic step

The two-sided information estimate used for
[(7) in the adelic argument](Dec29FXAffineRigid.md#the-adelic-spaces-and-a-zero-entropy-exclusion)
also follows from Birkhoff's theorem and a counting bound. Let
\(T\) preserve a probability \(\sigma\), be invertible and have zero
entropy. Take a countable partition \(\eta\) of finite entropy, such
as the first-return partition there. Its entropy rate is zero by
finite truncation, since conditioning the partition on a truncation
has entropy tending to zero and the error per time is bounded by
this conditional entropy.

Fix a positive block length \(l\) and let \(\mathcal B\) be the join
of the partition over \(0,\ldots,l-1\). Write \(A_j(x)\) for the
\(\mathcal B\)-atom of \(T^{lj}x\) and \(J_k(x)\) for the entire
atom at times \(-kl,\ldots,kl-1\). For every \(\epsilon>0\),
\[
           \sigma(J_k(x))\ge e^{-\epsilon k}
                          \prod_{j=-k}^{k-1}\sigma(A_j(x))
\]
eventually for almost every \(x\). Indeed summing the masses of
the violating intersections costs at most \(e^{-\epsilon k}\), by
summing the products over all block names. Apply Borel–Cantelli.
Two-sided Birkhoff for \(T^l\), then \(\epsilon\downarrow0\), bounds
the limsup of the negative log mass per time by
\[
      \frac1l\mathbb E_\sigma\!\left[
          -\log\sigma(\mathcal B(x))\ \middle|\ \mathcal I_{T^l}
                               \right](x),
\]
with \(\mathcal I_{T^l}\) the invariant sigma algebra. The same
limsup bound holds over all symmetric intervals by monotonicity and
rounding up to the next full block. The integral of this upper bound
is \(H_\sigma(\mathcal B)/l\), tending to zero with \(l\). Thus the
limsup is zero almost surely, with no ergodicity assumption. The
Bowen ball inclusion proved by the first-return partition in the
adelic argument gives its claimed probability lower bound.
