# Varying the center of the linear-ratio construction

Consider the smooth cubic surface $S$ with equation $x^3+y^3+z^3=nw^3$. For $n=114$, every fixed algebraic curve over $\mathbf Q$ outside the coordinate planes contains at most finitely many rational centers for which a rule $L(P)=2$ gives a genus-zero double cover of a smooth conic. The argument concerns this family of constructions. It does not determine the set of individual qualifying centers on $S$ or the integral points on the cubic.

## The norm and its line divisors

Normalize an affine center to $P=(u,v,w,1)$ and work over the splitting field of the cubic lines, with $\tau^3=n$. For a nonparabolic center, the two points of the tangent divisor $\theta$ are the solutions of $a=b=0$ in the plane of directions $(X,Y,Z,0)$, where $a=u^2 X+v^2Y+w^2Z$ and $b=uX^2+vY^2+wZ^2$. The genus-zero condition makes $\theta$ twice a rational degree-one divisor class, as in the [fixed-center proof](ratio_pencil.md). Every cubic line projects to a bitangent of the branch quartic. Hence the norms of the bitangent linear forms at $\theta$ have equal square classes over the fixed splitting field, by Weil reciprocity.

For a bitangent with coefficient vector $\ell$, the ratios of these norms are the ratios of $b((u^2,v^2,w^2)\times\ell)$, up to squares. This follows by writing $b|_{a=0}$ as a binary quadratic and evaluating it at the zero of each linear form. For the line $X+Y=0,\ Z=\tau W$, the bitangent is proportional to $(w-\tau,w-\tau,-u-v)$. With $s=u+v$ the value is
\[
N_w=\tau^2 s(\tau-w)\big(s^3-(\tau-w)^3\big)/3 .
\]
Cyclic permutation gives $N_u,N_v$. Writing $T=u+v+w$, $r_w=(T-w)/(\tau-w)$ gives $N_w=\tau^2(T-\tau)(\tau-w)^4(r_w^3+r_w^2+r_w)/3$. These formulas can be checked by reducing the polynomials modulo $u^3+v^3+w^3-\tau^3$.

Over the algebraic closure rescale to $x^3+y^3+z^3=W^3$. A line indexed by $(k,r,t)$ has $X_i+rX_j=0,\ X_k=tW$ where $r^3=t^3=1$ and $i,j$ are the other two indices. Its norm has, up to common factors and constant squares, the five linear factors
\[
s,\quad h,\quad s-h,\quad s-\zeta h,\quad s-\zeta^2h,
\qquad s=X_i+rX_j,\quad h=W-X_k/t .
\]
This follows from the displayed $N_w$ by a coordinate scaling preserving the Fermat cubic. Each factor cuts out three cubic lines. For each norm one line occurs five times and ten occur once.

The identification of the 27 lines and the exceptional divisor with the 28 bitangents is also given in Section 2.1 of [Casalaina-Martin and Zhang, *The moduli space of cubic surface pairs via the intermediate Jacobians of Eckardt cubic threefolds*](https://arxiv.org/pdf/2002.09861).

The 26 norm ratios give a cover of degree 64. Indeed, the matrix of divisors modulo two, with one column per cubic line, has rank six. The parity of a principal divisor determines its square class over the algebraically closed field because the Picard group of the smooth cubic surface has no torsion. The 27 columns are distinct and nonzero. The sum of the three corresponding columns at each triple point is zero. These assertions and the incidence counts below are exact computations in $\mathbf Q(\zeta_6)$ performed by [center_cover.py](center_cover.py).

Blow up the 18 triple points of the lines and normalize this blown-up surface in the cover. Denote the result by $V$. No exceptional divisor ramifies because its inertia is the sum of the three local inertia vectors. The strict transforms of the lines have only ordinary transverse intersections, with linearly independent inertia at every crossing. Thus $V$ is smooth, locally given at a crossing by taking two independent square roots. Its canonical class is the pullback of $(7H-\sum E_i)/2$, where $H$ is the hyperplane class. For a curve off the lines, intersection with the sum of all 27 lines gives $\sum_i\operatorname{mult}_{E_i}\le3H\cdot C$. Each line contains two triple points. These inequalities prove ampleness by the surface Nakai criterion. Intersecting the canonical class gives $K_V^2=2064$. Stratifying the blown-up surface into the complement of the strict transforms, their open parts, and their 81 double points gives $e(V)=64(54-108/2+81/4)=1296$.

These Chern numbers also give the qualitative finiteness of rational and elliptic curves on this smooth surface by [Bogomolov, *Families of curves on a surface of general type*](https://www.mathnet.ru/php/archive.phtml?jrnid=dan&option_lang=eng&paperid=41270&wshow=paper).

## Three differentials detect every nonparabolic rational curve

On the normalized affine surface $x^3+y^3+z^3=1$ put
\[
g_x=\frac{x(dx)^2}{1-x^3},\qquad
\Omega_z=\frac{g_x+g_y-g_z}{xy},
\]
and define $\Omega_x,\Omega_y$ by permutation. Squares here mean symmetric tensor products of differentials. These rational tensors on the cubic become regular on $V$.

* At a generic line above $x^3=1$ only $g_x$ has a pole, with numerator proportional to the square of the differential of $x-\zeta$. The local parameter on the cubic pulls back to the square of a parameter on the cover, so the pole disappears. The same argument applies to every line.
* At $x=0$, the identity $y^2dy+z^2dz=0$ implies equality of $g_y$ and $g_z$ **as quadratic covectors on the surface along the divisor**, since $x^2dx=0$ there. Thus the numerator of $\Omega_z$ vanishes to the order needed. The same holds at $y=0$.
* In homogeneous coordinates the expression for $\Omega_z$ is $(XY)^{-1}\sum_{i=1}^3\epsilon_i X_i(W\,dX_i-X_i\,dW)^2/(W^3-X_i^3)$, with signs $(+,+,-)$. This is regular at the generic point at infinity.
* At a finite triple point only one coordinate $x_k$ is nonzero. In the blowup chart use $(u,v)=(s,sb)$ for the other two coordinates. The cubic equation gives $x_k^3=1-s^3(1+b^3)$ and $x_k^2dx_k=-u^2du-v^2dv$. Modulo tensors whose coefficients lie in $(s^2)$, the sum $g_u+g_v$ and $g_k$ both equal $s(1+b^3)(ds)^2$. If both factors in $xy$ vanish, the minus sign is on $g_k$ and the first-order terms cancel. When only one factor vanishes every numerator term already vanishes to first order.
* At a triple point at infinity the two vanishing coordinates are $X_i$ and $W$. Blow them up as $(X_i,W)=(s,sb)$ in a chart with one nonzero projective coordinate normalized to one. The $i$th homogeneous numerator term has order at least two, since $W\,dX_i-X_i\,dW=-s^2db$. Each other term has leading tensor $-(dW)^2$. If the prefactor vanishes, those terms have opposite signs and their constant terms cancel.

These codimension-one checks suffice on the smooth cover. Off the 27 lines and the four coordinate planes, $dx,dy,dz$ are three distinct cotangent directions. Their squares form a basis of the three-dimensional symmetric square. The signs in the three $\Omega_i$ give an invertible coefficient matrix with determinant four. Consequently these regular tensors span that symmetric square. Every pullback to the normalization of a rational curve must vanish, since a projective line has no regular quadratic differentials. In characteristic zero this excludes every nonconstant rational curve on $V$ that projects outside the stated divisors.

## Elliptic images lie on diagonal quadrics

Swapping $z$ and $-W$ gives the automorphism $(x',y',z')=(-x/z,-y/z,1/z)$ of the normalized surface. It permutes the branch lines and triple points and preserves the equal-square-class cover, since it permutes the bitangents intrinsically. Equivalently, the same divisorial regularity checks apply to the transformed tensor. The fourth regular tensor $\Omega_W$ obtained by substituting these coordinates in $\Omega_z$ satisfies
\[
\Omega_W=-x^2\Omega_x-y^2\Omega_y-z^2\Omega_z.
\]
Substitution and $x^2dx+y^2dy+z^2dz=0$ verify the identity exactly. On an elliptic normalization each of the four restrictions equals a constant times one quadratic differential. The spanning result ensures that the constants of the first three cannot all vanish at a generic point. Hence an elliptic image outside the indicated divisors lies on a diagonal quadric.

Choose six independent ratio functions from the displayed matrix. Over the algebraic closure their square roots generate the full cover. One finite extension of the line-splitting field suffices to realize all remaining dependencies and the normalization, independently of the center. At a qualifying rational point all six nonzero values have square roots already in the line-splitting field, giving a rational point of this cover over the chosen fixed extension. No affine rational point at 114 lies on a geometric cubic line, since each line forces one coordinate to be a cube root of 114 times a cube root of unity. For any fixed geometrically integral curve, remove its singularities and the finitely many exceptional points of each covering component. An infinite set of lifted points then gives infinitely many points on one component normalization over a single number field. Its genus is at most one by Faltings. [Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*](https://doi.org/10.1007/BF01388432) If its image is nonplanar, the diagonal quadric determined above is unique and defined over $\mathbf Q$. Here is the degree argument. The rational Picard group of $S_{114}$ has rank one generated by $H$. Indeed Galois conjugation $\tau\mapsto\zeta\tau$ acts on the 27 lines like the geometric deck transformation of the map $S\to\mathbf P^2$ which forgets $W$. These lines generate the geometric Picard group. Pulling back a pushed-forward divisor shows that three times an invariant class is a multiple of $H$. The hyperplane class is primitive because a geometric line has intersection one with it. Thus a degree-three rational divisor is a plane section. A nonplanar curve in a quadric must be the full degree-six complete intersection. A second quadric with this same restriction would be proportional to the first, since the class is $2H$ and no quadratic equation vanishes on the whole cubic.

For a rational diagonal quadric $\sum q_i X_i^2=0$ of full rank, singular points of its intersection with the cubic correspond to the nonempty subsets on which the sum of the four numbers
\[
q_0^3,\quad q_1^3,\quad q_2^3,\quad q_3^3/114^2
\]
vanishes. Indeed the gradient equations force $X_i$ to equal a common multiple of $q_i/c_i$ on the support and zero elsewhere, where $c=(1,1,1,-114)$. Each singularity is an ordinary node. The quadratic term of the constrained equation is diagonal and nondegenerate in the four homogeneous directions, with coefficients proportional to $q_i$ on the support and $-q_i$ off it. Restricting to the tangent hyperplane and quotienting by the radial direction leaves a nondegenerate form of dimension two.

At most two subsets can have zero sum. A pair containing the fourth term would make 114 a cube. A triple of the first three contradicts Fermat's theorem at exponent three. A zero full sum cannot coexist with a zero pair or triple. Three zero triples would force the first three numbers to be equal and the fourth to be minus twice one of them, impossible since $114/2$ is not a cube. Two zero pairs among the first three force them to have magnitudes equal. Any additional zero triple then also forces the fourth to be plus or minus twice a cube. Finally, a pair and two triples require the complementary entries omitted by the two triples to be equal, again forcing the first three to have equal magnitudes or the fourth to vanish. Thus an integral degree-six section, with arithmetic genus four, retains geometric genus at least two.

For rank three, project from the missing coordinate to the smooth plane conic in the other three coordinates. The missing coordinate cubed equals a binary sextic on the parametrized conic over the algebraic closure. A multiple root corresponds to a zero-sum subset of the remaining three nonzero numbers by the same constrained gradient calculation. Its multiplicity is exactly two because the quadratic term is nondegenerate along the conic. Three nonzero numbers have at most two nonempty zero-sum subsets. The curve therefore has at most two ordinary cusps, and its normalization again has genus at least two. A rank-two or rank-one quadric has only plane components.

## Plane sections

The elementary plane calculation also gives quantitative genera. For each of the three norms from $N_u,N_v,N_w$, the odd support on the cubic consists of 11 lines. For two distinct norms the symmetric difference consists of 16 lines. A rational tangent plane at any affine rational center for 114 meets these lines in 16 distinct points. At infinity a line crossing on the tangent plane would force equal squares of two center coordinates, which the repeated-coordinate obstruction at 19 excludes. A finite crossing has its nonzero affine coordinates in $\tau\mu_6$. Its incidence would require $\tau^2$ to lie in $\mathbf Q(\zeta_6)$, which is impossible. Thus the double cover of the tangent cubic normalization has genus seven.

A rational plane with nonzero constant term also avoids all finite line crossings, by the same field-degree argument. At infinity it contains at most three triple points, removing at most two odd intersections each. A plane through the origin gives one or two rational linear incidence conditions on its coefficients for each of the 99 crossings. The 13 coefficient lines involved give 39 strata. The verifier checks a representative from every stratum. Apart from the three tritangent planes $X_i+X_j=0$ which contain no affine rational center, all three 16-line covers have no branch points only for a coordinate plane. In every other case one of the three covers has at least six branch points. This gives genus at least two even for a rational plane-section normalization.

At a coordinate-zero center $(u,v,0,1)$ all the tested classes really agree. For any projected line form $\ell$ one gets $b((u^2,v^2,0)\times\ell)=114uv\,\ell_z^2$. The polar quadric is then a cone, and its tangent divisor is double. The arguments for a nonsingular polar quadric do not classify genus-zero members at these centers.

The exact local blowup expansions, the fourth tensor identity, and the finite combinatorics of singular supports are independently executable with [center_differentials.py](center_differentials.py). These geometric results have not been formalized in Lean. Degenerate conics at a split nonparabolic polar quadric constitute an additional case outside the smooth-conic statement.
