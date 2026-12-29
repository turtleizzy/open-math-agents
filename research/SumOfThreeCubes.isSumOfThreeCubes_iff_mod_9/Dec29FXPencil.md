# The elliptic curve in the orthogonal space and a count on every fiber

Use \(A(x,U,0)=M(x)+K(U)\) and \(D(x,U)=\det A(x,U,0)\)
from [Witt](Dec29FXWitt.md). Put \(F(x)=\sum x_i^3\),
\(s=\sum U_i,\ e=\sum_{i<j}U_iU_j,\ C=s^2-3e,\ t=s/3\).
Throughout the paper proof the characteristic differs from 2 and 3.
In the counting statements the ground field is \(k=\mathbb F_q\).
Write \(E\) for the smooth plane curve \(F(\xi)=0\) and
\(a_q=q+1-\#E(k)\).

There is an exact decomposition of the unweighted \(x\)-sum at
**every** \(U,n\) into cubic norm forms in \(U\). The coefficients are
computed from two degree-three covers of a projective line, one from
the elliptic curve and one from another projective line. A correction
on at most two planes is needed when the field has cube roots of unity
other than one. In particular each ordinary summand in the corresponding
character sum has the Fourier symmetry of the original sum.

This concerns complete sums. No lower bound on the number of small
integer representatives is inferred.

## Coordinates for the answer

Let \(\rho(x_1,x_2,x_3)=(x_2,x_3,x_1)\). For \(\xi\in E\) put
\[
 d=3\xi-(\textstyle\sum\xi_i){\bf1},\qquad
 V=V(d)=(d_1d_2,d_2d_3,d_3d_1),\qquad l=\sum V_i .
\]
Here \({\bf1}=(1,1,1)\). The projective direction \(d\) lies on the
line \(P:\sum d_i=0\). It exists everywhere on \(E\).
For a representative \(d=(a,b,-a-b)\), the fiber consists of
\([\xi]=[r{\bf1}+d]\) with
\[
            r^3+2(a^2+ab+b^2)r-ab(a+b)=0.                         \tag{1}
\]
The three coordinates of \(V\) span the quadratics on \(P\), and
\(\sum_{i<j}V_iV_j=0\). In particular \(d\mapsto V\) identifies
\(P\) with a smooth conic. If \(l\ne0\), put
\[
        L_j(U)=\frac{\rho^j V\cdot U}{l},\qquad
        N_d(U)=L_0(U)L_1(U)L_2(U).
\]
These three linear forms are an orthonormal frame for the dot
product, and their values have sum \(s\) and second elementary
symmetric function \(e\). They are permuted by \(\rho\) on \(d\).

A rational cyclic class is an orbit under \(\rho\) over \(\bar k\)
preserved as a set by Frobenius. Count **distinct** classes throughout.
For \(l\ne0\), a class of \(d\)'s has size three. It is *split* if
its members are rational and *nonsplit* if Frobenius cycles them.
For a rational cyclic class, \(N_d\) is defined over \(k\).
In the split case it is a product of three independent rational
linear forms. Otherwise it is the field norm of \(L_0\) from the
cubic extension, with the trace pairing on that extension carried
back to the dot product.

Define the following numbers.
* \(\nu\) counts rational cyclic classes of \(\xi\) on \(E\)
  with \(l\ne0\) and \(N_{d(\xi)}(U)=n\).
* \(\mu\) counts nonsplit rational cyclic classes of \(d\) on \(P\)
  with \(l\ne0\) and \(N_d(U)=n\).
* \(\iota\) counts \(d\in P(k)\) with \(l=V\cdot U=0\).
* \(b=\#\{z\in k:z^3=n-t^3\}\).

Then
\[
 \boxed{\quad \#\{x\in k^3:D(x,U)=n\}
    =q^2+a_q+q\left(\nu-\frac32\mu+\frac32\iota(b-1)\right).\quad}    \tag{2}
\]
In particular for \(C\ne0\) the parenthesis is simply
\(\nu-3{\bf1}_{f\ {\rm irreducible}}\) for
\(f(Z)=Z^3-sZ^2+eZ-n\).

## The rank-one curve and a second determinant

Set \(J=M({\bf1}),\ Q(\xi)=J M(\xi)\) and
\[
                  R(\xi)=M(\xi)^2 J^2 .
\]
As \(M(\xi)^3=F(\xi)I\) and \(\det M=F\), we have
\(M(\xi)^\#=M(\xi)^2\) as a polynomial identity, with \(\#\)
denoting the adjugate. Hence \(Q^\#=R,\ \det Q=3F\).
Direct multiplication gives
\[
 R=A(X,V,0),\qquad M(\xi)R=F(\xi)J^2,\qquad
 \operatorname{tr}(R A(x,U,0))=V\cdot U.                            \tag{3}
\]
The coordinates \(X\) are given in
[Dec29FXPencil.lean](Dec29FXPencil.lean).
The six quadratics \((X,V)\) have coefficient determinant \(729\)
in the monomials \((\xi_1^2,\xi_2^2,\xi_3^2,\xi_2\xi_3,\xi_1\xi_3,
\xi_1\xi_2)\). Thus \(R\) is a linear isomorphism from symmetric
matrices, evaluated on \(\xi\xi^{\mathsf t}\), into the space \(L\)
of the matrices \(A(x,U,0)\). On \(E\), \(R\) has rank one.

Here is a composition identity on the singular locus of the
companion symmetric determinant. For triples \(a,c\) put
\(B(a,c)=\sum a_i^2 c_i\). Then
\[
 \det(R(a+c)-R(a)-R(c))
    =9(9B(a,c)B(c,a)-F(a)F(c)).
\]
Indeed the matrix is \((M(a)M(c)+M(c)M(a))J^2\) and the claim
follows by expansion. If \(k_0F(a)=3B(a,c)\), the right hand side
is \(9F(a)F(k_0a-c)\). For \(a={\bf1}\) the matrix is
\(3M(c_1+c_2,c_2+c_3,c_3+c_1)\). Thus the plane of interest is one
of a family of planes obtained by fixing a factor of a split
symmetric form. See [Dec29FXPolar.lean](Dec29FXPolar.lean).

For the inverse of the rank-one construction, put
\(B_v=(M(e_1)v,M(e_2)v,M(e_3)v)\) for a nonzero column \(v\).
Its rank is at least two. Otherwise a projective line would lie on
the smooth cubic \(E\). Also \(M(\xi)\) has rank two on \(E\)
since rank at most one would kill every derivative of its determinant.
It follows that
\[
         E\longrightarrow E_v:\det B_v=0,\qquad
             \xi\longmapsto \ker M(\xi)
\]
has inverse \(v\mapsto\ker B_v\), both regular by the minors.
Here \(\det B_v\) is nonzero as a polynomial, for example at
\(v=(0,1,0)\). The cubic \(E_v\) is smooth. At a singularity a
nonzero left null row \(c^{\mathsf t}\) of \(B_v\) would satisfy
\(c^{\mathsf t}M(\xi)=0\) by determinant differentiation.
Then \(M(\xi)^\#\) would be proportional to \(vc^{\mathsf t}\),
forcing all derivatives of \(F\) to vanish since
\(c^{\mathsf t}M(e_i)v=0\). Thus every rank-one point
\([vc^{\mathsf t}]\in\mathbb P(L)\) is exactly \([R(\xi)]\)
by (3) and uniqueness of the two null lines.

## The direct count when a simple rational root exists

The characteristic polynomial of \(A(x,U,0)\) is
\(Z^3-sZ^2+eZ-D(x,U)\). If \(f\) has a simple root \(\lambda\in k\),
each matrix at the required level has a unique right eigenline for it.
Count pairs of \(x\) and such lines \([v]\). For \(v\notin E_v\)
there is one solution of
\[
                B_v x=(\lambda I-K(U))v.
\]
For \(v\in E_v\) there are \(q\) or zero according as
\(V\cdot(U-\lambda{\bf1})=0\) or not, by (3). The answer is
\[
 q^2+a_q+q\,\#\{\xi\in E(k): V\cdot (U-\lambda{\bf1})=0\}.          \tag{4}
\]
This counts the constant term correctly since
\(\#\mathbb P^2(k)-\#E_v(k)=q^2+a_q\).

The equation for \(d=(a,b',-a-b')\) here is
\[
 -(U_3-\lambda)a^2+(U_1-U_2-U_3+\lambda)ab'
                       -(U_2-\lambda)b'^2=0.                      \tag{5}
\]
Its discriminant is \(s^2-4e+2s\lambda-3\lambda^2\), the square
of the difference of the other two roots. Every class with
\(l\ne0,N_d(U)=n\) has exactly one member with \(L_0=\lambda\),
by simplicity and the first two symmetric functions. In a rational
class this member is rational. The same applies to the classes
of \(\xi\). Hence \(\mu=0\) and the regular part of (4) is \(\nu\).

The exceptional directions \(l=0\) are the two eigenlines of
\(\rho\) on \(P\), rational exactly when \(q\equiv1\bmod3\).
Their \(V\)'s are the isotropic lines in \({\bf1}^\perp\).
Thus \(V\cdot U=0\) for such a direction implies \(C=0\), and
\(f(Z)=(Z-t)^3-(n-t^3)\). If that direction is rational and
a simple rational root exists, \(b=3\). There are three rational
\(\xi\)'s over the direction, as one sees in (1) with
\(d=(1,\omega,\omega^2)\) or its reverse, where \(\omega\)
is a primitive cube root of unity. This proves (2) in this case.

## The irreducible case via the three projections

Suppose \(f\) is irreducible. Work first over \(\bar k\) and label
the roots \(1,2,3\) in Frobenius order. Let \(S\) be the cubic
surface obtained by homogenizing \(D(x,U)=n\) with coordinate \(w\).
The plane at infinity cuts out the smooth cubic \(E\), so the surface
is integral. For each \(i\), it has an alternative equation
\[
          \det(M(x)+w(K(U)-\lambda_i I))=0 .
\]
The matrix has rank two everywhere on the surface, by simplicity
on the affine chart and smoothness of \(E\) at infinity.
Its right kernel gives a morphism \(\pi_i:S\to\mathbb P^2\)
whose restriction at infinity is always the same map \(E\to E_v\).

Here are details on the six centers of each projection, including
possible coincidences. The graph is the incidence variety
\[
           B_v x+w(K(U)-\lambda_i I)v=0 .
\]
Away from \(E_v\) one recovers a unique point with \(w=1\).
Near any point of \(E_v\), eliminate two of the \(x\)-coordinates
using an invertible minor. This leaves one equation
\(z x'+g w=0\) in a projective line, where \(z\) is a local
equation of \(E_v\), and \(g\bmod z\) is, up to a unit,
\(V\cdot(U-\lambda_i{\bf1})\). Indeed the remaining row on \(E_v\)
is a local choice of the left null row in (3).
The centers are precisely the two fibers (1) cut out by (5).
The two directions are distinct, and each fiber has length three.
No multiplicity exceeds two since a triple root in (1) would force
\(a^2+ab+b^2=ab(a+b)=0\). In local parameters at a center the ideal
is \((z,y^m)\) where \(m=1,2\). The incidence equation is the blowup
of this ideal. One ordinary blowup suffices for \(m=1\). For \(m=2\)
there is an ordinary double point with equation \(z x'=y^2\) on
one chart. The minimal resolution amounts to two ordinary blowups
on the plane, first at the center and then at the point on the
strict transform of \(E_v\) above it. The strict transform of the
first exceptional divisor is contracted to the double point. These
claims also follow by substituting \(z=y z'\) in the ideal and
blowing up the remaining \((z',y)\).

Use the common minimal resolution \(\widetilde S\). Write \(D_i\)
for the pullback of a line by \(\pi_i\), \(H\) for the hyperplane
class of \(S\), and \(D_1=\ell\). In the first plane model the
geometric Picard lattice has orthogonal basis \(\ell,e_1,\ldots,e_6\),
where the \(e\)'s are **total** exceptional classes, and diagonal
\(1,-1,\ldots,-1\). We have \(H=3\ell-\sum e=-K_{\widetilde S}\)
by the strict transform of \(E_v\). Every \(D_i\) has square one
and intersects \(H\) in three. Moreover
\[
             D_1+D_2+D_3=3H,\qquad D_iD_j=4\quad(i\ne j).            \tag{6}
\]
The determinant of the three right eigenlines is a section of the
sum on the left, nonvanishing over the affine chart by simplicity.
Its divisor is supported on the single irreducible \(E\), with
multiplicity three by intersecting with \(H\). This also proves the
pairwise intersection numbers by intersecting with each \(D_i\).

For point counting we use the geometric Picard space over \(\mathbb Q\)
modulo the classes of the contracted curves. Each double center replaces
two tags \(e',e''\) by a single class \(e'=e''\) in this quotient.
The projective count on \(S\) satisfies
\[
               \#S(k)=q^2+1+q\operatorname{Tr}(\sigma\mid
                          {\rm Pic}(\widetilde S)_{\mathbb Q}/
                            \langle\text{contracted curves}\rangle).
                                                                        \tag{7}
\]
Here \(\sigma\) permutes geometric objects by raising coordinates to
the \(q\)-th power. For the lattice and trace formula see
[Blache and Hallouin, §§1.1–1.3, Proposition 1.15 and Theorem 1](https://www.math.univ-toulouse.fr/~hallouin/Documents/ClassificationSingulardelPezzo.pdf).
Indeed the smooth weak del Pezzo count uses the full Picard trace.
Each rational double point subtracts \(q\), since its exceptional
conic has \(q+1\) rational points. The geometric exceptional curves
of these nodes are disjoint and permuted, giving (7). Inverting the
Frobenius convention gives the same trace by the intersection form.

### Which lines correspond under Frobenius?

The actual exceptional line at a center of \(\pi_i\) has affine
direction \(\xi\) and meets \(E\) at \(\xi\). Along it the matrix
is \(A_0+b' M(\xi)\) with \(A_0\in L\). In a Jordan basis
\(M(\xi)\) has ones on the first superdiagonal and zeros elsewhere.
The first column of \(A_0\) is \((\lambda_i,0,0)^{\mathsf t}\).
As \(\operatorname{tr}(A_0M(\xi))=0\), the matrix is upper triangular.
If the other diagonal entries are \(\lambda_j,\lambda_k\) in that
order, call the line \(L_{ik}\), also retaining its label \(\xi\).
It has degree one for \(\pi_j\) and degree two for \(\pi_k\).
In fact the right eigenvectors for the middle and last entries,
normalized with last nonzero coordinate one, have first coordinates
of respective degrees one and two in \(b'\), with leading coefficients
nonzero by distinctness. These degrees also apply to the total tags
at a double center, as their difference is contracted.

For \(l\ne0\), the three successive diagonal entries are
\(L_0(U), L_1(U), L_2(U)\). To see the last, the left kernel of
\(M(\xi)\) is a fixed left eigenline of the family. Transposition
followed by conjugation by \(\left(\begin{smallmatrix}-1&0&0\\0&0&1\\0&1&0\end{smallmatrix}\right)\)
swaps the last two coordinates of both \(x,U\) in \(A(x,U,0)\).
Thus the analogue of (3) for the left line uses
\((V_3,V_1,V_2)=\rho^2 V\). The middle entry follows by taking trace.

The ordering still depends only on \(d\) at \(l=0\). Here
\(\rho^2 V=\kappa V\) with \(\kappa\) a primitive cube root of
unity, and the last entry is \(t+\kappa(\lambda_i-t)\).
For a direct verification by specialization, hold \(U\) and
\(\lambda_i\) fixed at their given values and vary \(\xi\) locally.
Along the varying direction replace \(U\) by
\[
 U+\frac{\lambda_i l-V\cdot U}{V\cdot Z}\,Z
\]
for a constant vector \(Z\) with denominator nonzero at the point.
This keeps the first entry equal to \(\lambda_i\). The linear system
for \(x\) admits a regular local choice by the same invertible minor
as above, and the diagonal entries in the nilpotent flag vary regularly.
Both \(V\cdot(U-t{\bf1})\) and \(\rho^2 V\cdot(U-t{\bf1})\)
vanish to order at least two in the direction at \(l=0\).
Indeed the centered vector is zero or proportional to the isotropic
\(V\) there, and the dot product with this fixed isotropic vector
cuts the conic tangentially there. Equivalently apply (5) with
\(\lambda=t\). Since \(l\) has a simple zero as a quadratic on
the line \(P\), the last-entry formula follows on specializing.

In the plane model for \(\pi_1\), write \(A\) for the tags of type
\(L_{13}\) and \(B\) for those of type \(L_{12}\). We use these letters
only in this line calculation. Each group is one full direction fiber
of length three. Indeed the ordering is constant within each fiber,
and by (6) the coefficients \(m_i\) in
\(D_2=4\ell-\sum m_i e_i\) sum to nine. They are one on \(A\) and
two on \(B\) by the preceding degree computation.

For a tag of \(A\), Frobenius sends its actual line to \(L_{21}\).
In the first plane this has class
\[
                  2\ell-\sum e+e_a,\qquad a\in A.                    \tag{8}
\]
For a tag of \(B\), the image is \(L_{23}\), of class
\[
                  \ell-\sum_{j\in B} e_j+e_b,\qquad b\in B.          \tag{9}
\]
Here and below sums use all six tags with repetitions before passing to
the quotient. For (8) the degree in the first plane is two. The
strict transform has \(H\)-degree one and square \(-1\) by adjunction,
as it is a smooth rational curve. Consequently the integral
multiplicities have sum and sum of squares both five. They are five
ones and one zero. Intersecting with \(D_2\) puts the omitted tag in
\(A\). For (9) the degree is one, and the same calculation gives
two ones, both on \(B\).

It remains to know which label is omitted. On \(E\), restriction of a
tag is its point \(\xi\), also for both total tags at a double center.
Each triple restricts in sum to \(H|_E\), since (1) is projection
from \([{\bf1}]\). Hence (8) sends the omitted point to its translate
by \((H-\ell)|_E\), and (9) uses the opposite translate.
The first translation is \(\rho\). For detail, take
\(P_0=(1:-1:0)\) as origin and \(P_1=(0:1:-1)\).
The line \(v_2-2v_3=0\) on the kernel plane pulls back to
\(2P_0+P_1\). Near \(P_0\), using column two of \(M(\xi)^\#\),
the equation is \(\xi_3(\xi_1+\xi_2+\xi_3)=0\), with order two
since \(\xi_1+\xi_2=0\) is the flex tangent. At \(P_1\) the kernel
is spanned by \((-2,2,1)\). As \(H|_E=3P_0\), the translate is
\(P_0-P_1\). The fixed-point-free cyclic permutation on \(E\) is a
translation, since otherwise its linear part minus the identity is a
nonzero endomorphism and hence surjective, giving a fixed point.
Since \(\rho P_1=P_0\), the asserted sign follows.

Thus on the Picard quotient the omitted label in (8) equals the
original one precisely when \(\sigma\xi=\rho\xi\). For (9) the
condition is \(\sigma\xi=\rho^2\xi\). For a regular direction these
are exactly the fixed cyclic classes counted by \(\nu\), each once.
Indeed \(L_0=\lambda_1\) selects a unique representative, and in
the two groups \(L_1=\lambda_2\) and \(L_2=\lambda_2\) respectively.
For exceptional directions in the irreducible case, \(q\equiv1\bmod3\)
and the three \(\xi\)'s are individually rational, so none satisfies
the required rotation.

The diagonal contribution of \(\ell\) is four. The negative terms
in (8) and (9) each contribute minus three, including any double
centers, since the sum of multiplicities in each triple is three.
The omitted terms contribute \(\nu\). Subtracting \(\#E(k)\)
from (7) gives \(q^2+a_q+q(\nu-3)\).

For clarity, in this case \(\mu=2-\iota\). The two distinct directions
in (5) give a cyclic class each outside \(l=0\). The class is
Frobenius-stable because its cyclic order of the three eigenvalues
is unchanged by Frobenius. To check uniqueness, if \(C\ne0\) the
two cyclic orders determine \(V/l\) uniquely by its dot products
with \({\bf1},U,\rho U\), which are a basis. If \(C=0\) and \(U\)
is nonconstant, exactly one direction in (5) is regular and the
other is exceptional. Its two rotations are the regular directions
for the other two roots. For constant \(U\) both directions are
exceptional. A regular class cannot split because the roots are not
rational. When \(\iota>0\) we have \(b=0\). These facts give (2).

## The triple root

It remains to consider \(f(Z)=(Z-t)^3\). Subtract \(tI\), giving
\(U'=U-t{\bf1}\) of sum and second coefficient zero. If \(U'\ne0\),
it is isotropic and defined over \(k\), so \(q\equiv1\bmod3\).
The equation \(V\cdot U'=0\) has the unique direction
\([V]=[U']\), by (5) and isotropy. The right-kernel count that gave
(4) now gives \(q^2+a_q+3q\) pairs. There are three rank-one
matrices, by (3) and the three points of \(E\) above this direction.
Each contributes \(q+1\) kernel lines rather than one. There is no
zero matrix, so the answer is \(q^2+a_q\). No regular direction can
give the required product, as the associated orthogonal map fixes
\({\bf1}\) and cannot send \(U'\) to zero.

If \(U'=0\), the count is \(1+(q-1)\#E(k)\). Here every regular
class gives \(N_d(U)=n\). There are \(\#E(k)\) rational cyclic
classes on \(E\) in all. Indeed for each \(j=0,1,2\) the equation
\(\sigma\xi=\rho^j\xi\) has \(\#E(k)\) solutions over \(\bar k\)
because \(\rho\) is a translation and \(\sigma-1\) a nonzero
endomorphism. The three-element orbits give the claim. The exceptional
directions remove \(\iota\) rational classes. On the line \(P\) the
equations \(\sigma d=\rho^j d\) each have \(q+1\) distinct solutions
as maps of degree \(q\) and one with transverse intersections, and
\(\iota\) are exceptional in each. Thus
\(\mu=2(q+1-\iota)/3,\ \nu=\#E(k)-\iota\). This proves (2)
also in the final case.

## Fourier consequence

Let \(\chi\) be a nontrivial multiplicative character extended by zero,
\(\psi\) a nontrivial additive character and \(G=\sum_z\chi(z)\psi(z)\).
For \(d\) representing a regular rational cyclic class, put
\[
 w(d)=\#\{\text{rational cyclic classes on } E
                        \text{ above the class of } d\}
                 -\tfrac32 {\bf1}_{d\ {\rm nonsplit}}.
\]
By (2), with one summand per regular class,
\[
 \sum_x\chi(D(x,U))
    =q\sum_{[d]}w(d)\chi(N_d(U))+
                 \tfrac{3q}2\iota\sum_{z\in k}\chi(t^3+z^3).          \tag{10}
\]
For each individual regular class,
\[
 \sum_U\chi(N_d(U))\psi(U\cdot B)= G^3\bar\chi(N_d(B)).
\]
In the split case this follows by separating the three orthonormal
coordinates. Otherwise apply the field Gauss identity over the cubic
extension with \(\chi\) lifted by norm and \(\psi\) by trace.
Its Gauss sum is \(G^3\), as can be seen without a lifting theorem.
Give a monic polynomial weight \(\chi(\prod r_i)\psi(\sum r_i)\)
using its roots with multiplicities. The weights multiply and the
sums over all monic quadratics and monic cubics vanish separately.
For each monic cubic the number of ordered triples of rational roots
giving it, minus the number of cubic-extension elements whose three
conjugates give it, equals three times the number of distinct rational
roots minus three. This follows in the five factorization types,
including the two repeated-root types. The weighted sum of this
difference is zero by factoring out one rational linear factor in
the root-count term. This proves the identity. The correction term
in (10) therefore has the same Fourier transformation by subtraction
from the [full identity](Dec29FXWitt.md).

## Scope of the checks

[Dec29FXPencil.lean](Dec29FXPencil.lean) checks the coordinate
and consistency identities in (1), (3), the orthonormal frame
via the first two symmetric functions, the characteristic polynomial
and (5)'s discriminant. [Dec29FXPolar.lean](Dec29FXPolar.lean)
checks the split-pair calculation. The geometry, counts (2) and (4),
and decomposition (10) are paper arguments. As an independent
arithmetic check I enumerated the counts for all \(U,n\), up to
scalar translation and symmetry of \(U\), at
\(q=5,7,11,13,17,19,23\).
