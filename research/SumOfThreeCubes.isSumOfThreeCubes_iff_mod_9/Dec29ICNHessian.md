# Integral descent from a unimodular Hessian

Write \(T=(T_{ijk})\) for a symmetric tensor with three indices in
\(\{1,2,3\}\) and integer entries. Put
\[
 T(X)_{ij}=\sum_k T_{ijk}X_k,\qquad
 G(X)=X^t T(X)X,\qquad H(X)=\det T(X).
\]
In particular \(T(X)\) is the matrix of second derivatives of \(G\)
divided by six. This integrality convention includes the multiplicities
three and six of mixed terms in the cubic \(G\).

**Theorem.** Suppose there are real linear forms \(L_i\) such that
\[
        H=L_1 L_2 L_3,\qquad |\det(L_1,L_2,L_3)|=1.                  \tag{1}
\]
Then \(G\) is the sum of the cubes of three integral linear forms of
determinant one. No smoothness assumption or rationality assumption on
the displayed factorization is required. Conversely every such sum
has (1).

In particular the test below uses two integer equations and no local
equivalence conditions. Its level variable occurs linearly in the
first equation. An integral construction passing both equations would
suffice for the three-cube problem. The descent does not supply this
construction for general \(n\).

## Splitting the lines over the integers

Apply the real Minkowski convex body theorem to the body
\[
   |L_1+L_2|<3/2,\qquad |L_1-L_2|<3/2,\qquad |L_3|<1 .
\]
Its volume is \(3\cdot3\cdot2/2=9>8\). At a nonzero lattice point
in the body we have \(|4L_1 L_2|<9/4\), so \(|H|<1\).
Consequently \(H\) has a nonzero rational zero.

The three factors are independent. They determine three projective
linear forms defined over \(\overline{\mathbf Q}\), by unique
factorization over algebraically closed fields. A transitive Galois
action on them is impossible: all conjugates of a vanishing form would
vanish at the rational zero. Hence there is a rational factor. One
can also see this without Galois theory. At a zero of just one factor,
the nonzero differential is a rational multiple in projective
coordinates of that factor. At a common zero of two factors the
quadratic Taylor term is a scalar multiple of their product, so the
quotient of \(H\) by this rational quadratic is the remaining linear
form up to scaling.

Take a primitive integral representative of the rational factor,
and use an integral unimodular change of variables making it \(X_1\).
Write the three real factors as
\(\alpha X_1,\ aX_1+bX_2+cX_3,\ dX_1+eX_2+fX_3\).
The quadratic obtained by restricting \(H/X_1\) to \(X_1=0\)
has integer coefficients and discriminant
\(\alpha^2(bf-ce)^2=1\). Its two distinct rational factors lift to
rational factors of \(H/X_1\): after rational changes and scalings of
the two variables the restriction is \(X_2 X_3\), and the coefficients
of \(X_1 X_2,X_1 X_3\) determine the two extensions.

Now \(H=h\ell_1\ell_2\ell_3\) with primitive integral \(\ell_i\).
By Gauss's lemma \(h\) is integral and (1) gives
\(|h\det(\ell_1,\ell_2,\ell_3)|=1\). Absorb the sign in one form
and change variables by the resulting unimodular matrix. The cubic
tensor stays integral, and its determinant polynomial transforms by
the square of the determinant and change of variables. Thus we have
\[
                             H=X_1X_2X_3.                            \tag{2}
\]

## Recovering the cubic from its determinant

Write \(A_i=T(e_i)\). The coefficient of \(X_1X_2X_3\) in \(H\)
is congruent modulo two to the determinant of
\(D=(T_{iij})_{ij}\). Indeed, the terms using a three-cycle cancel
in characteristic two and a transposition gives a square times a
linear form. Thus \(D\) is invertible modulo two. There is no
nonzero rational \(w\) with
\[
                           w^t A_i w=0\quad(1\le i\le3).
\]
Otherwise take \(w\) primitive integral. Reduction gives
\(D^t(w_i^2)_i=0\) in characteristic two.

By (2), \(A_i\) is singular and all first derivatives of \(H\) at
\(e_i\) vanish. If \(A_i\) had rank two, its adjugate would be
\(\lambda w w^t\) for a rational null vector \(w\ne0\) and
\(\lambda\ne0\). The three derivative equations would say
\(\lambda w^t A_j w=0\) for every \(j\), a contradiction.
Thus all three matrices have rank at most one. Their images are
independent lines since \(A_1+A_2+A_3\) is invertible. The vectors
\(A_i e_j=A_j e_i\) therefore vanish for \(i\ne j\).
It follows that \(G\) is diagonal and (2) gives the product of
the three integer coefficients as one. The signs are cubes and
the order of the three forms can be chosen to make their determinant
one. Conversely, for \(G=\sum (L_i X)^3\) the matrix is
\(L^t\operatorname{diag}(LX)L\), proving the converse.

## A test using one quartic and one binary cubic discriminant

Write \(A=A_1,B=A_2,C=A_3,\ t=\det A\) and use \(\#\) for the
adjugate. Suppose \(t\ne0\). Form the binary cubic
\[
        J(y,z)=\det[e_1,w,A^\#T(w)w],\qquad w=(0,y,z)^t .
\]
The two equations are
\[
                (BA^\#C)_{23}=(CA^\#B)_{23},\qquad
                            \operatorname{disc}J=t^2.               \tag{3}
\]
Here the discriminant of \(ay^3+by^2z+cyz^2+dz^3\) is
\(b^2c^2-4ac^3-4b^3d-27a^2d^2+18abcd\).

**Test.** For \(t\ne0\), (3) is equivalent to integral equivalence
of \(G\) with \(X_1^3+X_2^3+X_3^3\). In particular \(T_{111}\)
is a sum of three integer cubes. For the construction of the tensor
one may also choose any other pivot with nonzero determinant by
permuting variables.

To prove sufficiency set \(M(x)=A^{-1}T(x)\). The first row and
column of \(BA^\#C\) already agree with those of its transpose
since \(Be_1=Ae_2,\ Ce_1=Ae_3,\ Be_3=Ce_2\).
Thus the first equation says \(M(e_2),M(e_3)\) commute.
All the \(M(x)\) commute, and \(M(e_1)=I,\ M(x)e_1=x\).
A matrix commuting with every \(M(x)\) is determined by its first
column, by applying it to \(M(x)e_1\). Hence
\(M(x)M(y)=M(M(x)y)\). This defines a commutative associative
algebra with unit \(e_1\).

Over \(\mathbf C\) triangularize the commuting matrices in the same
basis. Denote their diagonal entries as linear forms in \(x\)
by \(\ell_i\), so \(\ell_i(e_1)=1\) and
\(\ell_i(M(x)y)=\ell_i(x)\ell_i(y)\). The forms are independent.
Indeed if two diagonal forms coincide, any \(w\) has a repeated
eigenvalue. Choose \(w\) with \(J(w)\ne0\), so \(1,w,w^2\) are a
basis of the algebra. Its multiplication matrix has minimal polynomial
of degree three. If that polynomial has a repeated root, then the
discriminant of the binary index form is zero, as the following
calculation also shows.

For a basis \(1,u,u^2\) with \(u^3=h_0+h_1u+h_2u^2\), the index
form for \(v=yu+zu^2\) is
\[
  \det[1,v,v^2]_{(1,u,u^2)}
      = y^3+2h_2 y^2z+(h_2^2-h_1)yz^2-(h_0+h_1h_2)z^3.
\]
It is the product over pairs \(i<j\) of
\(y+(\lambda_i+\lambda_j)z\) where the \(\lambda_i\) are the three
roots, counted with multiplicity, of
\(X^3-h_2X^2-h_1X-h_0\). A change of basis preserving the unit
only changes this binary form by an invertible linear substitution
and nonzero constant, since adding a scalar multiple of \(1\) does
not change an index. Thus the three eigenvalues at the chosen
\(w\) are distinct. On \(1,w,w^2\) the three forms now have a
nonsingular Vandermonde matrix.

Let \(L\) have rows \(\ell_i\). Applying \(L\) to the three columns
of the index form gives
\[
                  J(y,z)=\frac{t}{\det L}
                          \prod_{i<j}(\ell_j(w)-\ell_i(w)).
\]
All pair determinants of the three binary factors are \(\pm\det L\).
Consequently \(\operatorname{disc}J=t^4(\det L)^2\).
The positivity implies all three forms are real: a single conjugate
pair would make \(\det L\) purely imaginary. Now
\(H(x)=t\prod_i\ell_i(x)\) and \(|t\det L|=1\), giving (1).
In the other direction, if \(G\) is integrally equivalent to the
sum of three cubes, its diagonalization gives these commuting
matrices immediately. One takes the three integral forms divided
by their nonzero values at \(e_1\) as the \(\ell_i\), and the same
discriminant calculation proves (3).

For clarity, in the notation
\[
 A=\begin{pmatrix}n&u&v\\u&a&b\\v&b&c\end{pmatrix},\qquad
 B=\begin{pmatrix}u&a&b\\a&p&q\\b&q&r\end{pmatrix},\qquad
 C=\begin{pmatrix}v&b&c\\b&q&r\\c&r&s\end{pmatrix},
\]
the first equation is
\[
               (a,p,q) A^\# (c,r,s)^t=(b,q,r) A^\#(b,q,r)^t.
\]
In particular \(n\) enters only linearly. For \(u=1,\ v=0\),
put \(l=na-1\). It reads
\[
 (ac-b^2)^2+ab s-ac r-2b^2r+3bcq-c^2p+
 l(qs-r^2)+nb(qr-ps)+nc(pr-q^2)=0.
\]
The four coefficients of \(J\) in descending order are
\[
 \begin{aligned}
 ab+lq-nbp,\quad ac+2b^2+2lr-nbq-ncp,\quad
 3bc+ls+nbr-2ncq,\quad c^2+nbs-ncr.
 \end{aligned}
\]

## Verification scope

[Hessian.descent](Dec29ICNHessian.lean) proves the full forward
direction of the theorem with determinant a unit, allowing either
orientation. It assumes (1) only on integer vectors. The same module
gives the three-cube conclusion for the first diagonal entry. A
unipotent integer shear with first column \((1,m,m^2)^t\) provides
a pivot for the [real descent](Dec29ICNHessianReal.lean).

The formal proof uses the [volume argument](Dec29ICNHessianVolume.lean)
above. For rationality it uses
[field identities](Dec29ICNHessianField.lean) and
[projective normalization](Dec29ICNHessianProjective.lean) in place
of the projective splitting proof. In brief, divide each real row by
its nonzero first entry to give a matrix \(M\). The product of the
coordinates of \(Mv\) is rational for every integer \(v\), and so is
\(\det M\). Expanding at the first basis vector gives rationality of
the first two elementary symmetric functions of \(Mv\), and hence all
pairwise dot products. At a nonzero \(z=Mv\) of coordinate product
zero, its Vandermonde product is rational by polarization with any
\(y=Mw\) for which \(\det[\mathbf1,z,y]\ne0\). The two remaining
coordinates have rational sum and product, and the product times their
difference is rational as well. Thus \(z\) is rational, and all \(y\)
are rational by their dot products with \(\mathbf1,z,\mathbf1\times z\).

Clearing denominators gives an integral matrix \(B\) with
\(\prod_i(Bv)_i=\pm\det(B)H(v)\). The
[primitive descent](Dec29ICNHessianPrimitive.lean) removes one prime
at a time from its determinant by substituting \((1,m,m^2)^t\) in
the polynomial identity and working over \(\mathbf F_p[m]\).
The remaining argument uses
[adjugates](Dec29ICNHessianMatrix.lean),
[parity](Dec29ICNHessianParity.lean),
[projection identities](Dec29ICNHessianNormalized.lean) and
[integral diagonalization](Dec29ICNHessianSplit.lean). The converse,
choice of orientation, and discriminant test (3) are on paper.
