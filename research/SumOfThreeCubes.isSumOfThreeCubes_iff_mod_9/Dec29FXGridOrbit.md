# Cofactors and conjugacy in the cubic grid

This is a calculation for the grid of [Dec26Grid](Dec26Grid.md).
Three consequences are useful for assessing possible methods.

* A quadratic transformation works on **all inputs**, before imposing
  any equations. It multiplies all three error coordinates by the same
  determinant. On the homogeneous locus it exchanges two coordinates
  of the triple, up to overall scale.
* The homogeneous equations say that a conjugate of the inverse of
  multiplication by \(\theta\) has zero diagonal in the splitting basis.
  Its two oriented products of cyclic entries distinguish the order of
  the coordinates. There is an identity between the permanent of the
  conjugating matrix and its determinant.
* At a fixed twist, the rational grids above one ordered projective
  triple are exactly one orbit under left and right multiplication by
  the cubic field. In particular changing intertwiners or using those
  torus actions cannot improve the denominator of the primitive triple.

The orbit assertions are over the rationals. They do not assert that a
particular orbit contains an integral lift at scale one.

## Setup

Let \(n\ne0\) be a noncube integer. Write \(\theta=\sqrt[3]n\) real,
\(F=\mathbb Q(\theta),\ E=\mathbb Q(\omega),\ L=FE\), where \(\omega\)
is a primitive cube root of unity. Use \(N\) for the norm to \(E\)
on \(L\), including the ordinary cubic norm on \(F\). Write
\(\sigma(\theta)=\omega\theta,\ \sigma(\omega)=\omega\), and a bar for
complex conjugation. Put \(\ell(x+\omega y)=x+y\).

Fix \(q\in E^\times,\ \delta=q\bar q,\ \eta=\delta\bar q\).
For arbitrary \(A\in F,\ B\in L\), define
\[
 \alpha=N A,\quad \beta=\eta N B,\quad\gamma=\bar\beta,\quad
 R=\delta A B\bar B=R_0+R_1\theta+R_2\theta^2 .
\]
Then \(NR=\alpha\beta\gamma\). Identify \(r\in L\) in matrix expressions
with \(\operatorname{diag}(r,\sigma r,\sigma^2 r)\). Use
\[
 U=\begin{pmatrix}0&\bar q&0\\0&0&\bar q\\q&0&0\end{pmatrix},
 \qquad T=\operatorname{diag}(\theta,\omega\theta,\omega^2\theta),
 \qquad X=A+(\sigma^2B)U+(\sigma\bar B)\delta U^{-1}.
\]
The six permutation products in \(X\) are, by sign,
\[
       (\alpha,\beta,\gamma),\qquad (R,\sigma R,\sigma^2R).
\]
Write \(D=\det X=\alpha+\beta+\gamma-\operatorname{Tr}R\), with
\(\operatorname{Tr}\) the cubic trace, and
\(J=S_2(R)-\alpha\beta-\beta\gamma-\gamma\alpha\),
where \(S_2\) is the second elementary symmetric function of the three
conjugates.

The two homogeneous equations are
\[
                 \alpha+\omega\beta+\omega^2\gamma=0,\qquad R_2=0.      \tag{1}
\]
Indeed the first left side is \(N A-\delta\ell(\bar q NB)\).
On (1) use
\[
     NB/q=x+\omega y,\qquad R=\delta^2(-z+d\theta).
\]
Then \(\alpha=\delta^2(x+y)\), \(\beta=\delta^2(x+\omega y)\),
\(x^3+y^3+z^3=nd^3\), and \(D=3\delta^2(x+z)\).
Unless explicitly specified, in discussing (1) below take \(d\ne0\).
Then \(D\ne0\), as \(n\) is a noncube.

## The quadratic map

For \(C\in L\) use \(C^\#=(\sigma C)(\sigma^2 C)\). Set
\[
 q'=\bar q,\qquad A'=A^\#-\delta B\bar B,\qquad
 B'=\bar q B^\#-A\bar B.
\]
The matrix built from these primed data is exactly the matrix of
cofactors of \(X\), i.e. the transpose of its adjugate. For example
the entry \((1,2)\) in zero-based indexing is
\(\delta B^\#-q A\bar B=qB'\).
Consequently two iterations give \(D(A,B)\) at the original twist.

On any input the four quantities \(\alpha,\beta,\gamma,R\) all
transform by
\[
                           s\mapsto Ds+J.                            \tag{2}
\]
One can verify this on the six permutation products without divisions.
For a product \(s\) of one parity, the new product times \(s\)
is the product of \(s-t\) over the three products \(t\) of the other
parity, with an extra minus sign when \(s\) is odd. The two monic
cubics on the two triples of products have equal constant term.
Subtracting them gives (2) on the nonvanishing locus, hence identically
by polynomiality. In particular each of
\(\alpha+\omega\beta+\omega^2\gamma,\ R_1,\ R_2\) is multiplied by \(D\).

On (1) we have \(J=3\delta^4(z^2-x^2)\). Hence the new
\((x,y,z,d)\) is \(D(z,y,x,d)\). This works integrally whenever the
original grid is integral, with the twist conjugated. The two
congruences of Dec26Grid follow for the new data from these coordinates.

There is also a formula if only the first equation in (1) holds and
\(R/\delta^2=-z+a\theta+b\theta^2\).
For \(x+z\ne0\) the new coordinates after division by \(D\) are
\[
           (z-c,y,x+c,a,b),\qquad c=nab/(x+z),
\]
since \(J=3\delta^4(z^2-x^2-nab)\).

## Two traces and a third coefficient

The matrices \(X\) as \(A,B\) vary form a nine-dimensional
\(\mathbb Q\)-algebra \(\mathcal A_q\) containing \(F\). Indeed
\(U^3=\eta\), \(U r=(\sigma r)U\) for \(r\in L\), and
\(\eta\bar\eta=\delta^3\). In the algebra
\(L+LU+LU^2\) the operation \(r\mapsto\bar r,\ U\mapsto\delta U^{-1}\)
therefore defines an involutive automorphism over \(\mathbb Q\).
Its fixed matrices are precisely
\(A+bU+\bar b\delta U^{-1}\), with \(A\in F,\ b\in L\).
The inverse of any invertible matrix in this subalgebra belongs to
it by finite dimensionality. For \(q=1\), \(X\) is the matrix in
the splitting basis of the \(\mathbb Q\)-linear map on \(F\)
\[
       v\longmapsto Av+(\sigma^2B)\sigma v+(\sigma\bar B)\sigma^2v.
\]

If \(D\ne0\), put \(Y=X^{-1}T^{-1}X\). The four mixed traces are
\[
\begin{aligned}
 D\operatorname{tr}(TY)&=3(\alpha+\omega\beta+\omega^2\gamma),\\
 D\operatorname{tr}(T^{-1}Y)&=-9R_2,\\
 D\operatorname{tr}(TY^{-1})&=-9n R_1,\\
 D\operatorname{tr}(T^{-1}Y^{-1})&=3(\alpha+\omega^2\beta+\omega\gamma).
\end{aligned}                                                       \tag{3}
\]
To check, expand
\(D\operatorname{tr}(\Lambda X M X^{-1})\) for diagonal
\(\Lambda,M\). It is the sum of each entry times its cofactor weighted
by the corresponding row and column eigenvalues. Group the terms by
permutation. For opposite powers of \(T\) the odd products have zero
weight. For equal powers the even products have zero weight.

Since \(\operatorname{tr}Y=0\) and the eigenvalues of \(T\) are distinct,
(1) is equivalent to \(Y\) having zero diagonal. Equivalently,
\(Y\) is orthogonal to \(F\) in the trace pairing, or is a commutator
\([T,W]\) for some \(W\in\mathcal A_q\). Indeed \([T,-]\) has kernel
\(F\), and its image is contained in the six-dimensional subspace of
matrices with zero diagonal.

Conversely, every \(Y\in\mathcal A_q\) with zero diagonal and
characteristic polynomial \(s^3-1/n\) has this form for an invertible
\(X\in\mathcal A_q\). To see this, \(\mathcal A_q\) after scalar
extension to \(L\) is the full matrix algebra. The diagonal subspace
follows from the Vandermonde matrix of \(1,\theta,\theta^2\), and
the two cyclic bands can be separated by using \(b\) and \(\omega b\).
The linear system \(T^{-1}X=XY\) therefore has an invertible solution
after scalar extension by diagonalizability. Its determinant polynomial
on the rational solution space is not identically zero, so some rational
solution is invertible.

## Recovering the ordered coordinates

Write the hollow matrix as
\[
 Y=bU+\bar b\delta U^{-1}
   =\begin{pmatrix}0&A_0&C_0\\ C_1&0&A_1\\ A_2&C_2&0\end{pmatrix},
 \qquad
 M=\eta Nb=A_0A_1A_2,\qquad h=\delta(\sigma b)(\sigma^2\bar b)=A_1C_2 .
\]
Thus \(\bar M=C_0C_1C_2\), \(Nh=M\bar M\).
The characteristic polynomial condition is exactly
\(M+\bar M=1/n,\ \operatorname{Tr}h=0\).
The diagonal of \(Y^2\) is then \(-h\) in our diagonal convention.
Indeed its first entry is \(A_0C_1+C_0A_2=\operatorname{Tr}h-h\).
As \(Y^{-1}=nY^2\), the last two equations of (3) give
\[
                  h=\frac{-y\theta+d\theta^2}{n(x+z)}.                \tag{4}
\]
The sum and product of \(M,\bar M\) determine \(x,z\) up to
interchange, after fixing \(x+z\). The order is given by
\[
 \boxed{\quad
   \frac{n(M-\bar M)}{\omega-\omega^2}
       =\frac{\operatorname{per} X}{\det X}=\frac{x-z}{x+z}.
       \quad}                                                       \tag{5}
\]
Here \(\operatorname{per}\) denotes the permanent. The last equality
is the sum of the six products divided by their alternating sum.

For the first equality, abbreviate the entries as
\(A_0,A_1,A_2=a,b_1,c\), \(C_0,C_1,C_2=e,f,g\). At each eigenvalue
\(\lambda\) of \(Y\) a left eigenvector is
\[
      (\lambda^2-b_1g,\ \lambda a+eg,\ ab_1+\lambda e).
\]
Use the three rows in order
\(\theta^{-1},\omega^2\theta^{-1},\omega\theta^{-1}\).
Their determinant and permanent respectively are
\[
 \frac{3(\omega-\omega^2)}n(e^2g-a^2b_1),\qquad
             3(M-\bar M)(e^2g-a^2b_1).
\]
These follow by expansion using \(b_1g+ce+af=0\) and
\(ab_1c+efg=1/n\). The common factor cannot vanish. In fact
\(e^2g=a^2b_1\) would imply
\((b_1g)^3=(ab_1c+efg)^2=1/n^2\) by the same trace relation.
Since \(h=b_1g\in F\) is real, this gives \(h=\theta/n\),
contradicting (4) when \(d\ne0\).
The rows can thus differ from those of \(X\) only by individual
nonzero scalars. These cancel in the ratio, proving (5).

## The orbit over a projective point

For given \(q\), take two rational grids satisfying (1), with
\(d\ne0\). They yield the same ordered projective
\([x:y:z:d]\) if and only if their matrices differ by
\[
                             X\mapsto U_0 X U_1,\qquad
                             U_0,U_1\in F^\times.                   \tag{6}
\]
In one direction every permutation product acquires the same factor
\(N(U_0U_1)\), which proves the assertion.

For the other direction (4)–(5) give identical \(h,M\) for the two
conjugates \(Y,Y'\). Write their upper cyclic coefficients as \(b,b'\)
in the expression using \(U\). Both are nonzero since
\(M+\bar M=1/n\). For \(v=b'/b\) we have
\[
                    Nv=1,\qquad v\,\sigma\bar v=1 .
\]
Choose \(u\in L^\times\) with \(\sigma u=v u\). For example the
linear expression
\(t+v^{-1}\sigma t+(v\,\sigma v)^{-1}\sigma^2t\) has this property
and cannot vanish for all \(t\) by the Vandermonde matrix of the three
embeddings. Then \(\bar u\) is another solution, because
\(\sigma^2u=u/\sigma^2v\) and \(\sigma\bar v=v^{-1}\).
Use a nonzero one of \(u+\bar u\) and
\((\omega-\omega^2)(u-\bar u)\) to obtain \(U_1\in F^\times\)
with \(\sigma U_1=vU_1\).
Now \(Y'=U_1^{-1}YU_1\). Hence \(X'(XU_1)^{-1}\) commutes with \(T\),
so is in \(F^\times\), as desired.

The elementary cofactor and trace calculations are checked in
[Dec29FXGridCofactor.lean](Dec29FXGridCofactor.lean).
The eigenvector, chart exclusion, determinant and permanent identities
are checked in [Dec29FXGridEigen.lean](Dec29FXGridEigen.lean).
The matrix-algebra interpretation, orbit argument and identification
of the coordinates are on paper.
