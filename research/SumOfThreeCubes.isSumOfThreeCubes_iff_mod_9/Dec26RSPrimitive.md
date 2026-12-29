# One transvection and a primitive trace vector

Use the matrix \(M\) and the three trace functionals \(T\) of [GCMatrix](Dec26GCMatrix.md). Work with an arbitrary noncube \(n\in\mathbb Z\), a rational triple \(v/d\) of level \(n\), and its exact positive common denominator \(d\) coprime to six. Thus \(v\in\mathbb Z^3\), \(F(v)=nd^3\), \(F(x,y,z)=x^3+y^3+z^3\). Put
\[
 g=\gcd(v_1,v_2,v_3),\quad v=g(x,y,z),\quad V=M(v)/d.
\]
Permute the coordinates so \(3\nmid x+y\), possible since the divided triple is primitive. There is no restriction on \(g\) and no squarefreeness hypothesis.

**Theorem.** There are infinitely many distinct primitive vectors \(\lambda\in\mathbb Z^3\) for which there exist integral matrices \(U,W,E\) satisfying
\[
\begin{gathered}
     M(v)=dU+W,\quad T(U+tW)=(dt-1)\lambda,\qquad
     \operatorname{charpol}_{U+tW}(X)=X^3-n,\\
     E^2=EUE=0,\quad \operatorname{rank} E=1,\qquad
     U+tW=(I-\alpha E)V(I+\alpha E),\quad
     \alpha=(dt-1)/(gd).                                             \tag{1}
\end{gathered}
\]
These identities hold in \(\mathbb Q[t]\). The matrices \(U,W,E\) each have content one. The projective directions of \(\lambda\) are dense in the real projective line of vectors perpendicular to \(v\).

In particular the integral matrices on this line are **exactly** the \(U+tW\) with \(t\in\mathbb Z\). After an integral unimodular change of the three trace tests they have test values \((dt-1,0,0)\). The change of tests can depend on the line. The minimum absolute value in the first test is one when \(d>1\), and the rational zero \(t=1/d\) is the given source. An integral source already has \(d=1\). This theorem gives no integral zero for a nonintegral source.

When \(g=1\), all integral matrices on any one of these lines lie in one integral conjugacy class, common to **all** the lines for the fixed ordered \(v,d\). More generally this holds for the integral parameters with \(dt\equiv1\bmod g\), a nonempty progression. In fact \(U+tW\) then represents the action of \(V\) on its [largest stable sublattice](Dec26RSSaturation.md), now reached by just one rank-one change to a scalar matrix. This does not contradict the rank-three obstruction there. The matrices reached at integral parameters fail the full system of tests for \(d>1\).

For every admissible noncube, the [squarefree progression construction](Dec26RSLinear.md) supplies inputs with arbitrarily large \(d\) supported on arbitrarily large primes, and \(d\equiv1\bmod m\) for any prescribed \(m\). Thus \(U+W\) also has all three original tests divisible by \(m\), while \(U\) has coprime tests. If \(n\) is cubefree, \(g=1\) automatically. The [Lean file](Dec26RSPrimitive.lean) checks the conjugation, the local expansion, three test evaluations and the extended determinant formula below. The rest is a paper argument.

## A cubic map of directions

Write \(J=M(x,y,z)\) and, for any column \(e\), put
\[
 N(e)=e(e\times Je)^{\mathsf t},\qquad
 B(e)=J N(e)-N(e) J,\qquad L(e)=T(B(e)).
\]
Here \(N^2=NJN=0\), so \(J+sB=(I-sN)J(I+sN)\). In particular \(T(B)\cdot (x,y,z)=\operatorname{tr}(BJ)=0\). The map \(L\) consists of three integral ternary cubics. It is essential that the common zero set in the projective plane over \(\overline{\mathbb Q}\) be finite.

A short direct check is to restrict to \(e=(a,b,0)^{\mathsf t}\). The binary resultants of \((L_1,L_3)\) and \((L_2,L_3)\), up to sign, are respectively
\[
      27 y^3(x+y)^3(x^2-xz+z^2)^3,\qquad
      27 x^3(x+y)^3(x^2-xz+z^2)^3.
\]
One is nonzero, since \(n\) is a noncube. A positive-dimensional projective zero set would meet this line.

Here is a second proof, including a geometric bound of fifteen. Assume \(e\) is a geometric point with \(L(e)=0\), and \(e,Je\) are independent. Then \(B(e)\ne0\). Indeed the image of \(N\) is the line through \(e\), which would be \(J\)-stable if \(B=0\). The direction of \(B\) determines \(e\) projectively. If \(e,Je,J^2e\) form a basis then \(B\) has rank two and kernel the line through \(e\), by applying the commutator in this basis. Otherwise \(P=\langle e,Je\rangle\) is an invariant plane and \((e\times Je)^{\mathsf t}\) is a left eigenvector, say of eigenvalue \(\beta\). The kernel of \(B\) is \(P\), and its image is spanned by \((J-\beta I)e\). This determines \(e\) since the eigenvalues of \(J\) are distinct and \(J-\beta I\) is invertible on \(P\).

For any traceless \(B\) with \(T(B)=0,\ \operatorname{tr}(B^2)=0\), the last quadratic in [GCMatrix](Dec26GCMatrix.md#why-the-test-is-exact) factors over the cube roots of unity. Explicitly the solutions are the union of the two spaces
\[
 M(a,b,c)+hD_o,\qquad
 D_o=\begin{pmatrix}-2&o&2o\\ 2o+2&1&1\\ o+1&1&1\end{pmatrix},
 \qquad o^2+o+1=0.
\]
Indeed the two \(D_o\) are isotropic for the trace pairing and are independent modulo the three-dimensional \(M\)-space, as is seen using the two coordinates \(B_{11},B_{12}+B_{22}+B_{31}\) with one-based indices. For the present \(B(e)\) all these conditions hold by conjugacy and \(L(e)=0\). On either space the determinant is
\[
 R^3-3 A_1 A_2 A_3,\qquad
 (R,A_1,A_2,A_3)=(a+o^2 b+o c-h,\ a+o^2 b,\ a+o c,\ o^2 b+o c).
\]
These are invertible linear coordinates. At \(J\) the three \(A_i\) are nonzero since \(x,y,z\) are rational and cannot have two zeros.

Along the affine line \(J+sB(e)\) this determinant stays equal to \(F(x,y,z)\). If \(R\) is constant then the three linear factors \(A_i\) have constant nonzero product and are all constant, impossible. Normalize the slope of \(R\) to one. Then the three \(A_i\) must have as their roots a permutation of the three distinct roots in \(s\) of \(R(s)^3-F(x,y,z)\). Their initial values are known. Thus there are at most six possible directions in each space. The three eigenvectors omitted above give the bound \(2\cdot 6+3=15\).

## Local choices

We will choose an integral \(e\) for which
\[
 N(e)\equiv0\bmod d,\quad
 B(e)\equiv d^2 gJ\bmod d^3,\quad
 \lambda=L(e)/d^3\ \text{is integral and primitive}.                  \tag{2}
\]
For \(p\nmid d\) the only local requirement is \(L(e)\not\equiv0\bmod p\). The values
\[
 L_3(1,0,0)=-(x+y)^2,\quad
 L_3(0,1,0)=x^2-xy+y^2,\quad
 L_2(1,1,0)=3(2x^2+3xy-2xz-z^2)
\]
suffice. The first settles three. At any other prime, if the first two vanish then \(x=y=0\bmod p\), and the third is a unit.

For each \(p\mid d\), the matrix \(J\) is cyclic modulo \(p\). Indeed reduction makes it nilpotent and rank at most one would make all partial derivatives of its determinant vanish. This is impossible since \(p>3\) and \(x,y,z\) are primitive. Moreover \(g^3\mid n\) and \(g\) is a unit at \(p\). Write \(n_0=n/g^3\). Over \(\mathbb Z_p\) take a cyclic basis \(C\), in descending order, so that
\[
 C^{-1}J C=J_0=
 \begin{pmatrix}0&1&0\\0&0&1\\n_0 d^3&0&0\end{pmatrix},\qquad
 \tau=\det C\in\mathbb Z_p^\times.
\]
For \(e=C e'\), conjugating \(N(e), B(e)\) into this basis gives \(\tau\) times the corresponding matrices for \(J_0,e'\), by transformation of the cross product. Use
\[
 e'=(c,rd,-d)^{\mathsf t},\qquad c=g/\tau.
\]
Then \(e'\times J_0e'\) is divisible by \(d\) and
\[
 C^{-1}B(e)C=\tau d^2\left(cJ_0+d
   \begin{pmatrix}
    -r&-r^2&c^3n_0-r^3\\ 1&2r&2r^2\\ 0&-1&-r
   \end{pmatrix}
   +O(d^2)\right).
\]
The error is coefficientwise divisible by \(d^2\). The \(J\) term has zero trace tests. Thus \(\lambda\bmod p\) is a vector of cubics in \(r\) with leading coefficient \(-\tau T(J^2)=-3\tau (x^2,y^2,z^2)\bmod p\). Here \(J_0^2\equiv E_{13}\bmod p\), and differentiation of \(\det J=F(x,y,z)\) gives the stated trace. Since at least one coefficient is nonzero and \(p>3\), some \(r\) gives a nonzero vector. This local choice persists under perturbing \(e\) modulo \(p^{3v_p(d)+1}\).

## Simultaneous primitivity and the line

Choose an integral \(e_0\) meeting the conditions at the primes of \(d\) by CRT, with \(L(e_0)\ne0\). Choose an integral \(e_1\) divisible by the moduli just used. For each prime \(p\nmid d\) dividing all entries of \(L(e_0)\), require \(L(e_0+e_1)\not\equiv0\bmod p\). This is possible by the three small values. We can require also that the projective line spanned by \(e_0,e_1\) avoid the finite common zero set of \(L\), by excluding finitely many proper linear spaces when choosing \(e_1\).

The three polynomials \(L(e_0+k e_1)\) have no common root, so every common prime divisor at an integral \(k\) divides a fixed nonzero integer, by a Bézout relation over \(\mathbb Q[k]\) with denominators cleared. At each such prime outside \(d\) either \(k=0\) or \(k=1\) works. CRT now gives an infinite arithmetic progression meeting (2). Furthermore the real directions of \(e_1\) available in this argument are dense, since a prescribed residue class of a full lattice can approximate any direction at large distance. The image of \(L\) in the projective line \(\mathbb P(v^\perp)\) is surjective on real points. Restrict to any real projective line avoiding the finite base set. A single homogeneous cubic condition for a prescribed image direction always has a real projective zero there, by odd degree. Taking \(k\to\infty\) along the progression proves the density assertion.

Finally set
\[
 E=N(e)/d,\qquad W=B(e)/d^2,\qquad U=(M(v)-W)/d .
\]
Equations (2) give integrality and both trace assertions. The conjugation in (1) follows from the commutator identity since \(V=gJ/d\). The matrix \(U\) is primitive by its trace tests. A prime dividing every entry of \(W\) must divide \(d\) since \(T(W)=d\lambda\), yet \(W\equiv gJ\bmod d\). This proves primitivity of \(W\). Any prime outside \(d\) dividing all entries of \(E\) would divide every entry of \(W\). At \(p\mid d\), the local choices make \(e'\) and \((e'\times J_0e')/d\) primitive since \(c\) is a unit, so \(E\) is primitive there as well.

When \(g\mid dt-1\), the integral matrix \(d(I+\alpha E)\) has determinant \(d^3\). Its columns span a \(V\)-stable sublattice by (1). The [local cyclic calculation](Dec26RSSaturation.md#a-local-calculation) shows that the largest such sublattice has index \(d^3\), proving equality and the common conjugacy assertion.
