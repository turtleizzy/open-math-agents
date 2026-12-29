# A polynomial matrix of determinant \(d^3\) and a fixed integral orbit

Write \(M(x,y,z)\) for the matrix of [GCMatrix](Dec26GCMatrix.md), using its displayed basis. Fix an admissible noncube \(n\). Write \(C\) for the transpose of the companion matrix for \(X^3-n\), with \(C(1,\theta,\theta^2)^{\mathsf t}=\theta(1,\theta,\theta^2)^{\mathsf t}\) for \(\theta=\sqrt[3]n\). Thus \(C\) has ones above the diagonal and bottom left entry \(n\).

**Theorem.** There is a single integral matrix \(U\) with characteristic polynomial \(X^3-n\) such that for each positive modulus \(m\) there exist homogeneous binary cubic forms \(x,y,z,d\) and \(3\)-by-\(3\) matrices \(P,Q\) of homogeneous binary cubic forms, all with integer coefficients, satisfying the polynomial identities
\[
\begin{gathered}
 x^3+y^3+z^3=n d^3,\qquad
 M(x,y,z)P=d P U,\\
 PQ=QP=d^2 I,\qquad \det P=\det Q=d^3 .                                  \tag{1}
\end{gathered}
\]
Here \(d\) is irreducible, \(d(1,0)\equiv1\bmod m\), and \(d(1,0),d(0,1)\) are coprime. One may simultaneously require the [linear lift](Dec26RSLinear.md) with its fixed parameters and split algebra.

In particular, for arbitrarily large positive squarefree \(d\equiv1\bmod m\) supported on arbitrarily large primes there are integral evaluations of (1) with \(\gcd(d,xyz)=1\). At **every** integral evaluation with \(d>0,\ \gcd(d,xyz)=1\), we have
\[
 \begin{split}
 P\mathbb Z^3
    &=\{v\in\mathbb Z^3: M v\in d\mathbb Z^3,\ M^2 v\in d^2\mathbb Z^3\},\\
              \operatorname{Smith}(P)&=(1,d,d^2).                         \tag{2}
 \end{split}
\]
Thus \(U\) describes the action of \(M/d\) on its largest stable sublattice of \(\mathbb Z^3\), and every large factor has been removed from the level of this integral matrix. To obtain an integral triple one still has to meet the three trace conditions in GCMatrix at level \(n\). The theorem does not prove this remaining step. The [Lean checks](Dec26RSSaturation.lean) cover the rank-three obstruction, the nine matrix entries in the final section and their pair factorization. The polynomial and lattice arguments are on paper. In particular the large factors in the scalar \(d\) have not been removed from the cubic parametrization itself.

## A local calculation

Let \(R\) be a discrete valuation ring in characteristic zero with fraction field \(F\). Suppose \(D\ne0\) lies in its maximal ideal, \(V\) is integral with \(V^3=nD^3I\), and \(V\) has rank two in the residue field. Reduction gives a nilpotent map with a single Jordan block of length three. Choose \(w\) so that \(w,Vw,V^2w\) form a basis over \(R\) by lifting a cyclic vector. The largest submodule of \(R^3\) stable under \(V/D\) is
\[
                         R D^2 w+R D Vw+R V^2 w.                          \tag{3}
\]
Indeed on \(a w+bVw+c V^2w\) the requirements of integrality after one and two applications of \(V/D\) are exactly \(D^2\mid a,\ D\mid b\). Closure under the third application is automatic. The determinant ideal of (3) is \((D^3)\). The same calculation holds for the transpose.

For \(V=M(x,y,z)\) the rank condition follows whenever at least one of \(x,y,z\) is a unit and the residue characteristic is not three. In rank at most one all cofactors vanish, so all partial derivatives of \(\det M=x^3+y^3+z^3\) vanish. At three with \(xyz\) a unit, the rank assertion also holds. In fact column two is cyclic whenever
\[
             (x+z)(x^2-xy+y^2)
\]
is a unit, by the determinant calculation of GCMatrix. Modulo three the three nonzero entries \(x,y,z\) must all be equal by the sum of cubes, making both factors units. This last argument is only used for \(R=\mathbb Z_3\).

## Cubic right and left eigenvectors

Start with the irreducible binary pencil from Linear, and let \(s,t\) be the binary parameters. Over \(K=\mathbb Q(\theta)\) the polynomial matrix
\[
       B=\operatorname{adj}(\theta d I-M)
             = M^2+\theta d M+\theta^2 d^2 I
\]
has rank one over the rational function field. This follows from the characteristic polynomial, which has three distinct roots there. Factor
\[
                          B=\psi\varphi^{\mathsf t}
\]
over \(K[s,t]\). Take a nonzero column and remove its polynomial gcd. The resulting primitive vector \(\psi\) divides every column by proportionality over the fraction field and unique factorization. Both factors are homogeneous, of degrees \(r,6-r\).

Let \(G,L\) be the rational coefficient matrices of \(\psi,\varphi\) in the ordered basis \(1,\theta,\theta^2\), so \(\psi=G(1,\theta,\theta^2)^{\mathsf t}\). Equating the coefficients of \(\theta^2\) and using the eigenvector identities gives
\[
          G J L^{\mathsf t}=d^2 I,\qquad M G=d G C,\qquad
          M^{\mathsf t}L=d L C,                                          \tag{4}
\]
where \(J\) is the anti-diagonal permutation matrix of size three. At the discrete valuation ring of \(\mathbb Q[s,t]\) at \(d\), reduction of \(M\) has rank two since the numerators are coprime to \(d\). Formula (3) forces
\[
      d^3\mid\det G,\qquad d^3\mid\det L
\]
in the polynomial ring. Their product is \(-d^6\), by (4). Thus both \(G,L\) have degree three and \(\det G=c d^3\) for a nonzero rational \(c\).

## Controlling denominators uniformly in the pencil

Only the field \(K\) is fixed at this step. Let \(\mathfrak a\) be the fractional ideal of its ring of integers generated by all coefficients of \(\psi\). By reciprocal scaling of the two factors make \(\mathfrak a\) integral. At every finite place the minimum valuation of the coefficients of a product of polynomials is the sum of the respective minima, by reducing the two primitive local polynomials. Applying this to the outer product at entries of minimal valuation proves that the coefficients of \(\varphi\) belong to \(\mathfrak a^{-1}\).

One can choose \(0\ne\alpha\in\mathfrak a\) with \(|N_K\alpha|\le c_n N\mathfrak a\) for a constant \(c_n\). Indeed in a fixed integral basis, a box of integer vectors of side length slightly larger than \((N\mathfrak a)^{1/3}\) contains two with the same residue modulo \(\mathfrak a\). Take their difference and use the fixed cubic norm. Replace \(\psi,\varphi\) by \(\psi/\alpha,\alpha\varphi\). The second is integral. The coefficients of the first lie in \(\mathfrak a/\alpha\), which contains the ring of integers with index \(|N_K\alpha|/N\mathfrak a\le c_n\). A fixed positive integer thus clears their denominators, irrespective of the pencil. Taking the additional fixed index of the power basis into account gives a positive integer \(b=b(n)\) with
\[
                  b G,\ b L\in M_3(\mathbb Z[s,t]).
\]
We may also take \(b\) divisible by \(6n\) up to sign. In particular \(c,c^{-1}\) are units at every prime outside \(b\), by the two determinant formulas and primitivity of \(d\).

## One fixed basis correction

Enlarge the original modulus to a multiple of \(b\). Write \(G_0=G(1,0)\), \(d_0=d(1,0)\). Consider the rational lattice with localizations
\[
     \mathcal L_p=G_0^{-1}\mathbb Z_p^3\quad(p\mid b),\qquad
     \mathcal L_p=\mathbb Z_p^3\quad(p\nmid b).
\]
All are \(C\)-stable by (4) and the fact that \(d_0\) is a unit at each \(p\mid b\). They lie between \(b\mathbb Z_p^3\) and \(b^{-1}\mathbb Z_p^3\) since \(G_0^{-1}=d_0^{-2} J L(1,0)^{\mathsf t}\). Thus they specify a global lattice \(\mathcal L\) between \(b\mathbb Z^3\) and \(b^{-1}\mathbb Z^3\), simply by CRT on this finite quotient. There are only finitely many choices, independently of \(m\).

Choose a fixed basis matrix \(R\) for each possible \(\mathcal L\), allowing either orientation. Put
\[
         U=R^{-1} C R,\qquad P=G R,\qquad Q=R^{-1} J L^{\mathsf t}.
\]
The matrix \(U\) is integral and belongs to a fixed finite list. Outside \(b\) the matrices \(P,Q\) are integral coefficientwise. At each \(p\mid b\), the leading matrix \(P(1,0)\) is invertible over \(\mathbb Z_p\) and \(Q(1,0)=d_0^2 P(1,0)^{-1}\) is integral. Consequently \(c\det R\) is a unit at every prime and can be made \(1\) by the orientation of \(R\). The other coefficients of \(P,Q\) have denominators dividing \(b^2\). The substitution \(t\mapsto b^2 t\) therefore proves all of (1) in integral forms. It preserves the coprime endpoints since \(d_0\) is prime to \(b\), and preserves the splitting and integrality conditions on Linear's forms.

If each possible \(U\) failed for one modulus, use the product of those moduli as input. Hence a single \(U\) works for all of them. The [squarefree progression sieve](SquarefreeCubicPositive.lean) and exclusion of the primes of the resultants give the evaluations asserted in the theorem. To prove (2), note that \(P\mathbb Z^3\) is stable under \(M/d\). At each prime of \(d\) formula (3) applies, and the determinant of \(P\) gives equality of the local sublattices since the indices agree. At other primes \(P\) is invertible.

## A restriction on changing the basis

Whenever \(d>1\) and \(\gcd(d,xyz)=1\), every integral matrix in the subspace of GCMatrix of the form \(M(a,b,c)\), \(a,b,c\in\mathbb Z\), differs from \(M(x,y,z)/d\) by a matrix of **rank three**. Otherwise
\[
                  (x-da)^3+(y-db)^3+(z-dc)^3=0,
\]
so at least one difference vanishes by [Fermat's theorem for exponent three](TangentAtInfinity.lean). This contradicts the coprimalities.

There is a stronger restriction on a single noncube level. For any two rational triples \(v,w\) of that level, the difference \(M(v)-M(w)\) is singular **if and only if** the triples are equal or related by a transposition. Indeed the same Fermat argument after clearing denominators gives an unchanged coordinate. The other two coordinates have equal sums, since their differences are opposites. These sums are nonzero by the noncube hypothesis. Equality of the two cube sums then gives equality of products, hence equality of unordered pairs. The reverse implication is immediate. This is the [singular_difference calculation](Dec26RSSaturation.lean). In particular the rank-three obstruction for passage from a nonintegral rational triple to an integral one at the same level applies even if one coordinate is already integral.

In particular write \(V=M(x,y,z)/d\) and suppose \(B\) is a rational invertible matrix differing from some element of the centralizer of \(V\) by rank at most one. Then \(B^{-1}V B-V=B^{-1}(V B-B V)\) has rank at most two. Thus such a basis change cannot produce a solution. Formula (1) already gives an integral matrix \(U=P^{-1}V P\), but additional basis choices must meet this restriction.

For comparison, allowing **bounded index** in the new stable lattice gives a necessary and sufficient basis test. Indeed identify the space on which \(U\) acts with \(K\) by letting \(\theta\) act by \(U\). This identifies \(\mathbb Z^3\) with a lattice \(\Omega\subset K\) stable under \(\mathbb Z[\theta]\). For any such lattice there is \(0\ne\alpha\in\Omega\) with
\[
     [\Omega:\alpha\mathbb Z[\theta]]\le c'_n
\]
uniformly. To check this, first multiply the lattice by a nonzero integer to put it inside \(\mathbb Z[\theta]\), then use the preceding box argument with the power basis and the lattice index. For another such lattice \(\Omega'\) choose \(\beta\in\Omega'\) in the same way and put \(j=[\Omega':\beta\mathbb Z[\theta]]\). Then
\[
                (j\alpha/\beta)\Omega'\ \subset\ \Omega
        \quad\text{with index}\quad
                [\Omega:\alpha\mathbb Z[\theta]]\,j^2\le(c'_n)^3 .
\]
This inclusion respects multiplication by \(\theta\). Taking \(\Omega'\) from any actual integral solution gives a basis of a \(U\)-stable sublattice of that bounded index in which all three linear tests vanish. Conversely any basis of such a sublattice with the three tests zero gives a solution by GCMatrix. Existence of a passing basis remains open.


## Explicit factorization by three grids

Here is the relation of the eigenvector factorization to the original grid coordinates. It also gives simultaneous size bounds on the two factors at any integral solution of height \(H\), with \(d=1\).

Take three cyclic lifts with distinguished coordinates \(x,y,z\) respectively, writing \(A_x,B_x,\delta_x,q_x\) for the first and similarly for the others. Put \(p=\theta d\) and
\[
 u=\frac{x+y+z-p}{A_x A_y A_z},\qquad
 V_x=\frac{x+\omega(y+z)-p}{A_x\sigma^2 B_z\sigma^2\bar B_y},
 \qquad v_x=V_x\bar V_x
\]
with the last two definitions continued cyclically. The notation \(p\) in this section is a field element. Use
\[
 \begin{split}
 (\Gamma_0,\Gamma_1,\Gamma_2)
   &=(A_z\sigma^2 B_y\sigma\bar B_y,\ A_x\sigma^2 B_z\sigma\bar B_z,\ A_y\sigma^2 B_x\sigma\bar B_x),\\
 (\Delta_0,\Delta_1,\Delta_2)
   &=(A_y\sigma B_z\sigma^2\bar B_z,\ A_x\sigma B_y\sigma^2\bar B_y,\ A_z\sigma B_x\sigma^2\bar B_x).
 \end{split}
\]
All \(\Gamma_i,\Delta_j,u,v_i\) are in \(K\). Let \(R_3=M(1,1,1)\), take \(S\) with rows \(e_3^{\mathsf t}R_3^i\) and \(T\) with columns \(R_3^j e_2\), for \(i,j=0,1,2\), using the ordinary basis numbered from one. Both determinants equal two.

Define \(F=-S B T\), where \(B=\operatorname{adj}(pI-M)\) as above. Entrywise division gives
\[
   \left(\frac{F_{ij}}{\Gamma_i\Delta_j}\right)=
   \begin{pmatrix}
      u^2/v_x & u & v_z \\
      u & v_x & 3u^2/v_y \\
      v_y & 3u^2/v_z & 3u
   \end{pmatrix},
          \qquad v_xv_yv_z=3u^3 .                                        \tag{5}
\]
For instance
\[
 \begin{aligned}
 F_{10}&=(p^2+pz+z^2)-(x^2-xy+y^2)\\
       &=\frac{(x+y+z-p)(x^2-xy+y^2)}{p-z}=u\Gamma_1\Delta_0,\\
 F_{20}&=(p-y)^2+(p-y)(x+z)+(x+z)^2=v_y\Gamma_2\Delta_0 .
 \end{aligned}
\]
For the first equality in the second line use \(p^3-z^3=(x+y)(x^2-xy+y^2)\), and then the grid for \(z\). The second formula follows by multiplying the two plane forms in the definition of \(v_y\). Direct multiplication gives \(F_{01},F_{22}/3\) by replacing \(z\) in \(F_{10}\) with \(y,x\) respectively and using the other two coordinates in the quadratic norm. It gives \(F_{11},F_{02}\) from \(F_{20}\) with \(y\) replaced by \(x,z\) respectively. These six entries and rank one prove (5).

In particular put
\[
 W=(u^2\Gamma_0/v_x,\ u\Gamma_1,\ v_y\Gamma_2)^{\mathsf t},\qquad
 Z=(\Delta_0,\ v_x\Delta_1/u,\ v_xv_z\Delta_2/u^2)^{\mathsf t}.
\]
Then \(F=W Z^{\mathsf t}\). For the coefficient matrices \(G_W,L_Z\) with columns in increasing power order, we have
\[
   G_W J L_Z^{\mathsf t}=-d^2 S T,\qquad
   \det G_W=\frac{2d^3}{\delta_y^2\delta_z},\qquad
   \det L_Z=2\delta_y^2\delta_z d^3.
\]
Indeed \(W\Delta_0=-S B e_2\), whose coefficient determinant is
\(2d^3(x+z)(x^2-xy+y^2)\) by the cyclic basis formula in GCMatrix. Multiplication by \(\Delta_0\) has determinant \(N_K\Delta_0=\delta_y^2\delta_z(x+z)(x^2-xy+y^2)\). The other determinant follows by taking the coefficient of \(\theta^2\) in the outer product.

For \(d=1\), choose all three short lifts. The [full three-factor plane estimates](Dec26RSQuadratics.md#relation-to-the-line-variables) put \(u,V_x,V_y,V_z\) in fixed finite sets. They are nonzero. Every \(\Gamma_i,\Delta_j\) is a product of three factors of size \(O_n(H^{1/3})\) in every embedding. Hence \(G_W\) and \(G_W^{-1}\) simultaneously have entries of size \(O_n(H)\) with denominators bounded in terms of \(n\). The bound for the inverse follows from the coefficient identity and the independent estimates on the left eigenvector.
