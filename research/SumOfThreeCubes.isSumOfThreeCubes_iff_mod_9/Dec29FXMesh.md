# Compatible lifts for a prescribed class of profinite solutions

Write \(F(X)=X_1^3+X_2^3+X_3^3\), \(G(X)=(X_1^2,X_2^2,X_3^2)\). All vector sizes here are maximum norms. A path represents \(U\in\widehat{\mathbb Z}^3\) at positive moduli \(q_j\mid q_{j+1}\) if
\[
             T_j\equiv U\bmod q_j,\qquad F(T_j)\equiv n\bmod q_j^2.
\]
It then satisfies the compatibility condition of [the recovery theorem](Dec29Block.md). The particular choice of \(U\) matters.

**Theorem.** Take \(n\ne0\) outside the classes \(4,5\bmod9\). Along any such modulus chain there is a profinite solution \(F(U)=n\) admitting a path with
\[
                      \|T_j\|\ll_n q_j^{4/3}.
\]
If the chain is cofinal for divisibility, the solution can be chosen with the following properties for a constant \(c_n>0\).

1. Every nonzero \(v\in\mathbb Z^3\) with \(v\equiv kG(U)\bmod q_j\) for some \(k\) has \(\|v\|\ge c_n q_j^{2/3}\).
2. Every nonzero \(w\in\mathbb Z^3\) with \(w\cdot G(U)\equiv0\bmod q_j\) has \(\|w\|\ge c_n q_j^{1/3}\). In particular the three squared coordinates of \(U\) have no nonzero integer linear relation.
3. For the specific [block moduli](Dec29BlockModulus.lean), **every** path representing this same solution satisfies \(\limsup_j\|T_j\|/q_j^{4/3}>0\). This last assertion still holds if the congruences defining a path are required only eventually. It does not exclude better paths for other profinite solutions at the same level.

All the estimates above are unconditional. They do not supply the smaller sizes required by the recovery theorem. When an integer point exists, the constant path at that point is of course much smaller.

## The local choices

Use only local solutions with third coordinate a unit. The direction is represented by \(\ell=(\alpha,\beta,1)=G(U)/U_3^2\). We will choose this direction one prime digit at a time. At all sufficiently large \(p\nmid n\) at least \(p^2/24\) initial pairs \((\alpha,\beta)\bmod p\) are admissible, and **every** further digit of such a pair may be prescribed.

Here is an elementary count. For \(\psi(t)=e^{2\pi i t/p}\) put \(S(a)=\sum_x\psi(a x^3)\). Orthogonality gives \(\sum_a |S(a)|^2\le3p^2\). For \(a\ne0\) the value \(S(a)\) repeats at each \(a u^3\), \(u\ne0\), hence \(|S(a)|^2\le 9p^2/(p-1)\). Fourier inversion now gives
\[
        \big|\#\{X:F(X)=n\bmod p\}-p^2\big|\le 12p^{3/2}
\]
for \(p\ge3\). At most \(9p\) triples have a zero coordinate. Thus at least \(p^2/2\) triples of units remain for \(p\ge1600\). At given \((\alpha,\beta)\) the ratios \(u=U_1/U_3,\ v=U_2/U_3\) have at most four choices. The equation \(U_3^3(1+u^3+v^3)=n\) gives at most three more choices since \(p\nmid n\). For any lift of \(\alpha,\beta\) first lift \(u^2=\alpha,\ v^2=\beta\), then the equation for \(U_3\), by simple-root lifting in the indicated classes.

At each remaining prime, a single open box of admissible directions suffices. For \(p\ne 3\), a solution modulo \(p\) exists by the bijectivity of cubing or Cauchy–Davenport on three copies of the cube set. Take a nonzero solution, using \((0,1,-1)\) at level zero. Permute to make the third entry nonzero, lift the first two entries to nonzero integers and lift the third cube root. At 3 each admissible class is a sum of three members of \(\{0,1,-1\}\) with a nonzero last member, using \((0,1,-1)\) for zero. Lift the first two members to nonzero integers in those classes modulo 3. The remaining unit congruent to \(\pm1\bmod 9\) is a cube, by lifting \(((\pm1+3t)^3-(\pm1))/9\) whose derivative is a unit. In these local solutions all three coordinates are nonzero. Since \(n\ne0\), the derivatives of the three one-variable equations for \(u,v,U_3\) above are nonzero over \(\mathbb Q_p\). Hensel's lemma, with sufficiently high initial precision, supplies the asserted open box.

Fix the exceptional digits by a base modulus \(q_*\) and the Chinese remainder theorem. One can enlarge the chain to \(Q_j=\operatorname{lcm}(q_j,q_*)\), insert \(q_*\) first, and refine all the ratios into primes. Thus \(q_j\mid Q_j\le q_*q_j\). For a cofinal chain the enlargement changes only finitely many terms. In general one can transfer lower bounds from \(Q_j\) to \(q_j\) after multiplying a tested vector by \(Q_j/q_j\).

## Choosing one prime digit

For any chosen representatives of the two direction coordinates set
\[
  \Lambda(q)=\{v\in\mathbb Z^3:v\equiv v_3\ell\bmod q\},\qquad
  B_q=\begin{pmatrix}q&0&\alpha\\0&q&\beta\\0&0&1\end{pmatrix}.
\]
Thus \(\Lambda(q)=B_q\mathbb Z^3\) and the index is \(q^2\). Fix \(0<\delta\le1/100\) small enough that \(\delta q_*^{2/3}\le1\). We keep the inequality
\[
                  \|v\|\ge\delta q^{2/3}\qquad(0\ne v\in\Lambda(q)).       \tag{1}
\]
On lifting the modulus from \(q\) to \(pq\) put \(\alpha'=\alpha+q d,\ \beta'=\beta+q e\). A vector \(B_q h\) survives just when \(h_1\equiv d h_3,\ h_2\equiv e h_3\bmod p\). There are \(p^2\) allowed pairs \((d,e)\) when \(p\mid q\), and at least \(p^2/24\) when \(p\nmid q\), in which case \(p\ge1600\).

Let \(S\) consist of the nonzero vectors of \(\Lambda(q)\) shorter than \(R=\delta(pq)^{2/3}\). For \(v=B_qh\in S\), \(h\) is nonzero modulo \(p\), since \(p\delta q^{2/3} > R\). Thus \(v\) excludes at most one pair of digits. If the vectors in \(S\) span a proper subspace, their \(h\)'s are orthogonal to one primitive integer vector. Reducing this normal modulo \(p\) leaves it nonzero. All the excluded pairs therefore lie on one affine line, or there are none. There is a choice left even at \(p=2\).

In the full-rank case take three independent vectors from \(S\). Every coset of \(\Lambda(q)\) in \(\mathbb Z^3\) has a representative of size at most \(3R\), by reducing its coordinates in this real basis modulo 1. Adding these \(q^2\) representatives to the vectors in \(S\) produces distinct integers in a cube of radius \(4R\). Since \(R>1\),
\[
                   |S|q^2\le (8R+1)^3\le729R^3,\qquad
                   |S|\le729\delta^3p^2<p^2/24 .
\]
An admissible lift preserving (1) is again available. Iteration gives a compatible direction. Complete any finite prime-digit strings arbitrarily in their local sets and take the local solutions for the resulting direction, using arbitrary solutions at unused primes. This gives one \(U\) with the required direction at every stage.

## Three independent vectors and transference

Fix one of the refined moduli \(q\). We give the details with constants to avoid any assumption about the shapes of the lattices. Put \(R_0=\delta q^{2/3}\), \(H=\lceil100\delta^{-2}q^{2/3}\rceil\). Among the \((H+1)^3\) integer points in \([0,H]^3\) one coset of \(\Lambda(q)\) contains at least \((H+1)^3/q^2\). Subtract one of the points. The resulting points in \([-H,H]^3\cap\Lambda(q)\) cannot lie in a proper linear subspace. Indeed choose a normal and drop its largest coordinate in absolute value. Projected points are separated by at least \(R_0/2\) in maximum norm, by (1) and the normal equation. There would be at most \((1+4H/R_0)^2\) points by dividing each axis into half-open intervals of length \(R_0/2\). This contradicts \(H\ge100\delta^{-2}q^{2/3}\).

Take three independent such vectors \(v_1,v_2,v_3\). The three cyclic cross products \(w_i=(v_{i+1}\times v_{i+2})/q\) are independent integers, with
\[
  w_i\in\Gamma(q)=\{w\in\mathbb Z^3:w\cdot\ell\equiv0\bmod q\},
  \qquad \|w_i\|\le 2H^2/q \le C q^{1/3}
\]
for \(C=2\cdot101^2\delta^{-4}\). Indeed \(v_i=v_{i,3}\ell+q b_i\) for an integer vector \(b_i\). Cross products are divisible by \(q\), and their products with \(\ell\) by \(q^2\). The lattice \(\Gamma(q)\) has index \(q\). For \(0\ne w\in\Gamma(q)\) choose two of the \(w_i\) giving a nonzero determinant with \(w\). The determinant is divisible by \(q\), so \(q\le6\|w\|C^2q^{2/3}\). This proves the second lower bound.

Choose any integer representative \(X\) of \(U\bmod q^2\). Reduce \(X\) modulo the three vectors \(q w_i\), by subtracting the integer parts of its coordinates in this basis times the basis vectors. The result \(T=X+q w\), \(w\in\Gamma(q)\), has \(\|T\|\le3C q^{4/3}\) and
\[
       F(T)\equiv F(X)+3q\,w\cdot G(X)\equiv n\bmod q^2 .
\]
Use the representatives at the enlarged moduli \(Q_j\) in the original chain.

## Sharpness for the block chain

For any path with this same limit, write \(T_{j+1}-T_j=q_j w\). Taylor expansion gives \(3w\in\Gamma(q_j)\), since \(U_3\) is a unit. Therefore each nonzero step has \(\|T_{j+1}-T_j\|\ge c_n q_j^{4/3}/3\).

Take \(J=2^{4k+1}\). For every \(j\in[J,8J)\) the integer \(\lfloor\log_2 j\rfloor\) is \(4k+1,4k+2\) or \(4k+3\). Thus \(2\le q_{j+1}/q_j\le4\) throughout this interval. If \(\|T_j\|=o(q_j^{4/3})\), every step on these intervals vanishes for large \(k\). Hence \(G(T_J)\in\Lambda(q_{8J})\) and is nonzero because \(U_3\) is a unit. But
\[
          \|T_J\|^2\ge c_n q_{8J}^{2/3}
               \ge c_n q_J^{3},
          \qquad q_{8J}\ge 2^{7J}q_J\ge q_J^{9/2}
\]
using \(q_J\le2^{2J}\). This is a contradiction. The argument forces a positive lower bound on the normalized size along infinitely many indices, even if the level is known by other means to have an integer point.


## Lean coverage

The [prime-digit step](Dec29FXMeshLift.lean), theorem `lift`, is proved in Lean for an arbitrary finite set of allowed digits of cardinality greater than \(p\) and at least \(p^2/24\). The proof uses [counting and rank](Dec29FXMeshRank.lean), the [congruence lattices](Dec29FXMeshLattice.lean), and [reduction by an integer sublattice](Dec29FXMeshBasis.lean). The separation condition is written with \(\delta=1/D\) and integer \(D\ge100\). The [projection argument](Dec29FXMeshPlane.lean), [cross-product basis and tangent lower bound](Dec29FXMeshCover.lean), and [construction at one level](Dec29FXMeshLevel.lean) give explicit, slightly larger constants.

The [single-step bounds](Dec29FXMeshSharp.lean) and [path theorems](Dec29FXMeshPath.lean) prove `upper_path` and `lower_path` for the block chain. The input consists of any compatible classes with the unit-coordinate and square-precision hypotheses and a separated normalized gradient at every depth. The conclusion gives a compatible path of size \(O_D(q_j^{4/3})\), and for every such sequence of classes even its best representatives have size \(\ge q_j^{4/3}/K(D)\) infinitely often. The Lean path statements assume the congruences at every index.

The local availability of the prime digits, their assembly into a profinite solution and the passage to arbitrary chains or eventually imposed conditions are paper proofs. The Lean modules do not establish the universal three-cubes theorem.
