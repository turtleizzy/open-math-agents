# Infinite coprime denominator sets on a fixed elliptic curve

An integral cubic model can have arbitrarily large least rational denominator even if its rational points contain an infinite set of pairwise coprime denominators. The examples below all have level 10 and the same smooth rational cubic curve. They vary the lattice of integral coordinates. Thus the coprimality and local-solubility data alone cannot give a model-independent bound. The saturated embedding \((x,y,2x)\) still contains the integral representation \((1,1,2)\) of 10. [Simultaneous deletion on actual radial planes](rank_two_simultaneous_denominator_deletion.md)

## An irreducible binary cubic

The primitive irreducible Thue equation
\[
                  9u^3+(71u+101v)^3=10
\]
has no integer solution. Its smooth projective curve has infinitely many rational points with pairwise coprime exact affine denominators. In particular its affine equation has a primitive solution in \(\mathbb Z_p\) for every prime \(p\). The coordinate change \(x=u,\ y=71u+101v\) restricts the original lattice for \(9x^3+y^3=10\) to index 101. Irreducibility follows because 9 is not a rational cube. Primitivity of the form follows by reducing its leading coefficient and its \(v^3\) coefficient modulo 101. The original integral equation has exactly \((x,y)=(1,1)\), which misses the new lattice. Its complete solution is obtained by the following unconditional PARI/GP computation. Plain Thue finiteness suffices for the unbounded family below. [PARI/GP documentation for Thue equations](https://pari.math.u-bordeaux.fr/dochtml/html/Polynomials_and_power_series.html#thueinit)

~~~gp
thue(thueinit(x^3+9,1),10)
\\ [[1, 1]]
~~~

On the original projective curve \(9x^3+y^3=10w^3\) set \(T=(1:1:1)\), and let \(\mathcal H\) denote its hyperplane divisor class. If \(r\equiv1\bmod3\), the point denoted \(T_r\) has degree-one class
\[
 [T_r]=[T]-\frac{r-1}{3}(\mathcal H-3[T]).
\]
With any boundary flex \(U\) as origin this is multiplication by \(r\), since \(\mathcal H=3[U]\). The three boundary flexes form a subgroup \(K\) over the algebraic closure, by collinearity and flex tangency. At every \(p\nmid30\) the original integral cubic is smooth. If \(T_r,T_s\) both specialize to its boundary and \(\gcd(r,s)=1\), Bézout implies that \(T\) specializes into \(K\). Its fourth coordinate is one, ruling this out.

At 101 the unique rational boundary flex is \((1:19:0)\). Put \(b=19,\ k=92,\ z=y-bx\) over this field. The linear coordinates \((kw:k(6b^2x+3bz):z)\) transform the cubic to the Weierstrass equation \(Y^2Z=X^3-3b^2k^2Z^3\) with this flex as origin. The image of \(T\) is \((51,65)\); multiplication by 51 kills it and multiplication by 3 does not. Its multiple by 7 is \((98,25)\), which is affine on the original cubic, with \(y/x=71\). Thus \(\mathcal H-3[T]\) is a rational point of the Jacobian whose reduction has order 17. By Mazur it is nontorsion in characteristic zero. In particular all distinct \(T_r\) are distinct points. [Kernel-checked field calculations](FixedPlaneCoprimeCoset.lean)

For \(p=2,3,5\), sufficiently deep divisibility of \(r-1\) by a power of 210 makes \(T_r\) integral at \(p\). Indeed the Jacobian has \(j=0\) and potentially good reduction. For an elliptic curve over \(\mathbb Q_p\) of this kind, the quotient by the first formal subgroup has order supported on primes at most seven when \(p\le5\). In good reduction use Hasse, giving at most ten points. In additive reduction use the nonsingular additive group of order \(p\) and component group of order at most four. Successive formal quotients are \(p\)-groups. The formula for \(T_r\) and integrality of \(T\) now give the assertion by continuity. Take
\[
                   r\equiv1\bmod 210^h,\qquad r\equiv7\bmod51
\]
with \(h\) sufficiently large. These congruences specify an invertible residue class modulo their least common multiple because \(\gcd(210^h,51)=3\). It contains infinitely many pairwise coprime positive integers: recursively prescribe the next index to be one modulo the product of earlier indices. At 101 every resulting \(T_r\) lies in the new integral lattice. At 2, 3 and 5 it remains integral; at every other prime the change of coordinates is invertible and the coprime-index argument applies. This proves the assertion for all primes including the variable primes of the denominators. Squarefreeness of 10 forces every local affine solution to have at least one unit coordinate.

## Arbitrarily large least denominator

Fix any positive bound \(H\). On the original curve, only finitely many rational points have exact affine denominator at most \(H\), since each denominator \(1\le d\le H\) gives a Thue equation \(9a^3+b^3=10d^3\). Take a prime \(k\equiv1\bmod 3\cdot210^h\) large enough that \(T_k\) is outside this finite set. The numerator direction \([x:y]\) uniquely determines a rational affine point of the level curve, since two proportional rational pairs with the same nonzero level have scale factor one. Omit the finitely many primes where \(T_k\) is nonintegral, where its direction coincides with one of these finitely many directions, or where its first numerator vanishes in reduction. The first numerator is nonzero in characteristic zero because 10 is a noncube.

By Dirichlet choose an arbitrarily large prime \(\ell>H\) outside the omissions with \(\ell\equiv2\bmod3,\ \ell\equiv1\bmod k\). Over \(\mathbb F_\ell\) the original cubic has \(\ell+1\) points, directly by bijectivity of the cube map, with one boundary point. Let \(c\) represent \(y/x\) of \(T_k\) modulo \(\ell\). In the index-\(\ell\) model
\[
                         9u^3+(cu+\ell v)^3=10
\]
every rational point has affine denominator larger than \(H\). Indeed a point with denominator \(d\le H\) would map into the original low-denominator set and, since \(\ell>d\), would reduce to the excluded direction. All such models are primitive since \(9+c^3\) is nonzero modulo \(\ell\) at the chosen affine point. They are irreducible by rational linear change of variables.

Use indices \(r\equiv k\bmod\operatorname{lcm}(3\cdot210^h,3(\ell+1))\). This is a unit residue class. The old-prime continuity and the Jacobian multiplication formula give \(T_r\equiv T_k\bmod\ell\). The same recursive CRT construction and the boundary subgroup argument give infinitely many pairwise coprime new denominators. This produces arbitrarily many different integral models for each \(H\) at a fixed target, and uses no computational Thue solution.

The same construction applies to a fixed curve of rank at least two at level 10. Take the integral \(T=(1,1,2)\) as prescribed source in the simultaneous-deletion theorem and fix one of the infinitely many rank-at-least-two planes it provides. Exclude the at most three planes through \(T\) and a rational Fermat boundary point, so the binary restriction \(H\) is irreducible. Use a saturated integral basis for the plane. Since \(T\) is integral, the content of \(H\) divides 10. At 2 and 5 the Fermat cubic is smooth and contains no geometric line, so this content is one. The marked class \(\mathcal H-3[T]\) is nontorsion on the chosen plane by independence. At the finitely many bad primes choose a fixed integer \(L\) such that \(r\equiv1\bmod 3L\) preserves local integrality near \(T\). At every good \(\ell\equiv2\bmod3\) the equation \(H(u,v)=10w^3\) still has \(\ell+1\) projective points. The finite-direction, prime-selection and lattice-restriction arguments apply unchanged. [Prescribed-source rank-two planes](rank_two_simultaneous_denominator_deletion.md)

## A rank-two coset on one saturated plane

There is also a fixed plane and fixed finite-index Mordell–Weil coset with no integral point despite its infinite coprime sequence. On \(X_{10}\) put \((x,y,z)=(u+v,u,2u-v)\). The resulting affine curve is
\[
                   u(10u^2-9uv+9v^2)=10.
\]
Because \(4(10u^2-9uv+9v^2)=31u^2+9(2v-u)^2\), integral solutions require \(u=1,\ v=0,1\). In projective coordinates \((X:Y:Z)=(10w:30v-15u:u)\) this is \(Y^2Z=X^3-775Z^3\), with the rational boundary flex as origin. The two integral marks are \(T=(10,-15)\) and \(-T\). The point \(S=(20,85)\) is independent of \(T\). Modulo 23 their multiples by 12 are respectively \(O,(9,0)\); modulo 29 their multiples by 15 are \((27,0),O\). Any relation has both coefficients even. The rational group has no 2-torsion because 775 is not a rational cube, so a primitive relation is impossible. Modulo 317 one has \([6]T=(162,10)\), while the group order is 318 since cubing is bijective in that field. Hence neither \(T\) nor \(3T\) is divisible by 53 over \(\mathbb Q\). The finite-index coset \(2T+53E(\mathbb Q)\) misses both possible integral points. [Arithmetic and integral classification in Lean](FixedPlaneCoprimeCoset.lean)

Away from \(2,3,5,31\) the displayed projective change is invertible, the fiber is smooth, and the boundary is the same order-three subgroup as above. At these four exceptional primes, respectively, \(6T,6T,15T,31T\) lie in the first formal subgroup. At two and five use \(x(3T)=919/49\), a unit, so \(3T\) reduces to a nonsingular point of an additive cubic. At three use \(2T=(80,715)\); at 31 the point \(T\) itself reduces to a nonsingular point. The smooth locus of each cuspidal reduction has order \(p\). Consequently \(r\equiv1\bmod930^h\) keeps \(rT\) integral there for all sufficiently large fixed \(h\). Append \(r\equiv2\bmod53\) and take pairwise coprime indices as above. This yields the assertion for the full coset.

A related full reducible model is supplied by the lattice \(v\equiv12u\bmod37\). Both integral points miss this line. Modulo 37 the point \(T\) has order 49 and \(2T=(6,12)\) gives \(v/u=12\). Taking \(r\equiv2\bmod49\) and \(r\equiv1\bmod930^h\) gives an infinite coprime sequence in the restricted model. Its equation is
\[
                   1198u^3+7659u^2s+12321us^2=10 .
\]
Its lack of integer solutions is checked in Lean independently of PARI. The group-law reduction arguments, arbitrary-bound construction, and the prime and Thue theorems are classical deductions.

## What the profinite test decides

For any fixed smooth plane of positive rank and any coset of a positive-rank finitely generated subgroup, existence of infinitely many distinct marks with pairwise coprime denominators is equivalent to the closure of the coset in the product of its \(p\)-adic curves containing an affine-integral point at every \(p\) simultaneously. This also equals the condition that every finite list of primes can be avoided by one rational mark. Indeed affine integrality is clopen in the projective local curve. Compactness gives the finite intersection criterion; a neighborhood of finitely many local conditions pulls back to an open union of cosets of finite index in the group of rational markings. Recursively apply it to all preceding denominator primes, taking a fresh mark. Conversely, among an infinite pairwise-coprime sequence only finitely many points can fail a fixed finite list of tests. If the closure misses the everywhere-integral locus, finitely many primes already cover the entire coset by their nonintegrality conditions. Each can occur in at most one member of a pairwise-coprime family, giving an explicit upper bound once such a cover is found. The examples above show exactly why passing every finite test does not imply an integral rational mark.

## The saturation restriction on a second linear representation

For the explicit family of irreducible forms let \(\ell\equiv2\bmod3,\ \ell\ge5\), and assume \(9+c^3\) is an \(\ell\)-unit. Suppose an integral identity
\[
  9u^3+(cu+\ell v)^3=\sum_{i=1}^3(a_i u+b_i v)^3
\]
has a coefficient matrix whose \(2\times2\) minors have greatest common divisor one. Then \(\max_i|b_i|\ge\ell^3/2\). Indeed the two columns remain independent modulo \(\ell\). The binary form there is a nonzero pure cube, so the projective numerator line in the smooth Fermat cubic meets it with multiplicity three at the nonzero vector \(b\). This point is a flex, so after a permutation \(b_3\equiv0,\ b_1\equiv-b_2\ne0\bmod\ell\). The \(v^3\) coefficient gives \(\sum b_i^3=\ell^3\). Since the other factor \(b_1^2-b_1b_2+b_2^2\) is a unit, \(\ell^3\mid b_1+b_2\).

If \(\max_i|b_i|<\ell^3/2\), this forces \(b=(m,-m,\ell)\) with \(\ell\nmid m\). Comparing the two polar coefficients gives \(a_1+a_2=t\ell^2,\ a_3=c-tm^2\) for an integer \(t\). If \(t=0\) the \(u^3\) coefficients differ by 9. Otherwise the second relation is \(\ell(a_1-a_2)=m(2c-tm^2)\). Substitution in the \(u^3\) coefficient gives \(36=t^3(\ell^6-m^6)\). The difference of the distinct sixth powers of \(\ell\) and \(|m|\) already exceeds 36 in absolute value for \(\ell\ge5\). This rules out all such representations with small \(v\)-coefficients; it leaves open the existence of larger saturated embeddings. [Verified substitution identity](FixedPlaneCoprimeCoset.lean)

There is a stronger ineffective finiteness statement. Apart from a finite set of primes \(\ell\), **no** form \(9u^3+(cu+\ell v)^3\) admits a saturated integral linear representation as three cubes, uniformly in \(c\). Any such representation gives, after undoing the rational change of variables, a rational graph line on the fixed cubic threefold
\[
  W:\quad X_1^3+X_2^3+X_3^3=9X_4^3+X_5^3 .
\]
The projection of this line onto \((X_4:X_5)\) is an isomorphism. The Fano surface of lines on \(W\) has a rational point from the graph \((x,2x,y)\). Its Albanese map is therefore defined over \(\mathbb Q\) after choosing that point, and it is a closed embedding by the cubic-threefold Albanese theorem. This surface is of general type. By Mordell–Lang its rational points are contained in finitely many points and translates of positive-dimensional abelian subvarieties lying in the surface. A two-dimensional translate would be the whole irreducible surface, which is impossible. The positive-dimensional translates are elliptic curves. [Clemens and Griffiths](https://publications.ias.edu/sites/default/files/intermediatejacobian.pdf) · [Faltings, The General Case of S. Lang’s Conjecture](https://www.sciencedirect.com/science/chapter/edited-volume/abs/pii/B9780121972707500127)

Over \(\overline{\mathbb Q}\) the threefold is the Fermat cubic threefold. Roulleau's classification identifies its 30 elliptic curves of lines as the rulings of the 30 cones from the coordinate-pair Eckardt points. Each vertex has exactly two nonzero coordinates, with cancelling cubic terms. A geometric elliptic curve in this list that has infinitely many rational points is Galois invariant, since distinct curves have finite intersection. Its unique cone vertex is then rational. A rational vertex cannot involve \(X_4\), since 9 is not a rational cube. If the vertex also has \(X_5=0\) then it lies outside every graph line because both coordinates of the projection vanish. The remaining possibility, up to permuting the first three coordinates, is \(X_1=X_5\) with \(X_2=X_3=X_4=0\) at the vertex. A graph through this point has the three forms \(y+\gamma x,\alpha x,\beta x\). Comparing the \(xy^2\) coefficient forces \(\gamma=0\), leaving \(\alpha^3+\beta^3=9\). This proves there are only finitely many rational graph decompositions outside these coordinate families. [Roulleau, Elliptic curve configurations on Fano surfaces](https://arxiv.org/abs/0804.1861)

In each coordinate family the \(v\)-column after substitution \(x=u,\ y=cu+\ell v\) is \(\ell\) times a coordinate vector, so every minor of an integral representation is divisible by \(\ell\). In each of the finitely many other decompositions the same column is \(\ell\) times a fixed rational vector. Its entries are locally divisible by \(\ell\) at all primes outside the common finite denominator support of these vectors. Thus those primes cannot permit a saturated representation either. This proof does not identify whether 101 is one of the exceptional primes. It explains why the bad integral models above cannot in general be transferred to a saturated spatial plane by changing their linear three-cube presentation.
