# A finite set of possible reciprocal total formulas

Let \(n\) be indeterminate and \(A,B\) nonzero rationals. Consider
\[
 x,y,z\in\mathbb Q(n),\qquad x^3+y^3+z^3=n,\qquad x+y+z=A+B/n.         \tag{1}
\]
The interest of this particular shape is that **one** example would give rational triples of integer total at **every** fixed nonzero integer level \(n_0\). Substitute \(n=n_0/k^3\) in the formula and multiply the three entries by \(k\). The total \(Ak+B k^4/n_0\) would be integral for sufficiently divisible integers \(k\), and only finitely many substitutions can hit a pole. Integrality of the individual summands would remain a separate problem.

**Theorem.** There are at most finitely many \(L=B/A^4\) for which (1) holds. More explicitly put
\[
 \begin{split}
 H&=16t^3+24t^2-9,\\
 D&=32t^6+96t^5-360t^3-540t^2-324t-81,\\
 \Lambda(t)&=\frac{27H^3}{256D^2}.
 \end{split}
\]
Except possibly \(L=-27/256,-3/256\), every such \(L\) must satisfy **both** tests below.

1. \(L=\Lambda(t)\) for some rational \(t\).
2. With \(g(u)=u(u+1)^3\), at least one of \(g(u)-L,\ g(u)-9L\) is reducible over \(\mathbb Q(\sqrt{-3})\).

For each of the two quartics the curves above the \(t\)-line parametrizing a root or a monic quadratic factor are geometrically irreducible of genus five after normalization. Thus the theorem follows from four applications of Faltings' theorem. We do not determine all rational points on those curves or assert that (1) exists. The cases \(AB=0\) are covered by the [monomial argument](Dec26RSMonomialTotal.md) for nonzero total. An identically zero total would require a point on \(XY(X+Y)=-n/3\), impossible by valuation at zero if all three factors have equal order, or by the constant elliptic curve argument after \(n=s^3\) in general.

This is a paper proof with an [exact calculation in SymPy](Dec26RSReciprocalElim.py). The first test comes from two-descent and the four collinear hyperflexes of a plane quartic. The second uses a three-isogeny.

## Normalization and the two-division quartic

Divide the triple by \(A\) and put \(u=B/(An)\). The new level and total are
\[
                  N=L/u,\qquad S=u+1 .
\]
Use \(K=(S^3-N)/3\). The [total plane](ramified_total_sum.md), with one of the three boundary points as origin, has model
\[
        E:\quad y^2=x^3+(Sx+K/2)^2 .
\]
At \(u=\infty\), dividing \(x,y\) by \(u^2,u^3\) gives good reduction to the Fermat cubic of total one and level zero. Thus rational torsion injects into the three boundary points by the exponent-three Fermat theorem, and those three points already occur as rational sections. An affine triple in (1) therefore requires positive rank.

From now on let \(L\) avoid the two exceptions and zero. The two-division curve \(C\) can be written with \(u=Lv\) as the plane quartic
\[
              W^4-v\big(2X^3+(W+Lv-2X)^3\big)=0 .                   \tag{2}
\]
At \(W=1\) its equation is \(2X^3+(S-2X)^3=N\). Indeed a root of the two-division cubic is \(\theta=-(S-X)^2\), with \(X\) recovered from \(K=-2X\theta\). The four points at \(W=0\) are distinct, and \(v=0\) gives no point on the affine part. The two critical values in the \(X\)-variable are \(S^3,S^3/9\) when \(S\ne0\), attained at \(X=S,S/3\), respectively. The case \(S=0\) has nonzero \(N\). A singular point would require a multiple root of \(g(u)-L\) or \(g(u)-9L\), and the only nonzero critical value of \(g\) is \(-27/256\). Thus \(C\) is smooth and geometrically integral.

Positive rank on \(E\) requires
\[
                          J(C)(\mathbb Q)[2]\ne0 .                    \tag{3}
\]
To see this, use [ordinary two-descent](https://doi.org/10.1006/jnth.1995.1044) with class \(x-\theta\) in \(\mathbb Q(C)^\times\) modulo squares. Its norm is a square. Away from \(0,\infty\), \(\theta\) is integral, a pole of \(x\) has even order and the three roots are distinct on reduction except at \(g=L,9L\). At either exceptional value there is a simple root and a double root with distinct \(\theta\)-values, giving two places of residue degree one since the parameter change is unramified. Thus a positive valuation of \(x-\theta\) is possible at a unique place above the base place, of residue degree one, so it is even. At infinity make the same argument after dividing \(x,\theta\) by \(u^2\). At zero the pole of order one of \(N\) forces total ramification of degree three by the equation in \(X\), so the norm again suffices. If (3) fails the half-divisor is principal over \(\mathbb Q\), by Hilbert 90, and the remaining scalar is a square by the odd-degree norm. Then the group equals its doubles, incompatible with positive rank by finite generation.

## Limiting the orbit of a two-torsion class

Write \(P_0=[1:0:0]\) in coordinates \([X:v:W]\), and let \(P_1,P_2,P_3\) be the other three points on \(W=0\). These are four hyperflexes. Indeed \(v\) and the three linear factors of \(2X^3+(W+Lv-2X)^3\) each cut out four copies of the corresponding point. The latter three are conjugate by the irreducibility of \(X^3-2\). Thus
\[
      V_i=2[P_i-P_0]\in J[2],\qquad V_1+V_2+V_3=0 .
\]
The relation follows by comparing \(W=0\) and \(v=0\). None of the \(V_i\) is zero, since the smooth plane quartic is nonhyperelliptic. They span a plane over \(\mathbb F_2\). For any rational \(T\in J[2]\) the three Weil pairings with \(V_i\) are equal, hence trivial by their product. Thus \(T\) lies in the perpendicular space to this plane, of size \(16\).

For a nonzero rational \(T\), the theta characteristic \(M=2P_0+T\) is ineffective. Otherwise its unique effective divisor would double to a rational line section, since \(\mathcal O_C(1)\) is canonical. The only rational line whose intersection divisor is twice a divisor is \(v=0\). Here are details. A candidate line other than \(v=0\) would give on restriction a binary form identity
\[
 v\big(2X^3+(W+Lv-2X)^3\big)=W^4-c Q^2
\]
for some rational \(c\ne0\) and quadratic form \(Q\). The right side splits into two quadratics over a field of degree at most two. If the restrictions of \(X,W+Lv-2X\) are independent, the cubic on the left stays irreducible over this field. Otherwise the line passes through their common zero, where \(W=-Lv\ne0\). The left side has a triple zero there, impossible for the product of the two quadratics, which cannot vanish simultaneously there. This proves the claim.

We now work over the open \(L\)-line excluding the three bad values. The nonzero two-torsion classes perpendicular to the \(V_i\) form a finite étale cover of degree at most 15. Indeed the Jacobian is an abelian scheme there and the perpendicular condition on this finite local system is Galois invariant. A rational \(T\) as above lies on an integral component defined over \(\mathbb Q\) of degree at most 15 over the \(L\)-line. The generic theta characteristic on that component is ineffective by upper semicontinuity. Line bundles representing the classes exist since \(P_0\) is a section. The point of passing to the component is to keep the orbit bound when specializations of polynomial roots collide.

## A scalar on the cover

By the [symmetric presentation of an ineffective theta characteristic, Beauville, Proposition 4.2](https://arxiv.org/pdf/math/9910030#page=12), there is a symmetric matrix \(X A_0+W C_0+v B_0\) of linear forms of size four, with determinant proportional to (2) and the indicated cokernel, over an algebraic closure of the generic field. The matrix is unique up to congruence and scalar. Indeed two such presentations of the same sheaf differ by invertible constant matrices on the left and right by uniqueness of minimal resolution. If \(M_2=P M_1 Q\), symmetry says \(M_1 R=R^{\mathsf t} M_1\) with \(R=QP^{-{\mathsf t}}\). This induces a scalar endomorphism of the line bundle. Twisting the resolution by one and passing to global sections shows that \(R^{\mathsf t}\) itself is scalar.

The matrix \(C_0\) is invertible. At \(v=0\) the determinant is proportional to \(W^4\) and \(A_0\) has rank three by smoothness at \(P_0\). Hence \(C_0^{-1}A_0\) is a single nilpotent Jordan block. Choose its matrix \(J\) with superdiagonal ones. The form \(C_0\) makes \(J\) self-adjoint, so \(C_0=R_0 P(J)\) where \(R_0\) has ones on its antidiagonal and zeros elsewhere and \(P(0)\ne0\). This follows since the centralizer of \(J\) consists of polynomials in \(J\). Taking the truncated inverse square root of \(P(J)/P(0)\) as change of basis makes \(C_0\) proportional to \(R_0\). Any further change preserving this normalization is scalar, since the square of that change must be scalar in the truncated polynomial ring.

Consequently \(C_0^{-1}B_0\) in this basis is uniquely determined and descends to the function field of the component. It is persymmetric. Comparing the coefficients linear in \(v\) in
\[
 \det(W I+XJ+v C_0^{-1}B_0)=W^4-v\big(2X^3+(W+Lv-2X)^3\big)
\]
gives the form
\[
       C_0^{-1}B_0=
       \begin{pmatrix}
         a&b&c&d\\
         e&-1/2-a&g&c\\
         -6&-6-2e&-1/2-a&b\\
         -6&-6&e&a
       \end{pmatrix}.
\]
In particular \(e\) has degree at most 15 over \(\mathbb Q(L)\).

## Exact elimination and normalization

Here are the details of the [reproducible polynomial calculation](Dec26RSReciprocalElim.py). The three coefficients of order two in \(v\) give an invertible constant linear system for \(c,d,g\). Substitute into the residual coefficients of \(v^4,v^3X,v^3W\), clearing constant denominators, and denote them \(h_0,h_1,h_2\). Set
\[
 U=\operatorname{Res}_b(h_1,h_2),\quad
 V=\operatorname{Res}_b(h_1,h_0),\quad
 R=\operatorname{Res}_a(U,V).
\]
Then \(R(e,L)=0\) on our component. With weights \(4,3,2,4\) for \(b,a,e,L\), the first three weights are at most \(12,8,9\) and the degrees in \(b\) are \(3,2,2\). The weights of \(U,V\) are at most \(18,24\) with degrees \(6,8\) in \(a\). Thus the weight of \(R\) is at most \(8\cdot18+6\cdot24-3\cdot6\cdot8=144\) by homogeneity of the resultant. At \(L=1\) the irreducible factor degrees in \(e\) are \(12,24,36\), all simple. It follows that the leading coefficient of \(e^{72}\) is a nonzero constant. Every factor over \(\mathbb Q(L)\) can therefore be specialized without losing degree. There can be at most one factor of degree at most 15, of degree exactly 12.

Put \(E_0(t)=-243t(t+1)/8,\ M_0(t)=27H(t)^3/256\). The calculation verifies
\[
          R\big(E_0(t)/D(t),M_0(t)/D(t)^2\big)=0
\]
by evaluating the numerator after multiplication by \(D^{72}\) at 433 distinct integers, since its degree is at most 432. These rational functions generate \(\mathbb Q(t)\). Indeed the two equations in \(z\) obtained by equating the functions at \(z,t\) and clearing denominators have gcd of degree one at \(t=1\), with both degrees preserved. The generic gcd therefore has degree one. As \(\Lambda=M_0/D^2\) has degree 12, this parametrizes the unique degree-12 factor. Our component has degree at most 15 and divisible by 12, so its function field is precisely this rational field. The map to the projective \(t\)-line extends at every point of the component because it is smooth. In particular the original rational point has rational \(t\), and \(t=\infty\) would give \(L=0\). This proves test 1.

## The independent three-isogeny test

Write \(G=g(u)-L,\ F=g(u)-9L\), so \(K=G/(3u)\). Suppose both quartics irreducible over \(k=\mathbb Q(\sqrt{-3})\). On \(E\) and the three-isogenous curve
\[
             \widehat E:\quad y^2=x^3-3(Sx+F/(18u))^2
\]
use the descent functions \(y-Sx-K/2\) and \(y-\sqrt{-3}(Sx+F/(18u))\), respectively, modulo cubes. These are the [standard three-isogeny formulas, Cohen–Pazuki, Proposition 1.4](https://arxiv.org/pdf/0903.4963#page=4). The kernel statements work over the characteristic-zero function field as well. Indeed the functions have divisor three times the relevant kernel point minus three times the origin, so evaluation gives the Kummer pairing for the dual isogeny. In the second case restriction to \(k(u)\) does not lose a class, since the extension has degree two, coprime to three. On the first curve the rational three-torsion point \((0,-K/2)\) has class \(-K\). On the second curve the two points at \(x=0\) are not rational.

For a point with \(x\ne0\), the descent class has valuations divisible by three away from \(u=0\) and the roots of \(G\) or \(F\), respectively. Indeed the product of the two factors \(y\pm\sqrt{d}(Sx+B)\) is \(x^3\), with \(d=1,-3\) and \(B=K/2,F/(18u)\). At a place of integrality of \(S,B\) where \(B\) is a unit the two factors cannot vanish together. At a pole of \(x\), \(y\) dominates and has order divisible by three. Infinity is included by dividing \(x,y,S,B\) by \(u^2,u^3,u,u^3\), respectively.

On the first curve the degree condition at infinity and irreducibility give just the class of \(K\) and possible constants. Indeed \(u^i G^j\) must have \(i+4j\equiv0\bmod3\). On the second curve conjugation over \(\mathbb Q\) negates the class, since the product is a cube. Both possible finite places are fixed by conjugation, so only constants remain. On the first curve subtract a rational three-torsion point to leave a constant class.

Every such constant class is trivial by the place \(u=0\). Multiply \(x,y,S,B\) by \(u^2,u^3,u,u^3\), respectively. The new \(S,B\) have orders one and two. If the new \(x\) has order at most zero, the leading terms satisfy \(y_0^2=x_0^3\), and the leading coefficient of the descent function is \(y_0\), a cube. Order one for \(x\) is impossible since the right side would have order three. Order at least two gives one factor of order two and the other of order \(3\operatorname{ord}(x)-2\), neither a multiple of three. This excludes a constant class in that case. It follows that \(|E(\mathbb Q(u))/3E(\mathbb Q(u))|\le3\) by composing the dual isogenies. The rational three-torsion already accounts for this, contradicting positive rank and proving test 2.

## Four curves of genus five

For \(j=1,9\), take the cover \(g(u)=j\Lambda(t)\) and its induced cover on unordered pairs of distinct roots. We work geometrically. The first has degree four and the second degree six. The zeros of \(\Lambda\) all have order three, and the six poles have order two. The preimages of the nonzero critical value \(-27/256\) under \(j\Lambda\) have four points of odd multiplicity, by the [polynomial check](Dec26RSReciprocalElim.py). The inertia permutations on the four roots are therefore double transpositions at the poles and single transpositions at these four points, with no other ramification. Indeed \(g\) has ramification indices \(4,3,2\) over infinity, zero and \(-27/256\) respectively.

There is no rational function root over \(\overline{\mathbb Q}(t)\), since any pole of such a root would give a pole of order divisible by four. Nor is there a quadratic factor. Comparing coefficients, any factorization into monic quadratics must take the form
\[
 \left(u^2+(1+l)u+\frac{l^3}{2l-1}\right)
 \left(u^2+(2-l)u+\frac{(l-1)^3}{2l-1}\right),\qquad
 j\Lambda=-\frac{[l(l-1)]^3}{(2l-1)^2}.
\]
Equal linear coefficients in the two factors are impossible by direct comparison. A pole of \(l\) would again give a pole of order divisible by four.

The monodromy is transitive on the three partitions into two pairs as well. Otherwise there would be a fixed partition, giving a rational function \(h=l(l-1)\) with \(j\Lambda=-h^3/(4h+1)\). The zeros of \(4h+1\) all have order two because the poles of \(\Lambda\) do, so \(4h+1\) is a square over \(\overline{\mathbb Q}(t)\). This makes \(l\) rational, already excluded. Transitivity on four roots and three partitions, together with an odd permutation, forces the full symmetric group. In particular both covers are geometrically connected.

The six double transpositions and four transpositions contribute \(6\cdot2+4=16\) to ramification on the four roots, and \(6\cdot2+4\cdot2=20\) on the six pairs. Riemann–Hurwitz gives genus five in each case. At the nonexceptional parameters in our theorem the quartics are separable and the covers unramified. A proper factor over \(k\) gives a \(k\)-point on one of the two smooth covers by taking a linear or quadratic factor. Faltings' theorem now gives the asserted finiteness.
