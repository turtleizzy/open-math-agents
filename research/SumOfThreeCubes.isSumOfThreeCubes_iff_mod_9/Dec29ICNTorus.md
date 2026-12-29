# An elliptic quotient is necessary for a moving two-pole formula

Let \(F=x^3+y^3+z^3\), \(E\subset\mathbf P^2\) its zero locus, and let \(N\) be indeterminate over \(\mathbf Q\). Suppose a vector \(U\) of three rational functions over \(\mathbf Q(N)\) on the parameter line satisfies \(F(U)=N\). Suppose that the union of their geometric poles is a conjugate pair of distinct points over the quadratic extension \(L/\mathbf Q(N)\). Write \(m>0\) for the largest pole order at either point.

**Theorem.** The smooth projective curve \(B\) with function field \(L\) is geometrically integral and has a nonconstant map \(\varphi:B\to E\). The map sends a choice of pole to its projective leading vector. Permuting coordinates and using \(O=(1:-1:0)\) as origin on \(E\), the involution of \(B\) negates \(\varphi\). If \(P=\varphi=(x:y:z)\) at the generic point, then
\[
   r=\frac{z}{x+y}\in\mathbf Q(N),\qquad
   L=\mathbf Q(N)\left(\sqrt{-3(1+4r^3)}\right).
\]
The rational function \(r\) has poles at **both** \(N=0\) and \(N=\infty\). It has degree at least two, and if its degree is two then \(B\) has genus three. In particular no constant quadratic extension and no genus-zero quadratic base, including \(\sqrt{N}\) or \(\sqrt{N^2-1}\), can supply such a formula in any degree.

This is a restriction on a formula in two free parameters. It does not exclude curves on a single level or individual integral representations. It complements the [local lower bound on the pole order](Dec28PoleFifteen.md). The proof uses the [cross determinant](Dec28PoleCross.lean) and the [constant norm classes on a rational curve](two_pole_norms.md). The new [cleared Laurent determinant and scalar contradiction](Dec29ICNTorusCross.lean) and [formal cubic norm test](Dec29ICNTorusNorm.lean) have Lean proofs. The geometry, descent, and passage to formal series are on paper.

## The two-dimensional case is forced

Choose a coordinate \(s\) with finite poles \(a,b\) and use \(t=(s-a)/(s-b)\). The coordinates of \(U\) are Laurent polynomials in \(t\) with exponents between \(-m,m\). Their two extreme coefficient vectors are nonzero and conjugate. Both represent points of \(E(L)\).

Work over \(k=\overline{\mathbf Q}\) on one component of the base after extending constants. Its function field \(K\) has degree one or two over \(k(N)\). Thus \(N\) is not a cube in \(K\). Adjoin \(\theta^3=N\) and put \(V=U/\theta\), so \(F(V)=1\). Write \(D=t\partial_t\), and let \(\delta\) extend \(N\partial_N\) to \(K(\theta)\), fixing \(t\).

Suppose one projective endpoint is constant. Arrange it at \(t=0\). The vectors \(DV,\delta V\) satisfy the two tangent equations for \(F(V)=1\). On multiplying each of \(V,DV,\delta V\) by \(t^m\), all coordinates are polynomials of degree at most \(2m\), and the cubic sum of the first vector is \(t^{3m}\). Some coordinate \(x\) of the first vector has nonzero constant term and degree \(2m\), by conjugation of the original coefficients. The two derivative vectors after clearing denominators have proportional constant terms, in the sense that their minors vanish there.

For clarity write \(W=t^m V\), \(A=t^m DV\), \(C=t^m\delta V\), \(H=W\cdot(A\times C)\). Then
\[
 x^2 H=t^{3m}(A\times C)_x .
\]
The right side has order at least \(3m+1\) at zero and degree at most \(7m\). This forces \(H=0\), hence all minors vanish by the same identities. This is the statement `rank_one` of the cleared determinant proof.

In characteristic zero the two derivations span the derivations of \(K(\theta)(t)\) over \(k\). The differential criterion for algebraic independence now gives \(\operatorname{trdeg}_k k(V)=1\), since \(V\) varies in \(t\). Its affine image closure is a curve \(C_0\) on \(F=1\) over \(k\). This curve is rational. Indeed specializing the finitely many coefficients on the smooth base of \(K(\theta)\) at a general point retains a nonconstant parametrization in \(t\), so Lüroth applies.

An automorphism of \(K(\theta)/K\) sends \(V\) to \(\omega V\) for a primitive cube root of unity \(\omega\). Hence scalar multiplication by \(\omega\) preserves \(C_0\) and acts on its smooth projective normalization, a projective line. Its action has order three since the scalar has no fixed point on \(F=1\). It has two distinct fixed points on this line. Both must be poles of the affine coordinates. There are at most two poles since the original nonconstant parametrization over \(K(\theta)\) induces a surjection of projective lines and only \(0,\infty\) can lie over poles.

Use a coordinate \(w\) putting the fixed points at \(0,\infty\). The action has the form \(w\mapsto\mu w\) and the parametrization of the normalized curve is \(w=c t^d\) with \(c\ne0\) and \(d\ne0\) an integer, by the description of units on the punctured line. Thus the affine coordinate functions of \(C_0\) in \(w\) are Laurent polynomials with the same largest pole order \(j=m/|d|\) at both ends. The extreme terms transform by \(\mu^j\) and \(\mu^{-j}\). Each must equal \(\omega\), impossible. This last comparison for two possibly different coordinates is `scalar_impossible` in Lean.

Consequently the endpoint maps must be nonconstant. A constant quadratic extension would give a projective-line component mapping nontrivially to \(E\), impossible by Riemann–Hurwitz. This proves geometric integrality and gives the asserted elliptic quotient. It also proves that the scaled image \(V\) has dimension two, since the normalization contradiction only used the rank bound.

## The conjugate endpoints

The two endpoints \(P,P'\) are distinct. Otherwise their common map would factor through the projective \(N\)-line. Their chord on \(E\) has a third point over \(\mathbf Q(N)\), necessarily constant and rational by the same genus argument. Fermat's theorem for exponent three makes this point a rational flex. Permute it to \(O=(1:-1:0)\). Now \(P,P'\) have coordinates \((x:y:r),(y:x:r)\), normalizing \(x+y=1\). In particular \(3(x-y)^2=-1-4r^3\), yielding the claimed field. Negation on \(E\) with origin \(O\) exchanges the first two coordinates. The square of degree-two quotient maps shows \(\deg\varphi=\deg r\).

The ratio
\[
                         H=\frac{y+r}{x+r}
\]
is a norm from \(L(\theta)/L\). Indeed each of \(U_1+U_2,U_1+U_3\) has full order at both poles since \(P\) is nonconstant. Each nonzero root of either Laurent polynomial has residue field containing a cube root of \(N\), by the equation for \(U\). After multiplication by \(t^m\) and division by its leading coefficient, the resulting polynomial is a norm of a monic polynomial over \(L(\theta)\). To see this without assuming the cube roots of unity are present, each monic irreducible factor has a root whose field contains a copy of \(L(\theta)\). Take its monic minimal polynomial over that copy and then its norm. The tower law gives exactly the original factor. Constant terms now give a norm for the ratio of trailing to leading coefficients of each sum. Taking their quotient cancels the common scalars in the two coefficient vectors, giving \(H\) or its reciprocal.

## Two forced values

Work at \(N=0\) or \(\infty\), with \(T=N\) or \(1/N\) respectively. At a split or ramified place the endpoints specialize to rational points of \(E\) since the residue field is \(\mathbf Q\). At a ramified place the two specializations coincide.

For an unramified nonsplit place the Laurent coefficients lie locally in a quadratic constant extension of \(\mathbf Q((T))\). Put \(v_i\) equal to the least coefficient valuation of the vector at exponent \(i\). Conjugation gives \(v_i=v_{-i}\). The minimum \(g(s)=\min_i(v_i+i s)\) is even and concave, with \(g(0)\) integral and \(3g(0)\le\operatorname{ord}_T N=\pm1\). Hence \(3g(s)<\operatorname{ord}_T N\) everywhere. At each break, substituting \(t=T^s v\) gives an initial Laurent vector with cubic sum zero, allowing fractional powers of \(T\). Its projective direction is constant in \(v\) since there is no nonconstant rational map from a line to \(E\). Consecutive faces share at least one nonzero leading coefficient vector. Thus both endpoint specializations agree, whence they too are rational. This is the strict-inequality case of the [local slope argument](Dec28PoleSlope.md).

The only rational flex fixed by exchanging the first two coordinates is \(O\). It remains to exclude the split case where the two other flexes are exchanged. Swap the endpoints if necessary so \(x(0)=0,\ y(0)=1,\ r(0)=-1\) in the local \(T\)-series. Then \(v=x+r\) is a unit with constant coefficient \(-1\), and
\[
                  3(x+r)(y+r)=(1+r)^3,\qquad
                  H=\frac{(1+r)^3}{3v^2}.
\]
Thus \(3v^2\) would be a norm from \(\mathbf Q((T^{1/3}))/\mathbf Q((T))\). The residue of a unit norm is a rational cube, whereas \(3\) is not. Explicitly clear a common power of \(T\) in the three coefficients of an alleged preimage to get
\[
       A^3+TB^3+T^2C^3-3TABC=T^d 3v^2
\]
with ordinary power series and \(d\ge0\). For \(d>0\) write \(A=TA'\), divide by \(T\) and rotate the coefficients to \(B,C,A'\). At \(d=0\) one obtains \(A(0)^3=3\), impossible. This is `no_flex_norm` in Lean.

Both fibers therefore map entirely to \(O\). The function \(z/(x+y)\) on \(E\) has its sole pole at \(O\) of order two. This proves the two pole assertions for \(r\).

Finally, if \(\deg r=2\), the prescribed poles give \(r=aN+b+c/N\) with \(ac\ne0\). Its finite critical values \(b\pm2\sqrt{ac}\) cannot be roots of \(1+4r^3\), which are cubic over the rationals. Hence there are six distinct simple zeros of \(1+4r^3\) and two poles of odd order. The quadratic cover has eight branch points and genus three.
