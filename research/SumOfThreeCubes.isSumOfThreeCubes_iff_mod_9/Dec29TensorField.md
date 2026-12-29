# The two universal companion cubics

Write \(F(x,y,z)=x^3+y^3+z^3\). The matrices
\[
 A=\begin{pmatrix}1&0&0\\0&0&-1\\0&1&-1\end{pmatrix},\qquad
 B=\begin{pmatrix}0&2&-1\\-1&-1&1\\-1&0&1\end{pmatrix}
\]
give \(\det(xA+yB+zI)=F(x,y,z)\). The other two ways of contracting this array give
\[
 D(v)=\det[Av,Bv,v],\qquad E(v)=\det[A^tv,B^tv,v].
\]
Both represent **every integer**, since \(D(1+n,n,n)=E(n,-1,1)=n\).
In fact put
\[
 f(r,s,t)=r^2s-3s^2t-3t^2r-6rst.
\]
Then
\[
 D(r+s,s+t,s+2t)=f(r,s,t),\qquad
 E(r-s,-s-t,2s+t)=f(t,r,-s).
\]
Both substitutions are unimodular. [Determinant calculations](Dec29TensorFieldForms.lean)

## Restriction on transfer

**Theorem on paper.** Let \(a,b\) be nonzero rationals, with \(b\) outside the rational cube classes of \(1,3,9\). From any of the three surfaces
\[
                 f=a,\qquad D=a,\qquad E=a
\]
there is no dominant regular map over \(\mathbb Q\) to \(F=b\).

Thus the integral formulas for the companion cubics cannot be transferred by a dominant map regular on the whole affine surface. The theorem permits rational formulas with poles, maps to curves and constructions at individual points. It does not resolve the integral existence problem. The excluded integer classes have direct solutions by scaling those of \(1,3,9\).

## Diagonalization

Take a real root \(\alpha\) of \(P=X^3-3X^2+3\). This polynomial is irreducible. The three roots in their cyclic order are
\[
             x=\alpha,\qquad y=\alpha^2-2\alpha,\qquad z=3+\alpha-\alpha^2 .
\]
Let \(K=\mathbb Q(\alpha)\), with \(\sigma\alpha=y\). If \(v\in K\) and \(v^3\) is rational, then \(\sigma v=v\) by real cube injectivity, so \(3v\) is its rational trace. [Conjugates](Dec29TensorFieldConjugates.lean) · [Cube descent](Dec29TensorFieldGround.lean)

Set \(u=1-y\). It satisfies
\[
      u(1-z)(1-x)=1,\qquad x^3u=-3(1-z)=-3\sigma u.
\]
Let \(\ell_x=r+sx+t(x-z)\) and cycle \(x,y,z\) to define \(\ell_y,\ell_z\). The coefficient matrix has determinant \(-9\) and
\[
             9f=(1-y)\ell_x^3+(1-z)\ell_y^3+(1-x)\ell_z^3.
\]
Thus over \(L=K(\rho)\), \(\rho^3=3\),
\[
       F\left(\ell_x,-\frac{x}{\rho}\ell_y,\frac{xy}{\rho^2}\ell_z\right)
                         =\frac{9}{u}f .
\]
This change and its inverse are integral away from three, since all roots are integral with product \(-3\) and \(u\) is a unit.
[Diagonal coefficients](Dec29TensorFieldDiagonal.lean) · [Splitting](Dec29TensorFieldSplit.lean)

## The two independent classes

For every nonzero rational \(q\), neither \(qu\) nor \(qu^2\) is a cube in \(K\). If \(r^3=qu\), then \((-xr/\sigma r)^3=3\), impossible by cube descent. If \(r^3=qu^2\), then \((r^2/u)^3=q^2u\).

By the [pure cubic calculation](Dec29MapThreeTransfer.lean), an element of \(K\) becoming a cube in \(L\) is \(3^j\) times a cube of \(K\), \(j=0,1,2\). Thus the two exclusions persist in \(L\), while a rational \(b\) becoming a cube in \(L\) would be in one of the three excluded rational classes. Put \(s_0=9a/u\). Then
\[
        s_0\notin L^{\times3},\qquad b/s_0^j\notin L^{\times3}
                                   \quad (j=0,1,2).
\]
For the first exclusion one can square \(s_0\) and multiply by \(u^3\). Applying the pure cubic calculation again shows that \(b\) remains a noncube over \(L(\sqrt[3]{s_0})\).
[Unit calculation](Dec29TensorFieldUnit.lean) · [Extension by a cube root of three](Dec29TensorFieldCubes.lean)

## Incompatible degrees

Suppose a dominant regular map exists, of maximum reduced coordinate degree \(d\). Here one uses the filtration by polynomial degree on the affine coordinate ring. For \(f\) the substitution \(s\mapsto s+r\) makes the equation monic in \(r\), so remainders with \(r\)-degree at most two compute this filtration. The diagonalization preserves the degree, giving a map from \(F=s_0\) over \(L\).

Over \(L(\sqrt[3]{s_0})\) use the [conic pencil](Dec29MapThreePencil.md) on this last source, choosing a pair sum of degree \(d\). Its restriction has norm of degree \(2d\) for a suitable parameter. On the zero algebra of the pair sum the remaining coordinate cubes to \(b\). The noncube result forces \(3\mid 2d\), hence \(3\mid d\). The argument for the pencil is unchanged over the larger characteristic-zero base field.

On the other hand choose a prime \(p\ne3\) such that \(3\nmid v_p(b)\), possible by the hypothesis on \(b\). Apply the [integral reduction argument away from three](Dec29AGITransfer.md) after scaling the source coordinates by \(a^{-1/3}\) and the target by \(b^{-1/3}\). Indeed the normalized source \(f=1\) becomes \(F=1\) by the displayed diagonalization and a unit scaling over a finite extension at \(p\). Both directions preserve the integral degree filtration. In particular they preserve whether the top reduced form has a nonzero reduction. Thus in the original rational monic basis some leading coefficient \(c\ne0\) satisfies
\[
                        v_p(c^3a^d/b)=0.
\]
This implies \(3\nmid d\), a contradiction.

[Transfer](Dec29TensorFieldTransfer.lean) proves the cube-class exclusions, the pencil divisibility and the contradiction under the precise pencil and valuation hypotheses. The geometric arguments supplying those hypotheses are on paper.
