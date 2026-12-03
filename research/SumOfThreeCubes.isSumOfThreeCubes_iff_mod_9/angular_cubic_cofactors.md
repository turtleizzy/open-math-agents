# Cancellation and an effective exclusion sector for the pair sum

Fix a noncube integer \(n\). For every fixed rational \(k\), every integer solution to \(x^3+y^3+z^3=n\) with sufficiently large \(|d|=|x+y|\) obeys
\[
      |z+kd|\gg_{n,k}|d|^{1/3}(\log |d|)^{1/583200}.
\]
The constants are effective. The bound concerns each rational direction with its own constants. A separate construction at \(k=3\) exhibits cancellation in the actual real phase of the cubic-root test, even within a sector where the bound prevents infinitely many exact solutions. [Lean algebra for \(k=3\)](AngularCubicCofactors.lean) · [PARI/GP check for general \(k\)](angular_cubic_cofactors.gp)

## The square cover at a noncube level

Set \(r=z+kd\) and \(A=(r^3-n)/d\). When \(k=a/b\) is reduced, \(br\) and \(b^3A\) are integers. Indeed \((br)^3=(bz+ad)^3\equiv (bz)^3\equiv b^3n\pmod d\). In particular \(A\ne0\) since \(n\) is a noncube. Using \(w=2x-d\), the cube equation \(4n=d^3+3dw^2+4(r-kd)^3\) gives
\[
 \begin{split}
 (3Aw)^2&=H_{k,A,n}(r),\\
 H_{k,A,n}(X)&=(12k^3-3)(X^3-n)^2-36k^2 AX(X^3-n)+36kA^2X^2-12A^3.
 \end{split}
\]
The discriminant in \(X\) equals \(176319369216 A^6(4k^3-1)n^6 P_k(A^3/n^2)\), where \(P_k\in\mathbb Z[k][U]\) is the cubic in the GP file with leading coefficient 16. For \(k=2\bmod5\) its values on \(0,1,2,3,4\) are \(2,1,1,3,3\); for \(k=3\bmod5\) they are \(3,4,3,1,4\). A rational root would be 5-integral by the unit leading coefficient, hence would produce a zero in that table. Thus every indicated cover with \(An\ne0\) has genus two. For \(k=3\) Lean checks an explicit polynomial Bézout identity between the sextic and its derivative, proving that no field extension of the rationals contains a common root. [Bézout identity and inverse root test](AngularCubicCofactors.lean)

For general rational \(k\ne0\), take the discriminant of the normalized cubic in \(U\) a second time. It equals
\[
6912k^6 (64k^9-48k^6-96k^3-1)^2(128k^9-129k^6+54k^3+1)^3.
\]
Neither degree-nine factor can vanish at a rational number. The first has unit leading coefficient and no roots modulo five, and the second has these properties modulo seven. Also \(4k^3-1\ne0\) over the rationals. Therefore every zero of the sextic discriminant as a function of the cofactor \(A\ne0\) is simple, since \(A\mapsto A^3/n^2\) has nonzero derivative there. A special fiber with a multiple root has exactly one double root and four simple roots. Indeed if its polynomial and derivative had a common factor of degree at least two over the algebraic closure, their Sylvester matrix would have corank at least two. All its maximal proper minors would vanish, forcing the derivative of its determinant in \(A\) to vanish as well. This contradicts simplicity. The unique double root is rational. Removing its squared linear factor reduces the square equation to a squarefree quartic. At integer arguments the resulting rational square root has bounded denominator after a fixed change to integral coordinates. Thus each of the finitely many exceptional rational cofactors has only finitely many integer solutions, with an effective height bound by the hyperelliptic theorem. The case \(k=0\) follows directly from \(|x^3+y^3|=|d|(d^2+3(x-y)^2)/4\ge|d|^3/4\). [Both symbolic discriminants and the finite-field checks](angular_cubic_cofactors.gp)

For effectiveness put \(R=br\), \(E=b^3 A\). The integral equation is
\[
 (3b^3 E w)^2=3 b^3\left((4a^3-b^3)(R^3-b^3n)^2-12a^2 ER(R^3-b^3n)+12aE^2R^2-4E^3\right).
\]
Outside the finitely many exceptional cofactors just treated, its polynomial is squarefree. Its coefficient height \(H\) is at most \(C_{n,k}(1+|E|)^3\) with computable \(C_{n,k}\). Over \(\mathbb Q\), using only the real place, Theorem 2.2 of Bérczes, Evertse and Győry gives \(\log\max(1,|R|)\le 24^{212\cdot6^4}H^{50\cdot6^4}\). Also \(|d|\le |R|^3+b^3|n|\) because \(E\) is a nonzero integer. It follows that \(|E|\gg_{n,k}(\log |d|)^{1/194400}\) for all sufficiently large \(|d|\). Finally \(R^3=Ed+b^3n\) gives the claimed bound for \(r=R/b\). In particular a width \(C|d|^{1/3}\) contains at most finitely many integral triples for every fixed \(C\). [Bérczes, Evertse and Győry, Theorem 2.2, equation (2.6)](https://publi.math.unideb.hu/paper/1797/download/10_5486_PMD_2013_5748.pdf#page=4)

This also gives an angular lower bound at **every real point of degree at most two** on the Fermat boundary \(X^3+Y^3+Z^3=0\). Write \(H=\max(|x|,|y|,|z|)\) and use the usual real projective distance on directions. For each such fixed point \(P\), all sufficiently high exact triples on the noncube level satisfy
\[
        \operatorname{dist}([x:y:z],P)\gg_{n,P} H^{-2/3}(\log H)^{1/583200}.
\]
For a quadratic point, its chord with its Galois conjugate has a rational residual intersection. By Fermat's theorem for exponent three this is one of the rational flexes. After permuting coordinates the line therefore has equation \(Z+k(X+Y)=0\) with \(k\in\mathbb Q\). The tangent line \(X+Y=0\) contains only its flex on the boundary, so \(X+Y\) is nonzero at our quadratic point. Near it \(|d|\asymp_P H\), and the normalized line value \(|z+kd|/H\) is at most a constant times the projective distance. For a rational flex use the line \(X+Y+Z=0\), permuting the distinguished coordinate so its complementary pair sum is nonzero there. Outside a neighborhood the lower bound follows from a constant separation. This corollary controls approaches to fixed low-degree directions and allows sequences with other limiting directions.

The noncube hypothesis is necessary even for the single direction \(k=3\). At target one, \((x,y,z)=(9,-6,-8)\) has \(d=3,w=15,z+3d=1\). At \(A=0\) the equation becomes \(3w^2=107d^2-108d+36\). Iterating
\[
  (d,w)\longmapsto(215d+36w-108,\ 1284d+215w-648)
\]
preserves the equation and the common parity, and makes \(d\) grow without bound. This is multiplication by the norm-one unit \(215+12\sqrt{321}\) after completing the square. Scaling yields infinitely many integer triples on every nonzero cube \(s^3\) with \(z+3(x+y)=s\) identically. [Lean proof of the unbounded orbit](AngularCubicCofactors.lean)

## Cancellation on an explicitly selectable sequence

Fix any nonzero \(n\) and finite local conditions \(d\equiv1\bmod M,\ z\equiv z_0\bmod M\). Choose a large integer \(r_0\equiv z_0+3\bmod M\), \(A=r_0^3-n>0\). For every positive integer \(t\) put
\[
       r=r_0+AMt,\qquad d=(r^3-n)/A,\qquad z=r-3d .
\]
Then \(d\) is integral and \(d\equiv1\bmod M\), while \(z^3\equiv n\bmod d\). For sufficiently large \(t\), \(-3d<z<-2d\). This allows all the fixed local offset exclusions used in the angular test. The reciprocal series on this sparse sequence converges. [Cubic-root angular test and its finite congruences](angular_root_frequency_criterion.md)

With \(\Phi(v)=1/2+\sqrt{-12v^3-3}/6\), the actual real root \(W=d\Phi(z/d)\) of \(F_d(X,z)=X^3+(d-X)^3+z^3=0\) has expansion
\[
       W=\alpha d+\beta r+O_{n,A,M}(1/t),\qquad
       \alpha=1/2+\sqrt{321}/6,\quad \beta=-27/\sqrt{321}.
\]
Here \(r^2/d\ll1/t\) controls the Taylor remainder. The polynomial \(\alpha d+\beta r\) in \(t\) has cubic leading coefficient \(\gamma=\alpha A^2 M^3\), a quadratic irrational. In each dyadic interval \(T<t\le2T\) and for \(1\le h\le T\), Dirichlet approximation supplies coprime \(u,q\) with \(q\le T^2\), \(|qh\gamma-u|\ll T^{-2}\). Quadratic irrationality gives \(\|qh\gamma\|\gg1/(qh)\), so \(q\gg T^2/h\). Cubic Weyl differencing bounds the exponential sum for the polynomial phase \(h(\alpha d+\beta r)\) by
\[
    O_\epsilon\!\left(T^{1+\epsilon}(q^{-1}+T^{-1}+q/T^3)^{1/4}\right)
       =O_\epsilon(T^{3/4+\epsilon}).
\]
All constants can depend on the fixed data. Applying Erdős–Turán to the polynomial phases with cutoff \(\lfloor T^{1/4}\rfloor\) gives discrepancy \(O_\epsilon(T^{-1/4+\epsilon})\). The uniform perturbation \(O(1/T)\) enlarges each testing interval by at most that amount at both endpoints, giving the same discrepancy for \(W\). Thus every sufficiently large dyadic interval contains candidates with \(\|W\|\ll_\epsilon d^{-1/12+\epsilon}\). [Wooley, cubic case of Weyl’s inequality, equation (7.1)](https://www.math.purdue.edu/~twooley/publ/2014icm.pdf#page=15)

The scale for a true hit with a fixed number of nearby spurious values removed is \(\asymp1/d\). Indeed the derivative of \(F_d\) at its real zero has order \(d^2\), and competing integer values are separated by \(d\). The power-saving discrepancy proved above falls short of that target. At noncube levels the genus-two bound establishes that this sparse candidate sequence has only finitely many true hits.

One can even impose \(d\|W\|\to\infty\) along the sequence while retaining the discrepancy estimate. Write \(f=321(X^3-n)^2-324AX(X^3-n)+108A^2X^2\). For fixed \(n\ne0\), every \(A\) outside a finite set gives \(f\) five distinct simple critical points with distinct critical values. Both conditions follow from the squarefreeness in \(U\) of \(\mathrm{Res}_X(f-U,f')\). At \(A=n=1\) this resultant modulo five is \(-U^5+2U^4-2U^3+U^2+U+2\), coprime to its derivative. Weighted scaling \(X=n^{1/3}X',\ A=n^{2/3}A'\) over the algebraic closure reduces the nonvanishing at any fixed nonzero \(n\) to the case \(n=1\). Choose \(r_0\) in the required progression avoiding those finitely many \(A\). For every fixed integer \(j\), the shifted condition \(F_d(x,z)=n+jd\) gives the square equation with polynomial \(f-12A^3+12A^2j\). This sextic is squarefree or has just one double root and four distinct simple roots. In the latter case its double root is rational by uniqueness. Removing its squared linear factor gives a squarefree quartic. For integral \(r\), the rational square root of that quartic has bounded denominator by integrality of a fixed multiple of its value. Siegel's integer-point theorem therefore gives only finitely many hits in both cases, with the double root itself treated separately. If \(d\|W\|\) were bounded along a subsequence, nearest-integer rounding and the derivative estimate would give bounded integral \(j=(F_d(x,z)-n)/d\) there, contradicting these finiteness statements. The construction distinguishes cancellation at a shrinking scale from recurrence at the scale needed for an integer triple. The analytic estimates, the height bound and the general-direction discriminant enter as paper deductions. [Critical-value computation](angular_cubic_cofactors.gp) · [Effective integral-point bound](https://doi.org/10.1017/S0305004100044418)
