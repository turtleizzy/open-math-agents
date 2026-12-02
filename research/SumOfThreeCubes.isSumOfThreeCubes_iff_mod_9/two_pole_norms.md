# A norm obstruction for rational curves through two conjugate boundary points

Let \(X_n\) denote \(x^3+y^3+z^3=nD^3\), with \(n\) a nonzero integer. On its boundary the line \(z=t(x+y)\) meets the rational flex \(O=[1:-1:0:0]\) and the conjugate points
\[
 P=[(1+\alpha)/2:(1-\alpha)/2:t:0],\qquad P'=[(1-\alpha)/2:(1+\alpha)/2:t:0],
 \qquad \alpha^2=-(1+4t^3)/3 .
\]
Assume the last expression is positive and nonsquare. Put \(\zeta^2+\zeta+1=0\), \(k=\mathbb Q(\zeta)\), \(F=k(\alpha)\), \(\pi^3=n\), and \(E=F(\pi)\). If \(n\) is a noncube, \(E/F\) is cyclic of degree three because \([F:\mathbb Q]\) divides four. The nine linear forms in this note are \(x+\rho y,x+\rho z,y+\rho z\) for \(\rho=1,\zeta,\zeta^2\).

A rationally parametrized curve of any degree on \(X_n\) containing \(P,P'\) as images of \(F\)-rational parameters must satisfy
\[
 \frac{\ell(P)/m(P)}{\ell(P')/m(P')}\in N_{E/F}(E^\times)
\]
for every two of the nine forms. In particular this applies whenever a parametrization over \(\mathbb Q\) has just the two conjugate poles with these distinct images. For 114 it excludes every 2-adically integral \(t\). It also excludes every nonzero residue \(t\bmod19\) for which both endpoints reduce to \(\mathbb F_{19}\). The slope \(t=-7/2\) passes *all* these norm conditions globally, even when the two endpoints must match the same rational affine base point.

## Constant norm classes on a rational curve

On a curve with function field \(F(T)\), the rational function \(h=\ell/m\) has the form \(cN_{E(T)/F(T)}(g)\) for some \(c\in F^\times\). Here is a direct proof. At a closed parameter whose residue field does not contain \(\pi\), the constant cubic extension is unramified and inert. Choose primitive projective coordinates in its discrete valuation ring. If \(x+\rho y\) vanishes in the residue field and \(y\) is nonzero there, its other two conjugate linear forms are units. Its valuation is a multiple of three by
\[
 (x+y)(x+\zeta y)(x+\zeta^2y)=nD^3-z^3=N(\pi D-z).
\]
If \(x,y\) both vanish there, the equation gives \(z^3=nD^3\), contradicting the assumption on the residue field since the projective coordinates are primitive. The argument works for all nine forms. Consequently the order of \(\ell/m\) at every inert closed point is a multiple of three. At split closed points the irreducible polynomial over \(F\) is a norm of a monic factor over \(E\). Factoring the numerator and denominator in \(F[T]\) gives \(h=cN(g)\). Here one assumes that the curve is not contained in a flex plane. For a noncube target such a plane section is a union of three conjugate lines and cannot contain a geometrically integral curve defined over \(F\).

The linear forms are all nonzero at the two specified boundary points. Thus the values of \(h\) at their parameters differ by an \(E/F\) norm. At an \(F\)-rational parameter a pole or zero of \(g\) would give one of its norm, so the specialization is legitimate. If a comparison point itself lies on a vanishing form, one can replace \(h\) by a rational function differing by a norm before evaluating it.

## Every compatible curve has the flex values of the rational origin

This conclusion applies to any slope passing the endpoint tests. Take \(m=x+z\) and use the regular values \(h_\ell\) at \(O\) defined below. On the two boundary points \(x+y=1,\ 3xy=1+t^3\), and the products are explicit
\[
 3(x+\rho t)(y+\rho t)=(1+\rho t)^3,\qquad
 (x+\rho y)(y+\rho x)=-\rho t^3\quad(\rho=\zeta,\zeta^2).
\]
Since \((1-\rho)^2=-3\rho\), these identities imply that \(h_\ell(P)h_\ell(P')/h_\ell(O)^2\) is an actual cube in \(F\). This includes the regularized \(x+y\) representative, whose product quotient is \(((1+t)^2/t^2)^3\). If the endpoint-to-endpoint ratio is a norm, then \((h_\ell(P)/h_\ell(O))^2\) is a norm. The group \(F^\times/N_{E/F}E^\times\) has exponent dividing three, so the unsquared ratio is also a norm. Any rational affine point \(V\) on the same rational path must therefore satisfy that \(h_\ell(V)/h_\ell(O)\) is a norm already from \(k(\pi)\) to \(k\): take the norm from \(F\) down to \(k\) and again use coprimality with 2. [Lean product identities](TwoPoleNormObstruction.lean)

For 114 this forces \(38\mid z\) and \(x,y\) odd at every integral \(V\) on such a curve. At 2 the integral triple cannot be all even; two entries must be odd. If the even coordinate were \(x\) or \(y\), the unit \((x+\zeta z)/(y+\zeta z)\) would reduce to a nontrivial element of \(\mathbb F_4^\times\), whereas its value at \(O\) reduces to 1. At 19, if \(z\) were a unit, normalize its reduction to \((a,b,1)\). Then \(a^3+b^3+1=0\). At least one of the three ratios
\[
 (y+11z)/(y+7z),\qquad(y+11z)/(x+11y),\qquad(y+7z)/(x+11z)
\]
has nonzero numerator and denominator at both this reduction and \(O\) and changes by a noncube. This finite assertion is checked over \(\mathbb F_{19}\), using the embedding \(\zeta=7\). The 3-adic calculation below also forces \(x\equiv y\equiv z-3\bmod9\). These conditions concern representations lying on the specified rational curves. [Lean primitive reduction at 19](TwoPoleNormObstruction.lean)

## The prime 2

Suppose \(3\nmid v_2(n)\) and \(v_2(t)\ge0\). In \(K=\mathbb Q_2(\zeta)\) the residues of \(x,y\) satisfy \(x+y=1\), \(xy=(1+t^3)/3\). Their quadratic has two distinct roots in \(\mathbb F_4\), and Hensel lifting gives both points over \(K\). For \(t\) even the reductions are \((\zeta,\zeta^2,0)\) and its swap. For \(t\) odd they are \((1,0,1)\) and its swap. For
\[
 h=\frac{x+\zeta z}{y+\zeta z}
\]
the reduction of \(h(P)/h(P')\) is a nontrivial element of \(\mathbb F_4^\times\) in either case. The cubic extension \(K(\pi)/K\) is totally ramified. Every unit norm has cube residue, which here must be 1. Thus no such curve can have these endpoints. [Lean finite-field obstruction](TwoPoleNormObstruction.lean)

If \(v_2(t)<0\), the same local test gives a positive answer for every pair of forms. In any completion of \(F\) above 2, normalize \(v(2)=1\). Then \(v(x)=v(y)=3v(t)/2<v(t)=v(z)\). For every form \(\ell\) except \(x+y\), the quotient \(\ell(P)/\ell(P')\) is a unit with residue \(-1=1\). The form \(x+y\) has value one at both representatives. Every 1-unit is a cube because the residue characteristic is 2. This handles both possible ramification behaviors of the quadratic pole field.

## The prime 19 for 114

The cube roots of unity in \(\mathbb F_{19}\) are \(1,7,11\). If \(t\ne0\bmod19\) and \(a^3+(1-a)^3+t^3=0\) in that field, at least one of
\[
 \ell=x+7y,\qquad \ell=x+z,\qquad \ell=x+7z
\]
has nonzero values on \((a,1-a,t),(1-a,a,t)\) whose quotient is a noncube. Taking \(m=x+y\) gives the required obstruction. All roots are simple, since \(1+4t^3\) has no zero modulo 19. The twelve excluded residues are \(1,5,7,8,10,11,12,13,15,16,17,18\). The local cubic is totally ramified because \(v_{19}(114)=1\). [Lean exhaustive test](TwoPoleNormObstruction.lean)

## Simultaneous global passage with an affine base point

Fix \(m=x+z\), which is one at \(O\). For the eight forms \(\ell\ne x+y\) take \(h_\ell=\ell/m\). For \(\ell=x+y\) use
\[
 h_\ell=\frac{m^2}{(x+\zeta y)(x+\zeta^2y)}.
\]
Its ratio with the original form differs by the norm of \((\pi D-z)/m\), and all nine \(h_\ell\) are now regular and nonzero at \(O\).

For any \(n\), choose \(L=2\cdot3^4\prod_{p\mid n,\;p>3}p\), optionally times any positive integer coprime to \(6n\), and set \(t=-(L+1)/L\). This provides a real quadratic pair since \(t<-1\) and \(v_2(-(1+4t^3)/3)=-1\). For both points, all nine ratios \(h_\ell(P)/h_\ell(O)\) are global norms.

At a place over \(p\mid 2n\), \(p\ne3\), one has \(v_p(t)<0\). After setting \(x=1\) projectively the reductions of both points equal \(O\), as follows from \(v_p(y)=v_p(x)<v_p(t)\). All eight forms used in the regular representatives are units at the reduction of \(O\), including \(1-\zeta\). Hence the quotients with their values at \(O\) are 1-units and are cubes. At 3, normalize \(v(3)=1\). Then \(v(t)=-4\), \(v(x)=v(y)=-13/2\). In the chart \(x=1\) the term \(z/x\) has valuation \(5/2\), and \(1+y/x=1/x\) has valuation \(13/2\), where the right-hand \(x\) uses the original normalization \(x+y=1\). Each form \(x+\rho z\) or \(y+\rho z\) differs relatively from its value at \(O\) to precision at least \(5/2\). For \(x+\rho y\) with \(\rho\ne1\), \(v(1-\rho)=1/2\) and the relative precision is 6. Each quotient is a cube by Hensel's inequality \(v(f(1))>2v(f'(1))\) for \(f(X)=X^3-u\).

At every other place projectively normalize the boundary point to primitive integral coordinates. If \(x+\rho y\) has positive valuation, \(x,y\) are units since \((x,y,z)\) is a point of the smooth Fermat boundary. The remaining two factors of \(x^3+y^3=-z^3\) are units, so this valuation is a multiple of three. The same holds for all nine forms. The extension by \(\sqrt[3]n\) is unramified or split at this place. Its local norm group therefore contains all elements whose valuations are multiples of three. The values \(h_\ell(O)\) are units there as well. The archimedean places of \(F\) are complex. The cyclic Hasse norm theorem now gives the global claim. [Local norms and the cyclic Hasse norm theorem](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

For 114 the construction gives \(L=3078\). The simpler slope \(t=-7/2\) also works and the pole field is \(\mathbb Q(\sqrt{2046})\). At 2 the above argument applies. At 19 reduce in \(\mathbb F_{19}[s]/(s^2-2)\). One endpoint is \((10+6s,10+13s,6)\), the other is its conjugate. With \(\zeta=7\) the nine values \(h_\ell(P)/h_\ell(O)\), in the three groups stated at the beginning, are
\[
 (6+10s,18+15s,6+10s),\quad (1,17s,12+3s),\quad(4+6s,5+8s,12+3s).
\]
Each has 120th power one and is a cube in the field with 361 elements. The embedding \(\zeta=11\) permutes the forms. At 3, \(F=\mathbb Q(\zeta,\sqrt{-682})\) has only one place because the first quadratic field is ramified and the second is unramified there. The local invariants of a cyclic algebra sum to zero. Since the other places give norms, the one place at 3 also gives a norm. [Lean identities at 19](TwoPoleNormObstruction.lean) [Brauer local-global sequence](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

An actual rational affine base point can replace \(O\). The Richmond parametrization over \(\mathbb Q\) goes through \(O\) at parameter zero. For 114 its parameters \(d=1,k=38/3,s=1,t=1\) give \(V=[54899:-53873:-11970:4017]\). All nine forms and \(m\) are nonzero at \(V\). Applying the rational-function argument to this path shows \(h_\ell(V)/h_\ell(O)\) is a norm for each form. At the possible zero \(x+y=0\) at \(O\), use the same regularized representative. Thus each of the two proposed endpoints is simultaneously norm-compatible with the same rational affine \(V\). This supplies no rational sextic through the three points and no integral representation of 114. [Lean Richmond identities](UniformRichmondCurve.lean) [Lean base-point identity](TwoPoleNormObstruction.lean)

## A smaller real quadratic field and the cubic norm at 3

The slope \(t=-3/4\) has pole field \(\mathbb Q(\sqrt{33})\). It passes all the global norm tests against the same \(V\). At 2 the denominator is even. At 19 use the same \(\mathbb F_{361}\) coordinates as above with \(z=4\), giving nine cubes as verified in Lean. At the places above 3 the pole extension splits over \(k_3=\mathbb Q_3(\zeta)\), and a wild norm computation is needed. [Checked finite values at 19 and 3](TwoPoleNormObstruction.lean)

In \(k_3(\sqrt[3]{114})\), the element \(\theta=(1-\zeta)/\sqrt[3]{114}\) satisfies \(\theta^3=\delta=-\zeta(1-\zeta)/38\). This polynomial is Eisenstein over \(k_3\), so \(1,\theta,\theta^2\) give an integral basis over its integers. The field norm of \(a+b\theta+c\theta^2\) is \(a^3+\delta b^3+\delta^2 c^3-3\delta abc\). Its reduction is a unit exactly when \(a\) is a unit. The valuation of \(N(\theta)=\delta\) is one in the normalization \(v(1-\zeta)=1\). For any nonzero value divide by \(\delta^{v(\cdot)}\) to obtain a unit. Norms of units are determined modulo \((1-\zeta)^4=(9)\). Indeed every \(1+9h\) is a cube because \((1+3s)^3=1+9(s+3s^2+3s^3)\), and the derivative of the polynomial in parentheses is a unit.

Here \(\alpha=(1+2\zeta)\sqrt{-11}/12\) for a choice of local square root. The integer 274 approximates that square root modulo \(3^6\). Replacing the root by 274 changes the nine linear forms by elements of valuation at least eleven, and the maximum valuation among the forms at the two approximate endpoints is six. The computed relative units are therefore exact modulo 9. In the usual ordering of the nine forms, the valuations and normalized unit residues of \(\ell(P)/\ell(P')\), written as pairs in \(1,\zeta\), are
\[
 (0;1,0),\ (-6;8,0),\ (6;8,0),\quad
  (0;7,4),\ (0;7,4),\ (0;7,4),\quad
  (0;3,5),\ (0;3,5),\ (0;3,5).
\]
All four distinct units occur as norms. Modulo 9, \((7,4)\) is minus the norm for \(a=1,b=\zeta,c=2\zeta\); \((3,5)\) is minus the norm for \(a=1,b=2\zeta,c=2\zeta\). Thus the endpoint-to-endpoint cyclic invariants vanish at both places above 3. For the comparison with \(O\), the two local invariants above the one prime of \(k\) over 3 are equal, because these two embeddings exchange \(P,P'\) while fixing \(O\). Their sum is zero by reciprocity and each has order dividing three, so both are zero. [Exact 3-adic checks](two_pole_wild_norms.py)

This calculation also narrows integral specialization on any of the two-pole rational paths considered here, all of whose flex values must match \(O\). An integral 3-adic triple for 114 has all entries congruent to 2 modulo 3. The equation modulo 27 permits nine ordered triples modulo 9. For these classes all nine linear forms at the affine triple are units. Checking against the 18 possible unit norm residues modulo 9 leaves precisely
\[
 (2,2,5),\quad(5,5,8),\quad(8,8,2)\pmod 9.
\]
Every listed class lifts to a 3-adic integral triple: fix the first two entries and vary the third within its residue modulo 9. Its cube varies over the full prescribed residue modulo 27. To descend the norm comparison from the quadratic pole field back to \(k\), take the norm to \(k\) and use that the norm quotient has exponent three while \([F:k]=2\). [Exact unit table and integral residues](two_pole_wild_norms.py)

## Rational paths through both prescribed boundary points

There is a constructive supply of slopes for which rational-curve interpolation succeeds on every \(X_n\). Give the boundary elliptic curve its origin \(O\) and choose \(R\) over a real quadratic field with \(\bar R=-R\). Assume all the boundary points below are distinct as needed for the secants. For the example below \(R\) has infinite order. The tangent line at \(R\) meets the boundary again at \(-2R\). Write \(A,B\) for three-coordinate representatives of \(R,-2R\). Then \(\sum A_i^3=\sum B_i^3=\sum A_i^2B_i=0\). With \(j=3\sum A_i B_i^2/n\), a parametrization of the tangent plane cubic is
\[
 C_R(u)=[A+j u^3 B:j u^2].
\]
It joins \(R\) to \(-2R\), as direct expansion verifies. Choose \(\theta\) generating the real quadratic field, \(U=(T-\theta)/(T-\bar\theta)\). Take the third point of the secant between \(C_R(U)\) and \(\overline{C_R}(U^{-1})\). Conjugation switches the two points, so the resulting map descends to \(\mathbb Q(T)\). At \(U=0,\infty\) the chords on the boundary are \(R,2R\) and \(-2R,-R\), giving the conjugate endpoints \(-3R,3R\). Since the endpoints are distinct, the map is nonconstant. Its image cannot be contained in the elliptic boundary, so it also contains rational affine points.

In Weierstrass coordinates \(X=-12t,\ Y=36\alpha\), the boundary is \(Y^2=X^3-432\). For starting slope \(-2/3\) take \(R=(8,4\sqrt5)\), with point \((40,100)\) on the rational twist \(v^2=u^3-54000\). Its double is \((496,-11044)\) and the triple has rational \(u\)-coordinate \(198985/3249\), which is nonintegral. By the Lutz–Nagell theorem it has infinite order. The new end slope is \(-39797/38988\), over the same field \(\mathbb Q(\sqrt5)\).

This example also shows why passing ordinary rational-curve interpolation is insufficient for the Pell construction. Choose the representatives \(A,B\) normalized by \(x+y=1\). Then conjugation swaps \(x,y\) in each and fixes \(j\). On the descended curve the involution \(U\mapsto U^{-1}\) exchanges \(x,y\). At the rational parameter values \(U=1,-1\) its images are fixed by that transposition. For 114 those images cannot be affine, and a rational boundary point fixed by the swap must be \(O\). Hence the parametrization has two additional rational poles, apart from the prescribed quadratic poles. [Diagonal obstruction](SymmetricPellObstruction.lean)
