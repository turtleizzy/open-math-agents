# A weighted determinant detected by its absolute norm

For a noncube level \(n\) the full bounded multiplier criterion admits one rational scalar equation. It only uses the absolute norm of the weighted determinant, with no condition on its argument. The implication from this scalar equation to a representation uses two finite divisor tests and a separate solution of the exceptional cube class \(7225\). Existence of the scalar value for all admissible levels remains open.

## The test

Use the [three-factor lift](Dec27Tri.md) with \(\theta^3=n\) and
\[
 A,B,C\in\mathbb Z[\theta],\qquad P=ABC=P_0+P_1\theta+P_2\theta^2.
\]
Take integers \(a,b\) with \(1\le a,b\le6|n|\), \(a\mid NA,\ b\mid NB\), and set
\[
 g=ab,\qquad E=NC+3g(b\,NA+a\,NB)-6gP_0,\qquad
 d=-P_1/g,\quad e=-P_2/g,\quad f=E/(3g^2).
\]
The two coefficient divisibilities are \(g\mid P_1\) and \(g^3\mid nP_2^3\), or equivalently \(d,ne^3\in\mathbb Z\). The scalar test is
\[
 R^2+3751n^2J^2=10976n^2,\qquad
 J=d^3-ne^3,\qquad R=2f^3-84nfde+85n(d^3+ne^3).              \tag{1}
\]
A representation of \(n\) by three integer cubes exists if and only if these conditions can be met. The witnesses in the forward direction can have \((d,e,f)=(1,0,0)\). [Lean criterion](Dec27IDWeightTest.lean)

To see why (1) can be useful, take \(\omega=(-1+i\sqrt3)/2\), \(u,v=(9\pm\sqrt{93})/2\) in that order, and the [weighted matrix](Dec27Cy.md) \(H(-1,u,v)\). Indicate the choice of \(\theta\) by a subscript, and divide the determinant by \(3g^2\). For \(\beta=(-5+i\sqrt{31})/2\) one gets
\[
 D_\theta(u,v)=\frac{\det H_\theta(-1,u,v)}{3g^2}
 = f+d\beta\theta+e\bar\beta\theta^2.
\]
Swapping \(u,v\) interchanges \(\beta,\bar\beta\). The product of the three values for \(\theta,\omega\theta,\omega^2\theta\) is
\[
 U=f^3-42nfde+n\beta^3d^3+n^2\bar\beta^3 e^3
   =\tfrac12(R+11i\sqrt{31}\,nJ).
\]
Thus (1) is equivalent to \(U\overline U=14^3n^2\). The Lean proof works with the two Fourier coefficients of the matrix and their sum and product. It checks the equality of the six-factor product with the rational scalar divided by four. [Pairing](Dec27IDWeightPair.lean) · [Six determinants](Dec27IDWeightSix.lean)

## Recognition from one scalar

The following argument uses only \(d,ne^3\in\mathbb Z\), with \(e,f\) rational. In (1), \(J\) is integral and \(J^2<4\). It cannot be zero since \(10976\) is not a rational square. Negating all three coefficients if necessary gives \(J=1\) and \(R=\pm85n\). Since \(n\) is not a cube, \(d\ne0\). [Lean recognition](Dec27IDWeightAbsolute.lean)

When \(R=85n\), we have
\[
 f^3-42nfde+85n^2e^3=0.
\]
For \(f=0\) the conclusion \(d=1,e=0\) follows immediately. Otherwise put \(t=ne^2/f\). Then
\[
 d^3-42dt^2+85t^3=(d-5t)(d^2+5dt-17t^2)=1.
\]
The monic cubic for \(T=85t\) gives \(T\in\mathbb Z\). With \(L=17d-T\) the equation reads
\[
 L(561d^2+9dL-L^2)=7225.
\]
The discriminant \(2325L^2+2244\cdot7225/L\) must be square. Of the signed divisors of \(7225=5^2\,17^2\), only \(17,-25\) qualify, and both give \(d=1\) as the only integral root. Consequently \(e=f=0\). [Divisor check](Dec27IDWeightCases.lean) · [Positive sign](Dec27IDWeightMonic.lean)

For \(R=-85n\) the equation becomes \(f^3-42nfde+85nd^3=0\). Now put \(t=fe/d^2\). It satisfies
\[
 d^3(t^3-42t+85)=85-42t.
\]
Write \(t=P/Q\) in lowest terms, \(Q\ne0\), reusing \(P\) here only for the rational numerator. Set
\[
 L=P-5Q,\quad M=P^2+5PQ-17Q^2,\quad
 LM=P^3-42PQ^2+85Q^3.
\]
One has \(P^3=(1-d^3)LM\). Thus both \(L,M\) divide \(P^3\) and are coprime to \(Q\). Since \(P\equiv5Q\bmod L\) and \(P(P+5Q)\equiv17Q^2\bmod M\), it follows that \(L\mid5^3,\ M\mid17^3\). The square identity
\[
 (66Q+15L)^2=93L^2+132M
\]
leaves only \((|L|,M)=(1,1),(5,-17),(125,-4913)\). Each gives \(Q=0,\ P=0\) or \(85Q=42P\). The first is excluded and the third forces \(d^3P^3=0\), so \(P=0\). We obtain \(d=1,\ e=0,\ f^3=-85n\). [Divisor check](Dec27IDWeightDiv.lean) · [Negative sign](Dec27IDWeightMinus.lean)

Without the sign normalization the conclusions are
\[
 d=\pm1,\qquad e=0,\qquad f=0\quad\text{or}\quad f^3=-85nd.
\]
When \(f=0\), the original three-factor decoding gives a representation of \(n\) or \(-n\). For \(f^3=-85nd\), \(f\) is integral and both \(5\) and \(17\) divide \(f\). Thus \(n=7225k^3\) for some integer \(k\), and
\[
 (-738k)^3+(-511k)^3+(812k)^3=7225k^3.
\]
[Exceptional level and decoding](Dec27IDWeightTest.lean)

## A relative norm with fewer divisibility assumptions

Instead use \(3c=1,\ u,v=(5\mp i\sqrt{11})/2\) as weights of the same matrix, giving a Fourier pair \(\beta,\beta'=(-3\pm\sqrt{33})/6\). Require only \(g\mid P_1\) among the two coefficient divisibilities. The product over the three choices of \(\theta\) now equals \(n\beta^3\) exactly when \(d=1,e=f=0\). Indeed the coefficients of \(1,\beta^3\) give
\[
 d^3-ne^3=1,\qquad f^3+2nfde-3n^2e^3=0.
\]
If \(f\ne0\), then \(T=3ne^2/f\) is integral by a monic cubic and
\[
 (3d-T)(3d^2+dT+T^2)=9.
\]
The positive quadratic factor is at most nine, giving \(|d|\le1,\ |T|\le4\). Those possibilities force \(d=1\), hence \(e=f=0\). [Integral test](Dec27IDWeightRigidity.lean) · [Relative norm](Dec27IDWeightNorm.lean) · [Matrix equivalence](Dec27IDWeightMatrix.lean)

## Restrictions on the weight field

Write the three weights in Fourier coordinates as
\(w_j=2+B\omega^{-j}+C\omega^j\). The product 9 gives
\[
 x+y=1+6p,\quad xy=p^3,\quad x=B^3,\ y=C^3,\ p=BC.
\]
There are two obstructions to making the field especially simple.

* If \(x,y,p\) are all rational then \(xy=0\). In general, for \(x+y=1+kp\), \(xy=p^3\), \(k\in\mathbb Z\), write \(x=X/Z\) in lowest terms and \(P=Zp\). The equation \(P^3=XZ(Z-X+kP)\) first makes \(P\) integral and then exhibits its cube as a product of three pairwise coprime factors. Hence \(x=r^3,y=s^3,p=rs\) for rational \(r,s\). For \(k=6\), put \(T=r+s-1,\ U=3r-T,\ V=3s-T\). The equation gives \(T^3=UV(U+V)\). If \(T\ne0\), applying the same cube lemma with \(k=0\) to \(U/(U+V),V/(U+V)\) contradicts Fermat for exponent three. Thus \(T=0\) and \(rs=0\). This excludes nontrivial pure cubic weights of the form \(B=b\sqrt[3]d,\ C=c\sqrt[3]{d^2}\) with rational \(b,c,d\). [Cube classes](Dec27IDWeightCube.lean) · [Hesse equation](Dec27IDWeightPure.lean)
* The discriminant of the weight polynomial \(t^3-6t^2+(12-3p)t-9\) is never square for \(p\in\mathbb Q\). A square would give \(4p^3=(1+6p)^2+3q^2\). Taking \(U=p^3-3p^2-6p-1,\ V=q(p^3+6p+2)\) gives \(4U^3=3V^2+729p^6\), whence \((27p^3+V)^3+(27p^3-V)^3=(6pU)^3\). Neither summand can be zero, since that would imply \(p^3-12p^2-6p-1=0\), impossible by reduction modulo seven of a monic polynomial without a root there. The remaining nonzero conditions follow from positivity, yielding another contradiction to Fermat. [Discriminant](Dec27IDWeightCyclic.lean)

All linked Lean results were checked with only the standard mathematical axioms. The descriptions with explicit radicals are shorthand for the polynomial identities used in those checks.
