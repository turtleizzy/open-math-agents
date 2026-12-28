# Integral secants and tangents for the simultaneous norm equations

Use the orders of the [fixed scalar system](Dec28EBGrid.md) with integer coefficients, allowing any level \(n\). Here the scale is included in the homogeneous coordinates. For \(P=(x,y,z,d)\) define
\[
 W_P=d\theta-z,\quad S_P=x+y,\quad C_P=x+\omega y,
 \qquad F(P)=x^3+y^3+z^3-nd^3 .
\]
An integral lift consists of \(A\in\mathbb Z[\theta]\), \(B\in\mathbb Z[\omega,\theta]\) such that
\[
 A B\bar B=W_P,\qquad NA=S_P,\qquad NB=C_P . \tag{1}
\]
The cubic norm of the first equation gives \(F(P)=0\). For \(P=m(x,y,z,1)\) this is exactly the earlier system with scalar \(m\). Write \(T(P,Q)=\sum_{i=1}^3 P_i^2Q_i-nd_P^2d_Q\) and \(X^\#\) for the cubic adjugate.

## Main results

1. If \(P,Q\) have integral lifts and \(S_P S_Q\ne0\), then so does
\[
 3R,\qquad R=T(Q,P)P-T(P,Q)Q.
\]
2. Suppose \(P\) has an integral lift and \(\gcd(x,y,z)=1\). For **every** integral \(D\) with \(T(P,D)=0\), the usual projective tangent
\[
             P'=F(D)P-3T(D,P)D \tag{2}
\]
has an integral lift. No assumption is needed on \(d\) or \(n\).
3. More generally, if \(g=\gcd(x,y,z)\) and \(S_P\ne0\), then \(27g^6 P'\) has an integral lift. For \(D\) obtained from an integral first-order deformation of (1), already \(P'\) has an integral lift.

The [homogeneous definitions](Dec28EBProject.lean) agree with the point and chord conventions of [CubicPath](CubicPath.lean). The main Lean theorems in the namespace `ThreeCubesResearch.FixedGrid` are [secant](Dec28EBSecLaw.lean), [tangent_all](Dec28EBTanAll.lean), [tangent_content](Dec28EBTanPrimitive.lean) and [tangent](Dec28EBTanLaw.lean). These results use only the standard mathematical axioms. They preserve integrality in the cubic orders. Getting fourth coordinate one, or the required fixed scalar, is a separate problem.

## Secant formulas

For each of the factors \(X=A,B\) put \(Y=B\bar B,A\bar B\), respectively. Thus \(XY=W_P\) and \(NX=\ell(P)\) for \(\ell=S,C\), respectively. At a second point \(Q\) use \(U,V\) in place of \(X,Y\). Define
\[
 Z=X^\# V-U^\# Y,\qquad
 \Delta_\ell(P,Q)=\ell(P)W_Q-\ell(Q)W_P.
\]
Then \(XU Z=\Delta_\ell(P,Q)\). This constructs the new factors as integral polynomials even if the input pair has common prime divisors.

More generally for arbitrary points \(P,Q\), expanding the cubic on their line gives
\[
\begin{split}
 N\Delta_\ell(P,Q)&=\ell(Q)^3F(P)-\ell(P)^3F(Q)
                         +3\ell(P)\ell(Q)\ell(R),\\
 \Delta_S(P,Q)\Delta_C(P,Q)\overline{\Delta_C(P,Q)}
 &=W_Q^3F(P)-W_P^3F(Q)+3 W_P W_Q W_R .
\end{split} \tag{3}
\]
For the first identity evaluate \(F\) at \(\ell(P)Q-\ell(Q)P\), where the sum of the first two cubes vanishes. For the second use \(W_Q P-W_P Q\), where the last two terms cancel. If \(F(P)=F(Q)=0\) and \(S_P S_Q\ne0\), cancelling in (3) gives (1) for \(3R\). In the row cancellation, \(N(W_P W_Q)\ne0\) suffices even when the cubic algebra is reducible. See [norm identities](Dec28EBSecIdentity.lean), [homogeneous formulas](Dec28EBSecForms.lean) and [transfer](Dec28EBSecLaw.lean).

## Tangent quotients

Set \(Q=P\) and replace the first argument of (3) by \(D\). Under \(F(P)=T(P,D)=0\), the identities read
\[
 N\Delta_\ell(D,P)=\ell(P)^2\ell(P'),\quad
 \Delta_S(D,P)\Delta_C(D,P)\overline{\Delta_C(D,P)}=W_P^2 W_{P'} .
\]
Therefore for \(S_P\ne0\) it suffices to prove the two exact divisibilities
\[
               X^2 \mid \ell(D)W_P-\ell(P)W_D .                          \tag{4}
\]
For a first-order deformation of (1), write dots for its integral derivatives. Then \(D=\dot P\) is tangent by differentiation of the norm identity. The quotient in (4) is \(\dot{(X^\#)}Y-X^\#\dot Y\). The polynomial formulas are checked by [adjugate differentiation](Dec28EBTanAlg.lean), [relative derivatives](Dec28EBTanFactor.lean), [tangent directions](Dec28EBTanJet.lean) and the [quotient theorem](Dec28EBTanLaw.lean).

## Why every integral direction works at a primitive center

The following argument uses the idea of cancelling a complementary adjugate from the [three pure norms](Dec27CRNormLinear.md). It treats both coefficient rings and keeps an explicit multiplier without a squarefreeness or cube-freeness hypothesis.

Write \(D=(u,v,t,h),\ X Y=W_P,\ m=NX,\ M=NY,\ a=\ell(D)\). We have \(mM=x^3+y^3\). Differentiating the binary expression, for arbitrary \(u,v\),
\[
               m\mid aM-3(x^2u+y^2v).                                  \tag{5}
\]
Indeed \(m\) is either \(x+y\) or \(x+\omega y\), and \(M\) the complementary polynomial. The integer tangent relation makes \(x^2u+y^2v=nd^2h-z^2t\). In the cubic order,
\[
 3(nd^2h-z^2t)-W_P^\# W_D
       =W_P\big(2zt+(dt+zh)\theta+2dh\theta^2\big).
\]
Set \(U=aY-X^\# W_D\). Then \(XU\) equals the right side of (4) and
\[
              U Y^\#=aM-W_P^\# W_D\equiv0\bmod X.
\]
Consider the ideal \(I=\{c:X\mid cU\}\) in the coefficient ring. It contains \(m\) and \(M\) by the preceding identity. Multiplying by \(X^\#\) gives \(X\mid U W_P^\#\). Since \(W_P^\#=3z^2+W_P(2z+d\theta)\), we have \(3z^2\in I\). Equation (5) at the two coordinate directions gives \(3x^2,3y^2\in I\). Thus \(3g^2\in I\) by Bézout. Using \(D'=3g^2 D\) proves the multiplier \(27g^6\) in (2).

If \(g=1\) and \(3\nmid S_P\), then \(3\in I\) and \(S_P^2\in I\). For the second assertion use \(C_P\bar C_P=S_P^2-3xy\) in the Eisenstein case. Thus \(1\in I\), proving (4). See [annihilator](Dec28EBTanDiv.lean), [cancellation](Dec28EBTanTheta.lean), [Bézout](Dec28EBTanGcd.lean), [criterion](Dec28EBTanCriterion.lean) and [both factors](Dec28EBTanBoth.lean).

Finally the pair sum is automatically a unit at three when \(g=1\). The imaginary coefficient of every Eisenstein cube is divisible by 3, hence so is \(y\) from \(NB=C_P\). If \(3\mid S_P\), then \(3\mid x\) too. Both \(A\) and \(B\bar B\) have norm zero modulo 3. In the reduction \(\mathbb F_3[\theta]/((\theta-n)^3)\), each is a multiple of \(\theta-n\). Their product \(d\theta-z\) must be a multiple of \((\theta-n)^2\), forcing \(d=z=0\bmod3\). This contradicts primitivity. The finite-ring calculation is verified in [TanThree](Dec28EBTanThree.lean) and [TanAll](Dec28EBTanAll.lean).
