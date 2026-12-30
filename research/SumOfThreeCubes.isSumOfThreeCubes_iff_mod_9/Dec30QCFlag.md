# Two nonzero divisors and one scalar divisibility for the full problem

Fix a signed integer \(n\). A level is **reduced** here if there is no
admissible integer \(m\) with \(n=27m\), where admissible means avoiding
\(4,5\bmod9\). This retains \(27m\) when \(m\equiv4,5\bmod9\).

For every reduced noncube the following test is equivalent to integral
representability by three signed cubes. The equivalence is
[checked in Lean](Dec30QCFlagIff.lean) and includes an equivalence with
the original universal assertion. No existence proof for the test on
all admissible reduced noncubes is known here.

## Test

Work in \(E=\mathbb Z[\omega]\), \(\omega^2+\omega+1=0\). Use \(Q(a)=a\bar a\),
\({\rm Tr}(a)=a+\bar a,\ F(y+z\omega)=y+z\). Choose \(q,a,c\in E\), with
\[
 Qq\le 2239488 n^2\cdot 6\cdot72^3(8|n|)^4 .
\]
Calculate the following integers.
\[
\begin{aligned}
 M&=Qa,\quad T=Qc,\quad R+S\omega=\bar a c,\quad U+V\omega=\bar q c^3,\\
 H&={\rm Tr}(\bar q a c^2),\quad D=F(\bar q a c^2),\qquad
 W=U+V-F(\bar q a^3).
\end{aligned}
\]
Choose a signed factorization \(3BL=-H\), put
\[
 A=-M-B,\quad P=T^2-(R+S)M-3RB,\quad
 e=(U+V-3SL)/P .
\]
Require \(e\) integral, \(3\mid M\), and \(Qq,T,B,L,e,P,W\) all
**prime to three**. The remaining tests are
\[
\begin{aligned}
 T^3 n&=L^3-B^3 e^3+e\big((Qq)T^2+(D-H)L+D B e\big),\\
 T^2&\mid Y,\qquad
 Y=U-(R+S)L-\big((A-B)R+BS\big)e .
\end{aligned}                                                    \tag{1}
\]
The second determinant also satisfies
\[
                    P(U+V+3RBe)=T^2 W.                          \tag{2}
\]
Thus \(B\) and \(P\) divide **nonzero** numbers already determined
by \(q,a,c\). There is no bound in this test on \(a,c\).
Recover the triple by
\[
              x=(L+Ae)/T,\qquad y=Y/T^2,\qquad z=e-y.
\]
In particular \(x\) is automatically integral.

For the [ordered equivalence](Dec30QCFlagLift.lean), reduction of the level
is unnecessary. Every representation of a noncube with \(3\nmid y+z\)
is obtained with exactly these \(x,y,z\). When all three pair sums vanish
modulo three, all the coordinates are divisible by three and the
representation descends to \(n/27\). Conversely a representation of
\(n/27\) rescales. Cubes are settled on the axis.

## The equations

Use the [unitary similitude](Dec30QCOrbit.md) and its third column
\(v=(a,b,c)^t\). Write \(\beta=y+\omega z\), \(e=y+z\), and
\[
 \mathcal M=
 \begin{pmatrix}x&0&\bar\beta\\\beta&\omega x&0\\0&e&\bar\omega x\end{pmatrix}.
\]
The columns of the similitude in order are \(\mathcal Mv,\mathcal M^2v,v\).
The last two zero entries of the Gram condition used here give
\(\langle v,v\rangle=\langle v,\mathcal Mv\rangle=0\), with
\(\langle v,w\rangle=\bar v^t Jw\) and \(J\) fixing the first coordinate
and interchanging the other two. The middle component of
\(v\times\mathcal Mv=q\overline{Jv}\) is the minor
\[
               \bar\beta c^2+(1-\bar\omega)x a c-eab=q\bar c.
\]
Write \(b\bar c=A+(A-B)\omega\), so \(M+A+B=0\). Put \(L=Tx-Ae\).
Multiplying the conjugate minor by \(c^2\) gives
\[
 T^2\beta=\bar q c^3-\bar a c\big((1-\omega)L+(A+\omega^2B)e\big).
                                                                  \tag{3}
\]
The real coefficient is \(Y\), while applying \(F\) gives the equation
for \(Pe\). The other Gram equation is
\[
 T\big((2R-S)y+(2S-R)z-3Ax\big)+e(A^2-AB+B^2)=0.
\]
Substituting (3) yields \(3BL=-H\). Equation (2) follows by
multiplying the \(Pe\) equation by \(3RB\) and using
\[
 (T^2-(R+S)M)(U+V)+3RSH=T^2 W.
\]

In the reverse direction start with the test and define \(y,z\) as above.
The equation for \(Pe\) supplies the other coefficient in (3).
Taking norms gives
\[
 T^3(y^3+z^3)=
 e\big((Qq)T^2+M G-(2L+Ae)H+(L+Be)D\big),\qquad
 G=3L^2+3ALe+(A^2-AB+B^2)e^2.
\]
Using \(3BL=-H\), the right side of the level equality (1) becomes
\((L+Ae)^3+T^3(y^3+z^3)\), so \(T^3\mid (L+Ae)^3\).
For example the scalar division cannot simply be discarded. At
\(q=1,\ a=3,\ c=2,\ B=-2,\ L=4,\ e=-4\), the level equality holds for
\(n=-11\) but \(Y=-136,\ T^2=16\). This numerical illustration is separate
from the Lean theorem.

## Enforcing the units

The original short lattice point need not give a suitable column.
Let \(\theta^3=n\), \(m=Q\beta\equiv1\bmod3\). Write \(N\) for the cubic
norm to \(E\), \(\sigma\theta=\omega\theta\), and \(u^\#=(\sigma u)(\sigma^2u)\).
Choose \(k=\pm1\) so \(3\nmid x-ke\), put \(j=k(\omega-\bar\omega)\),
and take \(G_0=1+j\theta^2\). We construct \(u\) with
\[
  \beta\mid u(x),\qquad Nu=q\beta,\qquad u\equiv G_0\bmod3.
\]

Indeed start from the [short lift](Dec26GridCriterion.lean)
\(u_0\) with \(\beta\mid u_0(x)\), \(Nu_0=q_0\beta\), and
\(0<K=Qq_0\le2239488 n^2\).
Round all six coefficients of \(\bar q_0\bar\beta G_0 u_0^\#\)
modulo \(3K\) to absolute values at most \(2K\),
writing \(V_0=\bar q_0\bar\beta G_0 u_0^\#-3K V_1\).
Then
\[
 u=m G_0-3u_0 V_1,\qquad K u=u_0 V_0,\qquad K^3 q=q_0 NV_0.
\]
Here evaluation modulo \(\beta\) respects products since \(x^3\equiv n\).
The [box bounds](Dec26GridSize.lean), at \(s\ge1\) with
\(|n|\le s^3\le8|n|\), give
\(Q(NV_0)\le6\cdot72^3(8|n|)^4 K^6\), yielding the stated bound on \(Qq\).

Take \(g=\sigma^2 u,\ h=\bar g g^\#\). The construction of the
similitude gives
\[
  m a=\bar\beta(h_1-\omega x h_2),\qquad b=h_2,\qquad
  m c=h_0+\bar\omega x h_1+\omega x^2 h_2
\]
in the basis \(h=h_0+h_1\theta+h_2\theta^2\).
Modulo three we have \(j^2=0,\ \omega j=j,\ \bar j=-j\),
\(g=h=1+j\theta^2\), and \(Nu=1\). Consequently \(Qq=T=1\),
\(M=0,\ a^3=0,\ b\bar c=j\) modulo three. This gives \(A=k,\ B=-k\),
\(L=x-ke,\ P=1,\ W=e\) there as required.

## Verification

The following are the new modules in dependency order, all in
namespace ThreeCubesResearch.QC.Flag. Lean 4.33.1 reports only
propext, Classical.choice and Quot.sound on the main statements.
Earlier imports are [GridLift](Dec26GridLift.lean),
[GridHeight](Dec26GridHeight.lean), [GridCriterion](Dec26GridCriterion.lean),
[UnitaryEis](Dec29FXUnitaryEis.lean), [OrbitSim](Dec30QCOrbitSim.lean)
and [OrbitIff](Dec30QCOrbitIff.lean).

* [Key](Dec30QCFlagKey.lean), [Level](Dec30QCFlagLevel.lean),
  [Div](Dec30QCFlagDiv.lean), [Matrix](Dec30QCFlagMatrix.lean),
  [Linear](Dec30QCFlagLinear.lean), [Test](Dec30QCFlagTest.lean)
* [Round](Dec30QCFlagRound.lean), [Adjust](Dec30QCFlagAdjust.lean),
  [Frame](Dec30QCFlagFrame.lean), [Three](Dec30QCFlagThree.lean),
  [Shape](Dec30QCFlagShape.lean), [Digits](Dec30QCFlagDigits.lean)
* [Certify](Dec30QCFlagCertify.lean), [Lift](Dec30QCFlagLift.lean) with
  ordered_iff, [Iff](Dec30QCFlagIff.lean) with found_iff and flag_iff
