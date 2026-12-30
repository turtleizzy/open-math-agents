# Primitive column recovery with a finite choice of twists

Fix an integer \(m>0\) divisible by \(30\). For every reduced noncube \(n\)
the test below is equivalent to \(n=x^3+y^3+z^3\) in signed integers.
Here **reduced** means that \(n=p^3r\) never holds for a positive prime
\(p\) and a signed integer \(r\not\equiv4,5\bmod9\).
The [universal equivalences](Dec30QCSolidIff.lean) use either one fixed
such \(m\) or every such \(m\). In particular we can take \(m=30|n|\)
at each noncube level and keep the twist norm prime to the level.

The [previous criterion](Dec30QCFlag.md) had a final divisibility
\(T^2\mid Y\). Here a primitive isotropic column makes this automatic.
The converse constructs such a column with its twist in a
[finite set](Dec30QCSolidFinite.lean) independent of the size of the
solution. The two column entries \(a,c\) are still **unbounded**.
Existence of a passing test for every admissible reduced noncube
remains open here.

## Test

In the Eisenstein integers \(E=\mathbb Z[\omega]\),
\(\omega^2+\omega+1=0\), use \(Qu=u\bar u\),
\(\operatorname{Tr}(u)=u+\bar u\), \(F(y+z\omega)=y+z\).
Choose a twist \(q\) from the finite set below with \(\gcd(m,Qq)=1\).
Choose \(a,c\in E\) with no positive rational prime dividing both in \(E\).
Compute
\[
\begin{aligned}
 M&=Qa,\qquad T=Qc,\qquad R+S\omega=\bar a c,\qquad U+V\omega=\bar q c^3,\\
 H&=\operatorname{Tr}(\bar q a c^2),\quad D=F(\bar q a c^2),\quad
 W=U+V-F(\bar q a^3).
\end{aligned}
\]
Take a signed factorization \(3BL=-H\). Put \(A=-M-B\) and require
\[
 \bar c\mid A+(A-B)\omega \quad\text{in } E.
\]
The quotient \(b\) makes \((a,b,c)^t\) isotropic, since
\(Qa+\operatorname{Tr}(b\bar c)=0\). Require integral \(e\) with
\[
 P=T^2-(R+S)M-3RB,\qquad Pe=U+V-3SL.
\]
Require \(3\mid M\) and \(Qq,T,B,L,e,P,W\) all prime to three. The
sole remaining equality is
\[
 T^3 n=L^3-B^3 e^3+e\big((Qq)T^2+(D-H)L+D B e\big).
\]
Besides \(3B\mid H\) one has \(P\mid T^2W\), with both dividends
nonzero by [Test.divisors](Dec30QCSolidTest.lean). The output is
\[
 x=(L+Ae)/T,\qquad
 y=Y/T^2,\qquad z=e-y,\qquad
 Y=U-(R+S)L-((A-B)R+BS)e .
\]
[Core.recovers](Dec30QCSolidCore.lean) requires only the primitive
isotropic column, \(3\nmid T\), the two linear equations and the level
equality. [ordered_iff](Dec30QCSolidLift.lean) gives the converse for
each ordered primitive solution with \(3\nmid y+z\) at a noncube level.
After reduction all solutions are primitive and some pair sum is a unit
modulo three, since three vanishing pair sums force all three coordinates
to vanish modulo three. The universal equivalence follows by scaling.

## Why the denominators vanish

Set \(Z=T^2e-Y,\ X=T(L+Ae)\). The three equations give
\(X^3+Y^3+Z^3=T^6n\). Put \(v=(a,b,c)^t\),
\(\beta=Y+\omega Z\), and
\[
 \mathcal M=
 \begin{pmatrix}X&0&\bar\beta\\ \beta&\omega X&0\\0&Y+Z&\bar\omega X\end{pmatrix}.
\]
The [inverse scalar equation](Dec30QCSolidOrth.lean) gives
\(\bar v^tJ\mathcal M v=0\), where \(J\) interchanges the last two
entries. The [middle minor](Dec30QCSolidWedge.lean) and isotropy give
the full cross product \(v\times \mathcal M v=T^2q\overline{Jv}\).

Write \(d=T^2\). More generally take \(X^3+Y^3+Z^3=d^3n\),
\(d\mid Y+Z\) and the same identities with \(dq\). At a prime
\(p\mid d\) we have \(p\ne3,\ p\mid X\). If \(p\nmid Y\), then
\(\beta\equiv(1-\omega)Y\bmod p\) has unit norm. The middle minor
implies \(p\mid c^2\), hence \(p\mid c\), as \(E/pE\) is reduced.
The last minor then gives \(p\mid a^2\), hence \(p\mid a\), a contradiction.
Thus \(p\mid Y,Z\) and we [cancel](Dec30QCSolidCancel.lean)
\(p\) from all three numerators and \(d\) and repeat.

## The finite twist set

Choose \(q_0\in E\) with \(0<d=Qq_0\le2239488n^2\). Write
\(K=d(md)\). Use the cubic order \(E[\theta]\), \(\theta^3=n\), and
the relative cubic norm
\[
 N(r+s\theta+u\theta^2)=r^3+n s^3+n^2u^3-3nrsu .
\]
Choose \(R_0=r+s\theta+u\theta^2\) with each of its six integer
coefficients in \([1,K]\), except for \(\operatorname{im} r\) in
\([-6K,6K]\). The following notation is local to the finite set.
\[
\begin{aligned}
 V_0&=nsu,\quad W_0=ns^3+n^2u^3,\quad \Delta=W_0^2-4V_0^3,\\
 C(z)&=N(R_0+z)=(r+z)^3-3V_0(r+z)+W_0\\
     &=z^3+(a_0+D_0\omega)z^2+(b_0+E_0\omega)z+c_0+F_0\omega,\\
 U_0&=D_0^2 b_0-(D_0a_0-E_0)E_0-D_0 F_0,\\
 Z_0&=D_0^2 c_0-(D_0a_0-E_0)F_0,\\
 \mathcal D&=Q\Delta\,(D_0 Z_0^2-E_0 U_0Z_0+F_0U_0^2).
\end{aligned}
\]
Choose an integer \(0\le t<|\mathcal D|\), and include \(q\in E\)
if \(d^3q=q_0 C(Kt)\). These bounds define [Pool](Dec30QCSolidPool.lean).
The set can be extremely large. This description is for the reduction.

## Constructing the primitive column

Let \(x,y,z\) be a primitive solution, \(e=y+z\) prime to three and
\(\beta=y+\omega z\). Work in the evaluation lattice
\(\Lambda=\{B\in E[\theta]:\beta\mid B(x)\}\).
The [short lift](Dec26GridCriterion.lean) gives \(P_0\in\Lambda\)
with \(NP_0=q_0\beta\) and \(Qq_0=d\) as above. The following construction
keeps the normalized norm \(q=NB/\beta\) a unit in norm at every
prescribed prime while controlling the other primes through a line of
vectors.

1. Put \(M_0=md\). As in [Flag](Dec30QCFlag.md), choose \(k=\pm1\)
   with \(3\nmid x-ke\) and set \(j=k(\omega-\bar\omega)\).
   Choose a [seed](Dec30QCSolidStart.lean)
   \[
    B_*=\beta r'+s'(\theta-x)+t'(Q\beta)(1+j\theta^2)
   \]
   using CRT so \(B_*\equiv1+j\theta^2\bmod3\) and
   \(Q(NB_*/\beta)\) is a unit at every prime dividing \(M_0\).
   At three take \(r'=s'=0,t'=1\). Elsewhere take \(t'=0\).
   If \(p\nmid Q\beta\), take \(r'=1,s'=0\). For \(p\mid Q\beta\),
   take \(s'=1\) and write \(h=\operatorname{Tr}\beta\).
   The norm modulo \(p\) is
   \[
     (e h+3x^2r')(3x^2r'-3x h(r')^2+h^2(r')^3).
   \]
   If \(h=0\bmod p\), then \(p\mid y,z\) and \(p\nmid x\), so
   \(r'=1\) works. Else \(p\ge5\) and \(p\nmid e\), and the
   [quartic](Dec30QCSolidLocal.lean) has a nonzero value.

2. For \(B,C\in\Lambda\) one has
   \(\beta\mid BC^\#\) coefficientwise, with \(C^\#\) the cubic adjugate.
   This follows by writing \(B=B(x)+(\theta-x)D\) and using the
   [adjugate identity](Dec30QCSolidDivide.lean). Hence there is
   \(U_*\in E[\theta]\) with \(U_*P_0=dB_*\), by taking
   \(U_*=\bar q_0 B_*P_0^\#/\beta\).
   [Polarization](Dec30QCSolidPerturb.lean) gives
   \(N(B+M_0 C)/\beta\equiv NB/\beta\bmod M_0\)
   for all \(B,C\in\Lambda\).

3. Take \(R_0=U_*+KV_*\) in the prescribed box. One can ensure
   \(\mathcal D\ne0\). Indeed \(\Delta=n^2(s^3-nu^3)^2\ne0\)
   by noncubeness and \(s\ne0\). The other factor of \(\mathcal D\)
   is a [degree eleven polynomial](Dec30QCSolidLeading.lean)
   of leading coefficient \(-243K^{11}\) along \(r\mapsto r+Ki\omega\)
   in the variable \(i\), so twelve consecutive samples suffice.

4. For every prime \(p\nmid K\) with \(p\mid\mathcal D\), the polynomial
   \(Q C(Kt)\) has degree six modulo \(p>6\) with nonzero leading
   coefficient. Use [CRT](Dec30QCSolidCRT.lean) to choose
   \(0\le t<|\mathcal D|\) with all these norms nonzero modulo \(p\).
   On the line
   \[
     B(i)=B_*+M_0(V_*+t+i)P_0,\qquad q(i)=NB(i)/\beta,
   \]
   we have \(d B(i)=(R_0+K(t+i))P_0\). Thus
   \(d^3q(i)=q_0C(K(t+i))\) and \(d^5Qq(i)=Q C(K(t+i))\).
   The seed conditions persist throughout the line. At every \(p\mid K\),
   \(p\nmid Qq(0)\). At every \(p\nmid K\), it is impossible that
   \(p^2\mid Qq(0),Qq(p)\) simultaneously.

   For the latter assertion let \(w=Kt\) and suppose both divisibilities.
   Taylor expansion gives \(p\mid Q C(w)\) and
   \(p\mid\operatorname{Tr}(\overline{C(w)}C'(w))\).
   Thus \(\overline{C(w)}C'(w)\) has zero trace and norm modulo \(p\).
   Its square vanishes and so does the element. With \(h=r+w\), use
   \[
   3\Delta=3(W_0+2V_0h)C(w)-(hW_0+2V_0h^2-4V_0^2)C'(w).
   \]
   Multiplying by \(\overline{C(w)}\) yields \(p\mid Q\Delta\) or
   \(p\mid C(w)\). In the second case the real and imaginary
   coefficients of \(C(w)\) vanish, so \(U_0w+Z_0\) vanishes too
   by [elimination](Dec30QCSolidForm.lean). Then the other factor
   of \(\mathcal D\) vanishes. Both cases contradict the CRT choice.

5. Use the [similitude construction](Dec30QCFlagFrame.lean) for
   each \(B(i)\). Suppose a rational prime \(p\) divides \(a,c\) of
   the column at \(i=0\). Then \(p\ne3\) and the first minor gives
   \(p\mid e b^2\), hence \(p\mid e b\). The [Gram identity](Dec30QCSolidGram.lean)
   \[
     Qq=3x^2Qa+(Q\beta)Qc+
       \operatorname{Tr}\big(\bar a\bar\beta(e b+(1-\omega)x c)\big)
   \]
   gives \(p^2\mid Qq(0)\), hence \(p>6\). Each of \(a,c\), multiplied
   by \(Q\beta\), is cubic in \(i\), and is integral after division at
   every integer \(i\). [Interpolation](Dec30QCSolidShift.lean) at
   \(-1,0,1,2\) shows its values at \(0,p\) coincide modulo \(p\),
   even when \(p\mid Q\beta\). Applying the Gram identity again
   gives \(p^2\mid Qq(p)\), a contradiction. This proves primitivity.
   The seed at three gives all required ramified digits as in Flag.

## Verification

All statements above needed for the equivalences are proved in Lean
4.33.1 in namespace ThreeCubesResearch.QC.Flag.Solid. Reimporting the
last module and checking pool_finite, Test.recovers, ordered_iff,
found_iff, solid_iff and uniform_iff reports only propext, Classical.choice
and Quot.sound.

Earlier direct project imports are [GridHeight](Dec26GridHeight.lean),
[LineCRT](Dec30QCLineCRT.lean), [OrbitIff](Dec30QCOrbitIff.lean),
[FlagTest](Dec30QCFlagTest.lean), [FlagFrame](Dec30QCFlagFrame.lean),
[FlagShape](Dec30QCFlagShape.lean), [FlagDigits](Dec30QCFlagDigits.lean).
The new modules are listed in dependency order.

* [Prime](Dec30QCSolidPrime.lean),
  [Pole](Dec30QCSolidPole.lean),
  [Cancel](Dec30QCSolidCancel.lean),
  [Scaled](Dec30QCSolidScaled.lean),
  [Orth](Dec30QCSolidOrth.lean),
  [Wedge](Dec30QCSolidWedge.lean),
  [Core](Dec30QCSolidCore.lean)
* [Gram](Dec30QCSolidGram.lean),
  [Shift](Dec30QCSolidShift.lean),
  [Path](Dec30QCSolidPath.lean)
* [Along](Dec30QCSolidAlong.lean),
  [Sample](Dec30QCSolidSample.lean),
  [Degree](Dec30QCSolidDegree.lean),
  [Form](Dec30QCSolidForm.lean),
  [Leading](Dec30QCSolidLeading.lean),
  [Tangent](Dec30QCSolidTangent.lean),
  [Det](Dec30QCSolidDet.lean),
  [Reserve](Dec30QCSolidReserve.lean),
  [CRT](Dec30QCSolidCRT.lean)
* [Seed](Dec30QCSolidSeed.lean),
  [Local](Dec30QCSolidLocal.lean),
  [Mods](Dec30QCSolidMods.lean),
  [Start](Dec30QCSolidStart.lean),
  [Divide](Dec30QCSolidDivide.lean)
* [Perturb](Dec30QCSolidPerturb.lean),
  [Family](Dec30QCSolidFamily.lean),
  [Pool](Dec30QCSolidPool.lean),
  [Finite](Dec30QCSolidFinite.lean),
  [Test](Dec30QCSolidTest.lean),
  [Certify](Dec30QCSolidCertify.lean),
  [Lift](Dec30QCSolidLift.lean),
  [Iff](Dec30QCSolidIff.lean)
