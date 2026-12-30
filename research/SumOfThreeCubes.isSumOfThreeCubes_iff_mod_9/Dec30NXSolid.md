# A fixed signed norm at every modulus, formalized

The qualitative equivalence in [FixedOne](Dec29FXFixedOne.md)
now has a full Lean proof. The theorem
[Solid.criterion](Dec30NXSolidIff.lean) in namespace
`ThreeCubesResearch.NX` asserts, for every \(n\in\mathbf Z\),
\[
\begin{aligned}
 n\bmod9\notin\{4,5\}\quad\Longleftrightarrow\quad
 &\exists h\in\{1,-1\}\;\forall m\in\mathbf Z\setminus\{0\}\;
   \forall H\in\mathbf Z\;\exists x,y,z\in\mathbf Z,\\
 & n=z^3+h(x^2-xy+y^2),\qquad m\mid x+y-h,\qquad |z|>H .
\end{aligned}
\]
The same sign works for all moduli and bounds, including at level zero.
The opposite implication uses just \(m=9\), since
\((x+y)(x^2-xy+y^2)=x^3+y^3\).
Obtaining the actual equality \(x+y=h\), allowing the coefficient
to vary with the desired representation, remains open.
Even exact norm approximation for every modulus can fail to give the
prescribed exact pair sum, as [these examples](Dec30NXForbidden.md)
illustrate.

This note gives the proof used in the formalization. It replaces
the place-by-place precision arguments by a fixed number of powers
of one modulus. Neither the quantitative exponents nor the general
Artin criterion in the earlier paper are claimed here.
The Lean 4.33.1 checks of the displayed criterion gave exactly
propext, Classical.choice and Quot.sound.

## One finite input

Put \(E=\mathbf Z[\omega]\), where \(\omega^2+\omega+1=0\), and use
\(Q(x+\omega y)=x^2-xy+y^2,\ F(x+\omega y)=x+y\). For a
commutative ring write
\[
    H_D(r,s,t)=r^3+D s^3+D^2 t^3-3Drst .
\]
This is the norm in the cubic algebra with root \(\theta^3=D\).
Only its explicit formula is needed.

Choose the sign of the nonzero level so that
\(N=\pm n\equiv0,1,2,6\bmod9\). Work with coefficient one and
take \(B=|3Nm|\). It suffices to find, modulo \(B^{30}\),
\[
 \begin{aligned}
   Z^3+Q(X)&\equiv N,\qquad X=x+(1-x)\omega,\\
   27 X&\equiv H_N(A,C,R),\qquad A,C,R\in E,
 \end{aligned}
\]
with \(p^3\nmid Z,\ p^2\nmid Q(X)\) at each \(p\mid B\).
These are the [finite inputs](Dec30NXSolidSeed.lean).
We give the passage to an integral answer first.

## Support of the first norm

Over a field, if \(H_D(r,s,t)=0\) with \(r,s\) not both zero,
then \(D\) is a cube. Indeed
\[
   (D t^2-rs)^3-D(s^2-rt)^3=(D t^3-s^3)H_D(r,s,t).
\]
Divide by \((s^2-rt)^3\) if nonzero. Otherwise \(D t^2=rs\)
and \(s^2=rt\), forcing \(t\ne0,\ D=(s/t)^3\).
[Field lemma](Dec30NXSolidNorm.lean).

Lift \(A\) to a nonzero element of \(E\). Lift \(C\) to be 1
at every prime outside \(B\) dividing \(Q(A)\), by CRT.
Keep \(R\) fixed. Thus \(Y=H_N(A,C,R)/27\) belongs to \(E\)
and \(Y\equiv X\bmod B^{25}\).
For any prime \(p\nmid B\) dividing \(Q(Y)\), \(N\) is a cube
modulo \(p\). Indeed if not, \(p\equiv1\bmod3\) and we may
choose a projection \(E\to\mathbf F_p\) killing \(Y\).
The norm vanishes there and \(A,C\) do not both vanish,
contradicting the field lemma.
[Congruences](Dec30NXSolidCong.lean), [prime support](Dec30NXSolidPrime.lean)
and [clearing 27](Dec30NXSolidSeed.lean).

Set \(K=Q(Y),\ D=N-K\). Separate the supported parts as
\[
   Z=z_0 u,\quad z_0\mid B^2,\quad (u,B)=1,\qquad
   K=k v,\quad k\mid B,\quad (v,B)=1 .
\]
Here \(Z,K\ne0\) by the valuation bounds, and \(D\ne0\) since
\(D\equiv Z^3\bmod B^{25}\).
At the primes of \(v\), \(D\equiv N\bmod v\) is a unit cube.
In this step, lifting a cubed unit away from 3 and CRT suffice.
See [Base](Dec30NXSolidBase.lean), [Strip](Dec30NXSolidStrip.lean),
[Cubes](Dec30NXSolidCubes.lean) and [Choose](Dec30NXSolidChoose.lean).

## The remaining denominator

Put \(J=B^{25}v\). Choose \(b\equiv Z\bmod B^{25}\) and
\(b^3\equiv D\bmod v\), so \(b^3\equiv D\bmod J\).
Also choose \(\gamma\) with \(b\gamma\equiv z_0\bmod J\),
using \(u^{-1}\bmod B^{25}\) and \(z_0/b\bmod v\).
Let \(L=3z_0^2\) and start with
\[
 r=z_0^2(2+b),\qquad s=z_0(b-1)\gamma,\qquad
 t=(b-1)\gamma^2 .
\]
Expansion gives \(H_D(r,s,t)\equiv L^3 b\bmod J\).
Modify \(r\) modulo \(J\) to be nonzero and a unit at every prime
of \(D\) outside \(J\). Modify \(s\) similarly to be a unit
at every prime of \(r\) outside \(J\).
Any prime outside \(J\) dividing the resulting norm has \(D\)
a unit cube modulo that prime by the field lemma.

As \(L^3\mid B^{15}\), we obtain an integer
\(d=H_D(r,s,t)/L^3\equiv b\bmod B^{10}v\).
Write \(d=z_0 a\). Then \(a\ne0,\ (a,Bv)=1\), and
\(D\) is a cube modulo \(a\).
[Adjustment](Dec30NXSolidAdjust.lean) and [denominator](Dec30NXSolidDatum.lean).

Now take arbitrarily large positive \(V\equiv0\bmod B^{10}v\)
with \(V^3\equiv-D\bmod a\). For \(U=V+d\), set
\[
  W=\frac{D+V^3+d(3V^2-d^2)}{3d}.
\]
The numerator is divisible by \(B^{10}v a\), hence by \(3dKm\).
Thus \(W\) and \(UV\) are multiples of \(Km\).
This is [Cover](Dec30NXSolidCover.lean).

## The final integral formula

Take
\[
   T=\frac{UV+\omega W}{Km},\quad
   z=U+V-3Km^2Q(T),\quad
   X'=Y\big(1-m(1-\omega)(z+U+\omega d)T\big).
\]
Everything is integral and \(F(X')\equiv1\bmod m\).
Using \(Q(1-(1-\omega)C)=1-3C_{\rm re}+3Q(C)\), one gets
\[
 z^3+Q(X')=K+U^3+V^3-3U^2V+3dW=N .
\]
Moreover \(2Kz\le2Kd+2K^2-V\) once \(U,V\ge1\), since
\(2Q(T)\ge T_{\rm re}^2\). This proves unboundedness.
The formula also works for a general coefficient \(h\ne0\) with
\(K=hQ(Y)\) and \(Q(X')\) replaced by \(hQ(X')\).
See [Face](Dec30NXSolidFace.lean), [Large](Dec30NXSolidLarge.lean)
and [Patch](Dec30NXSolidPatch.lean).

## Supplying the local models

All the following constructions work to arbitrary finite precision
\(p^j,\ j\ge1\). The [CRT proof](Dec30NXSolidCRT.lean) preserves
the two valuation bounds by combining representatives to extra precision.

For \(p\ne3\) dividing \(N\), use \(X=1,\ Z^3\equiv N-1\),
lifting \(-1\bmod p\). The norm condition holds with \(A=3,C=R=0\).
Otherwise at \(p\ne3\), choose a smooth residue solution of
\[
        Z^3+3x^2-3x+1=N .
\]
At 2 take \(x=Z=0\bmod2\). For \(p>3\) use
[the elementary finite Mordell argument](PairSumFibers.lean).
If \(Z\equiv0\bmod p\), use \(Z=p\) and lift in \(x\),
giving a unit norm. If \(Z\) is a unit, choose the lift of \(x\)
to avoid \(p^2\mid Q(X)\), then lift in \(Z\).
The lifts \(x,x+p\) cannot both have norm zero modulo \(p^2\)
because \(12Q(X)-(6x-3)^2=3\).
See [Lift](Dec30NXSolidLift.lean), [Simple](Dec30NXSolidSimple.lean)
and [Residue](Dec30NXSolidResidue.lean).

For a unit cube \(N\equiv b^3\bmod p^j\), use
\[
      (A,C,R)=(2+X,(X-1)/b,(X-1)/b^2).
\]
This gives \(H_N(A,C,R)\equiv27X\) even at 3.
If \(p\ne3\) and \(N\) is a unit noncube, \(p\equiv1\bmod3\)
and \(Q(X)\) is a unit. Project to the two roots of
\(\omega^2+\omega+1\bmod p^j\). Each component of \(X\)
is \(N^i y^3\) for some \(i=0,1,2\) by cyclicity of
\(\mathbf F_p^\times\) and lifting. Thus the desired triple
in that component can have just the corresponding entry \(3y\)
nonzero. Recombine the two components.
[Field](Dec30NXSolidField.lean), [Power](Dec30NXSolidPower.lean),
[Comp](Dec30NXSolidComp.lean), [Split](Dec30NXSolidSplit.lean),
[Axis](Dec30NXSolidAxis.lean), [Images](Dec30NXSolidImages.lean).

At 3, any unit congruent to \(\pm1\bmod9\) is a
[cube to all powers](Dec30NXDuoLift.lean).
For \(N\equiv0,2\bmod9\) use \(X=1,\ Z^3\equiv N-1\).
For \(N\equiv1\bmod9\) use \(Z=9\), lift
\(x^2-x=(N-1-9^3)/3\) from zero, then apply the unit cube section.

Finally suppose \(N=3d\equiv6\bmod9\). Let \(I=1+2\omega,\ I^2=-3\),
and use
\[
 s=\frac{(d^2-1)/3}{1+3d^2},\quad x=\frac{1-3s}2,\quad
 4X=(1-9s)(1+Id^2).
\]
The equalities here are modulo the desired powers of 3.
Then \(Q(X)\equiv7\bmod9\) so \(Z^3\equiv N-Q(X)\)
is soluble with a unit \(Z\).
Choose \(c\) with \(4c^3(1+N)\equiv1-9s\), possible since
\(4(1+N)\equiv1\bmod9\).
The triple
\[
                     (3c-IcN,\ 3c,\ -Ic)
\]
has norm \(27c^3(1+N)(1+Id^2)\), giving the required \(27X\).
See [Ramified](Dec30NXSolidRamified.lean),
[Wild](Dec30NXSolidWild.lean) and [Positive](Dec30NXSolidPositive.lean).

Restore the signs by negating \(X'\) and \(z\) if necessary.
At level zero use \(X'=r^3,\ z=-r^2\) for arbitrarily large
\(r\equiv1\bmod m\).
