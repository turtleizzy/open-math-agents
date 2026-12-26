# A quartic coordinate with a small pair sum

Put \(Q(X,Y)=X^2-XY+Y^2\). One way to seek three cubes is to solve \(n=z^3+P Q(x,y)\) exactly, while trying to make \(x+y\) small and congruent to \(P\) to high precision. Equality would give three cubes.

**Theorem.** Take any integers \(n,P\) with \(n\equiv3,6\bmod9\). Suppose rational polynomials \(A,B,Z\) satisfy
\[
 n= Z(t)^3+P Q(A(t),B(t)),\qquad
 \deg Z=4,\qquad \deg(A+B)\le3
\]
identically. Whenever \(t\) is rational and \((x,y,z)=(A(t),B(t),Z(t))\) is integral, we have
\[
 3\mid z,\qquad 3\nmid x+y-P,\qquad 9\nmid x^3+y^3+z^3-n.
\]
[Lean statement and proof](Dec26HQIntegral.lean). The degree restrictions matter. For example \(3=1^3+1^3+1^3\) has an integral solution, excluded from this family by the theorem.

## From a polynomial identity to a local restriction

Let \(v=v_3\). We first show \(3\mid P\) or \(3\mid x+y\). Assume to the contrary that both are units at three. Write \(S=A+B,\ D=A-B\). Then
\[
  3P D^2+P S^2=4((-Z)^3+n).
\]
By [leading terms](Dec26HQLead.lean), \(\deg D=6\) and \(3P w^2=4L^3\), where \(L,w\) are the leading coefficients of \(-Z,D\). We translate the variable over the rationals to remove the cubic term in \(-Z/L\), and write
\[
 H=-Z/L=(t^2+a)^2+bt+c,\qquad W=D/w,\quad R=S/(3w),\quad m=n/L^3 .
\]
This gives \(W^2+3R^2=H^3+m\). With \(k=vL-vw\), the valuations satisfy
\[
        v m=-2+6k,\qquad v R(t)=-2+3k
\]
at the translated specialization. [Rescaling](Dec26HQGeneral.lean)

## Comparing coefficients

The [six highest coefficients](Dec26HQDetermine.lean) of the monic sextic \(W\) are determined by the condition \(\deg(W^2-H^3)\le6\). Thus
\[
 W=(t^2+a)^3+\tfrac32(t^2+a)(bt+c)+\tfrac38 b^2+d,\quad
 R=e t^3+f t^2+l t+j.
\]
The [seven remaining equations](Dec26HQCoeff.lean) follow by interpolating at \(0,\pm1,\pm2,\pm3\). For \(e=0\) they make \(m\) a cube or three times a square, which the valuation excludes. [Small case](Dec26HQSmall.lean)

For \(e\ne0\), put \(b=2Be\), using \(B\) now for a rational scalar. The first two equations give \(d=-3e^2/2,\ f=Bc/2\). [Remaining system](Dec26HQNormal.lean) If \(Bc\ne0\), an [elimination identity](Dec26HQMixed.lean) shows
\[
              64c^3m=\big((B^2+3)(4ae^2+c^2)-8c^2\big)^3,
\]
again impossible.

## Two residual cases

The [residual identities](Dec26HQResidual.lean) and [valuation argument](Dec26HQAtThree.lean) give the following alternatives.

* If \(c=0\) then \(l=0\), \(6j=Be^2(9-B^2)\) and \(12m=e^4(B^2+3)^3\). This forces \(B=0\) or \(vB>0\), \(2ve=-2+3k\), and \(vj\ge3k\) if \(j\ne0\). The cubic term \(et^3\), when nonzero, cannot have valuation \(-2+3k\) by reduction modulo three. Adding \(j\) cannot attain that valuation either.
* If \(B=0,\ c\ne0\), then \(j=0\). Put \(u=8el/c^2\). We have
\[
    288e^4=c^3(2-u)(2+u),\qquad 128m(u-2)=-c^3(u-6)^3 .
\]
  Hence \(v(u-2)\equiv2\bmod3\) and \(v(u),v(u+2),v(u-6)\) all equal \(\min(v(u-2),0)\). It follows that \(l\ne0\) and either \(2ve=-2+3k,\ 2vl\ge5k\), or \(ve+6k=3vl\). For \(t\ne0\) the minimum of \(ve+3vt\) and \(vl+vt\) cannot equal \(-2+3k\). A tie can only occur above that threshold. [Valuation lemmas](Dec26HQPadic.lean)

This proves the [normalized exclusion](Dec26HQClass.lean). To finish, \(3\mid P\) or \(3\mid x+y\) gives \(3\mid P Q(x,y)\) and therefore \(3\mid z\). Now \(9\nmid P Q(x,y)\), so precisely one of \(P,x+y\) is divisible by three. The last assertion follows from
\[
                 x^3+y^3+z^3-n=(x+y-P)Q(x,y).
\]
