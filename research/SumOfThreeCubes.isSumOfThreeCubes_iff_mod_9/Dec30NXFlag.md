# An isotropic flag for each signed triple

This is a reduction. The existence step over all admissible noncubes remains open.
The Lean files use namespace ThreeCubesResearch.NX with the common prefix Dec30NX.
Here the word flag refers to an isotropic vector and its orthogonal plane.

## The finite menu and the one-vector test

Write \(E=\mathbb Z[\omega]\) with \(\omega^2+\omega+1=0\).
Use \(Q u=u\bar u,\ \mathrm{Tr}\,u=u+\bar u\),
\([a+b\omega]_0=a,\ [a+b\omega]_1=b\) and
\(F(a+b\omega)=a+b=-\mathrm{Tr}(\omega(a+b\omega))\).
Take any signed integer noncube \(n\).
In \(R=E[\theta]\), with \(\theta^3=n\), bar fixes \(\theta\).
Use
\[
 N(r+s\theta+t\theta^2)=r^3+ns^3+n^2t^3-3nrst,\qquad
 (r,s,t)^\#=(r^2-nst,nt^2-rs,s^2-rt).
\]
Allow the finite set of multipliers
\[
 p=q\,\overline{N(V)},\qquad q\in E,\quad Qq\le2239488\,n^2,
 \qquad V\in R,\quad\text{all six integer coefficients in }[0,12].
\]

Take one vector \(v=(A,B,C)\in E^3\). Write \(a,b,c\) for their conjugates.
Impose only the following quadratic equation on the vector initially.
\[
 Aa+Bc+Cb=0.
\]
Set
\[
 P=Ab=r+s\omega,\quad U=QB,\quad k=[Cb]_0,\quad
 G=QC-F(P),\quad D=3kG.
\]
Use three integral cubic traces
\[
 \begin{aligned}
 X&=-\mathrm{Tr}\bigl(p(ac^2+\omega a^2b+\bar\omega b^2c)\bigr),\\
 Y&=-\mathrm{Tr}\bigl(p\omega(a^2c+ab^2+bc^2)\bigr),\\
 Z&=\mathrm{Tr}\bigl(p(\bar\omega a^2c+\omega ab^2+bc^2)\bigr).
 \end{aligned}
\]

Every ordered triple of integers \(x,y,z\) with \(x^3+y^3+z^3=n\)
occurs as \((X,Y,Z)/D\) for some such \(p,v\) with \(D\ne0\).
Conversely, to represent \(n\) it suffices to impose
\[
 D\ne0,\qquad D\mid X,\qquad D\mid Y,\qquad X^3+Y^3+Z^3=nD^3.
\]
Indeed, then \(D^3\mid Z^3\), so \(D\mid Z\).
The Lean file Criterion proves the ordered lift, this decoding, the pointwise
equivalence, and the equivalence of the full signed mod-nine statement to
existence of such flags for all admissible noncubes.

## Why this works

Let \(d=y+\omega z,\ e=F(d)\), so \(n=x^3+eQd\).
Use
\[
 M=\begin{pmatrix}
 x&0&\bar d\\
 d&\omega x&0\\
 0&e&\bar\omega x
 \end{pmatrix}.
\]
The ordinary bilinear cross product satisfies the identity
\[
 v\times M(X,Y,Z)v=Dp(a,c,b).
\]
This is the Lean theorem chart in Minors. Conversely
\(v\times M(x,y,z)v=p(a,c,b)\) implies \(D(x,y,z)=(X,Y,Z)\).
Files Flag and Cleared give explicit linear combinations of the cross
equations and their conjugates proving this inversion.

To get the vector, invoke the earlier Dec26GridCriterion short_lift.
This gives \(R_0\in R\) with coefficients \(O_n(|d|^{1/3})\),
\(d\mid R_0(x)\), and \(N(R_0)=qd\ne0\) with \(Qq\) as above.
Here \(|d|=\sqrt{Qd}\). Write \(\sigma\theta=\omega\theta\), fixing \(E\).
Let \(h=(\sigma\bar R_0)V\), so
\(\bar d\mid h(\bar\omega x)\) and \(N(h)=\overline{pd}\).
Put
\[
 L=h(\bar h)^\#=l_0+l_1\theta+l_2\theta^2.
\]
Then \(L\bar L=Q(pd)\) and \(L^\#=pd\,\bar L\).
Now set
\[
 A=(l_1-\omega x l_2)/d,\qquad
 B=l_2,\qquad
 C=(l_0+\bar\omega x l_1+\omega x^2 l_2)/Qd.
\]
To see integrality, \(d\mid\bar h(\omega x)\) implies
\((\theta-\omega x)\bar h^\#=0\bmod d\) by the adjugate identity
for this root. Hence \((\theta-\omega x)L=0\bmod d\), giving \(A\in E\).
Also \(\bar h^\#(\bar\omega x)=0\bmod d\), since modulo \(d\)
the adjugate is a multiple of \(\theta^2+\omega x\theta+\bar\omega x^2\).
Together with \(\bar d\mid h(\bar\omega x)\), this gives \(C\in E\)
by evaluation of the product modulo \(Qd\), using \(Qd\mid n-x^3\).
This argument permits common prime factors of \(d\) and \(\bar d\).
Expanding the two identities on \(L\) gives isotropy and the cross
equations. See Clip, Divide and Pair in Lean.

Finally \(D(Qd\,v)\) is a polynomial of degree at most twelve in the six
integer coordinates of \(V\). It is nonzero somewhere. Indeed, if this
grid restriction is lifted, take \(V=(\sigma\bar R_0)^\# h_0\) for
\(h_0=1+2J\theta^2,\ J=1+2\omega\).
Scaling \(h\) by a nonzero scalar scales the cleared vector by a nonzero
scalar. Scaling that vector by \(t\) multiplies \(D\) by \((Qt)^2\).
For \(h=h_0\) one gets \(L=(1-24Jn^2,-24n,4J)\).
The cleared vector has \(k=-4 Qd(1+72n^2-24nx)\ne0\),
and \(G\) is odd. Interpolation on the stated grid finishes the proof.
See Regular, Sample, Degree, Evaluate, Grid and Spin.

## Splitting the integral tests

There are two simpler cubic polynomials
\[
 R_1=F(pab^2),\qquad R_2=[pb^3]_0+[\bar p ABC]_0.
\]
Direct identities on the isotropic cone give
\[
 rY-sZ=-G R_1,\qquad UX+(s-r)Y+rZ=3k R_2.
\]
Thus integrality implies \(3k\mid R_1\) and \(G\mid R_2\) for \(D\ne0\).
Conversely those two tests imply \(D\) divides every entry of
\(\gcd(3k,G)\, U\,(X,Y,Z)\). They suffice when \(\gcd(3k,G)=\gcd(U,D)=1\).
No coprimality claim is made for the general lift.

For clarity the six identities proving sufficiency up to these factors are
\[
\begin{aligned}
 UX&=(\mathrm{Tr}\,P+QC)R_1+3k([pb^3]_0-[pabc]_0)\\
   &=3(QA+k)R_2+G([pab^2]_0-2[pab^2]_1),\\
 UY&=(U+\mathrm{Tr}(\bar\omega Ac))R_1+3k([pa^2 b]_1-[\bar p B^2 C]_0)\\
   &=-3sR_2-GF(pb^3),\\
 UZ&=(-U-\mathrm{Tr}(\omega Ac))R_1+3k([pb^2 c]_1-[\bar p A^2 B]_0)\\
   &=-3rR_2-G\mathrm{Tr}(pb^3).
\end{aligned}
\]
See Residue, Left, Right and Split in Lean.

## A scale relevant to the missing existence step

The asymptotic arguments in this section are on paper.
For \(H=\max(|x|,|y|,|z|)\) large one may permute the coordinates so that
\(|x|,|z|\asymp H\), since the sum of the cubes is fixed. This gives
\(|d|\asymp H\) as well. The lift can be made to satisfy
\[
 |A|,|B|,|C|,|k|,|G|\asymp_n H
\]
simultaneously, with the very same finite menu.

To prove this, write \(L/d=f+g\theta+t\theta^2\) so the coefficients
are bounded by the short lift and finite choice of \(V\).
Then
\[
 A=g-\omega xt,\quad B=dt,\quad
 C=(f+\bar\omega xg+\omega x^2t)/\bar d.
\]
Consequently
\[
 k=x[\bar\omega g\bar t]_0+O_n(1),\qquad
 G=3z[g\bar t]_0+O_n(1).
\]
In fact \(Q C=(x^4 Qt-x^3F(g\bar t)+O_n(H^2))/Qd\),
\(F(P)=F(g\bar t\bar d)-xeQt\),
and \(eF(u)-F(u\bar d)=3z[u]_0\). Substitute \(x^3=n-eQd\).

For the required lower bounds, the possible values of \(L/d\) at \(V=1\)
have compact closure in \(\mathbb C[\theta]/(\theta^3-n)\). Every
point \(m\) of this closure has \(m\bar m=\delta>0\) scalar because
\(m\bar m=Qq\) on the original set. Varying \(V\) replaces \(m\) by
\(mV\bar V^\#\). The product \([\bar\omega g\bar t]_0[g\bar t]_0\)
for its new coefficients is a real polynomial of degree at most twelve.
It is nonzero somewhere. Take
\(V_0=c+(\bar c/\sqrt\delta)\bar m\), with \(c\in\mathbb C^\times\)
chosen so that \(V_0\) is invertible. At each of the three complex
roots, at most one value of \(c/\bar c\) is excluded.
Now \(mV_0=\sqrt\delta\bar V_0\), so \(V=V_0 h_0\) makes the new element
a nonzero scalar multiple of \((1-24Jn^2,-24n,4J)\).
For that triple \(g\bar t=96nJ\) and both indicated coefficients are
\(96n\ne0\). Interpolation followed by compactness gives a uniform
positive lower bound on the maximum absolute product over the finite grid.
Thus both coefficients, and \(|t|\), are bounded below for some choice
on the grid. The formulas for \(A,B,C,k,G\) give the claim.

Conversely, for fixed \(p\) suppose a family of isotropic flags lies at
this simultaneous scale. Put \(x=X/D,\ y=Y/D,\ z=Z/D\) in \(\mathbb Q\).
Then \(x,y,z=O(H)\) and in fact \(m=x^3+y^3+z^3=O(1)\).
To see the cancellation, set \(i=dA+\omega xB\).
The split identities imply
\[
 i\bar B=\bar\omega\frac{R_1}{3k}+\omega\frac{R_2}{G}.
\]
In particular \(i=O(H)\). The first and third components of the cross
product give the exact formula
\[
 mB^3-i^3=(\bar i B-i\bar B)pd.
\]
Indeed, expand the difference on the left as
\(d\big(\bar d B u_1+((\bar\omega-\omega)xB-dA)u_3\big)\)
where \(u_j\) are the cross components. Thus the right side and \(i^3\)
are \(O(H^3)\) while \(|B|\asymp H\). For integral outputs only finitely
many levels occur, and an open interval of radius one around \(n\)
selects precisely that level.

One further constraint on this range comes from
\(Cb=\omega(QA+k-\omega k)\). Taking norms gives
\[
 (QA+k)^3=k^3+(F(P)+G)Q(P).
\]
In particular the two quadratic quantities \(k,G\) must both be small
relative to the square of the vector height. Producing integral outputs at
a specified bounded level in this range remains a global problem.
