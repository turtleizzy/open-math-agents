# A backwards recurrence for split traces and an Eisenstein factor

Fix $n=3m$ with $m>0$. The following construction works even when $3\mid m$.

**Theorem.** There are arbitrarily negative integers $x$ with $m\mid x$ and $x\equiv m\bmod3$, and integers $d>0$, $1<p<r$, satisfying
\[
 dr=p^2+p+1,\qquad 3prx=p^3-1-nr^3.
\]
Here $p$ need not be prime. This says that the three rational factors $p^2/r,-1/(pr),-nr^2/p$ have product $n$ and sum $3x$. These are the trace and product conditions for a parabolic step on a split cubic norm surface. Indeed if the factors are $u,v,w$, the coefficient of $t^2$ in $(x+t)^3-(u+t)(v+t)(w+t)$ vanishes.

Furthermore write $p=3P+1$, $r=3R$ with $0<P<R$. There exist a positive integer $A$ coprime to $R$ and Eisenstein integers $U,C$ such that, for $\omega^2+\omega+1=0$ and $J=1+2\omega$,
\[
 n-x^3=A\,N(C),\quad N(U)=R,\quad
 3A=P-xR,\quad U^3 C=2P+1+P\omega+xRJ.                    \tag{1}
\]
If $D$ is an Eisenstein integer solving
\[
 \pi\left((U^3+3J D N(D))C\right)=1,\qquad
 \pi(a+b\omega)=a-b,                                       \tag{2}
\]
then writing $DC=y+z\omega$ gives $x^3+y^3+z^3=n$. Equation (2) remains open. In particular large split traces do not by themselves prove the three-cubes conjecture.

[Lean statements and the last implication](Dec27IDTraceGoal.lean) are in namespace ThreeCubesResearch.IDTrace. The necessary conditions there include $\gcd(N(D),R)=1$ and primitive coefficients for $C$. The construction prescribes a particular orientation of the Eisenstein factor. Missing a solution in that orientation has no implication for all triples.

## The recurrence

A stage with positive parameters $v,f$, $f\mid v$, $3\mid v$ is
\[
 p a=d^3+vf,\qquad d b=a^2+va+v^2.
\]
It carries $0<b\le a<d$, $d^2<p$, adjacent pairs $(p,d),(d,a)$ coprime, $p,d\equiv1\bmod v$ and $a,b\equiv1\bmod9$. Start with $a=b=1$, then $d=1+v+v^2$, $p=d^3+vf$. [Initial stage and general checks](Dec27IDTraceStage.lean)

Let $h=v/f$ and $V=v^3 h$. Given the stage with parameters $(V,v)$ and entries $(a,b,c,e)$, so
\[
 a c=b^3+Vv,\qquad b e=c^2+Vc+V^2,
\]
form the two quotients $d=(a^2+va+v^2)/b$, $p=(d^3+vf)/a$. For the first, reduce $c^2(a^2+va+v^2)$ modulo $b$. It becomes $v^2(c^2+Vc+V^2)$, which vanishes. For the second, reduce $b^3(d^3+vf)$ modulo $a$. It becomes $v^6+vf b^3=vf(Vv+b^3)$, which also vanishes. Adjacent coprimalities allow both divisions. Both strict growth estimates follow directly from the two stage equations. Starting at successively higher parameters and [mutating backwards](Dec27IDTraceBackward.lean) gives arbitrarily large $p$ at the fixed initial parameters.

Use a stage at $(n,1)$ after at least one backwards step. Then $a,b\equiv1\bmod n^4$. Reducing $a^2(p^2+p+1)$ modulo $d$ gives $n^2+na+a^2\equiv0\bmod d$, so $r=(p^2+p+1)/d$ is integral. The congruence $d r\equiv1\bmod p$ gives
\[
 d^2\left(d(p-1)-nr^2\right)\equiv-d^3-n\equiv0\bmod p.
\]
Since $p\equiv1\bmod n$, write $d(p-1)-nr^2=np z$. Then $x=mz$ gives the trace equation and $p<-2z$. To see the correct residue, $3\mid r$ and $p\equiv1+n\bmod 3n$, the latter since $a\equiv1\bmod3n$ and $d^3\equiv1\bmod3n$. Thus $z\equiv1\bmod3$. See [the integral quotients](Dec27IDTraceRow.lean) and [the residue and growth](Dec27IDTraceHigh.lean).

## The norm factor

Normalization gives
\[
 dR=3P^2+3P+1,\qquad (3P+1)Rx=P+3P^2+3P^3-3nR^3.
\]
In particular $A=(P-xR)/3$ is integral, coprime to $R$ and satisfies
\[
 (3P+1)A=nR^3-P^3.
\]
Hence $A\mid n-x^3$ and writing $B=(n-x^3)/A$ gives
\[
 4BR^3=(3P+2)^2+3(P+2xR)^2.
\]
These identities are proved [after normalizing the trace](Dec27IDTraceFactor.lean).

Put $Z=2P+1+P\omega+xRJ$, so $N(Z)=BR^3$. The identity $(1+\omega)Z-\omega\overline Z+3xR=1$ allows us to remove the whole cube from this factor. Factor $R=U V$ in $\mathbb Z[\omega]$ with $U\mid Z$, $V\mid\overline Z$. Then $U$ is coprime to $\overline Z$ and $V$ to $Z$. Thus $N(U)$ and $N(V)$ both divide $R$ and their product is $R^2$, forcing $N(U)=N(V)=R$. It follows that $U^3\mid Z$ and $C=Z/U^3$ has norm $B$. See [the extraction](Dec27IDTraceExtract.lean), using the earlier Euclidean algorithm in EisensteinResidual.

Finally $\pi(Z)=1+3A$ and $\pi(JDC)=-y-z$. Thus (2) says precisely $A=N(D)(y+z)$, giving $n-x^3=(y+z)N(DC)=y^3+z^3$.

## A determinant restriction

Write $H=N(D)$, $G=U^3\bar D=g+h\omega$, $T=R^3+9Hg$ and $p=3P+1$. Then
\[
 g^2-gh+h^2=R^3 H,\qquad T\ne0,
 \qquad A T=H\big((2g-h)p-g-h\big).
\]
The determinant cannot vanish because $R=N(U)$ is one modulo three, as follows from the norm of $Z$. For the last identity use $R^3 DC=\bar G Z$ and $A=H(y+z)$. It follows that
\[
 (27n R^3+1)T=p\big(T p^2-3(R^3-9H(g-h))p+3(R^3-9Hh)\big),
\]
and
\[
 (n-1)^2 R^3 T^2 <4p^4 H^3.
\]
For the bound, square the expression for $AT$ and add $3 H^2 (g+(p-1)h)^2$ to get exactly $4(p^2-p+1)R^3H^3$. Then use $pA=nR^3-P^3>(n-1)R^3$. These identities and the bound are checked in [TraceDet](Dec27IDTraceDet.lean) and [TraceBound](Dec27IDTraceBound.lean). In particular they constrain near-cancellation between $R^3$ and $9Hg$ for transfers with $H$ on the scale of $R$.
