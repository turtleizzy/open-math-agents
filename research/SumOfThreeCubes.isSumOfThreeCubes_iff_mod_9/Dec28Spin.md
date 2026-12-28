# A bounded integral lift for the whole three-cubes question

Let $\omega^2+\omega+1=0$ and $E=\mathbb Z[\omega]$. Write
$|a|^2=a\bar a$ and $[a,b]=a\bar b+\bar a b$. Fix a signed
noncube $n\in\mathbb Z$.

## Exact criterion

An integer solution $x^3+y^3+z^3=n$ exists if and only if there are
$d\in\mathbb Z$, $0<|d|\le 4|n|$, and $L,h,u,v\in E$, with $d\mid L$
in $E$, satisfying
\[
\begin{aligned}
 n|h|^2-[h,L]+[u,v]&=0,\\
 [nh-L,v]+|u|^2&=-2d^2,\\
 n^2 h^3-3nLh^2+3L^2h+u^3+nv^3-3(nh-L)uv&=d^3.
\end{aligned}
\]
The first two equations are ordinary integer quadratics. The last
is one Eisenstein cubic, or two integer cubics. The bound on $d$
is independent of the size of a representation. There is no bound here
on the other four variables.

[Lean proves the equivalence at a single level and for the exact
universal proposition](Dec28SpinSystem.lean), including the cubic
levels and the necessity of the two exclusions modulo nine in the
universal statement. The constructions are in the namespace
`ThreeCubesResearch.Spin`. Existence at every admissible noncube
is open.

## Why two coefficients suffice

Write $\theta^3=n$ and let $N$ be the cubic norm over $E$,
\[
 N(a+b\theta+c\theta^2)=a^3+nb^3+n^2c^3-3nabc .
\]
Take $l=L/d$ and $C=nh-L+u\theta+v\theta^2$. The system becomes
\[
 NC=d^3(n-l^3),\qquad
 C\bar C=d^2|l|^2+m\theta-2d^2\theta^2
\]
for some integer $m$. Taking the cubic norm of the second equation
and using the first gives, with $s=m/d^2$,
\[
 s^3+6|l|^2s+l^3+\bar l^3=9n.
\]
The polynomial for $s$ is monic over the integers. This proves that
$d^2\mid m$ automatically. Write $l=a+\omega b$. Reduction modulo
three gives $3\mid s-a-b$. Set $y=(s-a-b)/3$, $x=y+a$, $z=y+b$.
The last displayed identity then gives the desired cube sum.
The [integrality proof](Dec28SpinTotal.lean) and [recovery](Dec28SpinRecover.lean)
require only $n,d\ne0$ and the two norm identities with $l$ integral.

## Lifting an arbitrary representation

Let $V=M(x,y,z)$ be the [integral matrix](Dec26GCMatrix.md).
Let $U$ be the matrix of multiplication by $\theta$ in the basis
$1,\theta,\theta^2$, and take
\[
 A=\begin{pmatrix}0&\omega&-\omega\\-1-\omega&0&-2\\
 1+\omega&1&0\end{pmatrix},\quad
 \lambda=x-y+\omega(z-y),\quad W=AV-\lambda I.
\]
The three [twist identities](Dec28SpinTwist.lean) are
\[
 WV=\omega VW,\quad \det W=n-\lambda^3,\quad
 W\bar W=|\lambda|^2 I+\omega^2(x+y+z)V-2\omega V^2.
\]
Conjugation is entrywise.

Choose an integral matrix $T$ with $VT=TU$, $d=\det T\ne0$.
The final section supplies the bound on $d$. Set
$B=\operatorname{adj}(T)WT$.
[Transport](Dec28SpinMove.lean) gives
\[
 BU=\omega UB,\quad \det B=d^3(n-\lambda^3),\quad
 B\bar B=d^2\big(|\lambda|^2 I+\omega^2(x+y+z)U-2\omega U^2\big).
\]
The first identity [forces the shape](Dec28SpinRead.lean)
\[
 B=\begin{pmatrix}
 c&\omega^2 n v&\omega n u\\
 \omega^2 u&\omega c& n v\\
 \omega v&u&\omega^2 c
 \end{pmatrix}.
\]
Its determinant is $NC$ with $C=c+u\theta+v\theta^2$. The first
column of $B\bar B$ gives the coefficients of $C\bar C$, multiplied
respectively by $1,\omega^2,\omega$. Also
$B=\operatorname{adj}(T)ATU-d\lambda I$.
In particular the [bottom right entry](Dec28SpinMark.lean) gives
$n\mid c+d\omega\lambda$. Now put $l=\omega\lambda$, $L=dl$ and
$h=(c+L)/n$. This gives the [lift](Dec28SpinRecover.lean) and
$m=d^2(x+y+z)$. Rotating $\lambda$ permutes the output triple.

## Finding a small cyclic index

Write $F(t)=[t,Vt,V^2t]$. Since $V^3=n I$, $VF(t)=F(t)U$. For
$t=(0,1,0)^t$ we have
\[
 D=\det F(t)=(x+z)(x^2-xy+y^2)\ne0
\]
since $n$ is a noncube. Take $T_0=F(t)$. The lattice
$\operatorname{adj}(T_0)\mathbb Z^3$ has index $D^2$.
The [box argument](Dec28SpinBox.lean) gives a nonzero
$(a,b,c)^t=\operatorname{adj}(T_0)t'$ satisfying
\[
 |a|^3\le |n|D^2,\qquad |b|^3\le D^2,\qquad |n||c|^3\le D^2 .
\]
Indeed the nonnegative integer box has more than $D^2$ points, so two
have the same image modulo the lattice. Take their difference.

For $X=a^3,Y=nb^3,Z=n^2c^3,P=nabc$ and $H=|n|D^2$ we have
$P^3=XYZ$ and $|X|,|Y|,|Z|\le H$. Then
$|X+Y+Z-3P|\le4H$. For the upper bound it suffices to consider
$P<0$, say $X<0$. Use $XH^2\le P^3$ and
$(H+P)^2(2H-P)\ge0$ to obtain $X-3P\le2H$. Negating all four
variables gives the other bound. [Lean norm estimate](Dec28SpinNorm.lean)

Finally the [change of cyclic vector](Dec28SpinFrame.lean) gives
\[
 D^2\det F(t')=N(a+b\theta+c\theta^2).
\]
This norm is nonzero by irreducibility over $\mathbb Q$.
Consequently $T=F(t')$ has $0<|\det T|\le4|n|$.
[Lean bound](Dec28SpinSmall.lean)
