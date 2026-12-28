# A fixed finite list of congruence depths for the signed three-cubes problem

For an integer triple $X$ let $F(X)=X_1^3+X_2^3+X_3^3$, let
$G(X)=(X_1^2,X_2^2,X_3^2)$ and use the maximum norm.
Choose **any** integer $a\ge2$ in advance and set
\[
 r=12a,\qquad s=512ra,\qquad t=512sa,\qquad L=3t+4.
\]
The following are equivalent for each $n\in\mathbb Z$.

* $F(X)=n$ for an integer triple $X$.
* For **some** integer base $B\ge\max(10,|n|)$ there is a row
  of integer triples $T_r,\dots,T_L$ satisfying
  \[
  \begin{aligned}
  \|T_j\|&\le B^j,\\
  T_{j+1}&\equiv T_j\pmod{B^j}\quad(j<L),\\
  F(T_j)&\equiv n\pmod{B^{j+\lfloor j/a\rfloor}},\\
  \|T_{128r}\|&\le B^{72r},\qquad
  \|T_{128s}\|\le B^{72s}.
  \end{aligned}
  \]

For noncube $n$, **one of $T_{128r},T_{128s},T_t$ itself solves the equation**.
The depths depend only on $a$. The base can be composite and there is no
upper bound on it. Thus the result gives a finite list of tests at any
chosen base, with an unbounded search over bases. It gives no decision
procedure for negative instances.
Even at the shorter prefixes of depth $128i$, $i=r,s$, the cubic
can have size $3B^{216i}$ whereas the modulus is at most $B^{192i}$.

The [test and equivalence](Dec29FiniteTest.lean) and the
[three possible answers](Dec29FiniteScales.lean) are proved in Lean.
The function $T$ in Lean is indexed by the natural numbers. Its values
outside $[r,L]$ are unused. The relation for all pairs of depths follows
from the consecutive one by transitivity and divisibility, and the
formulation for $ka\le j$ includes $k=\lfloor j/a\rfloor$.
The proof from an exact witness uses the constant row and a large enough base.
Existence of a row for every admissible integer remains open.

## Why three possible answers suffice

Write $P=T_L$. A step $T_{j+1}=T_j+B^j v$ gives a direction $u=3v$ with
\[
          \|u\|\le B^2,\qquad u\cdot G(P)\equiv0\bmod B^k
          \quad(ka\le j).
\]
Subtract the two congruences and divide by $B^j$. The quadratic and
cubic terms vanish modulo $B^k$, and $P\equiv T_j\bmod B^j$.
Keeping the factor $3$ allows $3\mid B$.
[Step](Dec29FiniteStep.lean) · [Propagation](Dec29FiniteReach.lean)

For $k=12,512r,512s$ take **all** integral directions with these bounds
and congruence, giving three nested sets. If the last set contains only
zero then $T_t=P$ and the final modulus exceeds $|F(T_t)-n|$.
Otherwise take a nonzero direction in the last set.

* If every direction in the middle set is parallel to it, all changes
  from $T_s$ on are on this line. Use the line argument below with $i=s$.
* Otherwise take two independent directions in the middle set, with
  cross product $h\ne0$, $\|h\|\le B^5$. Set $S=h\cdot P$.
  The vector identity obtained by expanding determinants gives
  $S G(P)\equiv n h\bmod B^{512r}$. For each direction $u$ of the
  first set, $B^{12}\mid n h\cdot u$ and $|n h\cdot u|<B^{12}$.
  Hence every change from $T_r$ on is orthogonal to $h$.
  Use the plane argument below with $i=r$.

See [the two alternatives](Dec29FiniteDirections.lean).
For either argument set $D=B^i$, $U=T_i$, $W=T_{128i}$.
The data include
\[
 \|U\|\le D,\quad \|W\|\le D^{72},\quad W\equiv P\bmod D^{128},
 \qquad F(P)\equiv n\bmod D^{512}.
\]

## The line

For the selected direction $v$ take a nonzero component $q$, say the first.
Then $qP=qU+zv$ and $qW=qU+yv$, with
$z=P_1-U_1$, $y=W_1-U_1$.
Write
\[
 g(X)=F(qU+Xv)-q^3n=fX^3+3bX^2+3cX+d.
\]
Each of $f,b,c,d$ is at most $D^9$ in absolute value. At $z$ both
$g$ and $g'/3$ vanish modulo $D^{512}$. If $f\ne0$, eliminating
the leading terms gives
\[
  2(fc-b^2)z+fd-bc\equiv0\bmod D^{512}.
\]
When $fc=b^2$ use $(fz+b)^2\equiv0$ instead.
For $f=0$ use $2bz+c\equiv0$ directly, with the constant derivative
case decided by size.

Thus in the nonconstant cases we have $Az+C\equiv0\bmod D^{256}$
with $A\ne0$ and $|A|,|C|\le D^{20}$. As $y\equiv z\bmod D^{128}$
and $|y|\le D^{73}$, this gives $Ay+C=0$. Consequently
$D^{256}\mid A g(y)$, whose absolute value is at most $D^{251}$.
This proves $F(W)=n$.
[Multiple root](Dec29FiniteCubic.lean) · [Line](Dec29FiniteLine.lean)

## The plane

Here $h\cdot U=h\cdot W=h\cdot P=S$, so $|S|\le D^4$. Also $S\ne0$
since otherwise $D^{512}$ would divide all components of $n h$.
For $j=1,2,3$ put $X_j=h_jP_j$ and $A_j=n h_j^3$. Then
$S X_j^2\equiv A_j\bmod D^{512}$ and $\sum_j X_j=S$.
Writing $R=S^3+A_1-A_2-A_3$ gives
\[
           4S^2 R X_1\equiv R^2+4S^3A_1-4A_2A_3\bmod D^{512}.
\]
Indeed $R-2S^2X_1\equiv2SX_2X_3$ and one can square and substitute.
Replace $P_1$ by $W_1$ and reduce the modulus to $D^{128}$.
The two sides are now small enough to give equality. If $R=0$,
this equality forces $(S^3-A_2)(S^3-A_3)=0$, making $n$ a cube.

If $h_1\ne0$, multiply the original square congruence by the nonzero
$4S^2 R h_1$ and use the equality to substitute $W_1$. By size this
gives $S W_1^2=n h_1$. If $h_1=0$, the divisibility
$D^{512}\mid S P_1^2$ already gives $D^{128}\mid S W_1$ and hence
$W_1=0$. Repeat with the other coordinates. Taking the scalar product
with $W$ gives $S F(W)=nS$, as needed.
[Elimination](Dec29FiniteEliminate.lean) ·
[One square](Dec29FiniteSquare.lean) · [Plane](Dec29FinitePlane.lean)
