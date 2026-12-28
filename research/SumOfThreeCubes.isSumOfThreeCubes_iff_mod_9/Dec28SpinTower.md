# Simultaneous approximation on two exact quadratics

Use the notation of [the bounded integral lift](Dec28Spin.md), and let
$K$ denote the left side of its Eisenstein cubic. Write $a\wedge b$ for
the ordinary determinant in the basis $(1,\omega)$ of $E=\mathbb Z[\omega]$.

## What holds for every admissible level

Fix $n\ne0$ with $n\not\equiv\pm4\bmod9$, an integer modulus $m>0$ and
a bound $P\ge0$. There exist a prime $q>P+6m+|n|$, $q\equiv2\bmod3$,
and $k\in\{\pm q,\pm2q\}$ such that for **every** $j\ge0$ there are
$L,h,u,v\in E$ satisfying, for $M=mq^j$,
\[
\begin{aligned}
 n|h|^2-[h,L]+[u,v]&=0,\\
 [nh-L,v]+|u|^2&=-2,\\
 h\wedge v&=k,\qquad \gcd(h_0,h_1)=1,\\
 K&\equiv1\pmod{M E}.
\end{aligned}
\]
Moreover $u$ can vary over a full class modulo $3kM E$, with $h,v$
unchanged and $L$ adjusted in a fixed class modulo $M E$.

[Lean proof](Dec28SpinTower.lean) and [definition of Marked](Dec28SpinCorrect.lean).
The quantifiers fix $q,k$ before $j$. The four Eisenstein integers
may change with $j$. No boundedness or convergence in the real numbers
is asserted. The converse holds as well, so this simultaneous
approximation property is equivalent to admissibility for $n\ne0$.

## A scalar condition for exactness

Let $s$ be the coefficient of $\theta$ in $C\bar C$ for
$C=nh-L+u\theta+v\theta^2$, $\theta^3=n$. Under the two exact
quadratic equations the [norm calculation](Dec28SpinError.lean) gives
\[
 s^3+6|L|^2s+\operatorname{Tr}(L^3)-9n
  =e=n(|K|^2-1)-[K-1,L^3].
\]
In particular $2e=[K-1,n(K+1)-2L^3]$. Vanishing of this one pairing
suffices for an integer solution. It includes the case $K=1$.

If $9m'\mid M$ then $9m'\mid e$. The [extraction lemma](Dec28SpinApprox.lean)
gives $x,y,z,t\in\mathbb Z$ with
\[
 e=9m't,\qquad x^3+y^3+z^3=n+m't,\qquad
 x+y+z=s,\qquad L=(x-y)+\omega(z-y).
\]
Thus $|e|<9m'$ would suffice. We do not have this estimate.
Taking $M=81$ proves the converse above by reducing the recovered
sum of cubes modulo nine.

## Construction

Set $H=x^2-xy+y^2$, $D=(x+z)H$, $B=(x+z)^2H$.
The [seed](Dec28SpinSeed.lean) at $x^3+y^3+z^3$, scale $D$, is
\[
\begin{aligned}
 L&=D((y-z)+\omega(x-z)),& h&=x+\omega(x-y),\\
 v&=-H-(x-y)z+\omega yz,&
 u&=y(H-z^2)+\omega((y-z)H-xz^2).
\end{aligned}
\]
Here $|h|^2=H$ and $h\wedge v=(x-y+z)H$. If $B$ is a unit modulo
the working modulus, we can [divide the seed by $D$](Dec28SpinScale.lean)
there. The [normalized determinant](Dec28SpinRow.lean) is $(x-y+z)/B$.

* Modulo $6m$, first produce a triple at level $n$ with $B$ a unit
  and $(x-y+z)b\equiv2$ for some $b$. At [primes greater than three](Dec28SpinOdd.lean)
  we use smooth unit cube lifts or permute a local triple at a noncube
  residue. At [two](Dec28SpinTwo.lean) an even $n$ allows
  $y=1,z=n$ and $x$ an odd cube root of $n-1-n^3$ taken to two extra
  digits. Then $x-y+z\equiv2\bmod4$. For odd $n$ use $y=z=0$.
  At [three](Dec28SpinThree.lean) the rows $(0,a,-1),(a,0,0),(a,0,1),(a,1,1)$
  cover $0,1,2,3\bmod9$ with $a\equiv1\bmod3$. Negation covers
  the rest. [CRT combines these choices.](Dec28SpinLocal.lean)
* The normalized determinant $a$ now satisfies $ab'\equiv2\bmod6m$.
  For odd $a$ choose a signed prime in its class, and for even $a$
  a signed prime in the class of $a/2$ modulo $3m$. The sign allows
  the prime to be $2\bmod3$. [Dirichlet's theorem](Dec28SpinPrime.lean)
  gives $q$ as large as needed and $k\equiv a\bmod6m$ as above.
* At $q$ start with [$(x,y,z)=(a,a,0)$](Dec28SpinInert.lean) where
  $2a^3\equiv n\bmod q$. Lift to $q^{j+1}$ keeping $x=y$.
  In each [step](Dec28SpinStep.lean), change $z$ to $kB$ using the old
  values. As $q\mid k$, this fixes the determinant congruence to
  one more digit regardless of the new digits of $x,y,z$.
  Adjust $a$ using the unit $6a^2$ to match $n$.
* [Combine the two moduli](Dec28SpinSupply.lean) and reduce to $3kM$.
  Lift the residue $h$ to [a primitive pair of integers](Dec28SpinArea.lean)
  and adjust $v$ by a multiple of $3kM$ to get $h\wedge v=k$ exactly
  by Bézout. With $u$ arbitrary in its class the two quadratics
  are linear in $L$ with determinant $3k$. Their defects are multiples
  of $3kM$. [Cramer's rule](Dec28SpinCorrect.lean) corrects both
  by changing $L$ by a multiple of $M$, preserving the cubic congruence.
