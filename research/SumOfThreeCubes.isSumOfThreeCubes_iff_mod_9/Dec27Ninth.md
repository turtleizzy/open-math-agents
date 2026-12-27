# Integral cubic polynomials on lines of unbounded leading coefficient

Put $F(x,y,z)=x^3+y^3+z^3$. Fix a signed nonzero integer $n$. The following result is checked in Lean.

**Theorem.** The condition $n\bmod 9\notin\{4,5\}$ is equivalent to the following statement. For every bound $K$ one can fix an integer $L>K$ and a primitive integral direction $R$ from (1) below such that, for every positive integer $M$, there is an integral $H$ of the form (2) below with
$$
 F(H+qR)-n=6L(q^3+Uq^2+Vq+W),\qquad U,V,W\in\mathbb Z,\quad M\mid W .
$$
Here $L>0$. Thus the leading coefficient $F(R)=6L$ can be arbitrarily large. Any rational zero of the polynomial in parentheses gives an ordinary integer representation of $n$.

The construction fixes $R$ before the modulus. It allows $H$ to depend on $M$. It leaves open the existence of a choice of data with a rational zero. A stronger demand on $R$, requiring three coordinates in geometric progression, has a finite bound in the monic construction below.

## The direction

Take an even integer $b$, and put
$$
 v=3nb^3,\quad L=3v^2+1,\quad w=-3nb^2,\quad t=(2L+1)v,\qquad
 R=(t-1,-t-1,2L).                                                   \tag{1}
$$
Then $L=27n^2b^6+1$, $w^3-n=-nL$, and $L+9nb^4w=1$. Thus $w$ is a unit cubic root of $n$ modulo $L$. The first two coordinates of $R$ are coprime since they are odd and sum to $-2$. Expanding gives
$$
 F(R)=8L^3-6t^2-2=6L.
$$
The proof works for any even $v$ with such a unit root. [Formulas, primitivity and growth](Dec27NinthArm.lean)

Take
$$
 H=(L(x+y),L(x-y),z),\qquad x,y,z\in\mathbb Z .                      \tag{2}
$$
The two normalized intermediate coefficients are integral for every $x,y,z$,
$$
 U=(t^2+1)x-2ty+2Lz,\qquad V=-L(x^2+y^2)+2tLxy+z^2.
$$
For $W=(F(H)-n)/(6L)$ one needs a congruence. Solve it modulo $6LM$. At a prime dividing $L$ take $x=y=0$ and lift the root $w$ by the elementary unit cube lemma, since $3\nmid L$. At other primes apply [the finite solubility theorem](LocalSolutions.lean). Lift any three residue classes to integers and permute them so the first two have the same parity. They are a sum and a difference of two integers. Multiply those two integers by the inverse of $L$ in the residue ring. Use the Chinese remainder theorem on $x,y,z$ separately.
[Pair choice](Dec27NinthPair.lean) · [Local solutions and assembly](Dec27NinthCRT.lean) · [Polynomial identity and existence](Dec27NinthPencil.lean)

Conversely $M\mid W$ gives $F(H)\equiv n\bmod M$. This forces admissibility as soon as $9\mid M$. The rational root assertion uses monicity, via a reduction to the depressed cubic followed by divisibility at three. In Lean, `test_iff` fixes an arbitrary bound and `Pencil.solve` proves the root implication. [Both directions and exact recovery](Dec27NinthEnd.lean)

## A constraint on removing the leading coefficient

More generally let $H=(x,y,z)$ and $R=(a,b,c)$ be integral and suppose
$$
 F(H+qR)-n=(Dq+l)(q^2+s q+u),\qquad D,l,s,u\in\mathbb Z.
$$
Then every common divisor of $D,l$ divides $3abcn$. In particular, if $D$ divides $l$, the remaining root is integral for $D\ne0$ and $D$ must divide $3abcn$. To see the divisibility, write $P(R,H)=\sum R_i^2H_i$ and $A(R,H)=bcx+acy+abz$. One has
$$
 abcF(H)=A(R,H)P(H,R)-A(H,R)P(R,H)+xyz F(R).
$$
Substitute the coefficients $3P(R,H)=Ds+l$, $3P(H,R)=Du+ls$, $F(R)=D$, $F(H)=n+lu$ after multiplying by three. [Moment identity and content](Dec27NinthLine.lean)

For the construction in (1), $D=3c$ so this necessary condition holds automatically. For a primitive geometric direction $(a,b,c)=(i^2,ij,j^2)$ with coprime $i,j$, $D=i^6+i^3j^3+j^6$ is coprime to $abc$. Consequently $D\mid l$ implies $D\mid3n$ and
$$
 i^6+j^6\le 2D\le6|n| .
$$
This bounds all such directions with a monic integral quadratic factor and integral third root. It does not require the quadratic to split. [Bound](Dec27NinthBound.lean)

The same bound holds as soon as $(F(H+qR)-n)/D$ has integral coefficients, without assuming a factorization. Indeed, $D$ divides $3P(R,H),3P(H,R),F(H)-n$. Apply the same moment identity. [Proof](Dec27NinthLead.lean)

## The ninth roots in a geometric direction

Here use $F=F(x,y,z)$, $G=y^2-xz$, $A=x^3-z^3$, $B=y^3-z^3-3xyz$. In any commutative ring with $u^6+u^3+1=0$ we have
$$
 N=\prod_{i\in\{1,2,4,5,7,8\}}(x+yu^i+zu^{2i})
  =A^2-AB+B^2=F^2+3G(G^2-Fy).
$$
[Six factors](Dec27NinthOrbit.lean) · [Integer identity](Dec27NinthNorm.lean)

Suppose $F=nd^3$, $d>0$ and no prime divides all of $d,x,y,z$. Then the following tests apply.

* At any prime $p\mid d$ with $p\mid G$, we have $p\equiv1\bmod9$. The ratio $y/z$ has order nine modulo $p$. The case $p=3$ is ruled out separately modulo nine. At every such prime $A$ and $z^2-yx$ are units. [Field lemma](Dec27NinthField.lean) · [Denominator lemma](Dec27NinthPrime.lean) · [Exclusion](Dec27NinthExclude.lean)
* If $d^2\mid N$ then every prime of $d$ divides $G$. If $d^6\mid N$ then $d^3\mid G^2$ and $d\mid G$. When $d$ is squarefree and coprime to $n$, $d^6\mid N$ is equivalent to $d^3\mid G$. [Depth](Dec27NinthDepth.lean) · [Squarefree case](Dec27NinthSharp.lean)
* If $d^2$ divides both $N(x,y,z)$ and $N(y,z,x)$, then $d=1$. This also follows from $d\mid G$ and $d\mid A$. [Integral criteria](Dec27NinthTest.lean)
