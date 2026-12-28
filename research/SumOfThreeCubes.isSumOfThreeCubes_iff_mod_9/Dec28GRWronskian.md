# A shifted-disc obstruction to a uniform polynomial rule

For the factor 27 problem, the [finite rational rule argument](rational_rule_cancellation.md)
shows that positive-density success by a fixed finite collection of rational
maps would require a polynomial three-cube section for a linear target. This
note investigates one obstruction to such a section, continuing
[the simultaneous breaks](Dec27IDWeights.md). It does not exclude sections
in all degrees or decide the integer question.

## A characteristic-three lemma

Let $K$ be any field of characteristic three. Suppose $M,P,R$ are
polynomials over $K$, with $P$ nonzero, and $a,b,c,e,t$ are constants,
$a$ nonzero, such that
$$
             M^2 P-aP^2+bP+cT+e=tR^3.
$$
If $\deg M>\deg P$, then $M'=P'=c=0$. Thus when $c\ne0$ the
degree of $M$ is at most that of $P$. The [Lean module](Dec28GRWronskian.lean)
proves both statements, as `face` and `degree` in
`ThreeCubesResearch.GRWronskian`. No degree assertion follows in general
at $c=0$. Taking $M=T^3$, $P=a=t=1$, $b=c=e=0$, $R=T^2-1$
gives a counterexample.

Here is the proof. Write
$$
 H=P M'-M P',\qquad Y=M'H-aP'^2,\qquad L=aP+b.
$$
Differentiation gives $MH=LP'+c$ and hence $M H'=L P''-Y$.
Using the definition of $H$ and $H''=P'M''-M'P''$ gives
$$
 P Y=H^2+bP'^2+cP',\qquad P M H''=-cP''-Y P'.
$$
The second equality uses the vanishing of third derivatives.
When $P'\ne0$, the first differentiated equation gives $H\ne0$
and $\deg H<\deg P'$. Consequently $\deg Y<\deg P$ if $Y\ne0$.
Degree comparison forces $H''=0$ and then $Y=0$. Now
$H^2+bP'^2+cP'=0$ forces $b=0$, $c\ne0$, $H\mid P'$ and
therefore $H\mid c$ by $MH=aPP'+c$. This contradicts
$\deg H<\deg P'$ since $H^2=-cP'$. Thus $P'=0$ and $MH=c$
forces $H=c=M'=0$.

## Where the lemma applies

The remaining arguments are on paper. Let $x,y,z$ be rational polynomials
of cube sum $T$, write $s=x+y$, $A=(x-y)/2$, and use valuations
with $v(3)=1$ in an algebraic closure of $\mathbb Q_3$. Consider any
shifted disc
$$
           T=\alpha(1+\rho U),\qquad \alpha\rho\ne0,\qquad
           r=v(\alpha),\quad h=v(\rho)>0.
$$
Use Gauss valuations after this substitution. Put $B=v(s)$ and
$D=v(A)$. Assume the leading polynomials $P,M$ of $s,A$ have degrees
$p,m$ with $m>p$. They count roots in the closed disc with multiplicities.
This is precisely the excess one would need to exclude to extend the
simultaneous-root argument to multiplicities. Put
$$
 L=1+2D+B,\quad V=1+r/3+B+\min(r/3,B),\quad
 W=3/2+3\min(r/3,B),\quad X=r+h.
$$
Suppose $L\le \min(V,W,X)$.

* If $L=X<\min(V,W)$, there can be no such disc.
* If $L=V<W$ and $B\le r/3$, necessarily $L<X$ and both $P,M$
  have zero derivatives. In particular $3\mid p,m$.
* When $L<\min(V,W,X)$, one has $3\mid m-p$.
* When $L=W<\min(V,X)$ and $B<r/3$, there can be no such disc.

Indeed choose constants $q^3=1/4$, $u^3=\alpha$ and set
$Z=z+qs-u$. The exact equation is
$$
 3s A^2+Z^3+3(u-qs)Z^2+3(u-qs)^2 Z
            -3q u s(u-qs)=\alpha\rho U .
$$
If $v(Z)<L/3$, the cube is uniquely lowest by $L\le W$.
Thus $v(Z)\ge L/3$. Scale to weight $L$ and reduce. The term in
$Z^2$ disappears, and the linear term in $Z$ can survive only if
$L=W$. Denote the reduction of $Z$ at weight $L/3$ by $R$, allowing
zero. In the first case one obtains $M^2P+tR^3=cU$ with $c\ne0$,
impossible by differentiation since $M$ would divide a nonzero constant.
In the second case the two cross terms in $-3qus(u-qs)$ supply a
nonzero multiple of $P^2$ and possibly a multiple of $P$. The lemma
applies. In the third case $2m+p=3\deg R$. In the last case
$M^2P+tR^3+bP^2R=0$ with $tb\ne0$. Dividing by $P^3$ gives a
rational map to the smooth elliptic curve $Y^2=-tX^3-bX$.
This is impossible by Lüroth's theorem since $M/P$ is nonconstant.

The simultaneous equality $L=W=V<X$ with $B=r/3-1/2$ requires
a different argument. Its reduction has an extra $P^2$ term. In
characteristic three the identity
$$
             M^2P=R^3-P^2R+P^2,\qquad
             P=U^2,\quad M=U^5+U,\quad R=U^4
$$
has $m>p$ and even the single root of $P$ is shared by $M$. This
identity tests only the indicated reduced shape. No lift to
characteristic zero follows.

## Local check

Lean checked all nine named statements in Dec28GRWronskian.lean.
The printed dependencies are subsets of propext, Classical.choice
and Quot.sound. These checks do not include the valuation argument
or a solution to the integer conjecture.
