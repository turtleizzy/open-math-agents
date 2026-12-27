# The denominators of rational twists of an integral representation

For a noncube signed integer $n$, each integral solution of $x^3+y^3+z^3=n$ has a cyclic ordering for which **infinitely many distinct rational twists** realize that solution, with all their reduced denominators dividing the same positive integer $d$ satisfying
\[
 d\mid |n|,\qquad d^3\le |n|.
\]
Zero and one are excluded as twist values. More precisely, if $S=x+y+z$, the three cyclic denominator bounds multiply to a divisor of $\gcd(n,S^3)$. There is also a local restriction on the twist, strong enough to miss some individual representations in every ordering if one prescribes the twist in advance.

[The Lean theorem](Dec27IDMenu.lean) ThreeCubesResearch.ID.Twist.Inverse.bounded_lift states the resulting equivalence to the original three-cubes predicate for every noncube. It puts a bound on the denominator of the twist, with no restriction on its numerator. Finding the required integral outputs for arbitrary admissible noncubes remains open.

## The twist and the inverse formulas

Write $U=x+y$, $B=y+z$, $C=x+z$, so that $S^3=n+3UBC$. For a rational parameter $k$ and rational $p,\ell,r$ let
\[
 \begin{aligned}
 D_0 &= r^2+n\ell,\qquad S=\frac{n(r+\ell^2)}{D_0},\qquad t=\frac{n-\ell r}{D_0},\\
 U &= \frac{3k p^2n}{D_0},\qquad B=\frac{\ell S-r}{3p},
 \qquad C=\frac{\ell S+r-nt}{3k p}.
 \end{aligned}
\]
The construction requires $k p D_0\ne 0$. It gives the identity $S^3=n+3UBC$, and $U+B+C=2S$ is equivalent to
\[
 n\big(9k^2p^3-6kp(r+\ell^2)+(1+k)\ell^3+3\ell r-n\big)+(1-k)r^3=0.
\]
When the latter holds the outputs $S-B,S-C,S-U$ are a rational solution. The [Lean predicate](Dec27IDTwistResidue.lean) Image $n\,x\,y\,z\,k\,a$ allows a nonzero scale $a$, using level $na^3$ and requiring outputs $ax,ay,az$. The denominator theorem uses $a=1$. [Twist equations](Dec27IDTwist.lean)

Now fix a representation with $nUBC\ne0$. Given a rational $\tau$, put
\[
 h=1-S\tau,\qquad \nu=h^3+n\tau^3,\qquad D=n\tau^2-Sh^2.
\]
If $\nu D\ne0$, use
\[
 \begin{aligned}
 k&=3UB^2\nu/n,&
 p&=n/(3BD),&
 \ell&=n\tau/D,& r&=-nh/D,\\
 D_0&=n^2\nu/D^2,& t&=(n\tau+S^2h)/n .
 \end{aligned}
\]
These formulas recover the given representation exactly. For example $\ell S-r=n/D$ and $\ell S+r-nt=(S^3-n)\nu/D$. The common term $\nu$ is the norm of $1+(\theta-S)\tau$ in the algebra $\theta^3=n$. [Inverse calculations](Dec27IDInverse.lean)

## A progression of parameters

Let $g=\gcd(n,S^3)>0$, $N=n/g$, $R=S^3/g$. Choose integers $a,b$ with $na+S^3b=g$. For every $m\in\mathbb Z$, let
\[
 \tau=\frac{S^2b+nm}{g}.
\]
Then $h=N(a-Sm)$ and
\[
 J=\frac{g\nu}{n}
 = N^2(a-Sm)^3 + R^2 b^3 +3SRNm b^2+3S^2N^2m^2 b+gN^3m^3
\]
is integral. This also works at $S=0$. Since $n-S^3=-3UBC\ne0$, the polynomials $\nu$ and $D$ have degrees three and two. Each prescribed rational $k$ excludes at most three values of $\tau$. Infinitely many distinct twists remain after discarding $\nu D=0$, $k=1$ and any additional finite list. [Progression and finite fibers](Dec27IDMove.lean)

## Why the three bounds multiply to a divisor of $g$

The cyclic twists are
\[
 k_1=\frac{A_1 J}{g},\qquad k_2=\frac{A_2 J}{g},\qquad k_3=\frac{A_3 J}{g},\qquad
 (A_1,A_2,A_3)=(3UB^2,3BC^2,3CU^2).
\]
Equivalently they are $W B/C,W C/U,W U/B$, where $W=(S^3-n)J/g$ is integral. The reduced denominator of $k_i$ divides
\[
 d_i=\frac{g}{\gcd(g,A_i)}.
\]
Because $g\mid 3UBC$, it divides every pair product $A_iA_j$ for $i\ne j$, and $g^2$ divides $A_1A_2A_3$. Expressing each $\gcd(g,A_i)$ as a Bézout combination and multiplying, every term is divisible by $g^2$. Thus $d_1d_2d_3\mid g$ and $\min_i d_i^3\le g$. These bounds do not depend on $m$. For noncube $n$, all required nonvanishing conditions $nUBC\ne0$ hold automatically. [Product lemma](Dec27IDDenProduct.lean) · [Cyclic product and equivalence](Dec27IDMenu.lean)

## Residues of a prescribed twist

Let $P\ne3$ be prime and suppose $v_P(n)$ is nonzero modulo three. Suppose a representation is in Image at some nonzero rational scale and the twist satisfies
\[
                   d k=c-n w^3,\qquad c,d\in\mathbb Z,\quad P\nmid d,\quad w\in\mathbb Q.
\]
Then
\[
                     P\mid UBC(dB-cC).
\]
In particular for $P$-integral $k=c/d$ and $P\nmid UBC$, the twist must reduce to $B/C$.

To see this, the formula for $B$ gives, with $q=\ell/p$,
\[
 U\big((S q-3B)^3-n q^3\big)+9n B k=0,
\]
an equation homogeneous under the allowed scale. Write $q=L/A$ in lowest terms. Put $Z=SL-3BA$ and $G=d U L^3-9 Bc A^3$. Then
\[
 n G = d U Z^3 +9 B n^2(-w A)^3 .
\]
Suppose $P\nmid UBC$. For $\delta=v_P(n)$, the nonzero right-hand terms have valuations congruent to $0$ and $2\delta\bmod3$, respectively. Neither can be the valuation of the left side if $P\nmid G$. Hence $P\mid G$. Also $P\mid Z$, since otherwise $nG-d U Z^3$ would be a unit at $P$. [Valuation lemma](Dec27IDValuation.lean)

Modulo $P$ we have $S^3=3UBC\ne0$, so $SL=3BA$ and primitivity give $A\ne0$ there. Multiply $G$ by $S^3$ and reduce to get $27UB^2 A^3(dB-cC)=0$. [Residue calculation](Dec27IDPhase.lean)

For the earlier [single-field norm twist](Dec27IDTwist.md), $k=1-na^3$, the condition is $P\mid UBC(x-y)$. Thus two coordinates have equal squares modulo $P$. If two is a noncube modulo $P$, an opposite pair is forced. The family $(1,-2,7t)$ of level $(7t)^3-7$ lies outside that twist for every rational scale and every ordering, since the level has valuation one at seven and the three coordinate squares are distinct modulo seven. [Lean statements and checked example](Dec27IDTwistResidue.lean)
