# Rigidity and the converse problem in balanced ternary

Write $F(x,y,z)=x^3+y^3+z^3$. A balanced ternary row is a triple $T_j=(x_j,y_j,z_j)$ with
$$
       2\|T_j\|_\infty<3^j,\qquad T_{j+1}=T_j+3^j v_j,\qquad v_j\in\{-1,0,1\}^3 .
$$
All the results below were checked in Lean in the namespace `ThreeCubesResearch.XS.Tri`. A single coordinate is a [Ternary](Dec28XSTriLimit.lean). The test at level $j$ and surplus $R$ is $3^{j+R}\mid F(T_j)-n$. The proposition [Strong $n$ $J$ $R$](Dec28XSTriScalar.lean) means there exists such a row passing that test at every $j\ge J$.

## Eventual exactness

If for every $R$ one and the same row passes all sufficiently late tests, then $F(T_j)=n$ for every sufficiently large $j$. This is [eventual_exact](Dec28XSTriRigid.lean). The converse follows by taking ordinary centered ternary truncations of an integer solution. The possible delay before exactness is uniform over all rows after fixing any schedule $R(j)$ tending to infinity and a common starting depth, in the sense of an exact hit in some finite initial window. This is [finite_forced](Dec28XSTriFinite.lean), obtained by compactness.

The row has a limit $(X,Y,Z)$ over $\mathbb Z_3$ on the cubic level. As in [dyadic recovery](Dec28XSRecovery.md), the finite set of digit choices forces every sufficiently late digit to be exactly orthogonal to $(X^2,Y^2,Z^2)$. Here the centered representative is unique, so equal or opposite limits have equal or opposite digit sequences. An opposite pair cancels identically, and the remaining entry becomes constant. Otherwise a nonzero late change must use all three coordinates. Indeed one moving coordinate alone would force a zero limit and hence stationary digits. For two moving coordinates the squares must coincide or sum to zero. The second alternative forces both limits zero by reduction modulo three after dividing out their common valuation. The first would force equal limits and opposite nonzero steps, or an opposite pair.

Any two nonparallel full sign vectors would force one square zero by adding or subtracting the two tangent equations. Thus all changes follow a single line, or all entries have become fixed. On the line $U+tv$, the cubic in $t$ has a repeated root. Its leading coefficient $f=F(v)$ is nonzero of absolute value at most three. The [repeated-root calculation](Dec28XSArithmetic.lean) gives a rational root with the square of its reduced denominator dividing $f$. The root is therefore integral. Centering makes the prefixes equal to the ordinary integers eventually.

## The class $-6\bmod27$

Assume $n\equiv-6\bmod27$ and $J,r\ge2$. The following three alternatives, taken together, are equivalent to $\mathrm{Strong}(n,J,r+1)$ by [finite_class](Dec28XSTriFiniteClass.lean). All entries $a,b,c$ in a triple below satisfy $2|a|,2|b|,2|c|<3^J$.

1. $F(a,b,c)=n$.
2. $a-b=3^d u$ with $r\le d<J$, $3\nmid u(a+b)$ and $3^{J+d+1}\mid n-F(a,b,c)$.
3. $b=a$, $3\nmid a$ and $n=2a^3+c^3+3^{2d+1}v$ with $d\ge\max(J,r)$ and $v\equiv2a\bmod3$.

The role of the class can be seen directly from the first two digits. All three entries are $1\bmod3$ and their sum is $0\bmod9$, because $x^3\equiv3x-2\bmod27$ for $x\equiv1\bmod3$. Exactly one pair agrees modulo nine. Reorder so it is the first two. At every step the derivative congruence modulo nine gives $v_{j,1}+v_{j,2}+4v_{j,3}\equiv0\bmod9$. The digit bounds force $v_{j,3}=0$ and $v_{j,2}=-v_{j,1}$. For a nonzero exchange with first step $e$,
$$
 F(x+3^j e,y-3^j e,z)-F(x,y,z)
 =3^{j+1}e(x+y)(x-y+3^j e).
$$
Thus $3^r\mid x-y+3^j e$. When $j<r$ this is impossible by strict centering. Every active exchange therefore has $j\ge r$ and $x\equiv y\bmod3^r$. See [motion](Dec28XSTriMotion.lean) and [frozen](Dec28XSTriExchange.lean).

For a nonstationary row put $M=\max(J,r)$. Its initial pair $a,b$ agrees modulo $3^r$, and
$$
             n=(a+3^M t)^3+(b-3^M t)^3+c^3,\qquad t\in\mathbb Z_3.
$$
Conversely this equation gives a valid row by truncating $t$ and using opposite signs. Since $M\ge J$, neither coordinate ever leaves its centered interval. This is [paired_iff](Dec28XSTriPairTail.lean). For $a\ne b$ the equation after removing $3^{J+d+1}$ has unit derivative modulo three and is solvable by Hensel lifting. For $a=b$ it reduces to a square residual. Removing the valuation of $t$ gives the third alternative, and Hensel lifting gives the converse. The [regular and critical branches](Dec28XSTriRegular.lean) work for every target satisfying their respective conditions.

If $J=r$, the second alternative is impossible. In any nonstationary row $a=b$, $a\equiv1\bmod3$ and $2a+c\equiv0\bmod9$. There are at most $3^{r-1}3^{r-2}$ centered pairs, each fixing $n\bmod3^{2r+1}$. There are $3^{2r-2}$ eligible targets in the class $-6\bmod27$ in each period. Consequently [missing](Dec28XSTriObstruction.lean) gives an excluded target in every interval of length $3^{2r+1}$. Taking the interval high enough to rule out small exact triples proves [absent](Dec28XSTriObstruction.lean). This is a bound on uniform starting depths. It provides no counterexample to the three-cubes conjecture.

## The entire class $3\bmod9$

The [finite window theorem](Dec28XSTriThreshold.lean) takes $n\equiv3\bmod9$, $2\le J$, $2|n|<3^{3J}$ and requires only the tests for $J\le j\le r$ with surplus $r+1$. If $n\not\equiv12\bmod27$ and $3J\le2r+1$, equality holds already at $J$. For every $n\equiv3\bmod9$, the condition $9J\le5r+4$ gives an exact hit somewhere in the window.

Modulo three every digit change is zero, a pair exchange, or a common shift. Exchanges before $r$ are impossible by the same factorization. A common shift of size $t=\pm3^j$, $j<r$, requires
$$
             D+tS+t^2\equiv0\bmod3^r,\qquad D=x^2+y^2+z^2,\quad S=x+y+z.
$$
It follows that $D\equiv0\bmod9$, hence $S\equiv6\bmod9$ and $n\equiv12\bmod27$. If another common shift of size $u=\pm3^i$ occurred next with $j<i<r$, subtracting its equation from the first, up to sign, gives $(t+u)(S+2t+u)$. This has exact valuation $j+1<r$, a contradiction. See [no_second](Dec28XSTriCommon.lean).

Put $K=\max(J,3J-r-1)$. The bound $9J\le5r+4$ gives $K\le r$ and $3K\le2r+1$. With no change before $K$ the prefix at $J$ has precision $K+r+1\ge3J$, forcing equality by the height bound. If a change occurs at $j<K$, the new prefix persists through $r$ with precision $2r+1\ge3(j+1)$, forcing equality there. Outside $12\bmod27$ all steps before $r$ vanish, giving the stronger initial condition above. In that same range of residue classes any full fixed-surplus row, for arbitrary $J,r\ge2$, forces either a small exact triple or the short binary congruence
$$
   4n\equiv s^3+4z^3\bmod3^{2r+1},\qquad |s|<3^J,\quad 2|z|<3^J .
$$
This follows from the first active exchange by summing the exchanged pair. All statements have signed counterparts by negation.
