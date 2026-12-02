# The smallest residue boxes in prime cancellation

Write $F(x,y,z)=x^3+y^3+z^3$. Suppose $F(X,Y,Z)=p^3m$ with $p>3$ prime. Choose any integers $a,b,c$ and write $(X,Y,Z)=p(a,b,c)+(r,s,t)$. If
\[
 |r|^3+|s|^3+|t|^3<p,\qquad
 \max(|X+Y|,|X+Z|,|Y+Z|)<p^3 ,
\]
then $m$ is a sum of three integer cubes. One sufficient height bound is $2\max(|X|,|Y|,|Z|)<p^3$. The residue test is invariant under independent choices of representatives in the sense that one may use any triple satisfying it.

Indeed $F(r,s,t)\equiv0\bmod p$ and the first strict inequality forces $F(r,s,t)=0$ in the integers. Fermat's theorem for exponent three makes one of the residual coordinates zero and the other two opposite. Permute so that $p\mid Z$ and $p\mid X+Y$. If $p\mid X$, the three coordinates can be divided by $p$. Otherwise $X^2-XY+Y^2\equiv3X^2\bmod p$ is a unit. Since $p^3\mid X^3+Y^3$, this gives $p^3\mid X+Y$. The second inequality now forces $X+Y=0$ and $m=(Z/p)^3$. [Kernel-checked criterion](ResidueCubeGap.lean)

## An obstruction to local equidistribution in shrinking boxes

The first step works for every integer modulus $d$. Whenever $F(X,Y,Z)$ is divisible by $d$, every choice of representatives $(r,s,t)\equiv(X,Y,Z)\bmod d$ with all three entries nonzero satisfies $|r|^3+|s|^3+|t|^3\ge |d|$. In particular, any numerator triple from the squarefree pencil, each of whose entries is individually coprime to every prime $p\mid D$, avoids the entire cube $\max(|r|,|s|,|t|)\le R$ when $3R^3<p$. This hole holds for an arbitrarily large numerator height. For prime $p$ and integer $0\le R$ with $3R^3<p$ and $2R<p$, the total number of solutions of $F(r,s,t)\equiv0\bmod p$ in this cube is exactly $6R+1$. Apart from zero, they are the three placements of zero and the $2R$ signed choices of the first nonzero coordinate. The number with three nonzero coordinates is zero.

For comparison, if $H=\max(1,|a|,|b|,|c|)$ and $R=\max(|r|,|s|,|t|)$, direct expansion gives
\[
 |m-F(a,b,c)|\le 9H^2R/p+9HR^2/p^2+3R^3/p^3 .
\]
For example $R\le p/(32H^2)$ forces equality by integrality. If $H\ge p^{1/3}$, the entire box certified by this coordinatewise Taylor estimate lies inside the preceding hole for individually reduced witnesses. At a twist $m=q^3n$ in a fixed bounded real patch away from zero on the $n$-surface, $H$ is comparable to $q$ for large $q$. Thus $q\gg_n p^{1/3}$ prevents this particular isotropic rounding argument. To have room above the gap one needs, up to constants for the patch, $q\ll_n p^{1/3}$, or $p\gg_n D^{3/4}$ when $D=pq$. The squarefree sieve's bound of 41 prime factors in $q$ gives no such inequality. Different witnesses could have a coordinate divisible by $p$, and tangential cancellation could make the Taylor bound smaller. [Squarefree sieve window](quantitative_squarefree_cancellation.md)

A fixed affine tangent plane imposes a further restriction at large real height. Let $L(\mathbf x)=k$ be its integer equation and suppose the plane cubic is geometrically irreducible with irreducible binary cubic denominator and a nonsingular rational parametrization away from its singular point. The pencil and a numerator have nonzero homogeneous resultant. If $\|\mathbf x-\mathbf a\|_\infty\le1/(32H^2)$ for an integral $\mathbf a$ of height $H$ and $F(\mathbf x)=n$, then the Taylor estimate gives $F(\mathbf a)=n$, and for all sufficiently large $H$, integrality gives $L(\mathbf a)=k$. The plane section has only finitely many such integral points. In primitive parameter coordinates, integrality means that the binary denominator divides all numerator values. The two homogeneous resultant Bézout identities in the two charts bound this denominator by a fixed nonzero integer: it divides a fixed multiple of both $u^e$ and $v^e$ at coprime $(u,v)$. Each possible nonzero denominator value gives a cubic Thue equation with finitely many solutions. The one singular plane point adds at most one exception. Thus any finite family of these tangent planes eventually avoids the rounding ball at all integral centers of unbounded height, even for a target represented elsewhere. This last finiteness uses Thue's theorem outside Lean. [Tangent resultant computation](prime_tangent_cancellation.md) · [Thue's original paper](https://geodesic.mathdoc.fr/item/JRAM_1909__135_149305/)
