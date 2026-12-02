# Counting primitive parameters at a large prime divisor of a binary cubic

Let $F(U,V)=aU^3+bU^2V+cUV^2+dV^3$, where $a,b,c,d$ are integers, $a\ne0$, and $F(T,1)$ is irreducible over the rationals. Write $C=|a|+|b|+|c|+|d|$. At a prime $p$, fix an affine root $r$ of $F(T,1)$ modulo $p$. The estimates for one root require no assumption on the discriminant or the constant coefficient.

## Exact count in translated squares

For integers $i,j$ and a nonnegative integer $W$, let $N(s;i,j,W)$ count integer pairs in $[i,i+W)\times[j,j+W)$ with $x-ry=s\pmod p$. There is an integer $R$ depending on $F,p,r$, with $R^3\le 8Cp^2$, such that simultaneously for every $i,j,W,s$

$$
  \max(W-2R,0)^2\le pN(s;i,j,W)\le(W+2R)^2.
$$

The Lean theorem is **SquarefreeCubicSlopeLattices.slope_count**.

To construct $R$, apply the pigeonhole principle to the $(\lfloor\sqrt p\rfloor+1)^2$ pairs in the square with coordinates from zero to $\lfloor\sqrt p\rfloor$, mapping them to $x-ry\pmod p$. Divide the difference of a coincident pair by its coordinate gcd, which is less than $p$. This gives a primitive lattice vector $(u,v)$ of sup norm $0<H\le\sqrt p$. Then $p\mid F(u,v)$, and irreducibility gives $F(u,v)\ne0$. For $v=0$, this follows from $a\ne0$. Consequently $p\le CH^3$.

For a coset $s$, choose $k\equiv-vs\pmod p$, $0\le k<p$. By Bézout there are integer solutions to $uy-vx=k$. If $|u|=H$, translating along $(u,v)$ puts $x$ in $[0,H)$, and the equation gives $H|y|\le H^2+|k|$. If $|v|=H$, exchange the coordinates. The primitivity and slope conditions give $v\not\equiv0\pmod p$, so the resulting vector belongs to the desired coset. We may take $R=H+\lfloor p/H\rfloor\le 2p/H$.

Choose a representative $t(c)$ of each coset with sup norm at most $R$. For the upper bound send the pair $(c,z)$, with $z$ in the counted fiber, to $z+t(c)$ in the expanded square. Its residue determines $c$, so the map is injective. Conversely, send an integer point $w$ in the square contracted by $R$ on each edge to $(e,w-t(e))$ with $e=w_1-rw_2-s$. This is an injection into the product of the $p$ cosets with the counted fiber.

## Sieve moduli and the good-slope alternative

Fix an integer $K>0$. The theorem **short_or_cover** either supplies a primitive witness $(u,v)$ of height below $K$, with $v$ nonzero modulo $p$, or certifies bounded representatives in every coset with radius $R=2\\lfloor p/K\\rfloor$. Indeed, for the vector obtained by pigeonhole we have $H^2\\le p$, hence $H+\\lfloor p/H\\rfloor\\le2\\lfloor p/H\\rfloor$. This gives the good-slope bound whenever $H\\ge K$. On the other branch the vector uniquely determines $r$ modulo $p$, and a cubic root implies $p\\mid F(u,v)$.

For a modulus $m$ coprime to $p$ and a finite set $S$ of pairs of coordinate classes mod $m$, let $A$ count points in the original translated square of width $W$ whose coordinate reductions belong to $S$ and whose slope residue equals a prescribed $s$. For good cosets of radius $R$, Lean's **progression_union_count** yields

$$
 |S|\\max(0,W-2m(R+1))^2\\le p m^2 A\\le |S|(W+2m(R+1))^2 .
$$

The simultaneous map to $(\\mathbb Z/m)^2\\times\\mathbb Z/p$ admits representatives of sup norm at most $m(R+1)$ by lifting the first two classes by $a_0+m i,b_0+m j$ and solving the remaining slope condition for $(i,j)$. Summing disjoint fibers gives the stated count for $S$. The modulus $m$ can vary with the prime. In particular, if $m(R+1)=o(W)$, the relative discrepancy is $O(m(R+1)/W)$ independently of $|S|$.

For a finite set of prime-root labels with $Q\\le p$ and $2\\lfloor p/(T+1)\\rfloor\\le R$, assume $C T^3<Q^2$. The companion module **SquarefreeCubicSlopeExceptional** counts the labels that fail to have a cover at radius $R$. Their number is at most $(2T+1)^2$, their total reciprocal mass is at most $(2T+1)^2/Q$, and their total primitive count in $[X,2X)^2$ is at most $(2T+1)^2(8X^2/Q+1)$. Here a short witness yields a nonzero cubic value of absolute size below $Q^2$. Two distinct primes in the range cannot divide it, and the witness determines its slope at its unique prime. The module composes this injection with **HBMTranslatedShortLines.count_short**.

## Fixed progressions and primitive pairs

Fix $m\ge1$ and a pair of classes $(a_0,b_0)\pmod m$ with $\gcd(a_0,b_0,m)=1$. Take $p\nmid m$ and $X\ge1$. On the progression $x=a_0+mi,\ y=b_0+mj$, the condition $x=ry\pmod p$ becomes $i-rj=(rb_0-a_0)/m\pmod p$. Lean checks this identity in **affine_fiber**. The inverse image of $[X,2X)^2$ is a rectangle of integer side lengths between $\lfloor X/m\rfloor$ and $\lceil X/m\rceil$. Holding its lower-left corner fixed sandwiches it between squares of those side lengths. Thus

$$
 N_{m,r} = \frac{X^2}{m^2p}+
 O_{F,m}\!\left(\frac{X(p^{2/3}+1)+(p^{2/3}+1)^2}{p}\right).
$$

This holds uniformly in the root and in the coordinate classes.

Suppose $p>2X$. For fixed $B\ge 2$, remove all points with a common prime divisor at most $B$ by finite inclusion and exclusion. Common factors at primes of $m$ are impossible. For a squarefree divisor $h$ of the product of the remaining primes up to $B$, imposing $h\mid x,y$ leaves a single pair of classes modulo $mh$. In the range $p>\max(2X,B)$ its contribution has main term $X^2/((mh)^2p)$. The resulting main term acquires the factor $\prod_{\ell\le B,\ell\nmid m}(1-\ell^{-2})$, with the product over primes. The finite number of errors is $o_{F,m,B}(X^2/p)$ uniformly whenever $p^{2/3}=o(X)$.

For the remaining error, let $g=\gcd(x,y)>B$. Since $x,y<2X<p$, we have $g<p$. The pair $(u,v)=(x/g,y/g)$ is primitive, has the same slope, and lies in $[H_g,2H_g)^2$, where $H_g=\lceil X/g\rceil$. The determinant spacing bound **SquarefreeCubicSpacing.count_class** gives at most $1+8H_g^2/p$ such pairs in that layer. Also $g^3p\le 8CX^3$, by applying $p\le C\max(u,v)^3$ and multiplying by $g^3$. For every occupied layer $g<2X$, so $H_g\le X/g+1\le 3X/g$. Summing over $g>B$, using $\sum_{g>B}g^{-2}\le 1/B$, gives a loss of at most

$$
 (8C)^{1/3}Xp^{-1/3}+72X^2/(pB).
$$

Lean checks the finite layer estimates in **gcd_layer_count** and **gcd_layer_cutoff**. The theorem **gcd_tail_count** combines them and performs the reciprocal-square summation: for an integer $G\le2X$ such that $8CX^3<(G+1)^3p$, it bounds the discarded count by $G+\lfloor\lfloor72X^2/p\rfloor/B\rfloor$. One may take $G=\lfloor(8C)^{1/3}Xp^{-1/3}\rfloor$ as soon as $p>C$.

In particular the primitive count is

$$
 (1+o_{F,m}(1))\frac{X^2}{m^2p}
 \prod_{\ell\nmid m}(1-\ell^{-2})
$$

uniformly for $2X<p\le X^{6/5}$, including the narrower interval $X^{21/20}\le p\le X^{6/5}$ for large $X$. First fix $B$, take the uniform limit in $X$, and then let $B$ tend to infinity. This limiting argument is a mathematical consequence of the displayed finite estimates.

For a primitive pair, a prime $p>X^{21/20}$ dividing $F(x,y)$ leaves every distinct prime factor bounded by $8CX^{39/20}$. The same bound applies to an additional occurrence of $p$. When $p\le X^{6/5}$, the largest factor, including $p$ itself, satisfies this bound for $X\ge1$. Each pair is counted for at most two primes in this interval for all sufficiently large $X$, since their triple product would exceed $8CX^3$. At a given prime, the slope is unique because $y<p$ and $y>0$. Obtaining a positive frequency requires an estimate for the sum of the numbers of modular roots divided by $p$ over this interval. The lattice estimates treat each root separately.

More generally, fix $0<\epsilon<1/4$ and take the anchor interval from $X^{3/2-2\epsilon}$ to $X^{3/2-\epsilon}$. The ratio $p^{2/3}/X$ tends uniformly to zero. All prime factors of the anchored form values are then at most $8C X^{3/2+2\epsilon}$.
