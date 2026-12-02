# Three integral triples on one prime multiple in two hard residue classes

Let $n=3m$, where $m$ is odd and $m\equiv1$ or $-1\pmod9$. For any $M>0$ there are infinitely many positive primes $k\equiv1\pmod M$ with $k\nmid n$ such that **three pairwise inequivalent integer triples** represent $nk$ on one line parallel to the fixed direction $V=(1,1,-2)$. The proof uses the translated binary cubic prime theorem. The exact level $n$ enters through simultaneous local starting points. [Heath-Brown–Moroz, Theorem 2](https://ora.ox.ac.uk/objects/uuid%3Af9bbed32-c170-427e-b683-8fd72a426827/files/m98f5c889f0f41496bdbd5f3cfca2b711)

## Local integral triples at the exact level

Solve $u(u^2+2v^2)=m$. The first two triples are $(u-v,u,u+v)$ and $(u,u+v,u-v)$, with difference $vV$. The third parameter from the first point is $3u+v/2$, giving $(4u-v/2,4u+v/2,-5u)$. All three have cube sum $3u(u^2+2v^2)$. Their distinctness misses only finitely many lines in the $(u,v)$-plane. [Polynomial and residue identities](CyclicMidpointSix.lean)

At two, start with $v=0$ and the unit cube root of $m$. At three, $m\equiv\pm1\pmod9$ likewise gives a unit cube root. The derivative in $u$ is nonzero in each local field. Vary $v$ slightly and keep the exact level by the inverse function theorem. Taking $v$ sufficiently small keeps $u$ a unit, the three points distinct and $v$ even at two.

For $p\ge5$ dividing $m$, start modulo $p$ from $(u,v)=(0,1)$, where the derivative in $u$ is $2$. At $p\nmid m$, $u^3+2uv^2=mw^3$ is a smooth plane cubic. For $p\ge11$ Hasse's bound gives more than three rational projective points, hence an affine one. For five and seven the affine form represents every residue by enumeration. Each nonzero-level residue point is smooth in characteristic greater than three, by Euler's identity. Hensel lifting followed by a generic small perturbation gives primitive local starting vectors in the lattice of $(R,h)$ at every place, where $R=(u-v,u,u+v)$ and $h=v$. In particular, when $p\mid m$ the vector remains primitive since $v$ is a unit. At all primes the integrality of the third point follows for integral $(R,h)$ from
$$
 s=(R_1+R_2+4R_3)/2-h
$$
except possibly at two, where the imposed condition $R_1+R_2\equiv0\pmod2$ suffices.

## Prime specialization on the split quadric

The projective midpoint quadric in $[R:h]$ has nonzero discriminant of squareclass $3(1)(1)(-2)F(V)=36$. It contains a rational line by the displayed parametrization. It is a rational split quadric. Each of its rulings is parametrized by a rational projective line. The cyclic permutation pairs occupy one line. Use the other ruling so its line can be chosen separately near a given cyclic point at each of the finitely many prescribed primes.

There are finitely many rational points at its boundary $F(R)=0$. The first two roots project to Fermat flexes by exponent-three Fermat, and the line through $[V]$ and any such flex is the line through all three rational flexes. A repeated root there is impossible since that line meets the Fermat cubic transversely. The loci on which two of the three endpoints coincide or agree after a coordinate permutation are proper closed subsets. For instance the three collinear triples $(-2,0,0)$, $(-4,-2,4)$ and $(-1,1,-2)$ all have level $-8$ and are pairwise inequivalent. Only finitely many lines of the chosen ruling meet rational boundary points or lie in any one of these exceptional loci.

Let $S$ contain all prime divisors of $6nM$. At every $p\in S$ choose the local primitive starting vector above. Weak approximation on the parameter projective line gives one rational ruling line avoiding the geometric exceptions and passing sufficiently close to each desired local vector. A smooth ruling locally trivializes as $\mathbb P^1\times\mathbb P^1$, so this line has vectors as close as required to each prescribed representative, including scale. Its rational vector plane has saturated integral lattice of rank two. In lattice coordinates choose an integral primitive vector $B_0$ simultaneously close to the local choices. This follows by lifting the first coordinate as a nonzero integer and forcing the second to be one modulo every extra prime dividing the first. Complete $B_0$ to an integral lattice basis $B_0,B_1$.

For $K$ supported on $S$ and divisible by high enough powers at each of its primes, the binary cubic $G(U,W)=F(R(UB_0+KWB_1))/n$ has integral coefficients. On $U\equiv1,W\equiv0$ at the required finite precisions it is a unit at $S$ and is congruent to one modulo $M$. The third point stays integral at two. The form is irreducible because the line avoids all rational boundary points. At $p\notin S$ the saturated basis reduces to a rank-two plane; its projection to the first three vector coordinates is injective, since $[0:0:0:1]$ does not lie on the midpoint quadric when $p\nmid6$. The projected line cannot be contained in the smooth Fermat cubic. A nonzero degree-three form cannot vanish on all $p+1$ parameter directions. Thus the translated parameter lattice has no fixed prime divisor.

The cubic is odd homogeneous, so choose a positive real sector and apply the translated prime theorem, using a unimodular parameter change for its diagonal box. Avoiding the finitely many parameters giving coincident or equivalent points leaves infinitely many positive primes and proves the claim.

## Why four other hard classes fail on this direction

More generally fix a primitive direction with $F(V)=3g$ and $3\nmid g$ and assume $F(R)=3m$, $3\nmid m$. For three $3$-integral intersections, coordinates of $V$ have the same unit sign $\sigma\pmod3$ and coordinates of $R$ have sign $\epsilon\pmod3$, by the cubes modulo nine. The residual quadratic after division by three is $g t^2+A(V,R)t+A(R,V)$. Modulo three it is $gt^2$, so its two integral roots are multiples of three. Its constant term $A(R,V)$ is divisible by nine. Put $V_i=\sigma+3b_i$ and $R_i=\epsilon+3a_i$. Expansion gives
$$
 \sum a_i\equiv\sigma\epsilon(\sigma+\sum b_i)\pmod3,
 \qquad g\equiv\sigma+3\sum b_i\pmod9,
 \qquad m\equiv\epsilon(3+\sigma g)\pmod9.
$$
For $V=(1,1,-2)$ and also for every trace-zero primitive $V$ with $3\parallel F(V)$, this forces $m\equiv\pm1\pmod9$. Indeed for trace zero $g=-V_1V_2(V_1+V_2)\equiv-2\sigma\pmod9$. For a trace-zero primitive $V$ with $9\mid F(V)$ precisely two entries are units, so $A(V,R)\equiv2\epsilon\ne0\pmod3$. The residual-root sum cannot then be integral. Thus no primitive trace-zero direction has three integral intersections at the exact hard level when $m\equiv\pm2,\pm4\pmod9$. The two-integral-endpoint method has no such restriction.
