# Rational torsion gives an integral triple on a sum plane

Let $n,S$ be integers with $S\equiv n\pmod3$, and put $K=(S^3-n)/3$. Assume $K(8S^3-27K)\ne0$, so the sum plane is smooth. Choose one of its three rational points at infinity as origin. **Every rational torsion point away from the three boundary points gives an integral triple of target $n$.**

Indeed the pair sums $A,B,C$ satisfy $A+B+C=2S$ and $ABC=K$. Put $u=-BC$, $v=Bu$. Then
$$
 v^2-2Suv-Kv=u^3.
$$
The inverse on $u\ne0$ is $A=-K/u$, $B=v/u$, $C=2S-A-B$. Thus the boundary is the subgroup $O,(0,0),(0,K)$ of order three; the tangent $v=0$ at $(0,0)$ has triple contact. A cyclic permutation of $A,B,C$ is a translation by a generator of this subgroup. It acts freely on the smooth cubic: an affine fixed point would have $A=B=C$ and make $8S^3=27K$, and it cycles the three points at infinity. A projective order-three automorphism of an elliptic curve with a nontrivial linear part has a geometric fixed point, by surjectivity of the corresponding nonzero endomorphism $1-\alpha$. In particular, cyclically permuting a rational torsion point keeps it torsion. [Pair-sum model and its boundary isogeny](sum_plane_composition.md)

On an integral Weierstrass equation a point with nonintegral $u$ belongs to the formal kernel, with $v_p(u)=-2e$, $v_p(v)=-3e$ for an integer $e\ge1$. Over $\mathbb Q_p$ the kernel is torsion-free for odd $p$ by the formal logarithm. Its torsion is 2-primary at 2. Any 2-torsion in the kernel would satisfy $2v=2Su+K$, impossible since the left valuation is $1-3e$ and the right valuation is at least $\min(1-2e,0)$. A nontrivial finite 2-primary group contains an element of order two. Thus all three pair products $AB,BC,CA$ are integers. For example $A$ is a rational root of $T^2-2ST+(AB+AC)$, hence an integer, and the same holds cyclically. Subtracting each from $S$ recovers the three integer coordinates. [Silverman, The Arithmetic of Elliptic Curves, IV.6.4 and VII.2–3](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=210) · [Lean algebraic transfer](TotalSumTorsionIdentity.lean)

By Mazur's classification, a rational torsion subgroup strictly larger than the prescribed order-three subgroup contains a rational point of order two or nine. A point of order two has $2v=2Su+K$, which in the pair variables is $2B=2S-A=B+C$. Hence this case gives a symmetric triple. Conversely any symmetric affine triple on a smooth sum plane gives a point of order two after a cyclic permutation. The case $K=0$ gives $(S,0,0)$ and the case $8S^3=27K$ gives $(S/3,S/3,S/3)$.

## Complete list from order nine

For relatively prime integers $a,b$ put
$$
 L=a^3-3a^2b+b^3,\qquad D=2ab(a-b),\qquad N=L^3-3D^3 .
$$
The targets from a smooth integral sum plane with rational nine-torsion are exactly $k^3N$, with $k\in\mathbb Z\setminus\{0\}$ and $ab(a-b)\ne0$. The three coordinates for $N$ are
$$
 -a^3+a^2b-2ab^2+b^3,\quad
 a^3-3a^2b+2ab^2-b^3,\quad
 a^3-a^2b+b^3.
$$
Their sum is $L$. Their cubes sum to $N$ by a ring identity. The three pair sums, in the corresponding complementary order, are $2a(a-b)^2,2(b-a)b^2,-2a^2b$. The triple is primitive: $L$ is odd for each possible parity pair and is prime to $ab(a-b)$ by reducing successively at a prime dividing $a,b,a-b$. Thus $\gcd(L,D)=1$. A common prime divisor of the coordinates would divide $L$ and all the pair sums, hence $D$.

For completeness start from a chosen point $P$ of order nine with $3P$ the prescribed generator (replace $P$ by $-P$ if needed). Kubert's normal form is
$$
 Y^2+(1-c)XY-b'Y=X^3-b'X^2,\qquad
 c=t^2(t-1),\quad b'=c(t^2-t+1).
$$
Here $P=(0,0)$, $2P=(b',b'c)$ and $3P=(c,b'-c)$. The tangent slope at $3P$ is $t^2-1$. Substituting $X=u+c$, $Y=v+(t^2-1)u+b'-c$ gives exactly
$$
 v^2-(t^3-3t^2+1)uv-(t(t-1))^3v=u^3 .
$$
The coordinate change is checked symbolically in Lean. Any isomorphism between two such Weierstrass equations preserving the origin, the marked flex $(0,0)$ and its tangent $v=0$ is just a scaling of weights two and three, by the general Weierstrass change of variables. Writing $t=a/b$ in lowest terms therefore gives $S=qL$, $K=(qD)^3$ for some rational $q$. Since $S,K$ are integers, both $qL$ and $qD$ are integers. Their coprimality forces $q\in\mathbb Z$. Conversely these parameters give Kubert's smooth curve; $D\ne0$ and $8L^3=27D^3$ is impossible since $L$ is odd and $4\mid D$. [Kubert, Universal Bounds on the Torsion of Elliptic Curves](https://doi.org/10.1112/plms/s3-33.2.193)

For primitive parameters $N$ is odd and $N\bmod9\in\{1,3,6,8\}$. If $3\nmid D$, then $a,b$ are opposite nonzero residues modulo 3, making $3\mid L$. If $3\mid D$, then $L$ is a unit at 3.

The order-nine family supplies infinitely many cube classes that admit no rational symmetric triple. It suffices to take $b=1$, $a\equiv2\pmod {73^2}$. Then $N(a,1)\equiv-219\pmod {73^2}$, so $v_{73}(N)=1$. The equation $2x^3+y^3=0\bmod73$ has only its zero pair. Any nonzero value of this binary form over $\mathbb Q_{73}$ consequently has valuation divisible by three, after dividing out the common power of 73 from $x,y$. Thus the fixed sum-plane torsion yields actual integer triples even where the diagonal binary cubic has a local obstruction. At $a=2$ the triple is $(-7,-1,5)$ and the target is $-219$. [Kernel-checked family, 73-adic table and example](TotalSumTorsionIdentity.lean)

To see that the cube classes on this progression are infinite, $N(t,1)$ is squarefree. The numerator and denominator of $R(t)=(t^3-3t^2+1)/(t(t-1))$ are coprime; the numerator of $R'$ is $(t^2-t+1)^2$. At each critical point $R^3=27$, whereas a zero of $N$ requires $R^3=24$. Thus $N(2+73^2t,1)$ is a nonconstant separable integral polynomial. Schur's elementary theorem gives infinitely many prime divisors of its values. Discard its finitely many discriminant and leading-coefficient primes. At any remaining prime divisor a simple root modulo that prime can be lifted to a residue where the valuation of the value is exactly one. Successively avoid primes appearing in the finitely many earlier nonzero values; the resulting cube classes are all different.

These results give a sufficient criterion that can be checked on an individual integer sum plane. The local progression and the two convergent spectral ranges do not by themselves provide that torsion, and the complete order-nine description excludes, for example, every even cube-free target.
