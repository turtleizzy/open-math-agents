# Prime directions on the full integer lattice of a line

Take the Richmond point $P/d$ at target $n$, with $d=3(9n^2-3n+1)$. A line through this point and an integral point has a primitive integral direction $V$. For an integral origin $O$ on the line one can write $P=dO+eV$ with $\gcd(d,e)=1$. Allowing all such numerators $e$ gives a less restrictive sufficient test for the original conjecture. The global square remains open in general. [Exact Lean statement](ProjectivePrimeDirections.lean) · [Richmond point](richmond_prime_square_criterion.md)

Write $F(X)=\sum X_i^3$, $A(X,Y)=\sum X_i^2Y_i$. Dividing by the primitive old linear factor over the integers gives
$$
 F(O+sV)-n=(ds-e)(Ls^2+Ms+N),\quad
 dL=F(V),\quad dM=3A(V,O)+eL,\quad dN=3A(O,V)+eM.
$$
The constant equation is $eN=n-F(O)$. If $(L,M,N)=g(q,m,k)$ and $q$ is prime, a square $m^2-4qk$ gives an integer root and integer triple on the original cubic. The factorization holds for every reduced $e/d$. With a primitive $V$, the parameter of any integral point on this line is an integer, since a Bézout combination of the coordinates of $V$ equals one. [Integral factorization and implication](PrimitiveLinePrimeDirection.lean) · [Primitive parameter lemma](CubeDescentFamily.lean)

## Homogeneous binary prime values suffice

The simultaneous local prime construction for every admissible noncube and every reduced old $P/d$ now uses the homogeneous binary cubic theorem. At primes dividing $d$ choose the same integral base point $\beta$ as in the fixed-numerator construction, with its neighborhoods for numerator one. Include all old and small primes in a finite set $S$. Let $g\in\{1,2,3,6\}$ be the content chosen there, $D_0=dg$, and let $H=D_0 k$ have exactly the allowed prime support and be divisible by sufficiently high powers at $S$. Put $\beta=(a,b,c)$ and
$$
 V=(au,bu+H(v-u),cu),\qquad
 G(u,v)=F(V)/D_0 .
$$
This is an integral homogeneous binary cubic. Choose $ac(a+c)\ne0$. Fermat's theorem at exponent three excludes a rational projective zero by considering the three coordinates of $V$. For $p\in S$ the value $G(1,1)=F(\beta)/D_0$ is a unit. For $p\notin S$ the value $G(0,1)=H^3/D_0$ is a unit. The homogeneous prime theorem thus gives infinitely many primes $q$ in the diagonal boxes near $(u,v)=(X,X)$. The real starting direction $\beta$ can be chosen in a cone with real splitting. [Homogeneous form identity](ProjectivePrimeDirections.lean) · [Local choices](arbitrary_denominator_prime_directions.md) · [Heath-Brown and Moroz, Theorem 2.1](https://ora.ox.ac.uk/objects/uuid%3Ae1fc87e1-42f5-4827-9b1e-acbc13c8bc99/files/m55653d0698350e03b318cdbb5ef1eccc#page=4)

For a prime value $q$ outside $S$, $u$ is a unit at every $p\in S$. Indeed if $p\mid u$ then the formula for $G$ reduces to a multiple of $H^3/D_0$, divisible by $p$. Choose $e$ with $eu\equiv1$ to all the required finite precisions. Then $eV$ is close to $\beta$ and $O=(P-eV)/d$ is integral. At each prescribed finite place, this differs from the old construction by a unit change of the direction parameter to the required precision. At $p\mid d$ take the precision higher than $v_p(d)$ to control $O$. At infinity the raw discriminant is independent of the numerator $e$:
$$
 d^4(M^2-4LN)=9A(V,P)^2-12A(P,V)F(V).
$$
The fixed resultant with the second polar still supplies splitting at the moving prime $q$. The direction is primitive. At $p\mid d$ this follows from $eV\equiv P\bmod d$. Elsewhere a prime common to its entries would have its cube divide $dgq$, whereas the exponents away from $d$ are at most one for $q$ outside $S$. These arguments give one prime direction satisfying every specified finite splitting test at once, the real test, and the moving-prime test. For the Richmond point $g=3$ works for every $n$. In this construction the numerator class is chosen after the prime direction. [Unit rescaling, integral origin and discriminant in Lean](ProjectivePrimeDirections.lean)

## The restriction imposed by fixing the old numerator to one

Suppose an integer solution $R$ arises in the earlier chart $V=P+dW$, $R=-W+sV$. Put $I=dA(R,P)-A(P,R)$. The exact inverse test is
$$
 P-dR=(1-ds)V,\qquad I=(1-ds)^3q.
$$
Conversely, if an integer triple $R$ of cube sum $n$, a prime $q$, and integer $s,V$ satisfy these two equations, $W=sV-R$ supplies the earlier prime-square certificate. At most one absolute prime is possible for a given $R$. The prime exponents of $I$ modulo three determine it. Moreover $I$ is always even since $d$ is odd and $x^2=x$ over $\mathbb F_2$. For odd $q$ the divisor $1-ds$ must therefore be even and has absolute value at least $d-1$. This is a restriction on that choice of numerator. [Checked equivalence and parity obstruction](RichmondPrimeSquareInverse.lean)

For the full lattice put $h=\gcd_i(P_i-dR_i)>0$, $U=(P-dR)/h$, and $J=A(R,P)-dn$. The third rational point on this line has numerator $I R+J(P-dR)$ and denominator $I$, before reduction. The exact positive denominator for $I\ne0$ is
$$
 \frac{|I|}{\gcd(I,hJ)} .
$$
Primitivity of $U$ makes clearing all three coordinates equivalent to clearing the single parameter $hJ/I$. The third point is finite for a noncube target and different exact denominators by the Fermat direction lemma. With $R$ as origin, the original parameter is $h/d$. This explains why even a small prime can appear once one uses the primitive direction. [Exact denominator formula](IntegralPointPrimeChord.lean) · [Finiteness for distinct denominators](SecantDirections.lean)

For $n=2$ one has $P=(217,-199,-90)$ and $d=93$. Take $O=(359,-345,-177)$, $V=(-310,298,153)$ and $e=107$. The residual after content three is
$$
 911s^2-1972s+1061=(s-1)(911s-1061).
$$
The integral root gives $(49,-47,-24)$ and the other root has exact denominator $911$. The formula gives $h=14$. For this output the fixed old numerator one cannot produce the prime $911$, since neither $14$ nor $-14$ is $1\bmod93$. Kernel-checked examples with the same content three occur in each admissible target residue. The table gives the magnitude of the prime. [Seven examples with certified primality and squares](ProjectivePrimeExamples.lean)

| $n\bmod9$ | $n$ | $|q|$ |
|---:|---:|---:|
| 0 | 36 | 330128906069 |
| 1 | 28 | 20401602649 |
| 2 | 2 | 911 |
| 3 | 3 | 236881 |
| 6 | 60 | 292300777283 |
| 7 | 34 | 163489967 |
| 8 | 35 | 860980723 |
