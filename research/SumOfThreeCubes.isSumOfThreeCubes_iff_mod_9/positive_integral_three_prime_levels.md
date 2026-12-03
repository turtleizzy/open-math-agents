# Positive integral triples at levels three times a prime

**Fix any prime $q>3$ and any reduced progression $r\pmod M$. For $\gg_{q,M,r,\epsilon}X^{2/3-\epsilon}$ distinct primes $p\equiv r\pmod M$ with $3p\le X$, the level $3p$ has both a positive integral triple and a positive rational triple with the same integral third coordinate. The other two rational coordinates each have exact denominator $q$.** Discard $p=3$ so $3p$ is squarefree and the integral triple is primitive. Either sign of $3p\equiv\pm3\pmod9$ can be prescribed if compatible with the progression. For $q\ne7$ the scaled integral pair maps to the rational pair by multiplication by $-3$ on its Fermat elliptic curve. For $q=7$ an explicit equal-sums identity covers every progression.

A second result allows any finite list of primes $q_i>3$ on the *same* targets $3p$, with one positive integral endpoint and one positive rational pair of exact denominator $q_i$ for each $i$. The simultaneous argument below prescribes the hard residue modulo nine. Apart from the one-prime theorem above, no arbitrary progression claim is made for simultaneous lists.

## Producing the binary cubic

Suppose that, on $x^3+y^3=A$, we have a positive integral pair and a positive rational pair of common denominator $q$ with both numerators units at $q$. Normalize so that $A\equiv2\pmod9$. Scale both pairs by the positive variable $j$, coprime to $q$, and use the common third coordinate $z=j+3h$. Then
$$
 F(h,j)=\frac{(j+3h)^3+A j^3}{3}
       =9h^3+9h^2j+3hj^2+Cj^3,\qquad C=(A+1)/3 .
$$
The binary cubic is irreducible over the rationals since $A$ is the sum of two positive integer cubes and is consequently a noncube by Fermat's Last Theorem in exponent three. Its coefficients are primitive because $3\nmid C$.

Assume first $q\ne7$. Choose a positive pair $u,v$ congruent to $q$ modulo three, $u\equiv q\pmod{q^2}$, $v\equiv1\pmod q$, and $u=v=1\pmod\ell$ at all primes $\ell\mid M$ outside $3,q$. One may ensure $u<v$ and $v^3<3u^3$ by first fixing an appropriate positive difference $v-u$ using CRT and then taking $u$ large. Write $M_0=u^3+v^3$, $D=3uv(u^6+u^3v^3+v^6)$ and $g=D/(9q)$. At $3$, $u^3=v^3\pmod9$ and both are units, so $v_3(D)=2$; at $q$, $v_q(D)=1$. The [-3 multiplication formulas](positive_prime_division_and_denominators.md) give a positive rational pair $R=(A_0/D,B_0/D)=-3P$, $P=(u,v)$. Scaling by $g$ leaves each denominator exactly $q$: $9\mid A_0,B_0$ (substitute $v^3\equiv u^3\pmod9$), and $A_0,B_0\equiv\pm v^9\pmod q$. Thus the two required pairs at level $A=g^3M_0$ are $gP$ and $gR$. At $3$, $g\equiv q^{-1}\pmod3$ since $uv\equiv1\pmod3$ and $(u^6+u^3v^3+v^6)/3\equiv1\pmod3$. As $u^3\equiv v^3\equiv q^3\pmod9$, we obtain $A\equiv2\pmod9$. For odd $\ell\mid M$ outside $3,q$, the coefficient $A$ is a unit of cube class $2$, and at $q$ it is a unit cube.

For $q=7$, put
$$
\begin{aligned}
 U(t)&=4844+3124t+251t^2,&V(t)&=5768+5848t+1682t^2,\\
 C_7(t)&=1004+3124t+1211t^2,&D_7(t)&=6728+5848t+1442t^2.
\end{aligned}
$$
We have $U^3+V^3=C_7^3+D_7^3$ identically. At $t=0$ the two pairs are $4(7\cdot173,7\cdot206)$ and $4(251,1682)$. Write $K(t)=U(t)^3+V(t)^3$. The gcd of just $K(0),K(1)$ equals $7$. Thus we may take $t\ge0$ congruent to $0$ modulo $9\cdot49$ and, at each odd $\ell\mid M$ outside $3,7$, congruent to one of $0,1$ for which $K(t)$ is a unit. At the common level
$$
 A=(2U(t)/7)^3+(2V(t)/7)^3=(2C_7(t)/7)^3+(2D_7(t)/7)^3
$$
the first pair is integral, the second pair has both denominators exactly seven, and both pairs are positive. The seed congruences give $A\equiv2\pmod9$, $A\equiv-2\pmod7$. The curve can be obtained by a chord through the fixed vector $(-251,1442,-1211,1682)$ and the diagonal line on the equal-sums cubic surface, or checked by expansion.

## Local progressions and prime values

The lift of $F\equiv r\pmod{\ell^e}$ at each $\ell^e\Vert M$ is as follows. We always require $j$ to be a unit when $\ell=q$.

* At $3$ choose $Cj^3\equiv r\pmod3$. Then $(F-Cj^3)/3=3h^3+3h^2j+hj^2$ reduces to the invertible linear function $hj^2$, with a unit derivative at every $h$. This attains every requested higher digit.
* At $2$ choose $j=0,z=1$ modulo two. At odd inert primes $\ell\equiv2\pmod3$ the cube map is bijective. Choose any $j$, nonzero if required, and solve for $z$; at least one partial derivative of $z^3+Aj^3$ is a unit when the prescribed value is nonzero and $A$ is a unit, or when $z$ itself is a unit.
* At $7\ne q$ the coefficient $A$ has cube class $2$ on our first construction. Then $\{0,\pm1\}+\{0,\pm2\}=\mathbb F_7$. At $7=q$ the second construction has $A=-2$ in the residue field, and $\{0,\pm1\}+\{\pm2\}$ contains all six units, enforcing $j\ne0$.
* At $\ell\ge13$ where cubing is not bijective, $A$ is a unit, so the smooth projective plane cubic $z^3+Aj^3=3r w^3$ has at least $\ell+1-2\sqrt\ell>6$ points by Hasse. At most three lie on $w=0$ and at most three have $j=0$. An affine point remains and is nonsingular. At every prime outside $3$ the change $z=j+3h$ is invertible.

All unit-derivative choices lift by Hensel's lemma. If $q\nmid M$, impose additionally $j=1,z=0\pmod q$, to make $F=A/3$ a unit. In the seven construction $A$ is likewise a unit at $q$. If $3\nmid M$ and a sign for $3p$ is desired, fix the corresponding unit class $j\pmod3$. CRT gives a translated scalar lattice in $h,j$. At every prime dividing its modulus, $F$ is a unit throughout. At every other prime, $F(1,0)=9$ excludes a fixed divisor, treating $3$ separately through $F(0,1)=C$. Take $h,j$ in the positive shrinking square. The translated theorem supplies $\gg X^{2/3-\epsilon}$ distinct primes $p=F(h,j)\ll X$ for fixed arithmetic data, after adjusting the scale to ensure $3p\le X$. The output has $j,z=j+3h>0$ and the prescribed prime denominators survive scaling. [Heath-Brown and Moroz, Theorem 2](https://ora.ox.ac.uk/objects/uuid%3Af9bbed32-c170-427e-b683-8fd72a426827/files/m98f5c889f0f41496bdbd5f3cfca2b711#page=2)

## One integral endpoint for a finite list of denominators

Let $Q=\prod_i q_i$ with distinct primes $q_i>3$. Set $u=4Q$, $v=4Q+3$, $M_0=u^3+v^3$, $P=(u,v)$ and $R=-3P$ on $E:x^3+y^3=M_0$. The formulas above show that both affine coordinates of $R$ are $3$-integral. At every $q_i$ the curve has good reduction, $R$ reduces to the identity $O=(1:-1:0)$ and its local parameter has valuation exactly one. Indeed the numerator ratio at $q_i$ is $1:-1$, the common projective denominator has valuation one and the numerator coordinates are units. In the projective plane chart at $O$ the vanishing denominator coordinate divided by the first numerator is a uniformizer, since the tangent line is $x+y=0$ and $D=0$ meets the cubic transversely. The formal logarithm is an isometry from the first formal neighborhood to $q_i\mathbb Z_{q_i}$ for $q_i>3$. Hence $[m]R$ has local parameter valuation $1+v_{q_i}(m)$, and this gives the exact denominator valuation of each affine coordinate. In particular $R$ is nontorsion. [Silverman, *The Arithmetic of Elliptic Curves*, IV.6 and VII.2](https://www.math.brown.edu/johsilve/AECHome.html)

There is a positive integer $B$ supported on $2,3$ such that $m\equiv1\pmod B$ implies that $[m]R$ stays integral at three. In detail, choose an open formal subgroup $E_s(\mathbb Q_3)$ so small that every point in $R+E_s$ has two integral affine coordinates. On the Weierstrass model $Y^2=X^3-432M_0^2$, the discriminant has 3-adic valuation nine ($3\nmid M_0$), so this integral model is minimal; its singular reduction is additive. The finite component group has order at most four and $E_0/E_1$ has order three; the deeper quotients are 3-groups. Thus $|E(\mathbb Q_3)/E_s|$ is supported on $2,3$ and may serve as $B$. [Tate, canonical filtration and singular-fiber table](https://wstein.org/Tables/antwerp/tate/tate.pdf#page=9)

For each $i$ choose a positive multiplier $m_i$ congruent to $1$ modulo $B$, congruent to $q_i$ modulo $q_i^2$, and congruent to $1$ modulo every other $q_j$. The multiples of $R$ in this arithmetic progression are dense in the connected compact real group $E(\mathbb R)$. Connectedness also follows from the continuous affine graph $y=\sqrt[3]{M_0-x^3}$ and its point at infinity. Choose $m_i$ so that the affine coordinates of $R_i=[m_i]R$ are positive. Their denominator valuations at the $q_j$ are $2$ for $j=i$ and $1$ otherwise, and they are integral at three.

Choose a positive integer $L$ with each $v_{q_j}(L)=1$, $3\nmid L$, and enough factors at all other primes to clear the denominators of all $R_i$. Multiplying $L$ by $2$ if necessary ensures $A=L^3M_0\equiv2\pmod9$. At level $A$, $LP$ is positive integral and the scaled pair $LR_i=[-3m_i](LP)$ has two positive coordinates of exact denominator $q_i$. Here $LP$ denotes coordinate scaling to the isomorphic Fermat curve, and square brackets denote group multiplication.

Use the same binary cubic $F$. At every $q_i$ choose $z=j=1\pmod{q_i}$. Since $q_i\mid A$, the polynomial gives $3F\equiv1\pmod{q_i}$ and $j$ is a unit. At $3$ choose $j$ to prescribe either hard sign. The same fixed-divisor test and positive prime theorem show that $\gg_{Q,\epsilon}X^{2/3-\epsilon}$ distinct levels $3p\le X$ in each hard progression admit **all** these rational triples and the common positive integral preimage, with the same integral third coordinate. In the simultaneous construction $A$ is divisible by each $q_i$, which explains the stronger local restrictions on any additional progression for $p$.

[PositivePrimeDivisionMultiplier.lean](PositivePrimeDivisionMultiplier.lean) checks the binary cubic identity, the small residue computations, the actual four-quadratic identity, and its two-value gcd certificate. [PositivePrimeThreeDivision.lean](PositivePrimeThreeDivision.lean) checks the tangent and chord multiplication identities and the exact denominators in the initial explicit family. The large-prime counts, local elliptic group argument, real density, and the application of the prime-values theorem are paper arguments. These conclusions leave the individual prime multiplier $p$ variable.
