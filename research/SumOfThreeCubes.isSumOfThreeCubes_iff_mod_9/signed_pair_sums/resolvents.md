# Quadratic fields attached to the three pairs

Let $x^3+y^3+z^3=114$, $d=x+y$, and $w=(x-y)/3$. The equation modulo 9 ensures $w$ is an integer. The monic cubic $T^3+dzT+d^2w$ has discriminant $d^2R(d)$, where $R(d)=d(d^3-456)$. Modulo 27, exactly one of the three coordinate pairs agrees modulo 9. Each of the other two pairs gives a cubic without a root modulo 3 and hence irreducible over the rationals. [Lean proof](../PairSumResolvent114.lean)

The three values $R(x+y),R(y+z),R(z+x)$ are nonsquares and cannot all lie in one rational square class. In particular the compositum of their splitting fields contains at least two distinct quadratic fields. These conditions apply to integer triples of any height. [Lean proof](../DistinctQuadratic114.lean)

For a general cube sum $n$, write $R_n(d)=d(d^3-4n)$. For any primitive integer triple, the greatest common divisor of the three $R_n$ divides $2^3\cdot3\cdot7^3\cdot13$. At $n=114$ it divides $7^3\cdot13=4459$. The elimination uses pair sums $a,b,c$, for which $(a+b-c)^3+(a-b+c)^3+(-a+b+c)^3=8n$. Over $\mathbb Q[u,v]/(u^4-u,v^4-v)$ the polynomial
$$
(1+u-v)^3+(1-u+v)^3+(-1+u+v)^3-2
$$
has an inverse whose coefficients have common denominator $26754$. Homogenizing gives a polynomial identity expressing $26754a^{10}$ as a combination of $R_n(a),R_n(b),R_n(c)$. The same holds after cycling the parameters. Their pair sums have greatest common divisor dividing two for a primitive triple. Checking modulo 16 bounds the common power of two by $2^3$. At 114 the pair sums have greatest common divisor one, and the three radicands have no common factor two or three. Lean verifies the exact polynomial identity over the integers and both divisibility bounds. [Lean source](../CommonRadicand.lean)

If the three integral radicands were in the same rational square class, they could be written $D u_i^2$ for a common signed squarefree integer $D$ and integers $u_i$. Thus $|D|$ would divide $4459$. At least one of the three radicands is 1 modulo 8, and each is 1 modulo 3. These facts force $D$ to be 1 modulo 24, so the only squarefree possibility is $D=1$. For $|d|\ge229$, $R(d)$ lies strictly between consecutive integer squares. A finite check leaves $d=0,-8$ as the only squares, and both fail the cube sum modulo 8. This proves the assertion about distinct quadratic fields.

## Primes shared by two cofactors

Suppose that $a=x+y$ and $b=y+z$ are both cube roots of $4n$ in a field, and $4n\ne0$. In the case $a=b$, the element $t=2(y-2a)/a$ satisfies $t^3-24t-46=0$. In the case $a\ne b$, we have $a^2+ab+b^2=0$, $a+b\ne0$, and $t=2(y-a-b)/(a+b)$ satisfies $t^3-24t-26=0$. These two cubics are independent of $n$. [Lean proof](../CofactorCollision.lean)

For example 456 is a cube modulo 151, 114 is a noncube, and neither of the two fixed cubics has a root. Thus 151 can divide at most one of the three radicands for 114. Infinitely many primes have the same three splitting conditions by applying the Chebotarev density theorem to the Frobenius conjugacy class of 151 in the compositum of the splitting fields of the two cubics, $T^3-114$ and $T^3-456$. The finite example and general field identities were checked in Lean. The density assertion uses the classical theorem.

## Enumerating the common square class at any target

For every fixed nonzero $n$, one can list all integral triples at which the three nonzero radicands belong to one square class, allowing any of the three radicands to vanish. Dividing the coordinates by their common gcd multiplies the primitive radicands by the same fourth power, so the square class is preserved. If any radicand is nonzero, its common signed squarefree coefficient divides all the primitive radicands. Consequently its prime factors belong to $2,3,7,13$.

Write $d^3-4n=q w^2$ for a nonzero cofactor, with $q$ signed and squarefree. Since $\gcd(d,d^3-4n)$ divides $4n$, any prime dividing $q$ but not $4n$ must occur to odd order in the radicand when $d\ne0$. Thus it lies among $2,3,7,13$. Enumerate all signed squarefree $q$ on this finite support, then solve $(qw)^2+4nq=q d^3$ by the quadratic ideal and binary cubic descent. Add the exceptional pair sums $d=0$ and $d^3=4n$ separately. Each triple of candidate pair sums determines at most one integer triple in the corresponding order. Substitution and a final square-class check give the list.

At $n=1$ the solutions up to permutation are $(-1,1,1)$ and $(0,0,1)$, with classes $2$ and $-3$. At $n=2$ the only solution is $(0,1,1)$ with class $-7$. At $n=3$ it is $(1,1,1)$ with class $-2$. At $n=114$ the procedure gives the empty list. Run `python3 common_class.py 1 2 3 114` with PARI/GP and SymPy installed. [Exact enumeration](common_class.py)

For primitive triples at even targets $n$ congruent to $3$ or $6$ modulo 9, the common square class above forces all three radicands to be squares. At least one pair sum is odd, giving a radicand equal to $1$ modulo 8. All three radicands equal $1$ modulo 3. Applying both restrictions to the divisors of $107016$ leaves the square coefficients $1$ and $49$. For every nonzero $n$, the equation $R_n(d)=t^2$ implies $|d|\leq2|n|$, by comparison with the square immediately above or below $d^4$. Since $2x=(x+y)+(z+x)-(y+z)$, all coordinates in this subfamily satisfy $\max(|x|,|y|,|z|)\leq3|n|$. [Lean proof](../UniformCommonSquare.lean)

## Ramification for each pair at 114

Each of the three quadratic fields of a hypothetical solution has a ramified prime greater than 43. Let $r,q$ be the signed squarefree parts of $d$ and $d^3-456$. Both are $1$ modulo 3, and their signs agree once $d\notin[0,7]$. Every prime dividing both divides 456. A prime outside 456 that occurs in either signed coefficient ramifies in the quadratic field of $R(d)$. Thus a field ramified only at primes up to 43 gives a finite list of coefficients $r,q$, even allowing arbitrarily large $d$. For every prime of $r$, the equation modulo $d$ requires 114 to be a cube. Every prime of $q$ requires 456 to be a cube. Testing $d=r v^2$, $d^3-456=q w^2$ and the original target modulo small prime powers leaves 76 pairs and 62 distinct $q$. The complete norm solver leaves only $d=10$ outside the sign exceptions. The original pair-sum descent excludes both $d=10$ and the surviving sign exception $d=1$. Run `python3 smooth_radicands.py --bound 43` for the exact search. [Ramification search](smooth_radicands.py)

## Searching by the size of the squarefree part

For $n=114$ and $|d|>7$, the radicand is positive. Its squarefree part $D$ is $1$ modulo 3. For a fixed such $D$, distribute each prime of $D$ between $r$ and $q$, where $d=r v^2$ and $d^3-456=q w^2$. A common prime of $r$ and $q$ divides 456 and both coefficients are units at 3, so the only possible extra common primes are 2 and 19. For an odd $p\mid D$ outside 456, if $p\mid r$ then $-456q$ is a quadratic residue at $p$. If $p\mid q$ then $456r$ is a quadratic residue. The cube and small-modulus tests from the ramification calculation apply as well.

Through $D=100000$, there are 2,829 classes left by these restrictions, giving 4,547 admissible $(r,q)$ and 1,651 distinct $q$. The quadratic norm computations completed 2,240 Thue equations. After checking the squarefree part of $d$ and the pair-sum congruences, the possible values outside the small sign exceptions were $-17,-11,-5,10,25,34,82,121,250$. The sign exceptions added $d=1$. The full pair-sum descent at all ten returned the empty set. Thus the signed squarefree part of **each** pair radicand in an integral solution exceeds $100000$. Run `python3 squareclass_bound.py --bound 100000` for an independent replay from the coefficients. [Square-class search](squareclass_bound.py)

## Points of infinite order on quadratic twists

Write $R_n(d)=D t^2$. When $n d D\ne0$ there is a rational point
$$
  (X,Y)=(-4nD/d,\;4nD^2 t/d^2),\qquad
  Y^2=X^3+(4n)^2D^3 .
$$
Equivalently, over the field containing $v=\sqrt{-3R_n(d)}$, the two numbers $(3d^2+v)/(6d)$ and $(3d^2-v)/(6d)$ have cubes summing to $n$. Both identities follow directly from the defining square relation. [Kernel-checked identities](../ResolventMordell.lean)

At $n=114$, this rational point on the twist has infinite order. Its $X$ is nonzero. Rational two-torsion would require $(-X/D)^3=456^2$, and three-torsion with $X\ne0$ would require $(-X/D)^3=4\cdot456^2$. Both constants are strictly between adjacent integer cubes. If $D$ is the nonsquare squarefree coefficient, there is also no rational point with $X=0$, since its ordinate would have square $456^2D^3$. For any prime $l\ge5$, choose a prime $p$ prime to $6\cdot114 D l$ with $p\equiv2\pmod3$, $p\equiv1\pmod l$, using Dirichlet's theorem. Cubing is bijective modulo $p$, so the reduced elliptic curve has $p+1$ points, which is $2$ modulo $l$. Good reduction injects $l$-torsion, excluding that prime as well. The two- and three-division polynomial exclusions are kernel checked. The remaining torsion argument uses the classical elliptic-curve reduction theorem.

Thus a solution for 114 would supply points of infinite order on at least two different quadratic twists of $Y^2=X^3+456^2$. Over the compositum of their two real quadratic fields, the corresponding points on the untwisted curve are independent: each changes sign under a Galois involution that fixes the other. This follows by subtracting a conjugate of any putative integral linear relation. These implications hold at arbitrary coordinate height.
