# A forced denominator at two and an integral change of coordinate

Consider the slice $x^3+y^3=D$ at the integral coordinate $z$ of the level $n$, where $D=n-z^3$. The following results about the slice and the change of coordinate are checked in Lean 4.33.1.

## An obstruction using only the residual

Let $D$ be odd and congruent to $2$ or $7$ modulo $9$. If $x,y\in\mathbb Q$ solve the pair equation with at least one odd reduced denominator, then **some prime $p\equiv 1\bmod 3$ dividing $D$ has $2$ a noncube modulo $p$**. A stronger consequence taking account of multiplicities is that $D$ cannot be a rational norm from $\mathbb Q(\sqrt[3]2)$. No bound on the height of the pair or on the number of prime factors of $D$ is needed.

For example, on $x^3+y^3+z^3=2k^3$ with $3\nmid k$, every integral solution with $3\mid z$ has $2\mid z$. Otherwise $D$ is odd of the required residue and is the norm of $-z+k\sqrt[3]2$.

### The Eisenstein calculation

Write $\omega^2+\omega+1=0$ and use $Q(a,b)=a^2-ab+b^2$. For the moment suppose that every split prime dividing $D$ has the shape $u^2+27v^2$. A generator of norm $p$ can then be taken as $u+3v+6v\omega$.

* [DyadicNorm](Dec26DyadicNorm.lean) and [DyadicFactors](Dec26DyadicFactors.lean) treat an Eisenstein integer $C$ coprime to its conjugate, with $3$ dividing its $\omega$ coefficient, $\gcd(N(C),3L)=1$ and $N(C)L=Dt^3$. Remove a factor of norm $p$ whenever $p$ divides both $N(C)$ and $D$. The factor or its conjugate divides $C$. Its $\omega$ coefficient is divisible by six. The quotient retains divisibility of that coefficient by three. Inert primes are excluded by primitivity. At the end $N(C)$ is a cube. Unique factorization writes the remaining $C$ as a unit times a cube. A cube has $\omega$ coefficient divisible by six, and the condition at three forces the unit to be a sign. Thus the original coefficient is divisible by six.
* [DyadicCubes](Dec26DyadicCubes.lean) treats $a^3+b^3=Dt^3$ with $a,b$ coprime. If $3\nmid a+b$, reduction modulo nine gives $3\mid a-b$. Take $C=-b+(a-b)\omega$ and $L=a+b$. If $3\mid a+b$, write $a+b=3s$, take $C=(a-s)+s\omega$ and $L=9s$. Here $3\nmid N(C)$, so $3\mid t$ and then $3\mid s$. In both cases the preceding calculation gives $2\mid a+b$.
* [DyadicDenominator](Dec26DyadicDenominator.lean) removes primitivity by descent. Cancel a common prime from $a,b,t$ when possible. Otherwise its cube divides $D$ and can be removed from there. The two allowed residues are stable under removing such a cube. Since $D$ is odd, an odd $t$ is impossible. The two reduced denominators are equal because $x^3=D-y^3$.

### The character and the norm

[CubicJacobi](Dec26CubicJacobi.lean) and [CubicTwo](Dec26CubicTwo.lean) give the needed implication in Gauss's criterion. For a cubic character $\chi$ of order three on $\mathbb F_p$, the Jacobi sum $J=\sum_x\chi(x)\chi(1-x)$ has norm $p$ by the Jacobi sum identity and conjugation. Its $\omega$ coefficient is divisible by three by the congruence modulo $(\omega-1)^2$. If $2$ is a cube, pairing $x$ with $1-x$ shows that this coefficient is even. The fixed point contributes $1$. Now $J=r+6v\omega$ gives $p=(r-3v)^2+27v^2$, as required.

[NormAtTwo](Dec26NormAtTwo.lean) and [DyadicObstruction](Dec26DyadicObstruction.lean) use the norm form
$$
F(a,b,c)=a^3+2b^3+4c^3-6abc.
$$
At a prime where $2$ is a noncube, $F=0$ forces $a=b=c=0$ in the residue field. Lean uses the identity
$$
(2c^2-ab)^3-2(b^2-ac)^3=(2c^3-b^3)F(a,b,c).
$$
Clear rational denominators to get $F(a,b,c)=D w^3$ with $w\ne0$. At a split prime dividing $D$ without a representation $u^2+27v^2$, cancel the prime in the three coefficients. If it divides $w$, cancel there as well. Otherwise remove its cube from $D$ and multiply $t$ by that odd prime in the pair equation. This strictly decreases the absolute norm and eventually reaches the Eisenstein calculation.

## Why independent local points do not suffice

[ForcedSlices](Dec26ForcedSlices.lean) gives the unbounded family
$$
D=16+27k^6=F(3k^2,2,0)
 =\left(\frac{4+3k^3}{2}\right)^3+\left(\frac{4-3k^3}{2}\right)^3,\qquad k\text{ odd}.
$$
The residual is $7\bmod 9$ and either $1$ or $2\bmod 7$. The [local pair theorem](FixedCoordinateLocal.lean) gives integral pairs over every $\mathbb Z_p$. The minimum positive common rational denominator is exactly two.

Two individual fixed coordinates give similar examples. Both residuals are prime and of the required shape.

| Level | Marked coordinate | Residual | Rational pair |
|---|---|---|---|
| $114$ | $-7$ | $457=5^2+27\cdot4^2$ | $(41/6,31/6)$ |
| $627$ | $-4$ | $691=4^2+27\cdot5^2$ | $(19/2,-11/2)$ |

These statements rule out only the displayed coordinates.

## An orbit which leaves the obstructed slice

[DyadicPellReturn](Dec26DyadicPellReturn.lean) starts at $(a,z)=(-1,5)$ and iterates
$$
(a,z)\longmapsto (243+55a-72z,\ -177-42a+55z).
$$
This preserves $a^3+(7-a)^3+(z-12)^3-z^3=43$, keeps $z\equiv2\bmod3$ and increases $z$ by at least $135$ on the orbit. Thus for arbitrarily large $n=43+z^3\equiv6\bmod9$ every rational pair at $z$ has even denominator, while $(a,7-a,z-12)$ is integral. The first instance is $168=(7/2)^3+(1/2)^3+5^3=(-1)^3+8^3+(-7)^3$.

The orbit varies the level. Finding an integral change of coordinate for each prescribed admissible level remains open. The combined audit of these ten modules and their research dependencies checked 437 proof declarations across 27 modules with only propext, Classical.choice and Quot.sound allowed.
