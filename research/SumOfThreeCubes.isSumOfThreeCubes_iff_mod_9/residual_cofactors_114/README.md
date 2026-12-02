# Necessary conditions on every coordinate of a representation of 114

Choose any coordinate $z$ of an integer solution. Since 114 lies strictly between $4^3$ and $5^3$, there are a positive cube-free $m$ and a nonzero signed integer $u$ such that

$$
114-z^3=x^3+y^3=m u^3 .
$$

This applies independently to each of the three coordinates. In particular, $m$ is itself a sum of two rational cubes, witnessed by $x/u,y/u$. [Cube-free decomposition](../CubeFreeResidual.lean) · [Rational witnesses and local restrictions](../JoinedResidualSieve.lean)

## Proofs checked by the Lean kernel

For any coefficient $m$ in these two simultaneous equations, the sums of cube residues modulo 7 force $m\bmod 7\in\{1,2,5,6\}$. Modulo 9 they force $m\bmod 9\in\{2,7\}$. The residual equation also restricts $m$ modulo 4, 19 and 27. If a prime $q$ divides $m$, then $z^3\equiv114\pmod q$. Together these tests imply $m\ge83$ at every scale. [Joined sieve](../JoinedResidualSieve.lean) · [Residual sieve](../ResidualSieve.lean)

For $1\le m\le1000$ and $|u|\le10^{100}$, no $x,y,z$ satisfy both equations. No external list of Thue solutions enters this statement. At scales $|u|\le228$ the verifier brackets an integer cube directly. For larger scales, $z/u$ with the appropriate choice of sign has to approximate $\sqrt[3]{m}$. Adjacent continued-fraction convergents and a determinant of magnitude one bound all possible fractions through the indicated denominator. Lean checks each bracket, the integer equations, and an exact two-cube test. The final declaration is `CheckedResidualWindow.no_representation`. [Approximation lemma](../ThueApproximation.lean) · [Certificate generator](../ResidualCertificates.lean) · [Kernel-checked range](../CheckedResidualWindow.lean)

The unrestricted descent uses the Eisenstein integers. If a primitive pair $a,b$ has a cube for its norm $a^2-ab+b^2$ and both are equal units modulo 3, then $a+b=(r+s)(r-2s)(2r-s)$ for coprime $r,s$. The last factor is the sum of the first two. For a prime-power coefficient supported on a prime congruent to 2 modulo 3, this gives a new two-cube representation with a strictly smaller denominator. Every hypothetical representation of 114 supplies two-cube inputs that are units at 3. Thus none of its three cube-free coefficients can be a power of a single prime congruent to 2 modulo 3. [Eisenstein cube parametrization](../EisensteinCube.lean) · [Descent](../InertResidualDescent.lean) · [Unbounded exclusion](../InertResidual114.lean)

There is also a restriction involving several prime factors. If every prime divisor of a coefficient is congruent to 2 modulo 3, the corresponding choice of $z$ must be divisible by 7. The other two coordinate choices each require a prime divisor congruent to 1 modulo 3 in their residual coefficient. A second descent for coefficients of the form $2p$ excludes 362 and 398 even when all coordinates are unbounded. These restrictions give the first lower bound of 425. [Constraint modulo 7](../ResidualSplitSupport.lean) · [Two-prime descent](../EvenSplitResidual.lean)

Every cube-free cofactor in an actual representation exceeds 1000, for every scale $u$. The proof extracts an Eisenstein integer $d$ with positive norm dividing $m$ and writes the primitive binary pair as $d t^3$. The same $d$ must satisfy the tests at 2, 7, 13 and 29. Only 646 survives these and the previous unrestricted bounds up to 1000. In the cubic order with $\theta^3=646$, a hypothetical solution would produce the norm-one unit $(z+u\theta)^3/114$. Two finite-field evaluations of the norm-one group exclude this unit. Lean verifies the group argument, the finite calculations and the implication for each of the three coordinate choices. [Eisenstein factorization](../ResidualNormClasses.lean) · [Congruence tests](../ResidualNormSieve.lean) · [Cofactor 646](../Residual646.lean) · [Unconditional bound](../UnboundedResidual114.lean)

There are also restrictions on the prime divisors of arbitrarily large cofactors. Every odd cofactor contains a prime $p\equiv1\pmod3$ that cannot be written $p=X^2+27Y^2$. For each coordinate $z$ indivisible by 7, its cofactor contains a prime $q\equiv1\pmod3$ that cannot be written $q=X^2-21XY+441Y^2$. The proof factors a primitive norm in the Eisenstein integers and tracks its generator modulo 6 or 21. [Principal binary forms](../ResidualOrderSupport.lean) · [Prime-divisor restrictions](../ResidualParitySupport.lean)

## The coefficient 425

The equation $z^3+425u^3=114$ has a solution in $\mathbb Z_p$ for every prime $p$ and has no integer solution. Lean proves both statements. Put $\theta=\sqrt[3]{425}$ and $\eta=\theta^2/5$. The element $z+u\theta$ would have norm 114 in the cubic order with basis $1,\theta,\eta$. Multiplying by a suitable power of the explicit norm-one unit $165241+21978\theta+14616\eta$ places its real value in $[1/1000,500)$. Multiplication by the unit and its inverse preserves the parity of the $\eta$ coefficient. The norm identity bounds the absolute values of the three coefficients by 400, 60 and 40 respectively. Lean checks that no element in this box has norm 114 and even $\eta$ coefficient. The resulting unconditional lower bound on each residual coefficient is 457. [Cubic order and unit](../PureCubic425.lean) · [Archimedean bounds and integer exclusion](../PureCubic425Bound.lean) · [All local solutions](../LocalResidual425.lean)

An independent rational descent also excludes solutions in $\mathbb Q$. This calculation uses a PARI-certified rank and the classical descent homomorphism. Write $m=425$, $D=4\cdot114m$ and $E\colon Y^2=X^3+D^2$. A rational solution gives a point $X=-4mzu$, $Y=4m(z^3-mu^3)$ with $Y+D=8mz^3$. Here $z\ne0$ since $114/425$ has 2-adic valuation one. The map from $E(\mathbb Q)$ to $\mathbb Q^\times/(\mathbb Q^\times)^3$ given away from its exceptional points by $Y+D$ must therefore attain the class of 425. [Cohen and Pazuki, elementary 3-descent](https://arxiv.org/pdf/0903.4963)

PARI certifies rank one and torsion of order three, so $E(\mathbb Q)/3E(\mathbb Q)$ has nine elements. The point $P=(275500/49,159151600/343)$ has image $2^3 5^7 19^2/7^3$. The point $T=(0,D)$ has image $2^4 3\cdot5^2\cdot17\cdot19$. Their valuations at 2 and 5 give independent pairs modulo 3, so these two images generate the whole image. Both satisfy $v_2-v_{17}\equiv0\pmod3$, while $425=5^2\cdot17$ fails this condition. The script checks the curve, rank bounds, torsion and valuations. [PARI verification](rational_425.gp)

## Local and global solvability

The coefficient 646 has $p$-adic integer solutions to the binomial equation at every prime. At 2 and 19 set $z=0$ and lift a simple root of $17u^3=3$. At 3 take $u=1$ and lift the cube root of $-532$. The remaining primes admit smooth solutions. The coefficient $7065729848270=19189^3+1$ gives a stronger example. At every prime it has a single quadruple satisfying both $x^3+y^3+z^3=114$ and $x^3+y^3=7065729848270\,u^3$. The two choices $x=19189u$ and $y=u$ work with the local binomial solutions. The cubic-unit test excludes every integer quadruple. Neither example excludes other choices of $m$. [Cofactor 646 at every prime](../LocalResidual646.lean) · [Joined local solutions and global exclusion](../Residual646LocalFamily.lean)

## Exact integer Thue computations

For each positive cube-free $m\le 100000$, the checker tests the residual equation locally. It solves each remaining irreducible Thue equation by calling `thue(thueinit(x^3+m,1),114)`. The flag 1 requests unconditional certification. At $m=1$ the problem is a direct two-cube test. Among 5,861 Thue equations, 99 triples $(m,z,u)$ survive. The largest absolute third coordinate in the list is 1,302, from $(90498,-1302,29)$. None permits $114-z^3=x^3+y^3$. This calculation has no upper bound on the three coordinates or on $|u|$. [Executable verifier](verify.py) · [All solutions returned](verified.json) · [PARI documentation](https://pari.math.u-bordeaux.fr/dochtml/html/Polynomials_and_power_series.html)

Given $D=|114-z^3|>0$, put $s=|x+y|>0$ and $v=|x-y|$. One must have $s^3+3sv^2=4D$, hence $s^3\le4D$. This is a finite exact square test even if the coordinates may have any size. Lean checks the failure for each of the listed $z$. The completeness of the unbounded Thue calculation is an explicit premise of `ResidualCandidates114.large_cofactor`. [Lean candidate check](../ResidualCandidates114.lean)

## Primitive directions of pairs

Write $(x,y)=g(a,b)$, exchanging the pair and choosing the sign of $g$ so that $a>0$ and $-a\le b\le a$, with $\gcd(a,b)=1$. The cases $x+y=0$ would require $z^3=114$. All other cases satisfy $a^3+b^3=m s^3>0$, $s>0$, and $z^3+m(sg)^3=114$. A prime dividing $s$ forces $z^3\equiv114\pmod{p^3}$. Enumerating $a\le100$ covers 6,088 primitive directions. Congruences and the prime-divisor tests leave 51 Thue equations. PARI finds no solutions to those equations. Thus for every pair in a hypothetical representation, the larger absolute coordinate divided by the pair's gcd must exceed 100. The direct computation is independent of the bound on $m$ above. [Direction verifier](directions.py) · [Checked output](directions_100.json)

At height 250, there are 38,048 primitive directions. The initial congruences leave 287 coefficients. An ideal-class calculation in the certified field $\mathbb Q(\sqrt[3]{114})$ excludes 212 of them. It tests the cube class of $z-\sqrt[3]{114}$ above the divisors of $m$ and modulo 9. Certified Thue equations exclude all 75 survivors, with no bound on $z$ or $g$. Thus **every pair** of coordinates in a hypothetical representation of 114 satisfies $\max(|x|,|y|)>250\gcd(x,y)$. Choosing a different pair gives the same condition. [Fixed field calculation](fixed_field.gp) · [Derivation of the ideal classes](../cube_fiber_114/README.md) · [Direction verifier](directions.py)

Run the following from this directory with PARI/GP and SymPy installed.

```sh
python3 verify.py --first 1 --last 100000 --gp gp
python3 directions.py --height 100 --gp gp
python3 directions.py --height 250 --fixed-field --gp gp
```

A separate check extends the primitive ratio height to 12,000 when the gcd of that pair is at most $10^{100}$. For $c=a^3+b^3$, let $u$ be the positive scale and $v$ the signed remaining coordinate. The equation gives $|v^3-cu^3|=114$, and $\gcd(v,u)=1$ since 114 is cube-free. After checking small $u$ directly, one has $v>0$ and
$$
  |v/u-\sqrt[3]c|\leq 114/(c^{2/3}u^3).
$$
For $B=10^{100}$ use the rational approximation to $\sqrt[3]c$ obtained by rounding down to a multiple of $1/(cB^3)$. Its contribution to the right side is at most $1/(c^{2/3}u^3)$ for $u\leq B$. Once $2\cdot115<\lfloor\sqrt[3]c\rfloor^2 u$, Legendre's criterion forces $v/u$ to be a continued-fraction convergent. The lower bound $1/((A+2)u^2)$ for the error of a nonterminal convergent with next partial quotient $A$ rules out many of the remaining pairs. The terminal convergent is tested directly. Among $250<\max(|a|,|b|)\leq12000$, the local sieves leave 2,026,308 coefficients, and none gives a triple. The height-250 calculation above handles every smaller primitive ratio at arbitrary scale. Run `python3 ratio_window.py --height 12000` to replay the bounded calculation. [Continued-fraction enumeration](ratio_window.py)
