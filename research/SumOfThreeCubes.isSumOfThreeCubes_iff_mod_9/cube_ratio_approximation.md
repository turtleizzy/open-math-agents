# Rational three-cube representations with prescribed integral places and a cube ratio

Let $n\equiv 3,6\pmod 9$, and let $S$ be a finite set of primes. There are rational numbers $x,y,z,r$ such that

$$
x^3+y^3+z^3=n,\qquad x+z\ne0,\qquad (y+z)/(x+z)=r^3,
$$

and the common denominator of $x,y,z$ is coprime to every prime in $S$. Here is a constructive proof. For $n=3c^3$, use $(c,c,c)$. Otherwise the construction below applies. The hypotheses imply $n$ is nonzero and is not a cube.

## Multiplication on the plane of fixed coordinate sum

Write $a=x+y+z$, $u=y+z, v=x+z, w=x+y$, and $k=uvw$. Then $u+v+w=2a$ and $n=a^3-3k$. Define

$$
 A=u-v,\quad B=w-v,\quad H=A^2-AB+B^2,\quad P=vH+AB^2,\quad Q=vH+A^2B.
$$

The three new pair sums $U,V,W$ are $P^2/(HQ)$, $Q^2/(HP)$ and $kH^2/(PQ)$. Their sum is $2a$, their product is $k$, and $U/V=(P/Q)^3$. Subtract each from $a$ to recover a triple of cube sum $n$. In homogeneous coordinates $(x,y,z,d)$, the formulas have degree nine, with denominator coordinate $dHPQ$. The identities follow from polynomial multiplication in the base ring. [CubeRatioPoint.lean](CubeRatioPoint.lean)

## An endpoint at 3

The three hard-target paths in the existing construction start at $O=(1:-1:0:0)$. Their affine endpoints have coordinates integral at 3, with all three affine numerators equal and nonzero modulo 3, and their first two numerators equal modulo 9. For each target a unit scaling selects one of the three paths. Substitution in the integer coefficient lists checks the last congruence modulo 9 for the whole progression. [FiniteDenominators.lean](FiniteDenominators.lean) · [SeedCoefficients.lean](SeedCoefficients.lean) · [Executable coefficient check](cube_ratio_approximation.py)

At such an endpoint $3\mid A,B$, $9\mid A$ and $3\nmid v$. If $A=B=0$ the target is three times a rational cube, hence three times an integer cube, a case already settled. Otherwise take $g=\gcd(A,B)$, $A=gA_0,B=gB_0$. The primitive form $h=A_0^2-A_0B_0+B_0^2$ has 3-adic order at most one, by reduction modulo 9. If $3\mid h$ then $3\nmid A_0$, so $9\mid g$. Therefore both

$$
P/H=v+gA_0B_0^2/h,\qquad Q/H=v+gA_0^2B_0/h
$$

are congruent to $v$ modulo 3 and are units at 3. All three new pair sums are 3-integral. The theorem `three_units` checks the common-factor argument over the integers. [CubeRatioPoint.lean](CubeRatioPoint.lean)

## An endpoint at all prescribed primes other than 3

Use Richmond's path for $n$ with integer parameter $s\ne0$. At a prime $p\ne3$ choose $s$ with $p\nmid s$ and put $q=3n/s^3$ in the residue field. Up to a unit scaling, the three endpoint numerators are
$((1+q)h,3q-1-q^3,3q(1-q))$, where $h=1-q+q^2$. Its denominator is a unit multiple of $h$. [DenominatorAvoidance.lean](DenominatorAvoidance.lean)

At a point $J=(X,Y,Z,D)$ of the resulting path take a tangent direction
$$
V=(-Z^2c-Y^2b, X^2b,X^2c,0).
$$
Let $C=\sum_{i=1}^3V_i^3$, $E=3\sum_{i=1}^3 J_iV_i^2$. Then $T=CJ-EV$ lies on the surface by cubic expansion. At $O$ this map gives the same projective point if $c\ne0$.

First choose $(b,c)=(0,1)$. The product $F(q)=D_T H_T P_T Q_T$, evaluated using the normalized endpoint with denominator $h$, is an integer polynomial of degree at most 188 and $|F(0)|=3$. The tangent numerators have degree at most 21. The factors $H_T,P_T,Q_T,D_T$ have respective degrees at most $42,63,63,20$. The verifier computes their degrees and constant terms directly. Hence for $p>565$ the polynomial $s^{3\deg F} F(3n/s^3)$ has nonzero leading coefficient and degree at most 564. At least one of the first 565 positive integers $s$ makes it nonzero.

For all $p\le565$, $p\ne3$, direct enumeration in the prime field finds a suitable $s$ and a direction among $(0,1),(1,0),(1,2),(1,1)$. The enumeration covers zero and each coset of nonzero cubes, precisely the possible sets of $3n/s^3$ as $s$ varies. Chinese remaindering chooses a single $s,b,c$ meeting all prescriptions. Take $c\ne0$ by adding a multiple of the modulus. The resulting tangent path starts at $O$, and its affine endpoint has a unit denominator after tripling at every selected prime $p\ne3$. The algorithm includes 2 among these primes to ensure a nonzero endpoint even for an empty initial list. [Finite check and construction](cube_ratio_approximation.py)

## Interpolation

Denote the preceding paths by $A(t)$ and $B(t)$, with 3 handled by $A$. Take the third intersection of the line through $A(t)$ and $B(1-t)$, using the homogeneous polynomial chord formula from the existing construction. Its endpoints at 0 and 1 are, up to nonzero scale, the affine endpoints of $B$ and $A$ with the first two coordinates interchanged. Nonvanishing follows from $n$ being a noncube, since $x+y=0$ in an affine rational triple would give $n=z^3$. Swapping the first two coordinates interchanges $P,Q$ and preserves the denominator condition. [CubicPath.lean](CubicPath.lean)

Apply the homogeneous degree-nine map to the entire chord path. Write $D(t)$ for its fourth coordinate. For $p\in S\setminus\{3\}$, impose $t\equiv0\pmod {p^{1+v_p(D(0))}}$. For $p=3$, impose $t\equiv1\pmod {3^{1+v_3(D(1))}}$. Polynomial evaluation preserves these congruences in every coordinate. At the chosen endpoint each numerator is divisible by at least as large a power of $p$ as the denominator, so this remains true at the combined specialization. The denominator is nonzero since it has a prescribed finite 3-adic order. Dividing out the common content gives the claimed rational point and its cube ratio.

The companion program checks the degree and finite-field certificates with no arguments. A target followed by a list of primes produces and verifies a rational triple using exact arithmetic. For example, `python3 cube_ratio_approximation.py 114 2 3 7 19` checks the construction for those four primes. The end-to-end theorem above includes symbolic and finite Python checks in addition to its Lean-verified algebraic lemmas. A separate 114 example of 18-digit denominator is verified entirely by the Lean kernel in `example_114`. Establishing a denominator of one for arbitrary targets remains open.

## Effect on a rational input denominator

For integer $n$ the primitive input denominator divides the primitive output denominator under the degree-nine map above. Suppose a prime $p$ divides the input denominator $d$. If $x+y+z$ is a $p$-unit, preservation of the rational coordinate sum $(x+y+z)/d$ forces the output denominator to contain the full $p$-part of $d$. Otherwise reduce modulo $p$. The identity $3uvw=(x+y+z)^3-nd^3$ implies $p$ divides $uvw$, including at $p=3$ where the right-hand side is divisible by 27. At least one pair sum vanishes. Since the reduced coordinate sum is zero and the input is primitive, its projective reduction is a permutation of $(1:-1:0:0)$. Evaluating the homogeneous map there gives a unit first numerator, hence no factor of $p$ cancels from the raw denominator $dHPQ$. The Lean theorem `content_dvd_scale` proves the statement by showing that every common content of the four homogeneous output coordinates divides $HPQ$. Thus tripling a rational point to obtain the cube ratio preserves every prime power in its starting denominator. [CubeRatioPoint.lean](CubeRatioPoint.lean)
