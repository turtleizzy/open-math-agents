# Repeated cube classes of third coordinates

Fix a nonzero integer $n$. Write each nonzero residual as $n-z^3=MA^3$ with $M$ a **positive cube-free integer** and $A$ a nonzero signed integer. Only finitely many $M$ occur at two distinct integer coordinates $z$. All the corresponding coordinates are effectively computable. In contrast, for every prescribed modulus $L\ge1$, infinitely many such classes have exactly one integer coordinate and infinitely many explicit rational coordinates and multipliers integral at every prime of $L$. The three-cubes conjecture needs an integral pair on at least one residual. The results here control changes within the same cube class.

## An effective bound for every switch

Put $c=|n|$ and let $G$ be the largest positive integer with $G^3\mid n$. Every repeated class satisfies
$$
M<\min(1153c^9,314928c^8).
$$
For $M>c$, every representation has two nonzero summands of opposite signs. Write $z=gx$, $A=-gy$ with positive coprime $x,y$ and a common **signed** integer $g$. Then $n=g^3(x^3-My^3)$, so $g^3\mid n$ and $|x^3-My^3|\le c$. Once $(x,y)$ is fixed, $n\ne0$ fixes $g$. Consequently two distinct integer coordinates give two distinct reduced positive pairs, even if the original contents or signs differ.

Evertse's theorem gives at most one primitive positive pair of this inequality with $\max(x^3,My^3)\ge\mu_3c^9$, where $\mu_3=3^{77/12}<1153$. For $M\ge1153c^9$ every candidate is above this threshold. Siegel's coefficient bound gives at most one primitive positive pair if $M^{1/2}\ge4(3\sqrt3)^3c^4$. Squaring gives the second bound. Both cutoffs exceed $c$. [Evertse, Chapter II, Theorem 2.1 and the following page](https://ir.cwi.nl/pub/13027/13027D.pdf#page=26) · [Bennett, Pink and Rábai, Lemma 2.2](https://personal.math.ubc.ca/~bennett/BePiRa-PMD-2013.pdf#page=5)

There is a shorter enumeration. At least one coordinate in every repeated class has $|z|<11Gc^3$. To see this, any representation with $z=0$ or same-sign summands already satisfies $|z|^3\le c$. Otherwise both coordinates give reduced positive pairs and one has $x^3<1153c^9$. Enumerate $g>0$ with $g^3\mid n$ and signed integers $|x|<11c^3$. Take the cube-free part of $|n/g^3-x^3|$ whenever nonzero. This also captures the same-sign case by taking $g=1$. There are $O(\tau(c)c^3)$ candidate visits. For each distinct resulting $M>1$, the form $X^3+MY^3$ is irreducible, and the effective Thue algorithm supplies all its integer solutions at level $n$. For $M=1$ use the divisors of $n$ in $(z+A)(z^2-zA+A^2)=n$. This proves finiteness of **all** the exceptional integer coordinates, as well as the cube classes. PARI uses proven field invariants with the flag 1 in `thueinit(x^3+M,1)`. [PARI reference, thueinit and thue](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Polynomials_and_power_series.html#thueinit)

For any integer coordinate on this finite list, whether $D=n-z^3$ is an integral sum of two cubes is itself decidable by divisors. Test signed $h\mid D$ and use $3(x-y)^2=4D/h-h^2$ with $x-y\equiv h\pmod2$. Thus one can find **all** integral three-cube endpoints reachable by changing an integer third coordinate to another integer in its cube class, with no rank hypothesis. An endpoint in a class with a unique integer third coordinate lies outside this enumeration. If $n$ is a cube, the representation with $A=0$ belongs to no nonzero cube class. If one permits that degenerate representation to count for every $M$, then every class attained by any other coordinate automatically gives a pair, and infinitely many $M$ occur. If $n=0$, every nonzero residual has class $M=1$.

As a sharp control, the only repeated classes at $n=3$ are $M=2$ with $(z,A)=(1,1),(-5,4)$ and $M=3$ with $(z,A)=(0,1),(3,-2)$. For $M>3$ two positive reduced solutions would contradict the complete list in Theorem 1.4 below. For $M=1$ reduction modulo nine excludes two cubes summing to three. For $M=2,3$ the same table and the possible same-sign or zero solutions give exactly the pairs displayed. Negate both coordinates for $n=-3$. [Bennett, Pink and Rábai, Theorem 1.4](https://personal.math.ubc.ca/~bennett/BePiRa-PMD-2013.pdf#page=3)

## Infinitely many rational transitions at each fixed target

The tangent at $(z,A)$ on $x^3+My^3=n$ has third intersection $(F_n(z),A H_n(z))$, with
$$
 F_n(z)=\frac{z(2n-z^3)}{2z^3-n},\qquad
 H_n(z)=-\frac{n+z^3}{2z^3-n},\qquad
 n-F_n(z)^3=(n-z^3)H_n(z)^3.
$$
The scalar map already appears in the project. Here its height growth, integral switches and congruences can be controlled uniformly over *all* residual classes. [Earlier tangent construction](fiber_ratio_tangent_contraction.md) · [Checked polynomial identities](RepeatedCoordinateCubeClasses.lean)

For a rational point $[a:b]$ in primitive integer coordinates put $H=\max(|a|,|b|)$ and write $P=a(2nb^3-a^3)$, $Q=b(2a^3-nb^3)$. The two Bézout identities are
$$
4a^2bP+(2a^3-3nb^3)Q=3n^2b^7,\qquad
(2nb^3-3a^3)P+4nab^2Q=3a^7.
$$
Thus $\gcd(P,Q)\mid3n^2$. If $H=|a|$, the second identity gives $\max(|P|,|Q|)\ge H^4/(2c+1)$. If $H=|b|$, the first gives $\max(|P|,|Q|)\ge c^2H^4/(2+c)$, which is at least the same lower bound. In particular
$$
 H(F_n(t))\ge\frac{H(t)^4}{3c^2(2c+1)}.
$$
Any integer start with $|z|^3>3c^2(2c+1)$ therefore produces a strictly height-increasing orbit of rational coordinates in its own class. In fact $\infty$, zero residual points, and zeros of $H_n$ cannot occur on such an orbit, since infinity has height one, and every point with $t^3=\pm n$ has height at most $c^{1/3}$. As all repeated integral classes and all their integral coordinates are finite, **every sufficiently large integer $z$** has precisely one integer coordinate in its class and infinitely many rational coordinates in that class. Distinct such integer anchors give distinct classes.

Given any $L\ge1$, start with any sufficiently large multiple $z$ of $nL$. At every $p\mid L$ put $u=z^3/n$ and work in $\mathbb Z_p$. Here $u\in L\mathbb Z_p$ and $z\in L\mathbb Z_p$. Now
$$
 F_n(z)=z\frac{2-u}{2u-1},\qquad H_n(z)=\frac{1+u}{1-2u}.
$$
The first multiplier belongs to $\mathbb Z_p$ and the second is $1$ modulo $L\mathbb Z_p$. These conditions persist at all iterates because $F_n(z)^3/n$ is $u$ times an element of $\mathbb Z_p$. Thus the rational transitions preserve both starting coordinates modulo $L$ at every prime divisor. In this construction $z$ remains the only integer third coordinate in its class.

There is also a denominator cost for **any** transition. If $w\ne z$ is rational with denominator $d>0$ and $n-w^3=MB^3\ne0$ for rational $B$, then $dB\in\mathbb Z$ since $M$ is cube-free and $M(dB)^3$ is integral. Clearing $d$ gives a repeated class at the integer level $d^3n$. In particular
$$
 M<314928c^8 d^{24}.
$$
For fixed $n$, the least denominator of a distinct rational third coordinate tends to infinity with $|z|$. Indeed only finitely many $M$ can occur when $d$ is bounded, and every fixed $M$ has only finitely many integer anchors by Thue or the divisor argument. This quantifies why arbitrarily good congruence matching does not settle integrality.

## Exact one-tangent test and its distribution over targets

Suppose the input and its tangent output $z,w$ are integers with $z\ne0$, and $n-z^3\ne0$. The tangent equation is equivalent to
$$
 (2z^3-n)(w+2z)=3z^4.
$$
Put $z=ga,w=gb$ with $g>0$ and $\gcd(a,b)=1$. Set $h=b+2a$ and $j=2h-3a$. Both are nonzero, $\gcd(a,h)=1$, and
$$
 nh=g^3a^3j,\qquad
 a^3\mid n,\qquad h\mid3g^3,\qquad
 (2z^3-n)j=3na .
$$
The first identity gives $a^3\mid n$ and $3g^3a^4=h(2g^3a^3-n)$ gives $h\mid3g^3$. Thus $a\mid G$ and $2z^3-n\mid3nG$. After factoring $|n|$, enumerate signed divisors $\delta\mid3nG$. Keep those for which $(n+\delta)/2$ is an integer cube $z^3$ with $z\ne0$ and $n\ne\pm z^3$ (both residuals nonzero), and test $\delta\mid z(2n-z^3)$. Each success gives $w=z(2n-z^3)/\delta$. This tests *all* nontrivial integral tangents, using $O_\epsilon(c^\epsilon)$ divisor candidates, including nonprimitive inputs. The coefficient of $M$ at the output is integral by cube-freeness. To test full endpoint triples, apply the two-cube divisor test above.

Since $2|h|\le|j|+3|a|\le(1+3|a|)|j|$, we have $2|z|^3\le(1+3|a|)|n|$. In particular $|z|^3\le2|n|$ for a cube-free target. For general $0<|n|\le X$, it follows that $g^3\le2X$ because $a\ne0$. For each such $g$, fix a signed divisor $h$ of $3g^3$ and put $U=X^{1/3}/g$. We need
$$
 |a|^3|2-3a/h|\le U^3.
$$
There are $O(1+U)$ integer $a$, uniformly in $h$. For $|a|>2U$, we have $|2-3a/h|<1/8$, hence $|h|<2|a|$ and $|a-2h/3|\le |h|U^3/(3|a|^3)<U$. Sum the count over $g\le(2X)^{1/3}$ and its $O_\epsilon(g^\epsilon)$ signed divisors. The number of targets with even one integral one-tangent transition is $O_\epsilon(X^{1/3+\epsilon})$.

The power is sharp, including the hard residues with two complete integral triples. Take $n=2z^3-1$, $z\equiv-1\pmod3$, $z>1$. Then $n\equiv-3\pmod9$ and two inequivalent triples are
$$
 (z,-1,z),\qquad (-z(3z^3-1),\;3z^3-1,\;3z^4-2z).
$$
This gives $\gg X^{1/3}$ distinct target levels up to $X$; negating the triples covers the opposite sign. These levels also occupy infinitely many rational cube classes. For the polynomial $2(3t-1)^3-1$, avoid its discriminant, leading coefficient and any finite set of primes. A new prime dividing a nonzero polynomial value exists by Schur's elementary argument, and at its simple root one can choose the lift modulo the prime square to give valuation one. Positive large $t$ remains available.

The same upper bound applies to arbitrary finite chains of these tangents, allowing a different distinguished coordinate at each move. Consider a last step that starts nonintegrally and lands integrally at a noncube level. Its input distinguished coordinate is already integral, since its reduced denominator divides that of its image. An input coordinate zero makes the step the identity. Hence the last step is counted above. Cube levels contribute only $O(X^{1/3})$ further possibilities. [Final-step lemma in Lean](FiberRatioTangentContraction.lean)

Even for an actual nonintegral-to-integral step the power $1/3$ is achieved in both hard residues. Put $b=48t+11$, $D=(5^3+b^3)/8$, $L=D-1$, $N=(D+1)L^3$. Here $D$ is even and $D\equiv2\pmod9$, so $L$ is odd and $N\equiv3\pmod9$. A rational input of exact denominator two and its integral tangent endpoint at level $N$ are
$$
 L(5/2,b/2,1),\qquad
 (5(D+2)/2,\; b(D+2)/2,\;-(2D+1)).
$$
Indeed the scalar multiplying the pair is $(D+2)/L$. For $t=0$, $N=183\cdot181^3$ and the endpoint is $(460,1012,-365)$. Scaling this example by every positive integer $s\equiv1\pmod6$ preserves denominator two and gives $\gg X^{1/3}$ distinct hard levels up to $X$. Negating yields the opposite residue. Across $t$, the levels occupy infinitely many rational cube classes, because $D+1=(b^3+133)/8$ is a separable cubic and the same prime-divisor argument applies.

The signed-content uniqueness, tangent and Bézout identities, normalized divisibilities, sharp normalized size inequality, the two explicit families, and the small-point implication conditional on Evertse’s large-profile uniqueness are verified in Lean. Evertse, Siegel, effective Thue solution and the summatory bounds are paper arguments. [Lean companion](RepeatedCoordinateCubeClasses.lean)

The GP companion implements the exact signed-divisor and complete class searches. Its finite controls check $n=1$ by the general algorithm and $n=3$ using the published small-class shortcut. Full Thue enumeration can be expensive for larger levels. [Executable GP companion](repeated_coordinate_cube_classes.gp)
