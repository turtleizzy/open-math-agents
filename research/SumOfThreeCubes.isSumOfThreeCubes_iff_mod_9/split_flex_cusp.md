# Approaching a rational Fermat flex

Write $F(V)=\sum V_i^3$ and $B(X,V)=\sum X_i^2V_i$. Consider an ordinary rational input $X/p=(x,y,z)/p$ with $F(X)=np^3$, $p>3$ split, and $p\nmid xyz$. The pair sum $S=x+y$ is a unit modulo $p$ since $p\mid S$ would imply $p\mid z^3$. If a line with $F(V)=pq$ for a prime $q$ removes $p$, its normalized discriminant is a square. In particular, for an integer $K$,

$$
(3B(V,X))^2-K^2=12F(V)B(X,V).
$$

Adjacent integer squares give $6|B(V,X)|-1\le 12|F(V)B(X,V)|$ whenever the right hand side before absolute values is nonzero. Previously the integral step gave the opposite upper bound $|F(V)|\le3|B(V,X)|+3|B(X,V)|$. Along directions tending to $(1,-1,0)$ with first coordinate of size $H$, the first polar on the left has order $H^2$ and $|B(X,V)|=O_X(H)$. Thus excessively small nonzero cubic values also prevent a square on this approach. [Lean square gap](SplitFlexCusp.lean) · [Lean upper bound](SplitLatticeHeight.lean)

## An almost-prime cofactor at quadratic height

The direction $V=(a,1-a,c)$ has $F(V)=3a^2-3a+1+c^3$. Every ordinary input has choices aligned modulo $p$ for which $p$ divides $F(V)$ exactly once and the normalized discriminant is a square unit in $\mathbb Z_p$. Start with the local solution of the prime-direction construction, multiply by the inverse of its pair sum modulo $p^5$, and preserve the resulting residues of $a,c$ modulo $p^5$. Scaling by a unit preserves the square condition because the raw discriminant is homogeneous of degree four in $V$. The congruence modulo $p^5$ preserves that condition after division by $p^4$. Impose $c>0$ and $c\equiv0\pmod6$ independently. [Local square theorem](SplitLatticeLocalSquare.lean)

On the fixed progression for $a$, the polynomial $F(V)/p$ is positive with negative discriminant. Its values are units at $2,3,p$. At any other prime the leading coefficient is a unit, so the quadratic cannot vanish everywhere. Iwaniec’s theorem gives infinitely many cofactors with at most two prime factors counted with multiplicity. In this family $F(V)\sim3a^2$, and for large $|a|$ the raw discriminant is positive. The almost-prime conclusion uses the analytic theorem outside Lean. [Iwaniec’s theorem](https://doi.org/10.1007/BF01578070)

For a noncube target the family with fixed $c$ eventually fails to yield an integer output. In fact, allow $c=o(|a|^{2/3})$. For an output $(X+mV)/p$ with $m\in\mathbb Z\setminus\{0\}$ we need

$$m^2F(V)+3mB(V,X)+3B(X,V)=0.$$

Dividing by $a^2$, the three coefficients tend to $3,3S,0$, respectively. Thus $m$ stays bounded and eventually equals $-S$. Then the first two new coordinates cancel exactly and the target is a rational cube.

## The cubic cusp at linear height

For the critical scale set $a=3t^3-3et+b$ and $c=-3t^2+2e$. Now

$$F(V)=9(2b-1)t^3-9e^2t^2-9e(2b-1)t+3b^2-3b+8e^3+1.$$

For fixed $e,b$ the height grows cubically in $t$, so the cubic value has order $H$. Every ordinary input admits these directions with $p$ dividing $F(V)$ exactly once and a nonzero square discriminant after normalization modulo $p$. Take $t\equiv0\pmod {6p^5}$. Choose $b$ and $2e$ in the required local classes for $a,c$. Choose also $b>0$, $b\equiv1\pmod5$, $e\equiv4\pmod5$ and $e\equiv0\pmod3$. Modulo 5 the five values before division by $p$ are $3,2,2,2,1$, so this cubic is irreducible. Substitution by the progression is invertible modulo 5. The values are units at $2,3,p$. If another prime divides the leading coefficient it divides $2b-1$. It either misses $e$, leaving a nonzero quadratic coefficient, or divides $e$, leaving constant coefficient $1/4$ in the residue field. Thus there is no fixed prime divisor. The Buchstab–Richert bound gives infinitely many cofactors with at most four prime factors counted with multiplicity. [Richert, *Lectures on Sieve Methods*](https://mathweb.tifr.res.in/Documents/Publications/Lectures/tifr55.pdf#page=177)

For each fixed $e,b$, only finitely many parameters yield an integer square even before requiring the auxiliary cofactor to be prime. Write $R=x-y$ and $k=2b-1$. At a square choose the sign of $K$ to agree with $3B(V,X)$. Their difference $h$ remains bounded as $|t|$ grows, since the difference of their squares grows at most as $t^6$ and $B(V,X)\sim9St^6$. Infinitely many square values would give a constant $h$ for infinitely many $t$. The polynomial

$$6hB(V,X)+h^2+12F(V)B(X,V)$$

would vanish identically. Its top coefficient forces $h=-6kR$. The next two force $RSe^2+kz^2=0$ and $-Rk+e^2 z=0$. Thus $R^2S+z^3=0$, implying $F(X)=xy(x+y)$, a unit modulo $p$. This contradicts $F(X)=np^3$. Lean checks the cubic value and the incompatibility of a constant correction using exact interpolation at seven integer parameters. The bounded-correction finiteness argument is on paper. [Lean interpolation and cubic formula](SplitFlexCusp.lean)

## The quadratic cusp at height to the power two-thirds

Take $V=(d+48dt^3-3ct,\ d-48dt^3+3ct,\ c-24dt^2)$. Then $F(V)=2d^3+c^3-18dc^2t^2$. Write $R'=(x-y)/(x+y)$, $Z=z/(x+y)$ in $\mathbb F_p$. Aligning these directions modulo $p$ reduces to finding a root $u=2t$ of

$$u^3+Zu+R'/3=0.$$

Its discriminant equals $-4Z^3-3(R')^2=1$. Fix a primitive cube root $\omega$ in the residue field, and put $r=\omega^2$. Cardano’s radical is in the cube class of $r(x+ry)/(x+y)$. Indeed one choice is $(\omega-1)(x+ry)/(9(x+y))$ and $(\omega-1)^4=9r$. Its conjugate radical has product $(-Z/3)^3$ with it. A cube radical gives all three roots by Cardano. Conversely a root implies complete splitting since the cubic has square discriminant; Fourier combinations of its three roots provide cube roots of the radicals.

Cyclically permuting $(x,y,z)$ multiplies the class by $r$. The identity behind this rule is

$$(y+rz)(x+y)(x+ry+rz)^3=r(y+z)(x+ry)(x+y+rz)^3.$$

Both line factors are nonzero on an ordinary triple: vanishing of one implies vanishing of the other by the identity, then $y=0$ since $r\ne1$. The other dividing factors are nonzero by the Fermat equation. For $p\equiv4,7\pmod9$, $r$ generates the cyclic group of cube classes, since its order is 3 and the field has no ninth roots of order 9. Exactly one of the three cyclic choices supplies the required root. For $p\equiv1\pmod9$ all cyclic choices have the same cube class. For instance $(4,1,5)$ modulo 19 has no root in any cyclic order. [Lean cyclic identity and value formula](SplitFlexCusp.lean)

For a passing choice take $d=-1$ and normalize the known square-unit local directions to pair sum $-2$. The cubic root is simple, so Hensel lifting gives the parameter $u$ modulo $p^5$ matching both normalized coordinates. This determines $c$ modulo $p^5$ from $c/(2d)=Z+3u^2$. Take $c>2$ odd and divisible by 3 in the resulting class. The cofactor on the resulting progression for $t$ is an irreducible quadratic of positive leading coefficient and negative discriminant. All primes dividing the leading coefficient divide $6pc$. The cofactor is a unit at those primes by its construction at $p$, by the parity of $c$, and by $2d^3=-2$ at odd divisors of $c$. Iwaniec again gives infinitely many values with at most two prime factors. However $F(V)=O(H^{2/3})$ while $B(V,X)$ has order $H^2$ and $B(X,V)=O(H)$. The latter polar can vanish at only finitely many $t$, because its quadratic coefficient is $-24d z^2\ne0$. The square gap rules out all sufficiently large parameters. This final argument and the finite-field cube-class deduction use the fixed identities and ordinary arithmetic on paper.
