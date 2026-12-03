# Removing the entire denominator from a marked Fermat fiber

Let $n,z$ be given integers. Suppose $M=|n-z^3|>1$ is odd and squarefree. Let $A,B,D$ be integers with $D>0$ odd, $\gcd(A,B,D)=1$, and $A^3+B^3=MD^3$. Write $\omega(D)$ for the number of distinct prime factors of $D$, including $\omega(1)=0$. Assume the strict dyadic 2-Selmer group of $E'_M:Y^2+MY=X^3$ vanishes. There is an explicit finite class group test for this last hypothesis for $M\equiv6,7,8\pmod9$. [Ordinary and ray quotient tests](ramified_cube_shift_odd_class.md)

**If $2^{1+\omega(D)}\mid AB$, then $n$ is a sum of three integral cubes, with the given third coordinate $z$.** The two companions come from a rational $2^{\omega(D)}$-division point of $(A/D,B/D)$ which is forced to be integral. If $n-z^3<0$, negate its two coordinates. In particular, a single odd prime-power denominator can be removed when the even numerator is divisible by four. The criterion uses a single rational pair and allows every prime in its denominator to be shared by all the initial data.

## From the numerator to global division

The strict Selmer condition and Kummer theory imply that $E'_M(\mathbb Q)/2\to E'_M(\mathbb Q_2)/2$ is injective. The 2-division field calculation over $\mathbb Q_2$ shows that $E'_M(\mathbb Q_2)[2]=0$. Induct on $e$ to get injectivity of localization modulo $2^e$. Indeed, if $P=2^eR$ locally, it has a global half $Q$ when $e\ge1$. Cancellation of $2$ in the dyadic group gives $Q=2^{e-1}R$ locally, so the induction continues. [2-division field](ramified_cube_shift_odd_class.md) · [Group-theoretic induction in Lean](DyadicIntegralFermatDescent.lean)

Write $a=A/D$, $b=B/D$. The degree-three isogeny from $C_M:a^3+b^3=M$ to $E'_M$ sends $P$ to $(-ab,-a^3)$. Its dual composes with it to multiplication by three. It follows by Bézout that global $2^e$-divisibility of the image implies global $2^e$-divisibility of $P$. [Fermat isogeny](https://people.math.harvard.edu/~elkies/euler_14t.pdf#page=7)

The good reduction of $E'_M$ over $\mathbb F_2$ has three points. Its two nonidentity points are the reductions of the rational points of order three $(0,0)$ and $(0,-M)$. Let $E_j$ be the kernel of reduction modulo $2^j$ for $j\ge1$. One has $[2]E_j=E_{j+1}$. The integral formal multiplication series gives inclusion, since it is $2t+O(t^2)$. Each quotient $E_j/E_{j+1}$ has order two. Also $E_j$ is a compact one-dimensional pro-2 group with an open subgroup isomorphic to $\mathbb Z_2$ and no 2-torsion, hence $[E_j:2E_j]=2$. This proves equality at $j=1$ as well as at deeper levels. [Local index formula, Alpöge–Bhargava–Shnidman §5 and Theorem 7.5](https://arxiv.org/pdf/2210.10730#page=43)

Exactly one of $A,B$ is even. Put $h=v_2(AB)$. If $A$ is even, the isogeny image is congruent to $T=(0,0)$ modulo $2^h$, since its abscissa has valuation $h$ and its ordinate valuation $3h$. If $B$ is even take $T=(0,-M)$ and use $-a^3+M=b^3$. In either case the congruence depth is exactly $h$. Translation is defined on the smooth model, so $\phi(P)-T\in E_h$. The point $T$ is divisible by every power of two inside its rational order-three subgroup. The filtration gives local, and hence global, divisibility of $P$ by $2^{h-1}$.

## Why the division point is integral

For a nontorsion point $Q$ on the homogeneous Fermat cubic let $W_j$ denote the positive primitive denominator of $jQ$. The sequence has $W_i\mid W_j$ for $i\mid j$. The theorem of Everest, Ingram and Stevens says that each $W_j$ with $j>1$ has a prime divisor absent from all preceding terms. Positive odd squarefree $M>1$ excludes the rational torsion exceptions. For $P=2^eQ$, the terms with indices $2,4,\ldots,2^e$ give $e$ distinct prime factors of $D=W_{2^e}$, all outside the support of $W_1$. Hence

$$\omega(W_1)+e\le\omega(D).$$

Take $e=\omega(D)$, using the dyadic hypothesis $h\ge e+1$. This gives $W_1=1$ and supplies the integral pair. More generally, for any verified $k$-division $P=kQ$ on any cube-free nontorsion fiber, $\omega(W_1)+\tau(k)-1\le\omega(D)$ by considering every divisor of $k$ other than one. This latter implication requires neither a Selmer hypothesis nor a rank computation. [Everest–Ingram–Stevens, main theorem and divisibility sequence](https://arxiv.org/pdf/math/0703553#page=2)

The dyadic threshold is sharp: $h$ cannot exceed $1+\omega(D)$ by the same argument with $e=h-1$. For an even denominator the point reduces into the identity class on $E'_M$, and so does any dyadic $2$-power preimage since reduction has order three. At such a point the formal depth is $v_2(D)$, using the isogeny abscissa of exact denominator $D^2$. Consequently $v_2(D)\le\omega(D)$ in that case: a putative equality $v_2(D)=1+\omega(D)$ would give an integral preimage in the identity class, whereas an affine integral pair has affine integral isogeny image. Oddness of $D$ is thus essential to the positive test.

## Two cancellations at prescribed targets

- For the split-prime reduction, $129^3-124^3+133^3=19^3\cdot27\cdot14$ and $133=19\cdot7$. On the fiber $M=35$ the ordinary class group of $\mathbb Q(\sqrt[3]{140})$ is $C_3^2$ and $35\equiv8\pmod9$. Since $4\mid124$, the test removes $19$ and gives $27\cdot14=3^3+2^3+7^3$. The same source pair and cancellation work for every $z\equiv7\pmod9$ with $27m=35+z^3$.
- As a separate application at the ramified prime $3$, $4^3+5^3+15^3=27\cdot132$. The marked fiber $M=7$ has ray group $C_3$. The test removes $3$, giving $132=2^3+(-1)^3+5^3$. The same fiber has the fourth multiple $( -1256/183,1265/183)$ of $(2,-1)$, with denominator $183=3\cdot61$ and $v_2(1256)=3$. The two-prime test recovers an integral pair from this one mixed input.

The GP script certifies the necessary ordinary class groups, units and ray groups. Lean checks the general group induction, the denominator-support accumulation, the affine identities and the displayed integer equalities. The local formal-group facts, class field theory and primitive-divisor statement are external theorems. Without a mixed input passing both the class group and the numerator tests, the argument gives no integral point for an arbitrary prescribed $n$. [Class group and multiplication checks](dyadic_integral_fermat_descent.gp) · [Lean source](DyadicIntegralFermatDescent.lean)
