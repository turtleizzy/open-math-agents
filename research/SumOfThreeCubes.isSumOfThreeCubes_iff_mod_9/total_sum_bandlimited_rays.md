# A rectangular prime test with a small set of possible signed frequencies

Fix a noncube integer $n$. For every fixed $A>0$ there is a one-sided sufficient Fourier test for an integral representation at $n$ with the following properties.

- Its zero-frequency term exceeds a fixed positive constant for all large integer heights $B$.
- Frequencies outside $\|\alpha\|,\|\beta\|\le 6/B$ contribute exactly zero, simultaneously at every conductor.
- All nonzero frequencies $(\alpha,\beta)=t(a,b)\pmod1$ with a primitive integer direction $\max(|a|,|b|)\le B^A$ have combined contribution $o(1)$, simultaneously at every conductor. Here $t\in M^{-1}\mathbb Z/\mathbb Z$. The auxiliary sieve primes, and hence the weight and $M$, depend on $A$.

The new bound uses the conditional density of square values on *every rational parallel line* in a bounded physical box. It leaves the signed correlation on higher-complexity directions inside one small square. It provides no lower bound for that sum.

## Rounding and two bandlimited functions

Use coordinates $d,x$ and write $F=x^3+y^3+(d-y)^3$. Use the box $B\le d\le 2B$, $-3B\le x\le-9B/4$. If $B^3\ge |n|$, the larger box with upper $x$ endpoint $-2B$ admits a choice of integer $y$ satisfying $|F-n|\le K=24B^2$. Indeed the real quantity $q=\sqrt{[4(n-x^3)-d^3]/(3d)}$ lies in $[0,7B]$. Round $(d+q)/2$ with error $e$. Then $F-n=3de(q+e)$. On the smaller box $F\ne0$: Fermat's theorem for exponent three would force a zero coordinate and $x=-d$ or $d=0$. We may therefore omit the shift $j=-n$. [Lean rounding, identities and signed comparison](TotalSumBandlimitedMask.lean)

Use $J=\{j:0<|j|\le K,\ j\ne-n\}$. For each $p$ set $D_t=3d[4(t-x^3)-d^3]$. Let $C_p$ indicate that $D_n$ is a nonzero square, and $G_{j,p}$ indicate additionally that $D_{n+j}$ is square, allowing zero in the second condition. Write $C=\prod C_p$, $G_j=\prod G_{j,p}$. If a rounded point is false, $G_j=C$ at its shift, since $D_{n+j}=(3d(2y-d))^2$.

Normalize the two box coordinates to $u,v\in[-1,1]$, using their centers and half-widths $B/2,3B/8$. Write $s(u)=\sin(\pi u)/(\pi u)$ with $s(0)=1$, and use
$$
 P=(1-u^2-v^2)s(u)^4s(v)^4,\qquad
 Q=(\pi/2)^4 s(u/2)^2s(v/2)^2 .
$$
Pointwise $P\le1_{[-1,1]^2}\le Q$. Write $P_B,Q_B$ for the functions in $d,x$. The signed quantity is the absolutely convergent sum
$$
 L_B=\sum_{d,x\in\mathbb Z}\left[C(d,x)P_B(d,x)-\sum_{j\in J}G_j(d,x)Q_B(d,x)\right].
$$
Each summand is nonpositive outside the box, and is nonpositive inside the box whenever its rounded point is false. Consequently $L_B>0$ forces an integral triple. The Fourier transform of $s$ is the interval indicator $1_{[-1/2,1/2]}$ with the usual endpoint convention. The two transforms are supported in $[-2,2]^2$ and $[-1/2,1/2]^2$ respectively, also after differentiating to account for the polynomial. They are continuous and compactly supported. Poisson summation on the translated, scaled lattice now gives **exact zero** outside the indicated frequency square. One may equivalently periodize the transforms: their Fourier series converge absolutely because $|P|+Q\ll (1+u^2)^{-1}(1+v^2)^{-1}$. There are no angular oscillations or high-frequency truncation errors in this test.

## Exact means

Take $r=\lceil\log_2(4096K)\rceil$ primes $p\equiv5\pmod{12}$ in $[B^C,2B^C]$, for a sufficiently large fixed $C=C(A)$. The prime number theorem in progressions supplies them. Write $M=\prod p$. Take $B$ sufficiently large that $p>2K+6|n|$.

At fixed $d\ne0$ in $\mathbb F_p$, $x\mapsto D_n$ is bijective since cubing is bijective. The translated level gives $D_{n+j}=D_n+h$ with $h=12dj\ne0$. With $\chi$ the quadratic character, the indicators of nonzero squares and squares are $(1+\chi(t)-1_{t=0})/2$ and $(1+\chi(t)+1_{t=0})/2$. Since $\sum_t\chi(t(t+h))=-1$ and $\chi(-1)=1$, the number passing the two tests is $(p-1+\chi(-h)-\chi(h))/4=(p-1)/4$. The zero $d$ slice is empty. Thus
$$
 \mu=\overline C=2^{-r}\prod_p(1-1/p)^2,\qquad \overline{G_j}=2^{-r}\mu.
$$
Write $I_P=\int P=4/9-2/(3\pi^2)>0$ and $I_Q=\int Q=\pi^4/4$. These follow from $\int s^4=2/3$, $\int t^2s(t)^4\,dt=1/(2\pi^2)$ and $\int s^2=1$. The middle integral also follows by expanding $\sin^4$ as a linear combination of $1-\cos(2\pi t)$ and $1-\cos(4\pi t)$ and using Plancherel for the interval. Only the zero dual-lattice translate enters the untwisted sum. Its value is
$$
 (3B^2/16)\mu\,(I_P-|J|2^{-r}I_Q)\gg1 .
$$

## Projection onto entire lines of additive characters

Let $a,b$ be coprime, $\max(|a|,|b|)\le B^A$. Conditional averaging on the lines with fixed $m=ad+bx\bmod M$ keeps exactly the Fourier terms of $t(a,b)$, including the constant. By CRT it factors as the product of the corresponding prime-field averages. Distinct primitive directions up to sign meet only at the constant frequency, since their nonzero determinant has absolute value at most $2B^{2A}<p$. Hence their nonconstant contributions may be added without overcounting.

First truncate the *estimate of each projected correlation* to $|d|,|x|\le T=B^L$, where $L>10+2A$. The Fourier-support assertion applies to the original untruncated functions. The absolute total omitted per direction is $O((1+|J|)B^3/T)$ from their product decay and the bounds $0\le C,G_j\le1$ (also for conditional means). This is $o(B^{-2A})$. Choose $C>12(A+L+10)$. On this integer box $p>|m^3-b^3t|$ for $t=n$ and $t=n+j$, unless the integer on the right is zero, and $p$ exceeds all nonzero coefficients needed below. In particular $p\nmid b(4a^3-b^3)$ when $b\ne0$. The integer $4a^3-b^3$ cannot vanish for a primitive nonzero pair.

For $b\ne0$ set $k=-a/b$, $c=m/b$ in $\mathbb F_p$. On the line $x=c+kd$, put $H_t=4(t-(c+kd)^3)-d^3$. It has odd degree three. For $j\ne0$ the two cubics $H_n,H_{n+j}$ are coprime as their difference is the nonzero constant $4j$. Therefore $D_nD_{n+j}$ is nonsquare as a rational function: after removing a square it is the product of two coprime cubics of odd degree. When $m^3\ne b^3t$ the single factor $d$ of $D_t$ has odd order at zero, so $D_t$ too is nonsquare. For the central $n$, the integer equality is impossible, since $n$ is a noncube. The prime-field character bound for nonsquares of bounded degree, including after removing square factors and omitting their zeros, gives conditional means $1/2+O(p^{-1/2})$ and $1/4+O(p^{-1/2})$ whenever the two single polynomials are nonsquares. The constants are uniform in direction, intercept and shift. [Weil character-sum bound via the quadratic covers, Bombieri](https://doi.org/10.2307/2373048)

If $m^3=b^3(n+j)$ exactly, write the nonzero integer cube $n+j=c_0^3$, so $m=bc_0$. The zero target shift was omitted. The restriction is
$$
 D_{c_0^3}=-3d^2[(4k^3+1)d^2+12c_0 k^2d+12c_0^2 k].
$$
The quadratic has discriminant $-48c_0^2 k(k^3+1)$. For directions with $k\ne0,-1$ over $\mathbb Q$, its reduction is nonzero, since $p$ exceeds the relevant powers of $a,b$, and $p\nmid c_0$. Its leading coefficient is nonzero as above. The polynomial is again nonsquare. Therefore at **every** physical intercept in the box, these generic directions have the two estimates for the conditional means. Their CRT products differ from their exact means by a relative $O(rB^{-C/2})$. Since $\sum |P_B|+Q_B\ll B^2$ and $B^2(\mu+|J|2^{-r}\mu)\ll1$, the sum of the errors over $O(B^{2A})$ directions tends to zero, including the tails already accounted for.

On the two exceptional slopes $k=0,-1$, a cube shift has one exceptional integer line $ad+bx=bc_0$. Its $Q_B$ mass is $O(B)$, since each integer $d$ determines at most one $x$, and the separable bound can be summed in $d$. The conditional joint mean there is bounded by the conditional central mean $O(2^{-r})$. There are $O(K^{1/3}+1)$ nonzero cube shifts. Their exceptional lines therefore cost $O(BK^{1/3}2^{-r})=O(B^{-1/3})$ on each of these two slopes. All other intercepts have the regular bound. Finally $b=0$ is the single direction $(1,0)$ up to sign. The exact slice computation above applies for $d\ne0$, and the missing line $d=0$ costs $O(B(\mu+|J|2^{-r}\mu))$. This finishes the all-conductor ray estimate.

For a representation it now suffices that the real signed contribution on the remaining directions in the central frequency square exceed the negative diagonal by a fixed margin along some sequence of heights. The modulus increases when more directions are requested; the argument proves no uniform passage that exhausts the spectrum of one fixed weight. The Fourier and character estimates in this note are paper arguments. The displayed real rounding bound, signed transfer inequality and exact slice and discriminant identities have pinned Lean proofs.
