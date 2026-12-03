# Square common denominators in the scaled rational parametrization

Let $n$ be a nonzero integer, take $t\in\mathbb Q^\times$, substitute $r=n/t^3$ in the three rational functions displayed in `isSumOfThreeCubesRat_any`, and multiply the three outputs by $t$. Write $Q(n,t)$ for the **least positive common denominator** of this triple. Some $t$ gives a square $Q(n,t)$ exactly when the following hold.

* $v_2(n)\notin\{2,4\}$.
* Every prime $p\ge5$ has $v_p(n)\ne1$.
* If $v_7(n)=3$, then $n/7^3\not\equiv 2,-2\pmod7$.

In particular, for cubefree $n\equiv \pm3\pmod9$ the exact locus is $|n|=3s^2$ or $6s^2$ with $s$ odd, squarefree and prime to three. The same choice $t=3$ works on this entire locus. The prime $19$ appearing once in $114$ excludes every square common denominator in this family at that level. This property is specific to the displayed three functions. The earlier project theorem addresses integrality of their middle coordinate. [Pinned rational formulas](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/SumOfThreeCubes.lean) · [Previous middle-coordinate obstruction](RationalFamily.lean) · [Richmond's historical paper](https://doi.org/10.1017/S0013091500007604)

## Valuations of the least denominator

Write the scaled coordinates as $(x,y,z)$. The unimodular integral map to $(S,H,J)=(x+y+z,x+y,x+z)$ has inverse $(H+J-S,S-J,S-H)$, so the two ordered triples have the same least common denominator. The displayed rational functions simplify to

$$H=\frac{n^2+3t^6}{6nt^2},\qquad S=\frac{t^2}{H},\qquad J=\frac{n}{3H^2}.$$

All three are nonzero. At a prime $p$, set $N=v_p(n)\ge0$, $k=v_p(t)$, $h=v_p(H)$, and $c=v_p(3)$. Then

$$h=v_p(n^2+3t^6)-v_p(6)-N-2k,\qquad v_p(Q)=\max(0,h-2k,-h,2h-N+c).$$

Here $w_+=\max(0,w)$. The following table gives the exponent for **every** $t$.

| Prime | Condition | $v_p(Q)$ |
|---|---|---|
| $p\ge5$ | $N<3k$ | $(2k-N)_+$ |
| $p\ge5$ | $N>3k$ | $(N-4k)_+$ |
| $p\ge5$ | $N=3k$ | $(2\ell-k)_+$ |
| $p=2$ | $N<3k$ | $(2k+1-N)_+$ |
| $p=2$ | $N>3k$ | $(N+1-4k)_+$ |
| $p=2$ | $N=3k$ | $(2-k)_+$ |
| $p=3$ | $N\le3k$ | $(2k+1-N)_+$ |
| $p=3$ | $N\ge3k+1$ | $(N-4k)_+$ |

In the equal-valuation row at $p\ge5$, put $\ell=v_p((n/p^N)^2+3(t/p^k)^6)$. At $2$ the corresponding unit sum has valuation exactly two, since both unit squares and unit sixth powers are $1\pmod8$. At $3$ the two summands have distinct valuations $2N$ and $1+6k$. The table follows by substituting these valuations into the maximum. At each prime not dividing $6n$ the exponent is even for every $t$. The table therefore also gives the exact squareclass in $\mathbb Q^\times/(\mathbb Q^\times)^2$ by multiplying the primes with odd rows among $p\mid 6n$. [Lean identities and arithmetic cases](RyleySquareDenominator.lean)

## Choosing the scale

For $p\ge5$ with even $N>0$, take $k=0$. For odd $N\ge5$, take $k=(N-1)/2$, which gives exponent zero. For $N=1$ both possible branches have positive odd exponent. For $N=3$ the only possibility is $k=1$ with $\ell=0$. At every $p\ge5$ other than seven, at least one of the units $1,2$ works for $t/p$, because the difference of the two candidate unit sums is $3(2^6-1)=189=3^3\cdot7$. At $p=7$ every unit sixth power is one, so the failure is precisely $n/7^3\equiv\pm2\pmod7$.

At $2$, $k=0$ works for odd $N$ and for $N=0$. The three branches give an odd exponent for every integer $k$ if $N=2$ or $N=4$. For $N=6$ use $k=2$, and for even $N\ge8$ use $k=(N-2)/2$. At $3$ choose $k=-1$ for even $N$ and $k=\lceil N/3\rceil$ for odd $N$. In the hard case $N=1$, an even exponent occurs exactly for $k\ge1$, where it equals $2k$.

To make the choices simultaneously start with $t_0=\prod_{p\mid6n}p^{k_p}$. Multiply by a positive integer $c$ prime to $6n$, prescribing its nonzero unit residues for each of the $N=3$ tests and taking $c\equiv1$ at all other primes of $6n$. CRT permits $c\le\operatorname{rad}(6n)\le6|n|$. New primes of $c$ outside $6n$ give an even exponent automatically. This proves sufficiency; the impossible rows prove necessity. One may write the resulting $t=U/V$ in lowest terms with $V\le3$, $|U|\ll |n|^{3/2}$: at primes other than three $k_p\le N/2$, and the possible excess at three is at most $1/2$. With $P=n^2V^6+3U^6$, the unreduced denominator $6|n|U^2V^4P^2$ clears $H,S,J$. Thus the compatible targets have a square denominator $Q(n,t)\ll |n|^{22}$ here.

## All attainable squareclasses

Let $C$ be the product of the primes $p\ge5$ with $v_p(n)=1$. Include the factor $2$ in $C$ if $v_2(n)\in\{2,4\}$, and the factor $7$ if $v_7(n)=3$ and $n/343\equiv\pm2\pmod7$. Let $B$ be the squarefree product of the following primes.

* Always include $3$.
* Include $2$ if $v_2(n)=3$, or if $v_2(n)$ is even and outside $\{2,4\}$.
* Include each $p\ge5$ with $v_p(n)$ odd and at least three, except when $p=7$ already occurs in $C$.

Then **the squarefree parts of $Q(n,t)$ are exactly $Cd$ for $d\mid B$**. In particular $C$ itself is attained. For $p\ge5$ a sufficiently positive $k$ gives the parity of $N$; when $N$ is even the tie row also has even exponent. The choices above realize even parity at every optional odd $N$. For $p=2$, large positive $k$ gives parity $1-N$. For odd $N$ only the tie row can then contribute an odd exponent, which happens exactly at $N=3$. At $3$ the sufficiently negative and sufficiently positive choices of $k$ have opposite parities. The same CRT argument makes independent choices at all optional primes. For $114$ the squarefree parts are exactly $19$ and $57$, and $Q(114,3)=19\,(6\cdot1687)^2$.

### Same-sign witnesses of polynomial height

Every allowed squarefree part $Cd$ above also occurs with **all three coordinates of the sign of $n$**. At $r=3/5$ the unscaled coordinates are $(269/2940,165/196,29/210)$, all strictly positive. Continuity supplies absolute constants $0<\alpha<\beta$ such that for $n>0$ it suffices to take $t\in[\alpha n^{1/3},\beta n^{1/3}]$. For $n<0$ each of the three original functions is odd in $r$, so the same interval with $|n|$ makes them negative. The local restrictions on $t$ are open in the finitely many fields $\mathbb Q_p$ for $p\mid6n$, and every other denominator exponent is even. Weak approximation therefore gives a scale with the required properties.

One can take $Q\ll |n|^{80/3}$ uniformly for this simultaneous sign and squareclass prescription. Write $W=|n|^{1/3}$, $R=\operatorname{rad}(6n)$ and $t_0=\prod_{p\mid6n}p^{k_p}$. Use the earlier even choices where possible. At $p\ge5$ use $k=0$ when odd parity is wanted. At $2$ use $k=0$ for an odd exponent when $N$ is positive and even, and $k=1$ for $N=0,3$. At $3$ use $k=-1$ or $\lceil N/2\rceil$, whose exponents have opposite parities. Thus $1/3\le t_0\ll|n|^{1/2}$ and its denominator divides $3$. As above, there is a residue $c\bmod R$, prime to $R$, giving the required unit tests. Choose $B\equiv1\pmod R$ in the interval $[C_0R\max(1,t_0/W),(C_0+1)R\max(1,t_0/W)]$, with fixed $C_0>(\beta-\alpha)^{-1}$. The interval $[\alpha BW/t_0,\beta BW/t_0]$ has length greater than $R$ and contains an $A\equiv c\pmod R$. Then $t=t_0 A/B$ meets all real and finite restrictions. In lowest terms $t=U/V$, we have $V\le3B\ll|n|^{7/6}$ and $U\ll WV$. The earlier $P$ satisfies $P\ll |n|^2V^6$, so $Q\le6|n|U^2V^4P^2\ll|n|^{17/3}V^{18}\ll|n|^{80/3}$.

## A single explicit scale on the hard levels

For $v_3(n)=1$ write $a=n/3$, $D=a^2+243$. At $t=3$ the coordinates above become $(162a/D,D/(18a),324a^3/D^2)$. Thus

$$Q(n,3)=\begin{cases}9|a|D^2/4,&a\text{ odd},\\18|a|D^2,&a\text{ even}.\end{cases}$$

Indeed $D$ is prime to $3a$. For odd $a$ write $D=4d$ with $d$ odd, using $D\equiv4\pmod8$. The common denominator $36|a|d^2$ is exact: clearing by the corresponding signed denominator gives integral $H,J$ numerators $8d^3,729a^4$, which are coprime. For even $a$ the numerator pair at the signed denominator $18aD^2$ is $D^3,5832a^4$, again coprime. In both cases the stated denominator clears $S$ as well.

For $n=\pm3s^2$ with $s$ odd and $3\nmid s$, the exact denominator is $[3|s|(s^4+243)/2]^2$. For $n=\pm6s^2$ with $3\nmid s$ it is $[6|s|(4s^4+243)]^2$ for either parity of $s$. For example the exact common denominator at $3$ is $366^2$, and at $6$ it is $1482^2$.

The pinned Lean module proves the cube identity, the unimodular invariance of the least denominator, its valuation formula, arithmetic cases and unit tests, the obstruction from a prime of valuation one for the original scaled coordinates, the two exact clearing formulas at $t=3$, and the positive seed. The simultaneous CRT classification and its height bounds are proved above as paper arguments.
