# Positive rational triples of denominator \(O(n^{11/9+\varepsilon})\) for almost all levels

Fix \(0<\varepsilon<1/9\). For all sufficiently large \(N\), apart from
\[
 O_\varepsilon\big(N^{1-3\varepsilon/4}(\log N)^2\big)
\]
integers \(n\in[N,2N]\), there are
\[
 \gg_\varepsilon N^{3\varepsilon/4}/(\log N)^2
\]
distinct triples of positive rational numbers \(x,y,z\) satisfying
\[
 x^3+y^3+z^3=n,\qquad x,y,z\asymp n^{1/3}
\]
with least common denominator \(O_\varepsilon(n^{11/9+\varepsilon})\). The same lower bound counts triples up to permutations. In every subinterval of length \(N^{8/9+\varepsilon/4}\) inside \([N,2N]\), the exceptional proportion is \(O_\varepsilon(N^{-3\varepsilon/4}(\log N)^2)\).

The argument gives an explicit search for these representations. It improves the denominator exponent from the [uniform rounding bound](rounded_richmond_common_denominator.md) at the cost of an exceptional set. Both statements concern rational points. In particular the [inverse equation for this chart](Dec29AGIQuadratic.md) rules out integral specializations when \(3\parallel n\).

## The parameters and two cancellations

For integer \(n,v,w\) set
\[
\begin{aligned}
 J&=v^3+24vw^2-16w^3,& L&=v^3+6v^2w-24vw^2+8w^3,\\
 M&=(n+J)^2-72n(v-w)w^2,&
 T&=(n+J)^3-108nw^2\big(v(n+J)-wJ\big),\\
 X&=972nv^3w^3+T,& Y&=972nv^3w^3-T,\\
 Z&=108nvw^2(n+L),& C&=18vwM.
\end{aligned}
\]
Then \(X^3+Y^3+Z^3=nC^3\). When \(C\ne0\), use \(x=X/C,\ y=Y/C,\ z=Z/C\), so
\[
 S=x+y=\frac{108nv^2w^2}{M},\qquad
 A=x-y=\frac{T}{9vwM},\qquad
 z=\frac{6nw(n+L)}{M}.
\]

Here is the exact parameter match with earlier notes.

* In [the cubic numerators with quadratic denominator](Dec29AGIQuadratic.md), take the same signed \(v\), \(r=2w/v,\ t=n\). Then \(u=(n+L)/(18v^2w),\ G=-n/v^3,\ D=M/(108v^2w^2)\). The ordered triple is the same. Indeed the earlier \(J,L\) become \(J/v^3,L/v^3\), and the earlier \(H,I\) become \(2(v^3-12vw^2+20w^3)/v^3,(v^3-12vw^2-16w^3)/v^3\). Substitution in the identities for \(B_*,K_*\) gives \(D\) as above and \(P-Q=T/(972v^3w^3)\).
* In [the integer formulas for Richmond's chart](rounded_richmond_common_denominator.md), take \(m=n,\ a=-3v,\ g=2(w-v)\) before any scaling or rounding. Then \(c=6w,\ b=3(n+J),\ H=9M,\ D=-27C\). The earlier numerators \((U-V,V+W-U,U-W)\) equal \(-27(Y,X,Z)\). In particular the two choices of chart differ here by swapping the first two coordinates.

Suppose positive coprime \(d,w\) satisfy
\[
 d\mid v,\qquad d\mid n+8w^3,\qquad w\mid n+v^3. \tag{1}
\]
Then
\[
 d^2w^3\ \mid\ \gcd(X,Y,Z,C).
\]
Indeed \(w\) divides \(n+J\) and \(n+L\), giving \(w^2\mid M\) and \(w^3\mid T\). Also \(d\) divides \(n+L\), and
\[
 M\equiv(n+8w^3)(n+32w^3)\pmod v,\qquad
 T\equiv(n+8w^3)(n+8w^3-36vw^2)(n-64w^3)\pmod {v^2}.
\]
These show \(d\mid M,\ d^2\mid T\) and give the claim. All three coordinates thus have a single positive common denominator
\[
 |C|/(d^2w^3).
\]

## The real range

Put
\[
 \alpha=2/9+\varepsilon/4,\qquad \beta=2/9-\varepsilon/2,\qquad
 W=N^\alpha,\quad D=N^\beta .
\]
Here \(D,W\) denote sizes only. Fix an interval \(\mathcal I\subset[N,2N]\) with left endpoint \(N_0\) and length between \(N^{2/3}W/300\) and \(N^{2/3}W/100\). For all \(n\in\mathcal I\), take parameters in the fixed ranges
\[
 |v+N_0^{1/3}|\le W/100,\qquad W\le w\le16W,\qquad D\le d\le16D .
\]
Write \(P=n^{1/3}\). Then \(|v+P|\le W/50\) by the derivative bound for the cube root, and
\(\delta=(n+v^3)/(P^2w)\) has \(|\delta|\le1\) for large \(N\). Uniformly in these ranges \(w/P=o(1)\), \(v/P=-1+o(1)\) and
\[
 \frac{n+J}{P^2w}=\delta+o(1),\qquad
 \frac{n+L}{P^2w}=\delta+6+o(1),\qquad
 \frac{J}{P^3}=-1+o(1).
\]
Consequently
\[
 \frac{M}{P^4w^2}=\delta^2+72+o(1),\qquad
 \frac{T}{P^6w^3}=\delta^3+108\delta-108+o(1),
\]
\[
 \frac SP=\frac{108}{\delta^2+72}+o(1),\qquad
 \frac AP=-\frac{\delta^3+108\delta-108}{9(\delta^2+72)}+o(1),\qquad
 \frac zP=\frac{6(\delta+6)}{\delta^2+72}+o(1).
\]
In particular \(S>|A|\) with a margin \(\gg P\), and \(x,y,z\asymp P\) are positive. If (1) holds with \(d,w\) coprime, then
\[
 \frac{|C|}{d^2w^3}\ll \frac{P^5}{D^2}\ll N^{11/9+\varepsilon}.
\]

## Counting simultaneous hits

We need only the elementary prime count \(\#\{p\text{ prime}:B\le p\le16B\}\asymp B/\log B\) for large \(B\). For completeness write \(\vartheta(t)=\sum_{p\le t}\log p\). Using \(\prod_{m<p\le2m}p\mid\binom{2m}{m}\le4^m\) for \(m\) a power of two and summing dyadically gives \(\vartheta(t)\le4t\log2\). Conversely, the valuation of \(\binom{2m}{m}\) at each prime \(p\) is at most the number of powers \(p^j\le2m\) with \(j\ge1\), by subtracting the floor sums for the factorials. Thus
\[
 2m\log2-\log(2m+1)
 \le\log\binom{2m}{m}
 \le\vartheta(2m)+\sqrt{2m}\log(2m).
\]
The lower bound follows by the largest term in \((1+1)^{2m}\). Taking \(m=\lfloor8B\rfloor\) proves the prime count by subtraction and comparison of logarithms.

Choose \(w,d\) prime in their ranges. The ranges are disjoint for large \(N\) since \(W/D\to\infty\). For every such pair choose all \(v\) in the fixed interval with \(d\mid v\). There are \(\asymp W/D\) choices, so the list of configurations \(i=(w,d,v)\) has size
\[
 K\asymp W^2/(\log N)^2.
\]
Each specifies one residue class modulo \(wd\) by the last two congruences in (1). Write \(A_n\) for the number of hits and \(\mu=\sum_i 1/(w_i d_i)\asymp W/(D(\log N)^2)\). For the uniform distribution over the \(H\asymp N^{2/3}W\) integers in \(\mathcal I\),
\[
 \mathbb E A_n=\mu+O(K/H).
\]
To estimate \(\mathbb E A_n^2\) sum over ordered pairs of configurations. In the following bounds there is an additional \(O(K^2/H)\) in total for rounding interval counts to integers. Pairs with all four primes distinct contribute at most \(\mu^2\) before rounding, by the Chinese remainder theorem. The diagonal contributes \(\mu\).

* For a fixed first configuration, if \(w_1=w_2\), compatibility requires \(v_1^3\equiv v_2^3\bmod w_1\). There are at most three choices for \(v_2\), since its interval has length less than \(w_1\). Each such \(v_2\ne0\) admits at most one prime \(d_2\) in range because \(D^2>|v_2|\) for large \(N\), using \(2\beta>1/3\). These pairs contribute \(O(K/(WD))=O(\mu)\), even bounding each intersection by a single class of modulus \(w_1d_1\).
* For \(d_1=d_2,\ w_1\ne w_2\), compatibility requires \(w_1^3\equiv w_2^3\bmod d_1\) since \(d_1>2\). Again there are at most three possible residues, giving \(O(W/D)\) choices of \(w_2\), and each gives \(O(W/D)\) choices of \(v_2\). Each compatible intersection has modulus \(w_1w_2d_1\asymp W^2D\). The contribution is \(O(K/D^3)\).

Combining and using \(\mu\le K\) gives
\[
 \frac{\mathbb E(A_n-\mu)^2}{\mu^2}
 \ll \mu^{-1}+\frac{(\log N)^2}{D}+\frac{(WD)^2}{H}
 \ll N^{-3\varepsilon/4}(\log N)^2.
\]
Indeed \(\alpha-\beta=3\varepsilon/4\), \(\alpha+2\beta-2/3=-3\varepsilon/4\), and \(\beta>1/6\). Hence the proportion with \(A_n<\mu/2\) satisfies the same bound.

For each ordered triple the number of hits producing it is at most three. In the notation of [the quadratic chart](Dec29AGIQuadratic.md), the triple fixes \(u=z/S>0\) and \(\lambda=A/S\). Therefore \(r\) solves \(\lambda G-K_*=0\), a polynomial of degree at most three whose coefficients of \(r^3,r^2\) are \(\lambda-2u-1,-6(\lambda+u^2)\). They cannot both vanish since \(u>0\). Each \(r\) fixes \(v^3=-n/G\), then \(w=rv/2\), and then at most one prime \(d\) as above. Passing to unordered triples loses at most a further factor six. Partitioning any of the claimed intervals into intervals of the allowed sizes, assigning shared endpoints just once, proves the result.

## Verification scope

[Dec29AGIDensity.lean](Dec29AGIDensity.lean) imports [PositiveRoundedRichmond.lean](PositiveRoundedRichmond.lean). It checks the match to the integer formulas, the cubic identity, both expansions and the simultaneous divisibility under (1). Its axiom audit uses only the three standard axioms. The comparison with the quadratic chart, estimates, prime count, moment argument and distinctness proof are on paper. The argument does not supply a globally integral triple.
