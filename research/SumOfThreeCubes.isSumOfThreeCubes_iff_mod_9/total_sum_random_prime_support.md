# A one-sided bound on complete sets of large-conductor frequencies

For each sufficiently large $B$, the auxiliary primes in the [rectangular test](total_sum_bandlimited_rays.md) can be chosen so that the combined real contribution from **all** nonzero additive characters whose conductor contains at most $r/40$ of the $r$ chosen primes is at least $-O(B^{-0.07})$. This includes every character on each such conductor, irrespective of direction or numerator. All the primes themselves can exceed any preassigned function of $B$. The argument is on paper. This does not require a conjecture about primes in short intervals or random values of a character at integers.

The same choice can keep the preceding deterministic result on rational directions. After discarding both collections, the issue is the one-sided bound on characters in the tiny frequency square with more than $r/40$ local prime factors and with no small rational direction. No sign bound for that complement follows here.

## An elementary uniform collision count

Use the same $n,K,J,P_B,Q_B,D_t$ and $r=\lceil\log_2(4096K)\rceil$. Let $U_B$ denote a positive separable envelope
$$
 U_B(d,x)=\{(1+u^2)(1+v^2)\}^{-1}
$$
in the two normalized rectangular coordinates. It dominates $|P_B|+Q_B$ up to a fixed constant. Write $\mathcal H$ for the subgroup of rational squareclasses represented by $1,-1,3,-3$.

The total $U_B$ mass with $D_n=0$ or $[D_n]\in\mathcal H$ is $O(B^{3/2}\log B)$. For zeros, $d=0$ is a line, and for each other $d$ there are at most three possible $x$. For the four squareclasses use an elementary second moment. A bandlimited majorant of $U_B$ is a constant times the product, over the two variables, of $s(t)^2+s(t-1/2)^2$, where $s(t)=\sin(\pi t)/(\pi t)$. The squared sines in the two numerators sum to one, giving the majorant including the bounded range. Call it $V_B$. Its Fourier transform is supported in a square of width $O(1/B)$ and $\sum V_B\ll B^2$.

Take all primes $q\equiv2\bmod3$ between $c\sqrt B$ and $2c\sqrt B$, where $c>0$ is a sufficiently small fixed constant; discard 2 and 3. Their number $N$ is $\gg\sqrt B/\log B$. The complete mean of $\chi_q(hD_n)$ is exactly zero for each $h\in\mathcal H$: on $d\ne0$ use the bijection $x\mapsto x^3$; on $d=0$ the character is zero. For distinct $q,q'$ all nontrivial dual characters modulo $qq'$ lie outside the support square of $\widehat V_B$ by the choice of $c$. Poisson and CRT therefore give
$$
 \sum_{d,x} V_B(d,x)\left|\sum_q\chi_q(h D_n(d,x))\right|^2\ll B^2 N.
$$
On $|d|,|x|\le B^4$ a nonzero square $hD_n$ has $O(1)$ prime factors in the selected range, by its polynomial size. Its inner sum is at least $N-O(1)$. The omitted $U_B$ tail is $O(B^3/B^4)$. This proves the central exceptional bound.

At each pair with $D_n\ne0$ and $d\ne0$, the number of $j\in J$ such that $D_{n+j}=0$, $[D_{n+j}]\in\mathcal H$ or $[D_nD_{n+j}]\in\mathcal H$ is $O(1+\sqrt{|d|K})$. The values at these shifts lie in an integer interval of length $24|d|K$ and are all distinct. In any interval of length $Y$, one nonzero signed squareclass contains $O(1+\sqrt Y)$ integers: use its unique signed squarefree representative and the spacing of consecutive squares. There are at most eight classes. Since $\sum U_B(d,x)\sqrt{|d|}\ll B^{5/2}$, the joint exceptional mass summed over $(d,x,j)$, including all shifts on the centrally exceptional pairs, is
$$
 O(K B^{3/2}\log B+B^2+\sqrt K B^{5/2})=O(B^{7/2}\log B).
$$

## Selecting actual primes and bounding complete conductors

Trim to $|d|,|x|\le B^L$ for large fixed $L$; it can be increased to retain any desired rational-direction bound. Form the finite set of prime divisors in all nonzero $D_n,D_{n+j}$ there. Choose a random quadratic sign character on the generated squareclass group, extending to the group containing $-1,2,3$ and these prime generators, uniformly subject to $\chi(-1)=1$ and $\chi(3)=-1$. Every such vector is realized by arbitrarily large actual primes $p\equiv5\bmod12$. Indeed $p\bmod24$ can prescribe the sign at 2, and quadratic reciprocity and CRT prescribe $p\bmod q$ for each odd $q\ge5$ independently. Dirichlet's theorem supplies primes in the resulting reduced class. Independently choose $r$ such sign vectors, realizing each with a prime exceeding all relevant absolute values and $B^C$ for an arbitrarily large fixed $C$. One may assign disjoint size ranges for the $r$ selections because there are finitely many vectors. No polynomial upper bound on the selected primes is claimed. The exact local means from the preceding note continue to hold.

For $f=C$ or $G_j$, let $f_i$ be its local indicator and $m_i$ its precise local mean at the $i$th prime. The whole Fourier block of characters with active prime set *exactly* $E$ is pointwise equal to
$$
 \prod_{i\notin E}m_i\prod_{i\in E}(f_i-m_i).
$$
This follows by expanding each local indicator into its constant term and all of its other additive characters. Its weighted physical sum automatically includes all numerators at that conductor. Write $m=1/2$ in the central case and $m=1/4$ in the joint case; $m_i=m(1-1/p_i)^2$.

Away from the respective exceptions counted above, independence in the squareclass vector space modulo $\mathcal H$ gives $\mathbb E f_i=m$. Indeed the central bit is uniform, and in the joint case neither bit nor their product belongs to $\mathcal H$. Independence **between the different prime choices** lets the expectation of the displayed block factor over $i$. For $E\ne\varnothing$ at a good point its absolute value is at most $O(m^r B^{-C})$, uniformly in $E$: $|\mathbb E(f_i-m_i)|/m=O(B^{-C})$ on active good primes, and $m_i\le m$ on inactive primes. At all other points it is at most $m^r(3+O(B^{-C}))^{|E|}$, by the range of the local indicators, and the same bound holds for the unaveraged block outside the trim. Independence between different physical points is unnecessary.

It follows that for any fixed nonempty $E$, $k=|E|$, the absolute value of the expected **signed** block contribution is
$$
 \ll (3+O(B^{-C}))^k B^{-1/2}\log B + O(B^{-C}) .
$$
Here the central exceptions cost $2^{-r}B^{3/2}\log B$, and all joint exceptions together cost $4^{-r}B^{7/2}\log B$ before the $k$ factor. The $U_B$ tail contributes $O((3+o(1))^k(2^{-r}+|J|4^{-r})B^3/B^L)$, absorbed by increasing $L$.

By the elementary binomial entropy bound, letting $H_2$ denote binary entropy,
$$
 \sum_{1\le k\le r/40}\binom rk 3^k
 \le (r+1) 2^{r(H_2(1/40)+(\log_2 3)/40)}
 =B^{0.417+o(1)}\quad\text{as an upper bound}.
$$
The numerical constant is rounded upward. Hence the absolute value of the expectation of the **sum** of all these signed blocks is $O(B^{-0.07})$. The blocks are real by conjugation. Some actual prime selection yields the asserted lower bound. This gives a one-sided estimate for that selection, not an absolute estimate for every selection.

## Combining the two exclusions

If the rational directions of the previous note are discarded as well, their intersection with the small-active-set blocks may be handled explicitly. Conditional averaging on a direction replaces $f_i$ in the block by its local line mean. On regular intercepts every active difference is $O(p_i^{-1/2})$, so the sum of absolute bounds over all nonempty $E$ is $O(rB^{-C/2})$ times $m^r$. This holds uniformly on each of the generic directions. On a cube intercept for either of the two exceptional slopes the joint line mean is at most the central line mean, hence at most $1/2+O(p_i^{-1/2})$. The relative active difference there is at most $1+O(p_i^{-1/2})$ for $m=1/4$. Even summing over *all* subsets costs at most $O(2^r)$ times $4^{-r}$, giving the same $O(B^{-1/3})$ total as before. For $b=0,d=0$, each relative difference has absolute value one. For the restricted subset sizes their accumulated factor is at most $B^{2H_2(1/40)+o(1)}< B^{0.34}$, and the baseline contribution from that line is $O(B^{-1})$. The polynomial box tails may be made negligible even after summation, by increasing $L$ and the lower bound on the chosen primes. Thus intersecting the two sets of discarded frequencies changes the asserted signed bound by $o(1)$.
