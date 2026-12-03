# A fixed-target square sieve on ordinary near-curve points

For a fixed nonzero admissible $n$, this gives a sufficient one-sided test for an integer representation in one box. Its candidates are ordinary rational points near a real arc. There is **no cubic-root condition modulo their denominator**. The untwisted contribution has a positive lower bound, and the combined contribution of all nontrivial additive conductors up to a fixed power of the height tends to zero. A correlation with the remaining arithmetic weight is open.

Write $F_S(x,y)=x^3+y^3+(S-x-y)^3$. Choose a small compact real interval $I$ on which $F_1(u,f(u))=0$ is a smooth graph with $f''$ bounded away from zero. Choose a nonnegative smooth weight $w(S/B,x/S)$ compactly supported in $(1,2)\times I$ and positive somewhere. Let $\psi$ be smooth, nonnegative, supported in $(-1,1)$, and positive at zero. Fix $0<\eta<1/3$ and put $\delta=B^{-\eta}$. Each candidate integer triple $(S,x,y)$ has geometric weight
$$
 V_B(S,x,y)=w(S/B,x/S)\psi((y-Sf(x/S))/\delta).
$$
By the mean-value theorem, its support satisfies $|F_S(x,y)-n|\le K$, for $K=\lceil cB^2\delta\rceil$ and a fixed sufficiently large $c$. If desired, fix $S,x,y$ modulo $1890$ to the residues of a locally soluble plane and a local triple; the same count below permits this fixed lattice. The [local progression](total_sum_local_progression.md) supplies such residues for every admissible $n$, including $9\mid n$.

## A periodic weight of positive mean that rejects false targets

Take $r=\lceil\log_2(32K)\rceil$ distinct primes in $[r^4,2r^4]$ prime to $6n$ and the fixed lattice modulus. The prime number theorem supplies these for sufficiently large $B$. Let $M$ be their product. At any such $p$ write
$$
 H_j(S,x)=4(n+j-x^3)-(S-x)^3,\qquad D_j(S,x)=3(S-x)H_j(S,x).
$$
Let $I_{0,p}$ be the indicator that $D_0$ is a nonzero square, and $I_{j,p}$ the indicator that $D_j$ is a square, allowing zero. Put $C=\prod I_{0,p}$, $C_j=\prod(I_{0,p}I_{j,p})$ and
$$
 W(S,x)=C(S,x)-\sum_{0<|j|\le K} C_j(S,x).
$$
At any actual candidate with $F_S(x,y)=n+j$ we have $D_j=(3(S-x)(2y-S+x))^2$. Therefore at a false candidate $C_j=C$ and $W\le0$. A **strictly positive** sum of $V_B W$ implies an exact integral representation. This implication does not require $W$ to be positive on every true solution. The finite signed implication and polynomial identities are [kernel-checked](TotalSumDenseMask.lean).

For $p\nmid j$, at all but $O(1)$ values of $S\bmod p$ both $H_0,H_j$ are separable and neither vanishes at $x=S$. Indeed $\partial_x H_j=3(S+x)(S-3x)$, and the exceptional target levels are $S^3$ and $S^3/9$. Also $H_j-H_0=4j$, so the cubics have disjoint roots. The quartics $D_0,D_j$ and their product are then nonsquares as rational functions, the last after removing its double common factor at $x=S$. The quadratic-character bound for squarefree polynomials gives, on averaging over $S,x\bmod p$,
$$
 \overline I_{0,p}=1/2+O(p^{-1/2}),\qquad
 \overline{I_{0,p}I_{j,p}}=1/4+O(p^{-1/2}).
$$
The first estimate holds regardless of $j$. If $p\mid j$, the joint indicator equals $I_{0,p}$ exactly. All constants are absolute for these bounded degrees. For each nontrivial joint additive character the corresponding normalized Fourier coefficients are $O(p^{-1/2})$: for nontrivial $x$-character use the hybrid quadratic/additive bound on the good slices, and for a character in $S$ alone the constant slice mean cancels. The $O(1)$ exceptional slices cost $O(p^{-1})$. Finite changes where a polynomial vanishes have the same error on good slices. One can derive the hybrid estimate by passing to the bounded-genus quadratic covers of the $x$-line and applying the additive-character bound at their poles [Bombieri, On exponential sums in finite fields](https://doi.org/10.2307/2373048).

Since $\sum_{p\mid M}p^{-1/2}=O(1/r)$, multiplication of local means yields $\overline C=(1+O(1/r))2^{-r}$. Put $\omega_j=\omega((j,M))$. The corresponding joint mean is at most $(1+O(1/r))4^{-r}2^{\omega_j}$. Moreover
$$
 \sum_{1\le j\le K}2^{\omega_j}
 =\sum_{e\mid M}\lfloor K/e\rfloor\le K\prod_{p\mid M}(1+1/p)=(1+o(1))K .
$$
Consequently $c_1/K\le\widehat W(0,0)\le c_2/K$ for fixed positive constants. This estimate uses the joint average in $(S,x)$, so it does not restrict $S$ to one residue modulo $M$.

For an additive character $(\alpha,\beta)\in((1/M)\mathbb Z/\mathbb Z)^2$, its joint conductor $e\mid M$ is its order. The primes dividing $e$ are precisely its active CRT components. Multiplication of local bounds and the estimate for $\sum_j2^{\omega_j}$ give
$$
 |\widehat W(\alpha,\beta)|\ll K^{-1} C_0^{\omega(e)}e^{-1/2}.
$$
For summing a full conductor one obtains the stronger aggregate estimate
$$
 \sum_{\operatorname{cond}(\alpha,\beta)=e}|\widehat W(\alpha,\beta)|
 \ll K^{-1} C_0^{\omega(e)}e .
$$
Indeed the sum of absolute Fourier coefficients of any local indicator on $\mathbb F_p^2$ is at most $p$ by Parseval and Cauchy–Schwarz. Apply this bound at its active primes and the local means at all inactive ones, first to $C$ and then to each $C_j$. The factors $2$ or $4$ lost by ignoring the active local means are absorbed into $C_0^{\omega(e)}$.

## An unconditional range of the weighted count

Write $A_B(\alpha,\beta)=\sum V_B(S,x,y)e(\alpha S+\beta x)$ with the fixed lattice restrictions if imposed. Poisson summation in $y$ gives a sum of phases $h S f(x/S)$ with coefficients $\delta\widehat\psi(\delta h)$. A fixed nontrivial lattice modulus changes $h$ to $h/M_0$ and introduces only fixed factors and additive shifts. For $h\ne0$, the second derivative in $x$ has size comparable to $|h|/B$. The one-variable second-derivative estimate and partial summation therefore give an inner sum bounded uniformly in $\beta,S$ by
$$
 O\left(\sqrt{|h| B}+\sqrt{B/|h|}\right).
$$
Summing over $S$ and $h$ gives $O(B^{3/2}\delta^{-1/2})$. For $h=0$ the sum over $(S,x)$ is a smooth two-dimensional lattice sum at scale $B$. For the trivial character its value including the factor $\delta$ is $c_w B^2\delta+O_A(B^{-A})$ with $c_w>0$ (the fixed lattice density is included). For nontrivial characters of conductor $e\le B^c$, $c<1$, Poisson in $(S,x)$ makes it $O_A(B^{-A})$. A fixed auxiliary congruence costs at most a constant in the lower bound $1/(eM_0)$ on the distance from a dual lattice point, since $(M,M_0)=1$.

Thus $A_B(0,0)\asymp K$ for $\eta<1/3$. Without a fixed congruence, the ordinary near-curve count also has positive order $B^2\delta$ throughout $\delta>B^{-1+\epsilon}$ by Huang's Theorem 3 (take an interior subinterval and subtract two denominator cutoffs). The next estimate uses the elementary thicker range. [Huang, Rational points near planar curves and Diophantine approximation](https://arxiv.org/abs/1403.7388)

For any fixed $c>0$, the number of divisors $e\mid M$ below $B^c$ is $B^{o(1)}$. They contain at most $O(\log B/\log\log B)$ of $r=O(\log B)$ available primes, each at least $r^4$; summing the corresponding binomial coefficients gives the claim. Also $C_0^{\omega(e)}=B^{o(1)}$ there. Using the preceding aggregate bound, the entire nontrivial contribution with $e\le E$ is therefore
$$
 \ll K^{-1}B^{3/2}\delta^{-1/2} E B^{o(1)}
 \ll B^{-1/2+3\eta/2+o(1)}E .
$$
In particular this is $o(1)$ for $E=B^{(1-3\eta)/2-\epsilon}$ with fixed $0<\epsilon<(1-3\eta)/2$. The diagonal $\widehat W(0,0)A_B(0,0)$ is bounded below by a positive constant independent of $B$.

Let $R_B$ be the real part of the remaining Fourier sum over $e>E$. If along some unbounded sequence of boxes $R_B\ge-\widehat W(0,0)A_B(0,0)+\gamma$ for any fixed $\gamma>0$, a true triple occurs in each sufficiently large such box. For one representation a single box with a strict margin larger than its actual low-conductor error suffices. No bound here proves that inequality. In particular the argument does not assume the candidates are independent of the arithmetic weight: at a false candidate its own shifted discriminant is an integer square, creating a real correlation at the unresolved conductors. The external analytic estimates and the CRT coefficient bounds are paper arguments.
