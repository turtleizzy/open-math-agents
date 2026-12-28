# A growing allowance of failed levels in each dyadic shell

This is a paper proof. It extends [the finite-row argument](Dec28XSFinite.md). The [Lean theorem with bounded shell counts](Dec28XSShell.md) remains a separate result.

Write $F(x,y,z)=x^3+y^3+z^3$. Fix $n\in\mathbb Z$, $\delta>0$ and $0<\alpha<1/294$. Then $n$ is a sum of three signed integer cubes if and only if the following finite rows exist for some $K$ and arbitrarily large $N$.

* Start at $T_0=0$ and take $T_{j+1}=T_j+2^j v_j$ for $0\le j<N$, with integer triples $\|v_j\|_\infty\le2$.
* In every interval $[a,2a)$ with $a\ge1$, at most $K(\log N)^\alpha$ indices $j\le N$ may fail
  $$
               2^{j+\lfloor j^\delta\rfloor}\mid F(T_j)-n.
  $$

In particular $\alpha=1/300$ and $\delta=1/2$ work. The rows for different $N$ can be unrelated. The condition on failures may allow more than a constant times $\log N$ failures in total. The [previous finite criterion](Dec28XSFinite.md) also covers some highly clustered failures outside this version. The forward implication follows by taking signed truncations of an integer solution.

## Sparse polynomial congruences

The following quantitative lemma supplies the reverse implication. We give its proof for any integer base $p\ge2$.

Fix $m,d\ge1$. Define
$$
   E_0=0,\qquad E_r=d(E_{r-1}+d+1).
$$
For $0\le r\le m$ there is a constant $C_{m,d,r}$ with this property. Let $A,B,L$ be positive integers with $L\ge C_{m,d,r} B^{E_r}$ and put $H=A2^L$. Suppose

* $S\subset[A,H)$ is a set of integer exponents with at most $B$ members in every $[a,2a)$, $a>0$,
* $U,v_s\in\mathbb Z^m$ have max norm at most $p^{4A}$, and the $v_s$ lie in a rational vector space $V\subseteq\mathbb Q^m$ of dimension at most $r$,
* $P$ is an integer polynomial in $m$ variables of degree at most $d$, with coefficients of absolute value at most $p^A$.

Put $U_J=U+\sum_{s\in S,\ s<J}p^s v_s$. Then
$$
          p^H\mid P(U_H) \quad\Longrightarrow\quad
                   P(U_J)=0\text{ for some }A\le J\le H.        \tag{1}
$$

Allowing real $a>0$ is harmless in applications with integer shells, since at most a constant number of integer shells cover each such interval of positive integers.

### A gap for sums of exponents

For $x\in S$ build a finite tree of depth $d$, starting with residual $R=x$. From a positive residual $R$ take the children $R-y$ for
$$
                   y\in S,\qquad R/(2d)\le y\le 2R.
$$
Repetition is allowed. Each node has at most $c_d B$ children, by covering this interval with a fixed number of dyadic shells. Thus at most $c'_d B^d$ distinct nonzero absolute residuals occur in the entire tree. This count is independent of the number of scales between the smallest and largest frequencies.

Suppose $0<w<\eta<x$ and the interval $[w,\eta]$ contains none of these absolute residuals. If a sum of at most $d$ members of $S$ differs from $x$ by less than $\eta/4$, then a nonempty initial segment in decreasing order has sum within $w$ of $x$. Indeed, while $R>\eta$ the remaining sum lies between $3R/4$ and $5R/4$, so its largest summand is an allowed child. The next residual is at least $-\eta/4$. On first reaching a residual $\le\eta$ its absolute value must therefore be $<w$. This happens at latest when all the summands are used.

### Choosing the bands

We prove (1) by induction on $r$. In dimension zero the claim follows by comparing $|P(U)|\le c_{m,d}p^{(4d+1)A}$ with $p^H$. We may now assume $\dim V=r>0$. Fix a power of two $\rho=2^g>10^5(d+1)$. Increase all minimum lengths below by constants depending only on $m,d,r$ as needed. Define
$$
           b=\lceil C_{m,d,r-1} B^{E_{r-1}}\rceil+4.
$$

Use the upper half of the $L$ logarithmic levels, in the coordinate $\log_2(s/A)$. We choose $d$ decreasing bands $[L_i,H_i)$ with endpoints $A$ times powers of two and $H_i/L_i=2^b$. Each band has a gap $[w_i,\eta_i]$ in the absolute residuals of **all** trees centered at $x\in S\cap[L_i,H_i)$. We also choose a cutoff $A_*$ which is $A$ times a power of two. We require
$$
\begin{gathered}
 H_1\le H/\rho,\quad \eta_i\le L_i/\rho,\quad
 H_{i+1}\le\eta_i/\rho,\\
 A2^{\lceil L/2\rceil}\le A_*,\qquad
 w_i\le A_*/\rho,\qquad A_*\le\eta_i/\rho.
\end{gathered}                                                    \tag{2}
$$

Here is a length check including the dependence on $B$. A band contains at most $Bb$ centers. All its trees contribute at most $D=\lceil c'_d B^{d+1}b\rceil$ forbidden logarithmic values. In a logarithmic interval of length $F_q$ to accommodate $q$ remaining bands, start with a margin of $g$ at the top, then a band of length $b$, then a margin of $g$. Below that, provide $D+1$ disjoint closed subintervals of length $F_{q-1}+2g$, with integer endpoints and one unit of separation. One avoids all forbidden values. Use its endpoints to define $w_i,\eta_i$ and continue inside it, removing $g$ from each end. At $q=0$ use the available lower endpoint for $A_*$. In particular we can take
$$
  F_0=0,\qquad F_q=2g+b+(D+1)(F_{q-1}+2g+1).
$$
This gives $F_d\ll_{m,d,r} B^{d(d+1+E_{r-1})}$. Thus the stipulated length suffices, and every subsequent band and the final cutoff remain inside the preceding gaps with the required margins.

### Clusters and dimension loss

For every center $x$ of band $i$ put
$$
           C_x=\{s\in S:|s-x|<w_i\},\qquad
           W_x=\sum_{s\in C_x}p^s v_s .
$$
All members of $S$ in the indicated neighborhood count, including ones just outside the band. Clusters for a single band are disjoint or identical. If two intersect, their centers are within $2w_i$ and every member of one is within $3w_i$ of the other center. Such a member is a possible first step in the other tree by (2), and its distance to the other center is less than $\eta_i$. The gap therefore puts it in both clusters. Each cluster is an interval in the order on $S$.

If in any band the vectors $W_x$ span a proper subspace of $V$, compress that band. Take $a=2L_i$ and $b'=a2^{b-4}=H_i/8$. Replace every cluster with minimum $s_0\in[a,b')$ by its single contribution $p^{s_0}v'_{s_0}$, where $v'_{s_0}=p^{-s_0}W_x$ is integral. Take the new initial vector to contain all earlier contributions, including each cluster straddling $a$ whose minimum is below $a$. Every exponent in $[a,b')$ is in a cluster. Including the full contribution of a cluster straddling $b'$ preserves the correct congruence modulo $p^{b'}$.

The new support is a subset of $S$ and its vectors have rational span of dimension at most $r-1$. Cluster diameter is $<2w_i$. The new coefficients have norm at most $p^{4A+2w_i+1}$ and the initial vector has norm at most $p^{4A+a+2w_i+1}$, by summing the geometric progression of powers of $p$. These bounds are below $p^{4a}$ by (2) and the large lower margin. Apply induction with initial exponent $a$, length $b-4$, and upper exponent $b'$. Its exact prefix is an original prefix, since each cluster consists of consecutive terms of $S$. If a compressed cutoff falls inside a cluster included by its minimum, take the original cutoff just past that cluster. This stays below $H$. This proves (1) whenever any band loses dimension.

### Isolating a multilinear coefficient

We are left with $W_x$ spanning $V$ in **every** band. Choose one center $x_i$ from each of the first $k$ bands, $1\le k\le d$, and write
$$
                \sigma=\sum_{i=1}^k x_i,\qquad T=100(d+1)A_* .
$$
A sum of at most $k$ frequencies of $S$ within $T$ of $\sigma$ must consist of one member of each $C_{x_i}$. To see this, compare with $x_1$, then $x_2$, and so on. At stage $i$ the residual error relative to $x_i$ is bounded by
$$
                 T+\sum_{j<i}w_j+\sum_{j>i}x_j < \eta_i/4
$$
by (2). The gap lemma removes a nonempty group approximating $x_i$ to within $w_i$. There are at most $k$ summands to begin with, so each of the $k$ groups is a singleton and there is nothing left. Conversely, any such choice has weight within $d A_*/\rho$ of $\sigma$.

Put $U'=U_{A_*}$. Expand
$$
       d!P(U'+X)=\sum_{k=0}^{d} T_k(X,\ldots,X)
$$
with integer symmetric multilinear forms as in [the preceding paper proof](Dec28XSFinite.md). We use $X=\sum_{s\ge A_*} p^s v_s$ over the original support. Descend from $k=d$ to $1$, assuming all higher forms vanish on $V$. A term of weight $s$ in this expansion consists of an integer times $p^s$, where $s$ is the sum of the selected exponents. Constant terms have weight zero.

The sum of the absolute values of the integer factors, without the powers $p^s$, is at most $p^{(5d+2)A_*}$ for large enough $L$. Indeed $\|U'\|_\infty\le p^{4A+A_*}$, all original vectors have norm at most $p^{4A}$, coefficients of $P$ are bounded by $p^A$, and the number of terms is at most $c_{m,d}H^d$. The remaining fixed constants and $H^d$ fit under $p^{A_*}$ uniformly in $A\ge1$, since $A_*\ge A2^{L/2}$.

For the chosen tuple, lower terms of weight $\le\sigma-T$ have total absolute value less than $p^{\sigma-\lceil d A_*/\rho\rceil}$. All other terms and the modulus are divisible by this latter power. Thus the lower total vanishes as an integer. The selected terms of weight within $T$ of $\sigma$ have total absolute value less than $p^{\sigma+T}$. The remaining terms and the modulus are divisible by $p^{\sigma+T}$, since $\sigma+T<H$ by (2). The selected total vanishes too. By the isolation argument this total equals
$$
                    k!\,T_k(W_{x_1},\ldots,W_{x_k}).
$$
All chosen clusters are entirely above $A_*$. The choices in the $k$ bands are independent and span $V$ in each slot. Hence $T_k$ vanishes on $V^k$. After the descent $p^H\mid d!P(U')$, and the same bound on the integer factors forces $P(U')=0$. This finishes the lemma.

## Applying the lemma to signed cubes

Use the construction, notation and rank split in [the finite-row proof](Dec28XSFinite.md). At most $O(K(\log N)^\alpha)$ updates in each dyadic shell are irregular, since either adjacent test can fail. There is a good level above $N/2$. The scale choices $L_i$, the common rational space of regular directions, and $L,Q=L^2$ work unchanged. Here $Q$ grows at least as a fixed power of $N$. After dropping terms beyond the precision in use, the sparse initial vector has norm at most $2^{L+O(1)}$, and the vectors at irregular positions are uniformly bounded.

Apply (1) starting at $A=L$, taking the largest $A2^{L'}$ below the required precision $Q$ or $\lfloor Q/2\rfloor$. Then $L'\gg\log N$, while $B\ll(\log N)^\alpha$. The cutoff is at least $L$, enough for every convergence argument there. Fixed polynomial coefficients satisfy the bound for large rows. The following dimension choices control the exponents.

* In rank zero the polynomial is $F-n$ in three variables of degree three. This gives $E_3=156$.
* In rank two the degree-twelve polynomial there uses the one scalar $S=m\cdot A$ in that argument's notation. Apply the lemma directly to this scalar linear projection, giving $E_1=156$.
* In rank one with $F(v)=0$, use the two scalar linear forms in the preceding proof and degree at most three. This gives $E_2\le48$.
* In rank one with $F(v)\ne0$, the needed polynomial is the discriminant of $F(A+tv)-n$ in $t$. The cubic resultant in the previous argument is its negative times the fixed nonzero leading coefficient, so we can retain that factor to keep the precise modular divisibility. The discriminant has degree at most six in $A$, by the cubic discriminant formula, and is unchanged by translating $A$ along $v$. If $v_1\ne0$ after reordering, it is therefore a polynomial over the rationals in $v_1 A_2-v_2 A_1$ and $v_1 A_3-v_3 A_1$. Indeed substitute $A-(A_1/v_1)v$ before evaluation. Clear the fixed denominators, preserving divisibility and the zero locus, and apply the lemma to these two integer forms. This gives $E_2=6(42+7)=294$.

The inequality $\alpha<1/294$ suffices in every case. With the exact prefixes supplied by (1), the same rank-zero equalities, rank-two normal argument, and rank-one repeated-root argument complete the proof. This result leaves open how to construct the requisite finite rows for every admissible $n$.
