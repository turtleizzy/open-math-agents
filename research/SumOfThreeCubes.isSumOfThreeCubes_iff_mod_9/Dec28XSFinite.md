# Finite rows with a logarithmic number of failed levels

This is a **paper proof**. The preceding [bounded shell argument](Dec28XSShell.md) is in Lean. The stronger statements here have a different proof, and they do not settle the general conjecture.

## The criterion

Let $F(x,y,z)=x^3+y^3+z^3$ and fix any signed integer $n$. Fix also any real $\delta>0$. The following are equivalent.

1. $F(a,b,c)=n$ for some ordinary integer triple.
2. There is a constant $K$ such that for arbitrarily large $N$ one can find a finite row $T_0,\ldots,T_N$ of integer triples with
   $$
   T_0=0,\qquad T_{j+1}=T_j+2^j v_j,\qquad \|v_j\|_\infty\le 2
   $$
   for which all but at most $K\log N$ of the indices $0\le j\le N$ satisfy
   $$
                 2^{j+\lfloor j^\delta\rfloor}\mid F(T_j)-n.             \tag{1}
   $$

The rows can change completely with $N$. There is no restriction on how close together their failed levels are. For example, the test with $\delta=1/2$ asks for $\lfloor\sqrt j\rfloor$ extra bits and allows a logarithmic number of failures anywhere in the row. One may additionally require $\|T_j\|_\infty<2^j$ in (2).

The forward implication follows from the signed truncation of an exact triple. At small depths use its least nonnegative residues and switch to the exact entries once they fit. As in the [original dyadic criterion](Dec28XSRecovery.md), each digit has absolute value at most two.

## A lemma on sparse polynomial congruences

Fix a polynomial $P\in\mathbb Z[X_1,\ldots,X_m]$ and constants $B,K,\epsilon>0$, $0\le\beta<1$. For each large integer $N$, take an integer vector $U$ of norm at most $2^{N^\beta}$, a set $S\subset[0,N)$ of at most $K\log N$ integer exponents and integer vectors $v_s$ of norm at most $B$. Define
$$
                    A_J=U+\sum_{s\in S,\ s<J}2^s v_s .
$$
For all sufficiently large $N$, uniformly over those data,
$$
            2^N\mid P(A_N)
            \quad\Longrightarrow\quad
            P(A_J)=0\text{ for some }N^{1-\epsilon}\le J\le N.         \tag{2}
$$
A finite list of polynomials may be substituted simultaneously by taking the sum of their squares. The lemma applies even when neither the vectors nor the exponents are compatible between different $N$.

### Choosing a scale

Suppose there are counterexamples with $N\to\infty$. Throughout the proof we may pass to subsequences. Decrease $\epsilon$ if needed to have $0<\epsilon<1-\beta$. Write $L=\lfloor\log_2 N\rfloor$ and $a(l)=\#\{s\in S:s<2^l\}$. Choose a constant $C$ so large that $a(L)<C\epsilon L/2$ eventually. Let $l$ minimize $a(i)-Ci$ over $0\le i\le L$. Then
$$
        l>(1-\epsilon/2)L,\qquad
        a(l)-a(l-j)\le Cj\quad(0\le j\le l).
$$
Put $H=2^l$. We have $N^\beta=o(H)$ and $N^{1-\epsilon}=o(H)$. The congruence at $N$ gives the same congruence modulo $2^H$ after discarding all exponents at least $H$.

List the remaining exponents in decreasing order, pad by zeros and divide each by $H$. By a diagonal subsequence all fixed ranks have limits in $[0,1]$. Let $\Lambda$ be the set of distinct positive limits. The count bound above shows that each interval $[\theta,1]$ with $\theta>0$ encounters only finitely many ranks, uniformly along the sequence. Each positive limit has finite multiplicity. In particular $\Lambda\cup\{0\}$ is compact and every positive member is isolated.

Group all ranks having the same limit $\lambda>0$ into the integer vector
$$
             B_{\lambda,N}=\sum_{\text{ranks tending to }\lambda}2^s v_s .
$$
For each fixed $\lambda$, its entries have absolute value at most $2^{(\lambda+o(1))H}$ and are divisible by $2^{\lfloor(\lambda-o(1))H\rfloor}$. The sum here is over the exponents in those fixed ranks in the current row. For every compact interval in $(0,1)$ whose endpoints are outside $\Lambda$, eventually these groups account exactly for the actual exponents in that interval after normalization.

### Stabilizing the spaces spanned by the blocks

By another diagonal subsequence, for every finite $E\subset\Lambda$ the rational rank of $\{B_{\lambda,N}:\lambda\in E\}$ is eventually constant. Call it $r(E)$. For $t>0$ let $r(t)$ be the largest $r(E)$ over finite $E\subset(0,t)$. These are integers between $0$ and $m$. Choose $0<\tau<1$, outside $\Lambda$, such that $r(t)=r_0$ for all $0<t\le\tau$.

For every such $t$ we can therefore choose a finite set of $r_0$ frequencies below $t$ giving a basis of the same space $V_N$ eventually. More precisely, first choose one such set below $\tau$ and define $V_N$ as its rational span. For any further fixed choice, the rank of its union with the first set is eventually $r_0$. The same argument puts every fixed block below $\tau$ in $V_N$ eventually. We use only finitely many such assertions simultaneously.

### Isolating sums of positive frequencies

Suppose $a_1,\ldots,a_j\in\Lambda$ have sum $s$ with a unique representation, up to order, by at most $j$ positive members of $\Lambda$, allowing repetitions. This includes the case $j=0$. For all sufficiently small positive $\lambda\in\Lambda$, $s+\lambda$ has the analogous property at length $j+1$. Otherwise take a sequence $\lambda\to0$ with competing representations and pad each by zeros. By compactness we can make each of their $j+1$ entries converge. Every positive limit is eventually constant. They cannot all be positive since the sums vary. Discarding the zeros gives a representation of $s$ by at most $j$ entries, hence exactly the selected $j$ terms. The one remaining term must be $\lambda$.

A sum obtained this way is also isolated among all such sums of at most its length. Indeed, the same compactness argument for a sequence converging to it gives only positive limits, all eventually constant.

Write $d=\deg P$ and assume $d\ge1$, as the constant case is immediate. For each $1\le k\le d$ construct a finite tree of depth $k$. At each node choose a basis of $V_N$ from frequencies sufficiently small for the preceding uniqueness argument and below $\tau/(2d)$. The branches give tuples $(\lambda_1,\ldots,\lambda_k)$ whose sums are positive, less than $\tau/2$, uniquely represented and isolated among sums of at most $k$ positive frequencies. If $r_0=0$ there are no tuples needed. Otherwise choose a common $\eta>0$ less than the distances of all selected sums to zero, to $\tau$, and to every different sum of at most the corresponding length. There are finitely many branches, so this is possible.

### Eliminating the homogeneous pieces

Choose $\theta>0$ outside $\Lambda$ smaller than every selected frequency, with $\theta<\tau$ and $d\theta<\min(\eta/8,\tau/8)$. In the zero-rank case take $\eta=\tau/2$. Write $J=\lceil\theta H\rceil$ and $U'=A_J$. Its height is at most $2^{\theta H+o(H)}$. For all sufficiently late rows,
$$
      P\Big(U'+\sum_{\theta<\lambda<\tau}B_{\lambda,N}\Big)
                \equiv0\bmod 2^{\lfloor\tau H\rfloor}.                  \tag{3}
$$
All blocks in this fixed finite sum lie in $V_N$.

Expand $d!P(U'+X)$ as $\sum_{k=0}^d T_k(X,\ldots,X)$ using symmetric multilinear forms with integer coefficients, taking $T_0=d!P(U')$. Each form may depend on the row. The coefficient sizes are at most $2^{d\theta H+o(H)}$. To see the integrality, expand each ordinary monomial and average each resulting product of $k$ coordinate functionals over its $k!$ permutations. The factor $d!$ clears these denominators.

Descend from $k=d$ to $1$ and suppose all higher forms already vanish on $V_N$. In (3) fix a branch of the $k$th tree, of sum $\sigma$. The expansion now has only products of at most $k$ blocks. The terms of weight $\sigma$ are the evaluations on permutations of precisely the selected tuple. Every other term has weight at most $\sigma-\eta$ or at least $\sigma+\eta$, with the constant term given weight zero. Here weight is the sum of the normalized limiting frequencies of the blocks used.

* The total of the lower terms has absolute value at most $2^{(\sigma-\eta+d\theta+o(1))H}$. The selected and higher terms are divisible by $2^{\lfloor(\sigma-o(1))H\rfloor}$. The congruence therefore forces the lower total to be zero as an integer.
* The selected total has absolute value at most $2^{(\sigma+d\theta+o(1))H}$. The higher terms and the modulus are divisible by $2^{\lfloor(\sigma+\eta-o(1))H\rfloor}$. Hence the selected total also vanishes.

Only finitely many terms occur at the chosen cutoff, which justifies the displayed bounds uniformly over them. By symmetry, the selected total is a positive integer multiple of the evaluation of $T_k$ on the branch. All these evaluations vanish. The last slots at each parent form a basis, so by multilinearity we can free the last slot. Inducting back up the tree proves $T_k|_{V_N^k}=0$.

This leaves $2^{\lfloor\tau H\rfloor}\mid d!P(U')$. The size bound $2^{d\theta H+o(H)}$ forces $P(U')=0$. In the zero-rank case the same conclusion follows directly from (3). Since $N^{1-\epsilon}=o(H)$, this contradicts failure of (2).

## Applying the lemma to the finite rows

Assume (2) of the criterion and $n\ne0$. Decrease $\delta$ if necessary to have $\delta\le1$. Take a sequence of rows with $N\to\infty$. Some good level is above $N/2$, hence $F(T_N)\equiv n\bmod 2^{\lfloor N/2\rfloor}$. Call an update regular if both adjacent levels are good. At most $2K\log N$ updates are irregular. At a regular update Taylor expansion gives
$$
               v_j\cdot D_N\equiv0\bmod 2^{\lfloor j^\delta\rfloor},
               \qquad D_N=(T_{N,1}^2,T_{N,2}^2,T_{N,3}^2).
$$
We used that the odd factor three cancels and $T_N\equiv T_j\bmod2^j$.

Put $L_0=\lfloor N/4\rfloor$, $L_{i+1}=\lfloor L_i^{\delta/4}\rfloor$ for $i=0,1,2$. Let $H_i$ be the rational span of the regular directions occurring at indices $j\ge L_i$. The dimensions are nondecreasing and eventually at most two. Otherwise three independent bounded directions have a nonzero bounded determinant, and the adjugate identity forces all entries of $D_N$ to be divisible by arbitrarily large powers of two. This contradicts $n\ne0$. Thus some $i\in\{0,1,2\}$ satisfies $H_i=H_{i+1}$. Pass to a subsequence fixing $i$, a basis of actual directions from $H_i$, and the dyadic limit $P$ of $T_N$. There are only finitely many possible directions. Then $F(P)=n$.

Take $L=L_{i+1}$ and $Q=L^2$. Here $Q$ grows at least as a fixed positive power of $N$ and is below $N/2$ for large $N$. Each basis direction pairs with $D_N$ to zero modulo $2^{Q+1}$ since $\lfloor L_i^\delta\rfloor\ge L^4$. Separate
$$
      A=T_L+\sum_{\substack{j\ge L,\ j<N\\j\text{ irregular}}}2^jv_j,
      \qquad R=T_N-A\in H_i .
$$
After ignoring exponents at least $Q$, $A$ is an input of the sparse polynomial lemma at precision $Q$. The initial vector has norm at most $2^{L+1}\le2^{Q^{2/3}}$ eventually and there are $O(\log Q)$ exceptional digits. The same applies at precision $\lfloor Q/2\rfloor$. Every exact prefix $A'$ supplied below agrees with $A$ modulo powers of two tending to infinity. The prime denotes truncation.

### Rank zero

Here $A=T_N$, so apply (2) to $F(A)-n$ and obtain $F(A')=n$.

### Rank two

Let $m$ be the cross product of the fixed basis directions, with each $|m_j|\le8$. Put $S=m\cdot A=m\cdot T_N$. The same vector identity as in [the short plane proof](Dec28XSPlane.lean) gives
$$
                     S D_{N,j}\equiv n m_j\bmod 2^Q .
$$
There is a fixed nonzero integral polynomial satisfied by $S$ modulo $2^Q$. To see this, write $u,v,w$ for the cubes of the terminal entries and put $A_1=n^3m_1^3$, $A_2=n^3m_2^3$, $A_3=n^3m_3^3$. With $H=n^2 S^3+A_1-A_2-A_3$ we have
$$
 \big(H^2+4n^2S^3A_1-4A_2A_3\big)^2-16n^2 S^3H^2 A_1\equiv0\bmod 2^Q. \tag{4}
$$
Indeed $u+v+w\equiv n$ and $S^3u^2\equiv A_1$, cyclically. Square $H-2nS^3u\equiv2S^3vw$ and then square the rearranged result. The leading term of (4) is $n^8 S^{12}$.

Apply (2) to (4) with $S=m\cdot A$. The values $m\cdot A'$ are ordinary integer roots of a fixed nonzero polynomial. Along a subsequence they are a fixed integer $S_0$. Thus $m\cdot P=S_0$ and $S_0 P_j^2=n m_j$ exactly. The [normal theorem](Dec28XSPlane.lean) yields an integer triple.

### Rank one

Choose a primitive direction $v=(a,b,c)$ by dividing the fixed basis vector by its positive gcd, at most two. Its entries have absolute value at most two, $v\cdot D_N\equiv0\bmod2^Q$ and $T_N=A+t v$ for $t\in\mathbb Z$ by primitivity.

If $F(v)=0$, the [short digit table](Dec28XSLine.lean) gives $v=(0,1,-1)$ up to sign and permutation. Write the terminal point as $(x,y,z)$, and $s=y+z$, so $x,s$ are integer linear forms in $A$. We have $2^Q\mid s(y-z)$. At least one factor is divisible by $2^{\lfloor Q/2\rfloor}$. If it is $s$, then $x^3\equiv n$ to that precision. If it is $y-z$, then $4x^3+s^3\equiv4n$, using $4(y^3+z^3)=s^3+3s(y-z)^2$. Apply (2) to the corresponding polynomial in $A$. In the latter exact equality $s'$ must be even, giving $n=x'^3+2(s'/2)^3$.

Finally let $f=F(v)\ne0$. Form the cubic $g_A(T)=F(A+Tv)-n$ with fixed leading coefficient $f$. It has $g_A(t)\equiv g_A'(t)\equiv0\bmod 2^Q$, so the integral polynomial $\operatorname{Res}(g_A,g_A')$ in $A$ vanishes to the same precision. This follows directly by multiplying the Sylvester matrix by the column of consecutive powers of $t$ including one, then using its adjugate. Apply (2) to obtain $A'$ with a repeated root $t'$ of $g_{A'}$. A cubic with rational coefficients and nonzero leading coefficient has only one possible repeated root, and it is rational by the Euclidean algorithm or [the repeated-root calculation](Dec28XSArithmetic.lean). Its denominator divides $|f|$ by the rational root theorem.

Pass to a subsequence on which $t$ converges in $\mathbb Z_2$ and $t'$ in $f^{-1}\mathbb Z_2$. Then $A$ and $A'$ have the same dyadic limit $A_\infty$. Both limits of the parameters are repeated roots of $g_{A_\infty}$ and must agree since its leading coefficient is nonzero. In particular $t'\in\mathbb Z_2$ eventually, as this is an open subgroup. The exact dyadically integral point $A'+t'v$ is tangent in the short direction $v$. Apply the [line theorem](Dec28XSLine.lean) to finish.

## What this leaves to construct

For $\delta=1/2$ one may now seek unrelated finite rows with at most $K\log N$ failed tests. Taking arbitrarily many extra digits only at the final level does not give the simultaneous conditions used here. The [fixed-surplus rows](Dec28XSWindow.md) have a surplus tied to their first controlled depth and leave that initial segment uncontrolled. The finite criterion needs a new construction exploiting the allowed residues modulo nine.
