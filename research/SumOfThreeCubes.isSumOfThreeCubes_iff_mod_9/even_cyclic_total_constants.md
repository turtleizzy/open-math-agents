# Even cyclic isogenies between total-sum planes

Fix $n\in\mathbb Z\setminus\{0\}$ and two rational totals whose sum planes are smooth. Suppose their elliptic curves are joined by a rational cyclic isogeny of even degree $N$. Every prime $p>3$ with $3\nmid v_p(n)$ occurs in the row for $N$ below. In particular, any such prime outside $\{5,11,17,23,29,41,47,53\}$ excludes all even degrees. The necessary condition confines the possible levels to $O(X^{1/3})$ integers of absolute value at most $X$, since their cube-free parts have prime support in this fixed set together with 2 and 3. [Total-sum model](ramified_total_sum.md) · [Kernel-checked calculations](EvenCyclicTotalConstants.lean)

The table gives the sign of $\Phi_N(0,0)$ and its exact prime exponents. Each sum curve has rational three-torsion. If $3\nmid N$, adjoining that subgroup to the rational cyclic kernel gives a rational cyclic subgroup of order $3N$. Applying the rational isogeny degree classification to $N$, and to $3N$ when applicable, gives exactly the five candidates. [Kenku, *On the number of Q-isomorphism classes of elliptic curves in each Q-isogeny class*](https://doi.org/10.1016/0022-314X(82)90025-7)

| $N$ | sign | 2 | 3 | 5 | 11 | 17 | 23 | 29 | 41 | 47 | 53 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | − | 12 | 9 | 9 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 4 | + | 12 | 27 | 18 | 9 | 0 | 0 | 0 | 0 | 0 | 0 |
| 6 | + | 48 | 18 | 36 | 18 | 9 | 0 | 0 | 0 | 0 | 0 |
| 12 | + | 48 | 45 | 72 | 27 | 18 | 18 | 18 | 0 | 0 | 0 |
| 18 | + | 144 | 18 | 108 | 54 | 36 | 18 | 9 | 18 | 18 | 9 |

For total $S$ the invariant is

$$j(S)=\frac{110592\,n^3 S^3}{(S^3-n)^3(9n-S^3)}.$$

In particular $j(0)=0$. For $S\ne0$ write $a=v_p(n)$ and $b=3v_p(S)$. They differ, so both differences in the denominator have valuation $\min(a,b)$. Thus $v_p(j)=3(a-b)>0$ if $b<a$, and $v_p(j)=b-a>0$ if $a<b$. Both invariants lie in the maximal ideal of $\mathbb Z_{(p)}$. The integral-coefficient relation $\Phi_N(j(S),j(S'))=0$ reduces to $\Phi_N(0,0)=0\bmod p$. This step uses only specialization of an integral polynomial identity. [Formula for the invariant](integral_j_total.md) · [Classical modular polynomials and their cyclic-kernel interpretation](https://www-math.mit.edu/~drew/ClassicalModPolys.html)

## Computing the constants

Write $F_N(Y)=\Phi_N(0,Y)$, $A=54000$, $B=12288000$. The two prime polynomials give $F_2=(Y-A)^3$, $F_3=Y(Y+B)^3$. Composing cyclic isogenies of coprime degrees counts each cyclic kernel exactly once. For two consecutive 2-isogenies each of the three order-two subgroups supplies one chain with full two-torsion kernel, returning to the starting curve. Consequently $F_4=(\Phi_2(A,Y)/Y)^3$ and $F_6=\Phi_3(A,Y)^3$. For $F_{12}$ compose $F_4$ with $\Phi_3$. For $F_{18}$ compose $F_6$ with $\Phi_3$ and remove $F_2^4$. Indeed, a noncyclic composite kernel has full three-torsion and an order-two subgroup. For each such order-two subgroup, all four choices of an intermediate order-three subgroup give the same quotient, isomorphic to the original degree-two quotient. This counts labeled kernels with multiplicity also when their quotients have equal invariants. [Sutherland, *On the evaluation of modular polynomials*](https://msp.org/obs/2013/1-1/obs-v1-n1-p26-p.pdf)

At $Y=0$, the last two compositions reduce to $\operatorname{Res}_Z(F(Z),Z(Z+B)^3)=F(0)F(-B)^3$. Lean proves this resultant identity over $\mathbb Z$, checks the prime-polynomial specializations, the exact division at degree 18, the complete table, the valuation and the prime-support implication. PARI constructs all five full polynomials by resultants and separately checks them against products of Hilbert class polynomials. The identification with cyclic isogenies and the rational degree classification are external. [Lean source](EvenCyclicTotalConstants.lean) · [PARI verifier](even_cyclic_total_constants.gp)
