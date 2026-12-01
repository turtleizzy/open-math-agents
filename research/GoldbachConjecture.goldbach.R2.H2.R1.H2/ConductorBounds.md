# Goldbach progression errors on multiples of one conductor

The held step asks for a filtered weighted error at most $n/5$ for every even $n>50000$. Turtleizzy’s proposed fork reduction leaves an ordinary prime-progression estimate of $24n/125$ above one million, together with a finite subgoal. The theorems below use the exact integer cutoff $D=\lfloor\sqrt{\lfloor n/\lfloor n^{1/4}\rfloor\rfloor}\rfloor$. Run `./check_conductors.sh` to compile the original reduction sources, check the bounds and audit the named theorems' axioms.

## Checked bounds

Write $W_r=\sum_{d\le D,(d,n)=1,r\mid d}|\mu(d)|\log(d)/\varphi(d)$, $L=\log n$, and $E_r=\sum_{d\le D,(d,n)=1,r\mid d}|\mu(d)|\log(d)|\theta(n;d,n)-n/\varphi(d)|$. For even $n>10^6$ the kernel verifies

$$
  2rW_r\le L^2,\qquad 2rE_r\le nL^3.
$$

The second inequality bounds the **entire ordinary progression error** contributed by these moduli. If $r\ge10L^3$ the complementary moduli have a budget of $71n/500$, since $E_r\le n/20$.

If $1/2\le\beta\le1$ and $r(1-\beta)^2\ge36$, the kernel also verifies $W_r n^\beta/\beta\le n/36$. Thus a progression estimate with a correction $b/\varphi(d)$ on those multiples, where $|b|\le n^\beta/\beta$, suffices with budget $(24/125-1/36)n$. This assertion controls the correction itself. To apply it to an actual exceptional zero one needs a distribution estimate with that correction and a bound on the zero.

`original_step_of_alternatives` combines either assertion with the proposed fork reduction’s finite subgoal. Its conclusion is the imported proposition `OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H2`; the remaining analytic and finite estimates are explicit hypotheses.

## Reduction to primitive characters

For a primitive character $\chi$ modulo $r$, let $T_\chi(n)=\sum_{p\le n}\chi(p)\log p$ and $M_r(n)=\sum_{\chi\,\mathrm{primitive}\bmod r}|T_\chi(n)-n\mathbf1_{\chi=1}|$. The kernel proves the following sufficient estimate for the proposed fork reduction's infinite ordinary-progression subgoal, at every even $n>10^6$:

$$
\sum_{r=1}^D W_r M_r(n)\;\le\;\frac{47}{250}n.
$$

For each modulus, character orthogonality gives an exact Fourier expansion of the progression sum. A character and the primitive character that induces it agree on primes outside the modulus. The sum of the logarithms of the remaining primes is at most $\log d$. Summing these losses over all characters and moduli incurs at most $n/250$. The remaining analytic hypothesis is explicit in `standard_H2_of_primitive_moments`. The result applies the triangle inequality separately for each character and can discard cancellation that the original progression sum retains.

A floating-point diagnostic using the Fourier transform on each local unit group gives $\sum W_rM_r(n)/n$ about $0.279213$ at $n=1000002$ and $0.342045$ at $n=1000004$. These values suggest the stronger characterwise inequality fails close to the initial cutoff. The kernel-checked theorem `standard_H2_of_tail_moments` permits any larger threshold, retaining the original progression error below it.

## Quantified large conductors

Write $P_r=\sum_{\chi\text{ primitive mod }r}|\sum_{m\le n}\Lambda(m)\chi(m)-n\mathbf1_{\chi=1}|$. The cost of replacing the prime-only moments by $P_r$ is bounded by $(\psi(n)-\theta(n))\sum_{d\le D,(d,n)=1}|\mu(d)|\log d$. The proof injects the primitive characters of all conductors dividing $d$ into the $\varphi(d)$ characters of level $d$.

Suppose the raw primitive mean with weight $r/\varphi(r)$ and upper conductor limit $t$ is at most $a+bt+ct^2+et\sqrt t$ for $R\le t\le D$, with $b,c,e\ge0$ and $R\ge1$. The proved partial-summation bound for $\sum_{R<r\le D}W_rP_r$ is

$$
\frac{L^2}{2}\left[\frac aR+b\left(1+\log\frac DR\right)
+c(2D-R)+e(3\sqrt D-2\sqrt R)\right].
$$

Theorem 1.2 of Akbary and Hambrook gives a raw mean of this form. Its maximum over the summation endpoint includes the fixed endpoint $n$ used here. The Lean proposition `vaughanBound` conservatively uses 49 for their constant $48.83236\ldots$ and $L^4$ for $L^{7/2}$. The theorem `effective_large_conductor_budget` proves that this published mean inequality implies $\sum_{R<r\le D}W_rP_r\le n/500$ when $L\ge10^6$ and $L^8\le R\le D$. Its proof checks the exact integer bound $D^5\le n^2$ and all remaining numerical estimates. The external mean theorem is an explicit hypothesis. Small conductors and the intervening finite range remain in the ordinary Goldbach problem. [Akbary and Hambrook, Theorem 1.2](https://arxiv.org/pdf/1309.2730).

## Arithmetic argument

For squarefree $q$, the sum of $1/\varphi(e)$ over $e\mid q$ equals $q/\varphi(q)$. Indeed, $\varphi(e)\varphi(q/e)=\varphi(q)$ and $\sum_{e\mid q}\varphi(q/e)=q$. Multiplying any squarefree $k\le Y$ coprime to $q$ by each $e\mid q$ preserves squarefreeness and gives distinct products, since $\gcd(ke,q)=e$. With $G(Y)=\sum_{m\le Y}\mu^2(m)/\varphi(m)$, this bounds their total weight by $G(qY)\varphi(q)/q$. Apply the bound with $q=2r$ to $k=d/r$. Conductors that are even, nonsquarefree or share a prime factor with $n$ have zero weight. In all cases $2rW_r\le(\log D)G(2D)$.

The proof of $G(Y)\le e(1+\log Y)$ expands the divisor identity once more, removes a restriction from a harmonic sum, and bounds the remaining Euler product by $\exp(\sum_{j=2}^Y1/(j(j-1)))\le e$. For the direct estimate on $E_r$, each prime in the progression gives a distinct positive multiple $n-p$ of $d$. There are at most $\lfloor n/d\rfloor$ such multiples. For the zero correction, $t^2\le e^t$ at $t=(1-\beta)L$ gives the numerical bound.

## Analytic inputs considered

Ralaivaosaona and Razakarinoro's explicit bound $(1-\beta)\sqrt r\ge6.5$ for a positive real zero attached to a **negative fundamental discriminant** implies the checked gap condition for that parity. [Author preprint](https://arxiv.org/abs/2001.05782) and [published article](https://www.sciencedirect.com/science/article/pii/S0022314X25003014).

For large conductors of both parities, Banks's October 2026 preprint states $(1-\beta)\log r\ge0.003$ for $r\ge10^{10}$. Since $\sqrt r/\log r$ increases there, that bound implies the checked gap condition throughout its large-conductor range. The paper follows the October 2026 OpenAI manuscript. Lu, Zaman and Zhao separately give a numerical zero-free interval up to $10^{10}$. These papers are literature inputs and none of the Lean theorems invoke their conclusions. [Banks](https://arxiv.org/abs/2610.15483), [OpenAI manuscript](https://github.com/openai/math/tree/main/preprints/Uniform-exclusion-of-Landau-Siegel-zeros-October-1-2026), and [Lu, Zaman and Zhao](https://arxiv.org/abs/2602.03626).

Akbary and Hambrook give an explicit mean-value theorem for **primitive characters** in their Theorem 1.2. Their direct progression corollary restricts the smallest prime factor of the modulus. Yamada's explicit progression results distinguish a possible exceptional term or exclude multiples of an exceptional conductor. Those hypotheses matter here because the project sums over many squarefree moduli with small prime divisors. [Akbary and Hambrook](https://arxiv.org/abs/1309.2730), [Yamada, part I](https://arxiv.org/abs/1306.5322), and [Yamada, part II](https://arxiv.org/abs/1309.5798).
