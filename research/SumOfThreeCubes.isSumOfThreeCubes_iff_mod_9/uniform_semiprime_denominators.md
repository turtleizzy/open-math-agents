# Prime or semiprime denominators of polynomial height at every prescribed level

For every \(\varepsilon>0\) there is an absolute \(C_\varepsilon\) with the following property. Let \(n\) be any integer outside \(4,5\bmod9\), \(M\ge1\), \(r\in(\mathbb Z/M)^\times\). For **every** real \(Y\ge(2+|n|+M)^{C_\varepsilon}\) there is a rational representation
\[
 n=(a/Q)^3+(b/Q)^3+(c/Q)^3,\qquad Q\equiv r\bmod M .
\]
The exact positive denominator \(Q\) is a prime or a product of two **distinct** primes, each larger than \(Y\). All four integer coordinates have absolute value at most \(Y^{3+\varepsilon}\). For \(n\ne0\) each of the three fractions has reduced denominator \(Q\). The theorem supplies a polynomial bound as the target and modulus both vary. For fixed target and modulus, the translated binary cubic theorem already gives infinitely many *prime* denominators. [Bounded cubic pencils](uniform_progression_chart_height.md) · [Fixed-form prime theorem](prime_progressions_uniform.md)

The proof uses the following binary-form statement. Let \(F\) be a primitive irreducible integral binary cubic, with nonzero leading coefficient and no fixed prime divisor on integer pairs. Restrict to a class \((u,v)=(u_0,v_0)\bmod M\) with \(F(u_0,v_0)\) a unit modulo \(M\). Write \(H\ge2\) for a bound for \(M\), the coefficients, and any required exclusions (including the absolute values of finitely many nonzero resultants). For \(Y\ge H^{C_\varepsilon}\) we find primitive parameter pairs in this class for which \(F(u,v)\) is positive, squarefree, and has one or two prime factors greater than \(Y\). Additional cubic forms of coefficient height at most \(H\) evaluated there have absolute value at most \(Y^{3+\varepsilon}\).

It suffices to prove the binary statement along every sequence \(Y\to\infty,\ H=Y^{o(1)}\). Otherwise, for unbounded integers \(j\) a failing example with \(Y_j\ge H_j^j\) would contradict the sequence statement. All small parameters below are fixed before passing to this limit. No numerical value for \(C_\varepsilon\) is asserted.

## Distribution of the binary cubic on residue lattices

Fix \(0<\sigma\le\min(1/2,\varepsilon/2)\). Put \(X=Y^{1+9\sigma/16}\). Take a square box of side comparable to \(X\) on which \(u,v\) have bounded ratio, \(|v|\asymp X\), and \(F(u,v)\asymp\|F\|_\infty X^3>0\), with absolute comparison constants. One of \(F(i,1)\), \(1\le i\le4\), has absolute value \(\gg\|F\|_\infty\) by interpolation. A small neighborhood and an overall sign give such a box. Denote its area divided by \(M^2\) by \(A\). In particular
\[
 1<F(u,v)<Y^{3+7\sigma/4}
\]
eventually, and all auxiliary cubic coordinates satisfy the same absolute upper bound.

For a prime away from \(M\) let \(t_p\in\{0,1,2,3\}\) count the distinct projective roots of \(F\) modulo \(p\). Primitivity of the coefficients makes this well-defined. The zero density on residue pairs is \(g(p)=(1+(p-1)t_p)/p^2\). At the primes of \(M\) set \(g(p)=0\). Then \(0\le g(p)<1\) and \(g(p)\le3/p\). Use its multiplicative extension on squarefree integers.

For every squarefree \(d\) let \(R_d\) be the error on subtracting \(Ag(d)\) from the count of pairs with \(d\mid F(u,v)\). For each fixed \(b\ge1,\eta>0\),
\[
 \sum_{d\le D}\mu^2(d)b^{\omega(d)}|R_d|
 \ll_{b,\eta} (2HD)^\eta (D+X\sqrt D/M).
\]
Indeed, at \(p\nmid M\), the indicator of \(F=0\) is the sum of the \(t_p\) projective-root line indicators plus \(1-t_p\) times the indicator of the zero vector. This handles primes with no projective roots as well. Multiplication and CRT give, for \(d=mq\), lattices \(mL_{\boldsymbol\alpha}(q)\). The primes of \(m\) enforce the zero vector, the primes of \(q\) select root lines. The latter lattice has determinant \(q\). Intersecting with our class modulo \(M\) gives a translate of \(MmL_{\boldsymbol\alpha}(q)\). The lattice-point error for a square of side \(O(X)\) is \(O(1+X/(Mm\lambda_1))\), where \(\lambda_1\) is the shortest vector length of \(L_{\boldsymbol\alpha}(q)\). This estimate follows by counting parallel rows in a reduced lattice basis, or from the two-dimensional Lipschitz principle. [Lattice point bound, Widmer, Theorem 5.4](https://arxiv.org/pdf/1204.0927)

For \(q\le T\) one has \(\lambda_1\ll\sqrt T\) by Minkowski. A lattice with \(\lambda_1\le B\) contains some nonzero integer pair \(h\) of size \(O(B)\). Its value \(F(h)\) is nonzero by irreducibility, is divisible by \(q\), and has size \(O(H B^3)\). For each \(h\) the number of possible \(q\) and root-line choices, including the bounded weights per prime, is \(O_\eta((2HB^3)^\eta)\) by the divisor bound. This works when the vector is imprimitive. Summing over \(h\), then dyadic \(B\), bounds the sum of \(1/\lambda_1\) by \(O_\eta((2HT)^\eta\sqrt T)\), after decreasing the divisor-bound exponent. The sum over \(m\) in this term converges after extracting \(\sqrt D\), since its weight is \(O((2b)^{\omega(m)}m^{-3/2})\). The constant error terms cost \(D^{1+\eta}\). Summing the area terms gives precisely the CRT density above. In particular, the total weighted error is \(o(A/(\log Y)^4)\) for \(D=Y^{2+17\sigma/16}\), since \(X^2=Y^{2+18\sigma/16}\) and \(H,M=Y^{o(1)}\).

## Cubic root densities above a small power of \(Y\)

Let \(L\) be the splitting field of \(F(T,1)\). Its degree is three or six and its absolute discriminant is \(Y^{o(1)}\). For example, multiplying a root by the leading coefficient makes it integral of polynomial height in \(H\). The cubic field has discriminant polynomial in \(H\), and adjoining the square root of the polynomial discriminant to it gives the splitting field with the same type of bound. At each prime larger than \(Y^\delta\), for any fixed \(\delta>0\) and all sufficiently large indices, \(t_p\) is the number of fixed letters of Frobenius.

The Thorner–Zaman effective Chebotarev theorem, with the exceptional term retained, gives
\[
 \sum_{p\le x}t_p=(1+o(1))\operatorname{Li}(x)
 \quad\text{uniformly for }Y^\delta\le x\le Y^2.
\]
Primes of bad reduction contribute \(O(\log H)\). To see the cancellation of the exceptional term, the root action is transitive and its average number of fixed letters is one. In \(S_3\), the only possible exceptional quadratic character is the sign. The standard two-dimensional Artin factor is an entire Hecke induction from a nontrivial cubic character, and occurs squared in the zeta function of the normal closure. A simple exceptional real zero therefore comes from the quadratic subfield. Its coefficient in the weighted count is \((3\cdot1-1\cdot3)/6=0\), using the identity and the three transpositions. One may use the same order-two subgroup in Theorem 1.4 for both classes. In the cyclic cubic case the two nontrivial Hecke factors are conjugates and cannot supply a simple real zero. The absolute error after summing classes is \(o(\operatorname{Li}(x))\) because \(\log x/\log(2|\operatorname{disc}L|)\to\infty\) and the degree is bounded. [Thorner and Zaman, Theorems 1.1 and 1.4](https://arxiv.org/pdf/1803.02823)

By partial summation the finite measures
\[
 \sum_{Y^\delta\le p\le Y^2}g(p)\,\delta_{\log p/\log Y}
 \quad\text{on }[\delta,2]
\]
converge weakly to \(dt/t\). Replacing \(g(p)\) by \(1/p\) gives the same limit by Mertens. The maximum atom tends to zero. This fixed-window comparison is the only use of prime distribution for a changing field.

## A positive weight for at most two prime divisors

Write \(s=2+\sigma,\ v=s-1,\ \lambda=9v/(10\sigma)\). Sieve out primes up to and including \(Y\), then weight each surviving value by
\[
 1-\lambda\sum_{\substack{Y<p<Y^v\\p\mid F(u,v)}}\left(1-\frac{\log p}{v\log Y}\right).
\]
The coefficient of each pair is at most one. For squarefree \(F\) having at least three prime factors the sum is at least \(3-(3+7\sigma/4)/v\), since retaining the positive parts can only increase the sum. Multiplication by \(\lambda\) gives \(9/8>1\). Thus a positive remaining total supplies a prime or semiprime. [Finite weight argument and integral](UniformSemiprimeWeight.lean)

Here are details of the sieve comparison. Fix a sufficiently small \(\delta>0\). On primes below \(Y^\delta\) take upper and lower fundamental-lemma weights with support \(Y^{\sigma/16}\) in dimension three. Their expectations for independent divisibility of density \(g(p)\) are \(V_0(1+O(\eta_\delta))\), with \(V_0=\prod_{p<Y^\delta}(1-g(p))\gg(\log Y)^{-3}\) and \(\eta_\delta=o(\delta)\) as \(\delta\downarrow0\) for fixed \(\sigma\). The dimension bound follows from \(g(p)\le3/p\), Mertens, and the uniform strict inequality at the bounded small primes. The level-to-sifting exponent is \(\sigma/(16\delta)\), so the fundamental-lemma error decreases faster than any fixed power of \(\delta\). The constants are uniform in the forms. [Friedlander and Iwaniec, *Opera de cribro*, Chapters 6 and 11](https://mathscinet.ams.org/mathscinet/relay-station?mr=2647984) · [Fundamental lemma with remainder, Theorem 2.2](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/superscars-for-arithmetic-point-scatters-ii/3CCB969E058792C1803466AE0EF29136)

On \(Y^\delta\le p\le Y\) take the raw dimension-one Rosser lower weights of level \(Y^s\). When estimating the subtracted term for a prime \(p=Y^t>Y\), use the upper weights of level \(Y^{s-t}\). All levels multiply with the small weights and the distinguished prime, when present, to at most \(Y^{2+17\sigma/16}\). Their errors are covered by the preceding lattice estimate, including the divisor multiplicities from the distinguished prime. To minorize the product of the two sifting indicators, use \(L_0U_1+U_0L_1-U_0U_1\), where \(L_i,U_i\) are pointwise lower and upper weights. One may take \(U_1=1\) in this lower inequality. For the subtracted events the product of both upper weights is a majorant. [Two-layer inequality and endpoint \(s=1\), Grimmelt, Lemma 2.5](https://arxiv.org/pdf/1809.10008#page=18)

For the large-prime weights first evaluate the independent model \(g_*(p)=1/p\) on the indicated strip and zero outside. This model satisfies the dimension-one upper product bound uniformly, since deleting primes decreases every product ratio. The Rosser bounds give a lower expectation at least \((f(s)+o(1))V_*\) and upper expectations at most \((F_1(s-t)+o(1))V_*\), where \(V_*=\prod_{Y^\delta\le p\le Y}(1-1/p)\to\delta\). Here \(f(s)=2e^\gamma\log(s-1)/s\), and \(F_1(h)=2e^\gamma/h\) for \(1\le h\le3\). Both bounds apply on the displayed ranges, including the upper endpoint at \(h=1\). [Iwaniec, Rosser’s sieve](https://www.impan.pl/shop/publication/transaction/download/product/102606?download.pdf=) · [Linear weights and sieve functions](https://arxiv.org/pdf/1809.10008)

The same bounds on the lower expectation and on the *integrated* upper expectation hold for the actual \(g\) up to \(o_\delta(1)\) as \(Y\to\infty\). Indeed each Rosser sum is a finite signed sum over decreasing prime tuples of length at most \(s/\delta\). In logarithmic coordinates its constraints are linear inequalities on partial sums and the last prime, as in the definition of the Rosser weights. For the upper integral include the distinguished coordinate \(t\in[1,v]\) and replace the level exponent by \(s-t\). Products of the finite measures above converge weakly. The polyhedral boundaries and diagonals have limiting product measure zero. The factor \(1-t/v\) is continuous. Consequently these expectations differ from their reference-model versions by \(o_\delta(1)\), uniformly along the proposed sequence. This reasoning uses a fixed window before any limit in \(\delta\).

Combining terms gives a lower bound for the weighted count divided by \(A V_0\) of
\[
 \delta\left(f(s)-\lambda\int_1^v (1-t/v)F_1(s-t)\frac{dt}{t}\right)
       -O_\sigma(\eta_\delta)+o_{\sigma,\delta}(1).
\]
The integral equals \(f(s)(s-2)/(s-1)\), by partial fractions and \(s-v=1\). Hence the expression in parentheses is \(f(s)/10>0\). Choose \(\delta\) small enough first, then let \(Y\) tend to infinity. The weighted count is \(\gg_{\sigma,\delta} A/(\log Y)^3\). [Kernel-checked evaluation of the integral](UniformSemiprimeWeight.lean)

## Large squares, exactness and failed cancellation

If a rough pair is imprimitive, a common prime exceeds \(Y\). Their number in the unrestricted box is \(O(X^2/Y+X\log X+X)\). For a primitive pair with \(p^2\mid F(u,v)\), \(p>Y\), the leading coefficient and discriminant are units at \(p\), so \(v\) is a unit at \(p\) and \(u/v\) belongs to at most three simple root classes modulo \(p^2\). Two different fractions in one class are separated over the reals by at least \(p^2/(C X)^2\), using their cross determinant. A reduced fraction has at most two signed primitive representatives. The ratios range over a bounded interval. Summing \(O(1+X^2/p^2)\) up to \(p\ll \|F\|_\infty^{1/2}X^{3/2}\) costs \(O(X^2/Y+\|F\|_\infty^{1/2}X^{3/2})\). Both deletions are negligible compared with \(A/(\log Y)^3\). The weight removed per pair is at most one. This proves the binary-form assertion, in fact with \(\gg A/(\log Y)^3\) good pairs along the sequence.

For the surface, take the four cubics of the bounded pencil and the class \((1,0)\bmod M\). Its endpoint coefficients are coprime, so it has no fixed prime divisor. The coefficient height and nonzero resultants are \(O((2+|n|+M)^C)\) for an absolute \(C\). At a prime of \(Q=F(u,v)>0\) primitivity of \((u,v)\) and the corresponding resultant show that the numerator is a unit. At \(n=0\) the first numerator suffices for exactness. The cubic identities give the required rational representation. [Projective resultant test](ProjectiveResultant.lean) · [Bounded geometry](uniform_progression_chart_height.md)

If an admissible \(n\) has no integer triple, choose \(M=1\). For every \(Y\ge(3+|n|)^{C_\varepsilon}\) there is a prime \(p\in(Y,Y^{3+\varepsilon}]\) at which multiplication by \(p^3\) takes an unrepresented integer \(m\) to a represented one. Either \(m=n\), or \(m=q^3n\) with one prime \(Y<q<p\). Indeed if \(Q=pq\) with \(q<p\), use \(q\) directly when \(q^3n\) is represented, and otherwise use \(p\) on \(q^3n\). A prime denominator uses \(p=Q\) directly. In all cases \(p\nmid m\). This locates a failure in a polynomial window under the counterexample hypothesis. Establishing that such failures cannot occur would give the missing cancellation argument.

There are in fact \(\gg_\varepsilon Y/(\log Y)^3\) **distinct** such failure primes in the same window. In the lower bound for good pairs, the implicit constant depends only on \(\sigma,\delta\) and the absolute interpolation constants. The sequence argument therefore gives one constant \(c_\varepsilon>0\) and a power threshold uniform in the pencil, after increasing the threshold exponent if needed. With \(M=1\), at least \(c_\varepsilon X^2/(\log Y)^3\) primitive pairs remain. Associate to each pair one of the failing primes in its denominator by the preceding rule. Any assigned prime \(p>Y\) is good for the binary form and gives at most three projective slopes modulo \(p\). In any one slope the determinant spacing above, now modulo \(p\) rather than \(p^2\), gives \(O(1+X^2/p)=O(X^2/Y)\) primitive pairs. Dividing by this uniform multiplicity bound proves the assertion. This lower bound concerns the combined failures on \(n\) and its single-prime twists. It imposes no lower bound on either part separately.

The distribution, geometric heights and analytic sieve in this note are written proofs. Lean checks the weight inequalities, integral and final two-prime implication.
