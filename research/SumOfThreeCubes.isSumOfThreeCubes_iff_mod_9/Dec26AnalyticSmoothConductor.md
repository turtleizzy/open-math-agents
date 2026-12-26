# Removing a growing range of conductors from the fixed-level square test

For each fixed integer \(n\), the rectangular square test below has a positive constant Fourier term. The sum of the absolute values of its complete nontrivial conductor blocks with
\[
                         e\le B^{(\log\log\log B)/100}
\]
tends to zero as the integer box size \(B\) grows. Each block includes all additive numerators of its exact joint conductor. The estimate covers every fixed polynomial range in the height. A lower bound on the remaining signed sum would give an integer triple at a prescribed level. All logarithms in the cutoff are natural.

## The finite count

Use integer pairs \(B\le d\le2B,\ -3B\le x\le-9B/4\). Here \(d\) is the sum of the two missing coordinates. Let \(K=24B^2\), \(r=\lceil\log_2(32K)\rceil\), and take any \(r\) distinct primes in \([r^4,2r^4]\), possible for large \(B\). Let \(M\) be their product. Define
\[
 D_t(d,x)=3d(4(t-x^3)-d^3).
\]
At \(p\mid M\), let \(f_{p,0}\) indicate that \(D_n\) is a nonzero square. For \(0<|j|\le K\), let \(f_{p,j}\) indicate that \(D_n\) is a nonzero square and \(D_{n+j}\) is a square, allowing zero in the second condition. Set \(C_j=\prod_{p\mid M}f_{p,j}\), \(W=C_0-\sum_{0<|j|\le K}C_j\).

For \(B^3\ge |n|\) the positive square root \(s\) of \([4(n-x^3)-d^3]/(3d)\) is at most \(7B\). Rounding to the nearest integer \(m\equiv d\bmod 2\) gives
\[
               n+j=x^3+((d+m)/2)^3+((d-m)/2)^3
\]
with \(|j|\le (3d/4)(2s+1)\le K\) for large \(B\). Since \(D_{n+j}=(3dm)^2\), a false rounded triple has \(C_j=C_0\) and \(W\le0\). A strictly positive box sum of \(W\) gives an actual representation. [Lean rounding and signed-transfer lemmas](TotalSumBandlimitedMask.lean)

Write \(\mu_{p,j}=p^{-2}\sum_{d,x\bmod p}f_{p,j}\). If \(p\mid j\), including \(j=0\), the indicator is the central one and \(\mu_{p,j}=1/2+O(p^{-1/2})\). Otherwise \(\mu_{p,j}=1/4+O(p^{-1/2})\). To see this, exclude \(d=0\) and the at most six \(d\)'s satisfying \(d^3=4n\) or \(4(n+j)\). The relevant polynomials in \(x\) are scalar multiples of \(x^3-a\) with \(a=n-d^3/4\) and \(a'=n+j-d^3/4\). Each is squarefree and distinct ones are coprime. The quadratic-character Weil bound on their nonempty products gives the asserted slice means. The exceptional fibers cost \(O(1/p)\). This includes the shift \(n+j=0\). [Multiplicative character sum bound, Theorem 5](https://page.mi.fu-berlin.de/szabo/PDF/SubgraphsPNG.pdf#page=35)

Let \(\omega_j=\omega((j,M))\) for nonzero \(j\). Since \(\sum_{p\mid M}p^{-1/2}=O(1/r)\), the mean of \(C_0\) is \((1+O(1/r))2^{-r}\), and the mean of \(C_j\) is at most \((1+O(1/r))4^{-r}2^{\omega_j}\). Also \(\sum_{1\le j\le K}2^{\omega_j}\le K\prod_{p\mid M}(1+1/p)=(1+o(1))K\). The mean of \(W\) therefore lies between positive absolute multiples of \(1/K\). Multiplying by the number of pairs gives the positive constant term.

## Repeated shifts on the exact-conductor block

For \(e\mid M\) write \(g_{p,j}=f_{p,j}-\mu_{p,j}\). Inverting all additive frequencies of exact conductor \(e\) gives the physical function
\[
          \left(\prod_{p\mid M/e}\mu_{p,j}\right)\prod_{p\mid e}g_{p,j}.
\]
This follows by taking the nonconstant part at exactly the primes of \(e\). The sum of the inactive prefactors for the central and all shifted terms is \(O(K^{-1}4^{\omega(e)})\) by the local means above. It suffices to bound the normalized box average of the active product uniformly in \(j,e\). For \(1<e\le B^{1/2}\) the product has mean zero on the full box modulo \(e\) by CRT. Filling with complete periods bounds its normalized average by \(O(e/B)\).

Write \(L=\log\log B,\ C=(\log L)/100\). For \(B^{1/2}<e\le B^C\), choose a divisor \(e_*\) in \([B^{1/5},B^{1/4}]\) by adjoining primes until reaching \(B^{1/5}\). Divide \(e/e_*\) into blocks \(b_i\) by adjoining primes until reaching \(B^{2/5}\), with a last shorter block allowed. Each \(b_i\le B^{1/2}\); their number \(k\) is at most \(3C+2\). The primes are \(\le2r^4=B^{o(1)}\) and all blocks are pairwise coprime. For sufficiently large \(B\), \(V=2^k\le L^{1/20}\).

Fix \(d\), let \(\mathbb E_x\) average over the rectangular \(x\)-interval, and set \(H=\lfloor B^{1/3}\rfloor\). For functions bounded in modulus by one with \(G\) periodic of period \(b\le B^{1/2}\),
\[
 |\mathbb E_x GF|^2\le O(B^{-1/6})+
 2\mathbb E_{1\le h\le H}\left|\mathbb E_x F(x+hb)\overline{F(x)}\right|.
\]
Shift by \(hb\), average over \(h\), and use Cauchy–Schwarz to remove \(G\). Equal shifts in the expanded square cost \(1/H\); recentering costs \(O(Hb/B)\). The interval length is comparable to \(B\). At each subsequent step the shifted products at the next block are still bounded by one and still have its period. Iterating the displayed bound and Jensen's inequality gives
\[
 \left|\mathbb E_{d,x}\prod_{p\mid e}g_{p,j}\right|^V
 \le A^{kV}\left(B^{-1/6}+
 \mathbb E_{d,h_1,\ldots,h_k}
 \left|\mathbb E_x\prod_{p\mid e_*}\prod_{\nu\in\{0,1\}^k}
 g_{p,j}\!\left(d,x+\sum_i\nu_i b_i h_i\right)\right|\right)
\]
with absolute \(A\). At a step raised to power \(a\le 2^k\), use \((u+v)^a\le 2^{a-1}(u^a+v^a)\); multiplying the losses gives at most the displayed \(A^{kV}\). All the centered functions here are real. [Related periodic van der Corput estimates of Wu and Xi](https://arxiv.org/abs/1603.07060)

## Complete correlations at the remaining primes

Complete the last \(x\)-average to its period \(e_*\), at a cost \(O(e_*/B)\). Its absolute value for fixed \(d,\mathbf h\) is now the product of the absolute values of the individual complete \(x\)-averages at \(p\mid e_*\). These are nonnegative and at most one. Each \((d,\mathbf h)\) residue has weight at most its uniform mass times
\[
                    (1+O(e_*/B))(1+e_*/H)^k=1+o(1).
\]
We may therefore multiply the individual *mean absolute correlations* with \(d,\mathbf h\) complete at each \(p\mid e_*\).

For each \(p\), discard the at most seven exceptional values of \(d\) above. For remaining \(d\), each vertex \(\nu\) has at most six roots over \(\overline{\mathbb F}_p\), from one or two distinct cubics translated by \(\sum_i\nu_i b_i h_i\). Collisions at different vertices constrain \(\mathbf h\) to one of \(O(V^2)\) proper affine hyperplanes, because \(p\nmid b_i\) and the vertices differ. Each has at most \(p^{k-1}\) rational points even when its intercept lies in the algebraic closure. The total fraction of bad \((d,\mathbf h)\) is \(O(V^2/p)\).

For good parameters, off at most \(6V\) values of \(x\), each \(g_{p,j}\) is the sum of a constant of size \(O(p^{-1/2})\) and at most three bounded coefficients times quadratic characters of nonempty branch products at that vertex. This uses \((1+\chi)/2\) off zero together with the local mean formula. Every nonconstant term in the expanded \(V\)-fold product contains a simple root disjoint from every other selected root. Its polynomial is geometrically nonsquare of degree at most \(6V\). The complete normalized correlation is bounded by applying the Weil estimate termwise. Including the all-constant term, omitted \(x\)'s and bad parameters, the mean absolute correlation is at most
\[
                   \exp(O(V)) p^{-1/2}+O(V^2/p)\le p^{-1/3}.
\]
Here the constants inside \(O(V)\) are absolute; \(V\le L^{1/20}\), while \(\log p\asymp L\).

The product costs at most \(e_*^{-1/3}\le B^{-1/15}\). Taking the \(V\)-th root in the repeated-shift bound gives
\[
              \left|\mathbb E_{d,x}\prod_{p\mid e}g_{p,j}\right|
                    \ll \exp(-c\log B/L^{1/20})
\]
with absolute \(c>0\), including the smaller-modulus case. There are at most \(m=O((\log B)(\log L)/L)\) primes in an eligible conductor. Thus
\[
 \log\!\left(\sum_{e\mid M,\ e\le B^C}4^{\omega(e)}\right)
 \le \log\!\left(\sum_{s\le m}\binom rs4^s\right)
       =O((\log B)(\log L)^2/L).
\]
This is smaller than the saving. The prefactors and the box size contribute \(O(B^2/K)\). This proves the asserted estimate for the sum of absolute values of the signed blocks.

## Why the cutoff still matters

A finite obstruction applies to nonnegative square-test majorants on the Boolean bit cube. If \(P\ge0\), \(P(+)\ge1\) at the all-positive vertex, and its Walsh support has \(N\) elements, then \(\mathbb E P\ge1/N\) for independent fair bits. Each Walsh coefficient has absolute value at most \(\mathbb E P\), and evaluating at \(+\) sums all the coefficients. The exact inequality for rational weights is [formalized in Lean](Dec26AnalyticMaskBarrier.lean). The number of subsets whose conductor lies in the proved range is \(B^{o(1)}\). A nonnegative majorant supported just there cannot supply mean \(O(B^{-2})\) for the all-positive event. The obstruction concerns nonnegative masks on quadratic bits. Additional arithmetic information or signed comparisons can change the test.

The conductor estimate is a written proof. A putative unrepresented level can still have its entire positive constant term canceled by the larger conductors.
