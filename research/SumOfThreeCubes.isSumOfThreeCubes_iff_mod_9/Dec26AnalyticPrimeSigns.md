# Signs on small primes at one integer target

Fix an integer \(n\). For \(H\ge 1\) take the set \(V_H\) of **distinct positive integer values** in the unrestricted [pair-sum list](Dec26AnalyticUnweightedPrimeTest.md), with its zero and axis conventions. Set \(N=4H^2\). This list uses divisions of ordinary integers and reduction modulo four. Make no comparisons of squareclasses, and assign to each retained value the predetermined weight \(1/v\). At an odd prime use the statistic
\[
                 S_H(p)=\sum_{v\in V_H}\frac{(v/p)}v.
\]

There are absolute constants \(c,c'>0\). In each fixed nonempty Frobenius class of the splitting field of \(T^3-n\), a proportion at least \(c'(1+|n|)^{-4}\) of the primes in \((P/2,P]\) obey
\[
                       S_H(p)>c(1+|n|)^{-2}
\]
for all sufficiently large \(H\), provided \(P=P(H)\to\infty\) and \(\log N\sqrt{\log P/P}\to0\). The constants concern the **relative** proportion within the chosen class. For example \(P=(\log(3H))^{2+\epsilon}\) suffices for every fixed \(\epsilon>0\). For \(n=0\) take the splitting field to be \(\mathbb Q\).

If \(n\) has no representation by three integer cubes, the same lower proportion obeys \(S_H(p)<-c(1+|n|)^{-2}\) in **each** of the same Frobenius classes. In fact the whole limiting law, including its mean, is identical on every class. All three assertions hold simultaneously for the Frobenius classes of the compositum of the splitting fields of any finite list of integral pure cubics. Thresholds in \(H\) may depend on the fixed data. There is no uniform-in-\(n\) threshold assertion.

The arithmetic consequence is a one-sided bound with a fixed positive gap. Fewer negative primes than this threshold on any single class, along any subsequence, would prove an integer representation. This argument actually supplies the stated lower bound on the positive sign for every target. It leaves open the required upper bound on the negative sign for every admissible target.

## The distribution at polylogarithmic prime heights

Write \(v=hm^2\) with \(h\) positive squarefree, and define \(a_h(H)=\sum_{hm^2\in V_H}1/(hm^2)\) only for the proof. Thus \(0\le a_h(H)\le\zeta(2)/h\), and \(a_h(H)\uparrow a_h\) for each fixed \(h\). For independent random signs \(\epsilon_\ell\) indexed by the rational primes, put \(\epsilon_h=\prod_{\ell\mid h}\epsilon_\ell\). Then
\[
                  W=\sum_{h\ge1}^{\rm sf} a_h\epsilon_h
\]
converges in \(L^2\) by orthogonality. Its mean is \(\sum_{m^2\in\cup_H V_H}m^{-2}\), with duplicate equal integers counted once. This sum is positive exactly on represented targets, by the pair-sum reconstruction. The fixed weight keeps the contribution of any particular representation positive as \(H\to\infty\).

Use the uniform measure on the primes in \((P/2,P]\). Replacing each \((v/p)\) by \((h/p)\) makes an error at most \(\sum_{v\le N,\,p\mid v}1/v\ll(1+\log N)/P\), uniformly in \(p\). We next show that restricting the kernel sum to \(h\le Y\) has an \(L^2\)-error with
\[
            \limsup_{H\to\infty}\|\mathrm{tail}_{>Y}\|_{2,p}
                             \ll Y^{-1/2}.                    \tag{1}
\]

For \(h\le P^\eta\), choose a sufficiently small fixed \(\eta>0\). Products of two real characters in this range at the primes under consideration agree with the primitive real character attached to the product squareclass. Its conductor is at most \(16P^{2\eta}\). The total absolute prime mean of all such distinct primitive characters is bounded by an absolute constant, including the principal character and the possible exceptional real character. This follows from the aggregate dyadic form of [Gallagher's theorem as proved by Montgomery and Vaughan, Lemmas 4.1 and 4.3](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf#page=3). Precisely, first bound the sum of the absolute log-weighted dyadic means uniformly by that theorem, retaining the exceptional main term of absolute size \(O(1)\). In applying it to the positive square of the character polynomial, the prime counting and log-weighted means differ by at most a bounded multiplicative factor, since all primes lie in \((P/2,P]\). There is no need to sum errors from individually removing log weights. For each fixed product squareclass \(g\), Cauchy–Schwarz bounds \(\sum_{hj=g\ {\rm in\ squareclasses}} |a_h(H)a_j(H)|\) by the sum of the coefficient squares, since \(j\) is the translate of \(h\) by \(g\). Consequently the squared norm on \(Y<h\le P^\eta\) is \(\ll\sum_{h>Y}h^{-2}\ll 1/Y\).

For dyadic \(K<h\le 2K\) with \(P^\eta\ll K\ll P^2\), [Heath-Brown's quadratic large sieve, Theorem 1](https://doi.org/10.4064/aa-72-3-235-275) bounds the squared norm by
\[
                \ll_\delta (PK)^\delta\log P(1/K+1/P).
\]
Indeed the coefficients have squared sum \(O(1/K)\), and we may extend the sum of nonnegative squares over \(p\) to all odd squarefree outer arguments up to \(P\). Separate odd \(h\) from \(h=2h'\), extracting the common sign \((2/p)\) in the second sum. Choose \(\delta>0\) sufficiently small in terms of \(\eta\). Summing the norms of \(O(\log P)\) bins gives \(o(1)\).

For \(K\gg P^2\) apply the [classical multiplicative large sieve](https://kskedlaya.org/ant/chap-largesieve2.html) directly to the primitive Legendre characters modulo \(p\le P\), with coefficients supported on \(K<h\le2K\). The squared norm is \(\ll(\log P/P)(P^2+K)/K\ll\log P/P\). Summing norms over all \(O(1+\log N)\) bins is \(o(1)\) by hypothesis. Truncation of the last bin and bins crossing the cutoffs only changes the absolute constants. This proves (1). Conditioning on a fixed set of primes of positive density increases norms by at most a bounded factor.

For a fixed \(Y\), the vector of signs on positive squareclasses generated by primes \(\ell\le Y\) is uniform jointly with any fixed Frobenius class specified above, by Chebotarev. Indeed the splitting-field compositum embeds into a Kummer extension of \(\mathbb Q(\zeta_3)\) of odd degree, so its intersection with a totally real multiquadratic extension is trivial. The class may have any fixed positive Chebotarev density. For fixed \(Y\) the coefficients converge to \(a_h\). Letting \(Y\) increase in (1) thus proves weak convergence of the prime statistic to \(W\), and convergence of its mean, also under conditioning. The argument is an application of fixed-field Chebotarev only. For the counting-prime formulation one may use its usual asymptotic in two dyadic endpoints. [Chebotarev's density theorem, effective form of Lagarias and Odlyzko](https://aareyanmanzoor.github.io/assets/articles/lagarias-odlyzko.pdf#page=5)

## A positive sign and a negative-sign obstruction

The \(L^4\)-norm of \(W\) is bounded by an absolute constant. Indeed the fourth moment on every finite truncation is bounded by
\[
            \zeta(2)^4\prod_{\ell}(1+6/\ell^2+1/\ell^4),
\]
on expanding and retaining only square products. The infinite-bound statement follows from \(L^2\) convergence and Fatou. Choose the largest integer \(x\equiv n-1\bmod3\) strictly below \(\sqrt[3]n\). Then \(d=1,\ v_0=(4(n-x^3)-1)/3\) give a positive integer \(v_0\equiv1\bmod4\) in the eventual list, with \(v_0\ll(1+|n|)^{2/3}\). This follows from \(0<\sqrt[3]n-x\le3\). Consequently \(\|W\|_2\ge 1/v_0\), and interpolation gives \(\mathbb E|W|\ge\|W\|_2^3/\|W\|_4^2\gg v_0^{-3}\). Its mean is nonnegative, so \(\mathbb E W_+\gg v_0^{-3}\). Removing the part \(W_+\le c_0v_0^{-3}\) and applying Cauchy–Schwarz gives probability \(\gg v_0^{-6}\) for exceeding that threshold, with an absolute \(c_0>0\). If there is no integral representation the mean vanishes; the identical bound holds for \((-W)_+\). Weak convergence transfers each strict inequality via the open-set lower bound, reducing the absolute constants if necessary.

In particular, for nonzero \(n\) an unrepresented target would have this many negative primes even among the primes splitting completely in \(\mathbb Q(\zeta_3,\sqrt[3]n)\). At such good primes the *complete finite-field count* for the affine ternary cube level is \(p^2+6p+O(\sqrt p)\); when \(p\equiv1\bmod3\) and \(n\) is a noncube mod \(p\) it is \(p^2-3p+O(\sqrt p)\). This follows from the [checked split-prime spectral relation](SplitPrimeFourierCounts.lean). For noncube rational \(n\) those local main terms differ, whereas the limiting weighted distribution proved here is exactly the same. Selecting a fixed local cubic splitting pattern alone cannot increase its limiting mean. This is an analytic paper deduction. The unrestricted candidate reconstruction is [kernel-checked](Dec26AnalyticFullList.lean).
