# A one-prime test using primes of logarithmic size

Fix any noncube integer \(n\). Its sign and its residue modulo nine are unrestricted. The test below uses every candidate on a specified list, including repetitions. No square test, squarefree factorization or choice of a preferred representative of a squareclass is used to form the statistic.

**Result.** Primes between \(P\) and \(2P\), with \(P=\lfloor\log^{12}(3+T)\rfloor\), suffice to detect a single fixed solution as \(T\to\infty\). A computable signed average is eventually strictly positive for a represented level. For an unrepresented level it is eventually at most \(-c_n/\log(2+P)\), with a different positive constant allowed for each seed. Thus for the general conjecture it suffices to prove that the average is nonnegative for arbitrarily large cutoffs at every admissible noncube. **This lower bound remains open.**

The estimates here are paper proofs using the classical quadratic large sieve, Siegel–Walfisz and determinant bounds. They require neither the Riemann hypothesis nor a Vojta hypothesis. [ShortCriterion](Dec26ShortCriterion.lean) gives the actual statistic and the conditional implication to the original theorem. Its hypotheses are called **UniformBounds** and **Lower**. UniformBounds quantifies over admissible noncubes and their seeds, allowing constants that depend on both. The analytic argument extends to every noncube. It is the part proved analytically below. The Lean proof checks the reduction given these two arguments. [PrimeProducts](Dec26PrimeProducts.lean) and [PrimeBias](Dec26PrimeBias.lean) also prove the finite inequalities in the amplification step.

## The statistic and the two alternatives

Use the [pruned rows](Dec26ARPrunedList.lean) \(r=(x,d,v)\) with \(|x|, |d|,v\le T\) and
\[
\begin{split}
 d\ne0,\quad v\ge0,\quad 3dv&=4(n-x^3)-d^3,\qquad v\equiv d^2\bmod4,\\
 x^2\le v&\quad\text{or}\quad |x|^3\le |n|.
\end{split}
\]
Write \(a(r)=\max(1,v)\) and \(w(r)=1/\sqrt{a(r)}\). A square \(v=u^2\) recovers the triple \(x,(d+u)/2,(d-u)/2\). Conversely put the middle coordinate first in any ordered solution to obtain a row. The extreme coordinates have nonzero sum since \(n\) is a noncube. Replacing zero by one in the test preserves detection.

Choose any fixed row \(s\) as seed. For instance take \(d=1,\ x=n-1-3(|n|+2)\), and \(v=(4(n-x^3)-1)/3\). The congruences and size condition are [verified in Lean](Dec26ShortTest.lean). With \(b=a(s)\), primes \(P<p\le 2P\), \(\lambda=1/\log(2+P)\), define
\[
 S_T(p)=\sum_r w(r)\left(\frac{a(r)}p\right),\qquad
 A_T=\mathbb E_p\left[\left(1-\lambda\left(\frac b p\right)\right)S_T(p)\right].
\]
The expectation is uniform. The prime weights are nonnegative for large \(T\).

For each fixed positive integer \(j\), put \(M_j(T)=\sum_{r:\,j a(r)\ {\rm square}}w(r)\). We will prove that these sums have finite limits and, for every fixed \(L>0\),
\[
 \mathbb E_p\sum_r w(r)\left(\frac{j a(r)}p\right)
        = M_j(T)+O_{n,j,L}((\log P)^{-L}).                                  \tag{1}
\]
In particular
\[
                |A_T-(M_1(T)-\lambda M_b(T))|\le \lambda^2
\]
for all sufficiently large \(T\), by using \(L=3\) at \(j=1,b\). If the level is represented, \(M_1(T)\) is eventually bounded below by the positive weight of any one fixed square row. If the level is unrepresented, it vanishes and \(M_b(T)\ge w(s)\) eventually, by the seed itself. These arguments, including the sign margin \(-w(s)\lambda/2\) in the latter case, are in [ShortSign](Dec26ShortSign.lean).

## How much weight can a class carry?

For a squarefree positive integer \(h\), sum \(w(r)\) over **all** rows with \(a(r)=hu^2\) for some positive integer \(u\), without a cutoff. Call the result \(C_h\). We will use
\[
 C_h\ll_{n,\epsilon} h^{-7/26+\epsilon},\qquad
                 \sum_{h\le K} C_h\ll_n\log(2K).                          \tag{2}
\]
This exponent comes from using two different curves. For \(B\le\sqrt a<2B\), \(B\ge1\), one has \(|x|,|d|\ll_n B\) by the row conditions. Apart from the finitely many zero rows, the weighted mass at \(h\) in this box is at most
\[
  O_{n,\epsilon}\left(B^\epsilon
     \left(B^{-1/10} h^{-1/5}+B^{-1/5}h^{-2/15}\right)\right)                 \tag{3}
\]
by the [uniform conic covering, equation (4)](Dec26AnalyticReview.md#3-uniform-multiplicity-bounds-and-a-signed-test-on-the-original-rows), scaling the height by a constant depending only on \(n\). This proves convergence and already handles the upper tail.

On fixing \(v>0\), one gets the plane cubic
\[
                        4x^3+d^3+3vd=4n .
\]
The projective closure is smooth. There is no singularity at infinity, and an affine singularity would have \(x=0,\ d^2=-v,\ 2vd=4n\), impossible since \(v>0\). Thus the cubic is geometrically integral. [Pila's uniform bound, first page](https://people.maths.ox.ac.uk/pila/alcurves.pdf#page=1) bounds the number of points for each \(v\) by \(O_{n,\epsilon}(B^{1/3+\epsilon})\). There are at most \(2B/\sqrt h\) possible positive \(u\). This gives the second mass bound \(O_{n,\epsilon}(B^{1/3+\epsilon}h^{-1/2})\). Use it for \(B\le h^{9/13}\) and (3) above. The exponents at the junction are \(-7/26,-7/26,-53/195\), which proves the first bound of (2) by geometric summation with \(\epsilon\) adjusted. For the second, use the [linear bound on rows per box](Dec26AnalyticReview.md#1-a-smaller-exact-list-with-a-sharp-counting-bound) up to \(B=K^{30}\), then sum (3) over \(h\le K\). The same linear bound gives total truncated weight \(O_n(\log(2T))\).

For the next step fix \(j\), and group the rows in the box of cutoff \(T\) by the squarefree part \(l\) of \(j a(r)\). Write \(c_l\) for their total weight. Multiplication by \(j\) on squareclasses is an involution, and \(l/j\le h\le lj\). In particular \(c_1=M_j(T)\). We have \(l\le jT\) for \(T\ge1\), and can use
\[
  c_l\ll_{n,j} l^{-s},\qquad \sum_{l\le K}c_l\ll_{n,j}\log(2K),
                      \qquad s=53/200<7/26 .                            \tag{4}
\]
The class \(l\) defines a primitive real character \(\chi_l\) of conductor at most \(4l\), with \(\chi_l(p)=(l/p)\) at odd primes. In particular the character of \(l=1\) is trivial. Replacing \((j a(r)/p)\) by \(\chi_l(p)\) can change a term only at primes dividing \(j a(r)\). Their fraction among the sampled primes is \(O_j(\log(2T)/P)\). By the total weight bound the cost is \(O_{n,j}((\log(2T))^2/P)\), which is a negative power of \(P\). It remains to bound
\[
                         \sum_{l>1} c_l|\mu_l|,\qquad
                        \mu_l=\mathbb E_p\chi_l(p).
\]

## Amplification on distinct primes

Put \(N=\#\{p:P<p\le2P\}\asymp P/\log P\). For \(l\) squarefree with \(K<l\le2K\) let
\[
 E_k(l)=[X^k]\prod_p (1+\chi_l(p)X).
\]
The product is over the sampled primes. For any \(\beta>0\), suppose
\[
                    N P^{-2\beta}\ge4k,\qquad |\mu_l|\ge P^{-\beta}.
\]
Then
\[
                         |E_k(l)|\ge (N P^{-\beta}/2)^k/k! .               \tag{5}
\]
Indeed reverse the signs simultaneously if needed, and write \(M=N|\mu_l|\) and \(U\le N\) for the sum and the number of nonzero entries after this reversal. With the new coefficients \(e_j\) one has \(e_0=1,e_1=M\), and
\[
            (j+2)e_{j+2}=M e_{j+1}-(U-j)e_j .
\]
This follows by differentiating the product and multiplying by \(1-X^2\). Inductively \(2(j+1)e_{j+1}\ge M e_j\) through \(j+1=k\), using \(M^2\ge4Uk\). This proves (5). Taking products *without repetition* lets us use the squarefree version of the quadratic large sieve without having to estimate repeated prime factors.

Use the [Heath–Brown quadratic large sieve, equations (2) and (3) as recalled here](https://arxiv.org/pdf/2505.09637#page=3) on the squarefree products of \(k\) distinct primes, each with coefficient one by unique factorization. This gives
\[
 \sum_{K<l\le2K}^{\rm sf}|E_k(l)|^2
       \ll_\eta (K(2P)^k)^\eta (K+(2P)^k){N\choose k}                    \tag{6}
\]
for every fixed \(\eta>0\). Distinct positive squarefree \(l\) give distinct primitive characters. Alternatively, one may split off the factor two in \(l\), absorb its character into the coefficients, and use the odd-squarefree formulation with quadratic reciprocity.

Take \(K\ge P^{1/4}\), \(K\le jT\), \(k=\lceil\log(2K)/\log P\rceil\). By (5)–(6) the number of exceptional \(l\) with \(|\mu_l|\ge P^{-\beta}\) is at most
\[
 \ll_\eta K^\eta (Ck\log P\, P^{2\beta})^k,                               \tag{7}
\]
after renaming \(\eta\). Indeed \(P^k\ge2K\), \(P^k\le2KP\), \(K(2P)^k\) is polynomial in \(K\), and \(k!\le k^k\). The constant \(C\) is absolute. The choices below satisfy \(4k\le N P^{-2\beta}\) uniformly, since \(k\ll_j P^{1/12}/\log P\).

* If \(P^{1/4}\le K<P^{500}\), take \(\beta=1/100\). Here \(k\le501\) and \(k\le(5+o(1))\log K/\log P\). The exponent of \(K\) in (7) is at most \(\eta+1/10+o(1)\).
* If \(K\ge P^{500}\), take \(\beta=7/80>1/12\). Here \(k\le1.004\log K/\log P\) for large \(P\) and \(\log(Ck\log P)\le(\log P)/12+O_j(1)\). The exponent in (7) is at most \(\eta+1.004(1/12+7/40)+o(1)\).

Both are below \(s=53/200\) by an absolute margin if \(\eta\) is small. Therefore the exceptional contribution summed over these dyadic blocks is a negative power of \(P\), by (4). All remaining terms contribute at most
\[
              O_{n,j}(P^{-1/100}\log P+P^{-7/80}\log(2T)),
\]
also a negative power. The first range uses only the weight up to \(2P^{500}\), regardless of \(T\).

## Smaller conductors

For \(K\le P^{1/4}\) the [ordinary multiplicative large sieve](https://kskedlaya.org/ant/chapter-18.html) gives
\[
     \sum_{K<l\le2K}^{\rm sf}|\mu_l|^2
               \ll (P+K^2)/N\ll\log P.
\]
By (4) and Cauchy–Schwarz the contribution of this block is \(O_{n,j}(K^{-s/2}\sqrt{\log(2K)\log P})\). Sum over dyadic \(K\ge(\log P)^D\) with \(D\) sufficiently large in terms of \(L\). For the remaining \(1<l\le2(\log P)^D\), use [Siegel–Walfisz, Theorem 10.11](https://kskedlaya.org/ant/chap-errorbounds2.html) and partial summation. Every such \(\mu_l\) is smaller in absolute value than any prescribed inverse power of \(\log P\), with the implied constant allowed to depend on that power and \(D\). Since (4) charges at most \(O_{n,j}(\log\log P)\) in this range, this proves (1). The asymptotic is ineffective.

## Range and remaining difficulty

The same argument works with any exponent \(A>78/7\) in place of 12. Choose \(s<7/26\) and then \(\beta>1/A\) so that \(1/A+2\beta<s\), increasing the fixed transition exponent 500 as necessary. If one uses a product of \(m\) independent primes and replaces each symbol by the product of the corresponding \(m\) symbols, the condition on \(A\) becomes \(A>(26/7)(1+2/m)\). Indeed the mean of a primitive character becomes \(\mu_l^m\), and one needs only \(m\beta>1/A\) in the large-conductor range. The cost of removing imprimitive zeros increases by at most \(m\). The choices of \(m,A\) are fixed throughout the limit.

For comparison, the [previous signed criterion](Dec26AnalyticReview.md#2-an-unconditional-signed-test-using-universal-nonnegative-prime-weights) used the summable weight \(1/a\). Here the unprojected mass with weight \(1/\sqrt a\) diverges logarithmically by the two-sided counting bound. A fixed cutoff followed by prime equidistribution therefore needs a uniform argument on the tail. Formula (1) supplies it. The estimate works for the forbidden levels too. It does not prove the nonnegative subsequence in **Lower**, which requires information specific to admissibility.
