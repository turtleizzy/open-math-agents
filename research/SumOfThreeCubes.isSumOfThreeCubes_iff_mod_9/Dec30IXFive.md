# Five blocks at the boundary of the residue test

**Paper theorem.** Let \(m\) tend to infinity, with \(m\) allowed to be real. Fix a real number \(-1<h<1\). Over fields of characteristic zero, consider three nonzero Laurent polynomials \(A,B,F\) satisfying \(F\mid AB\) in the Laurent ring. Suppose their exponent supports lie in the following intervals, allowing \(o(m)\) errors at all six endpoints.
\[
\begin{array}{c|rr}
 &\text{left}&\text{right}\\ \hline
 A &7m&15m\\
 B &-15m&-7m\\
 F &(-2+h)m&(2+h)m
\end{array}                                                       \tag{1}
\]
Then \(A+B+F\) cannot have multiplicity \(20m-o(m)\) or higher at a nonzero point along such a sequence. Equivalently there is a positive proportional gap below \(20m\) for all sufficiently small proportional errors in (1).

There are \(20m+o(m)\) available monomials. The earlier [three-block bound](Dec30IXResidue.md) would need a prime at least \(10m-o(m)\) to shorten the combined span enough, but at most half the proposed multiplicity. Here we use primes near \(4m\) and five equations at each residue. The fields and the coefficients may vary. No common field of definition is needed.

## Reduction

We can assume contact at 1 by scaling the variable, extending the field as needed. Take primes \(\ell=4m-\delta\) with \(\delta>0,\ \delta=o(m)\), and all endpoint and order errors \(o(\delta)\). This follows by taking a sufficiently slowly shrinking relative interval below \(4m\), by the prime number theorem. Equivalently, first choose a small fixed positive relative interval, then pass to a diagonal subsequence. In particular \(\ell>7\).

As in the first residue test use a valuation ring in which \(\ell\) is a nonunit, and normalize the three polynomials by a common coefficient. In the residue field \(k\), of characteristic \(\ell\), they are not all zero. We first find their possible supports. All statements on the reductions use the same letters as in characteristic zero.

Group exponents by their residues \(j\) modulo \(\ell\), with \(0\le j<\ell\), writing \(t=X^\ell\). Since \((X-1)^{5\ell}=(t-1)^5\), the Laurent polynomial in \(t\) multiplying each \(X^j\) must have a zero of order at least five at \(t=1\). This follows directly from the free basis \(1,X,\ldots,X^{\ell-1}\) over \(k[t,t^{-1}]\). All exponents of \(t\) are between \(-4\) and \(3\). Five or fewer distinct exponents force the zero polynomial by the Vandermonde equations from \((t\,d/dt)^j\), \(0\le j\le4\).

The interval for \(A\) permits at most two terms in a given residue, except for an extra term at
\[
             7m-\ell+o(\delta) \ \le j\le\
             15m-3\ell+o(\delta).
\]
The analogous extra term for \(B\) occurs at \(-15m+4\ell+o(\delta)\le j\le-7m+2\ell+o(\delta)\). For \(F\) the normal count is one, with an extra term for \((-2+h)m+\ell+o(\delta)\le j\le (2+h)m+o(\delta)\). These three bands are disjoint, centered to leading order at \(3m,m,(2+h)m\), respectively. This uses \(|h|<1\). In order of increasing residue the only possible nonzero groups are as follows.
\[
\begin{array}{c|c|c|c|r}
 \text{band}& B& F&A&\text{coefficients across all six exponents}\\ \hline
 1 &-4,-3,-2&0&2,3& -15,56,-63,35,-21,8\\
 2 &-4,-3&-1,0&2,3& -5,14,-35,35,-14,5\\
 3 &-4,-3&-1&1,2,3& -8,21,-35,63,-56,15
\end{array}                                                       \tag{2}
\]
The middle columns list exponents of \(t\). The last column is determined up to one scalar per residue. Indeed the five equations have rank five, and after multiplying by \(t^4\), the three rows as polynomials are
\[
\begin{aligned}
 (t-1)^5(8t^2+19t+15),\qquad
 (t-1)^5(5t^2+11t+5),\qquad
 (t-1)^5(15t^2+19t+8).
\end{aligned}
\]
Every nonzero row has a nonzero \(F\) part. Consequently the reduction of \(F\) is nonzero. We have \(F\mid AB\) in the residue Laurent ring as well. To see this, clear powers of \(X\) in the original divisibility and use Gauss's lemma for the primitive denominator \(F\).

## Separating the bands

Let \(P_i(X)\) collect the residue scalars from row \(i\), each with its factor \(X^j\). At least one \(P_i\) is nonzero. We pass from a polynomial in one variable to a finite sum of powers \(s^\gamma\) with coefficients in \(k(Y)\), for \(\gamma\) in the additive subgroup \(\Gamma=\mathbb Z+\mathbb Z h\) of the reals. Powers add under multiplication. We use an additive map \(n:\Gamma\to\mathbb Z\) and an integer \(q\ge1\) as follows.
* For rational \(h\), write \(h=r/q\) with \(r,q\) coprime. Take \(n(\gamma)=q\ell\gamma\).
* For irrational \(h\), take \(q=1\), \(n(1)=\ell\) and \(n(h)\) a nearest multiple of four to \(\ell h\).

Thus \(n(\gamma)=q\ell\gamma+O(1)\) for each fixed exponent. Make the substitution \(X=Y^{4q}\). Set
\[
 R_1=Y^{-n(1)}P_1(Y^{4q}),\quad
 R_2=Y^{-n(2+h)}P_2(Y^{4q}),\quad
 R_3=Y^{-n(3)}P_3(Y^{4q}).
\]
All exponents of \(Y\) in the \(R_i\) are \(o(m)\). Also their three residue classes modulo \(4q\) are distinct, for all sufficiently large primes \(\ell\). In the rational case this uses \(0<q\pm r<2q\) and \(\ell\nmid 4q\).

Use the evaluation \(s^\gamma\mapsto Y^{n(\gamma)}\). Then \(s^4\) represents \(t\), and the three row multipliers are represented by \(R_1 s,R_2 s^{2+h},R_3 s^3\). From (2), after removing monomials and nonzero constants from each of \(A,B,F\) separately, their respective expressions are
\[
\begin{aligned}
 \mathcal A &=
   x(8s^8-21s^4)+z(5s^9-14s^5)+y(15s^{10}-56s^6+63s^2),\\
 \mathcal B &=
   x(-63s^8+56s^4-15)+z(14s^5-5s)+y(21s^6-8s^2),\\
 \mathcal F &=z(s^4-1)+x s^3-y s ,
 \qquad x=R_1 s^{-h},\quad z=R_2,\quad y=R_3 s^{-h}.
\end{aligned}                                                       \tag{3}
\]
For example multiplying the original rows by \(t^4\), with row multipliers as above, gives (3) on dividing the three columns for \(A,B,F\) by \(s^{21+h},s^{1+h},35s^{14+h}\), respectively.

We claim
\[
                   \mathcal F\mid \mathcal A\mathcal B
                    \quad\text{over } k(Y)[\Gamma].                \tag{4}
\]
Here is the finite division argument, valid also for irrational \(h\). Pass to a subsequence on which the supports in \(\Gamma\) of the denominator and numerator are fixed. Only finitely many possibilities occur. A finite expression with fixed possible exponents, whose coefficients have numerator and denominator degrees \(o(m)\) in \(Y\), has the following property. On clearing the coefficients by a common denominator of degree \(o(m)\), the evaluated bands of the nonzero terms are disjoint. The evaluated width in \(Y\) is \(q\ell\) times its width in \(\Gamma\), up to \(o(m)\). Indeed every pair of distinct fixed exponents has a positive fixed separation. This argument works for any further fixed finite list of sums and products.

Normalize each of the two expressions by translating its least exponent to zero and divide the denominator by its constant term, so it is \(1+L\) with all exponents of \(L\) positive. Write \(N\) for the numerator and \(M\) for the difference between its width and that of \(1+L\). If \(L=0\), divisibility holds. Otherwise \(M\ge0\), since the evaluated divisibility holds up to clearing denominators of degree \(o(m)\), and widths add for products. Form the truncated quotient \(J\) by keeping the exponents at most \(M\) in \(N\sum_{j=0}^k(-L)^j\), with \((k+1)\min\operatorname{supp}(L)>M\). This uses a bounded number of operations independent of the sequence. All exponents in the remainder \(N-(1+L)J\) exceed \(M\) and do not exceed the width of \(N\). Thus if nonzero, the remainder has width strictly smaller than the denominator, by at least a fixed positive gap after passage to a further subsequence. Its evaluation, cleared by factors of degree \(o(m)\), would have the same strict inequality. This contradicts evaluated divisibility. More explicitly, in evaluating the normalized remainder one can multiply by the common denominators and the original leading coefficients used in normalization. These factors have degree \(o(m)\), and the result is divisible by the original evaluated denominator in the Laurent ring since both original evaluated numerator and denominator were. This proves (4).

## Weighted leading terms

In \(k(Y)[\Gamma]\), give each term \(c s^\gamma\) weight
\[
                         \deg_Y(c)+w\gamma ,
\]
where the degree of a rational function is the numerator degree minus the denominator degree. Use the terms of greatest weight, replacing each coefficient by its leading scalar in \(k\). This operation respects products, since the ring of finite sums \(k[\Gamma]\) has no zero divisors by the extreme terms. In particular a binomial of distinct exponents cannot divide a monomial.

First assume \(z\ne0\) in (3), and divide all three expressions by \(z\). Now \(z=1\). Put \(\lambda=\deg_Y(R_1/R_2)\) and \(\mu=\deg_Y(R_3/R_2)\), with value \(-\infty\) for zero. Neither can equal zero by the different residue classes. It suffices to consider \(\lambda\ge\mu\), because \(s\mapsto s^{-1}\) exchanges the two outside expressions up to units on exchanging \(R_1,R_3\) and replacing \(h\) by \(-h\). We compare the leading terms under (4).

* If \(\lambda<0\), take \(w=0\). The denominator leads with \(s^4-1\), but both other leading expressions are nonzero at \(s=1\).
* If \(\lambda>0\) and \(\mu<0\), take \(w=-\lambda/(3-h)\). Then \(x,y\) have weights \(-3w\) and \(\mu-hw<-w\). The denominator leads with \(x s^3-1\), whereas the other two lead with the monomials \(-21x s^4\) and \(-15x\). Here and below the notation for a leading term retains the corresponding monomial in \(x,y\).
* If \(\lambda\ge\mu>0\), take \(w=\lambda/(1+h)\). Then \(x\) has weight \(w\), and the weight of \(y\) is at most \(w\) and strictly greater than \(-w\). The denominator leads with \(s^4+x s^3\), and the other two lead with \(15y s^{10}\) and \(-63x s^8\).

All three possibilities contradict (4).

Suppose next that \(z=0\), with \(x,y\) both nonzero. The degrees of \(R_1,R_3\) are different. By the same reversal assume \(\deg R_3>\deg R_1\) and use \(w=(\deg R_3-\deg R_1)/2\). The denominator leads with \(x s^3-y s\). The other two lead with \(15y s^{10}\) and \(21y s^6-63x s^8\). Modulo the binomial the latter equals \(-42x s^8\), a unit, again impossible.

Only one of rows 1 and 3 can therefore occur, and row 2 is absent. For either surviving row the extra factor in the polynomial following (2) takes value 42 at \(t=1\). Thus the multiplicity of the reduced sum at \(X=1\) is \(5\ell\) plus the multiplicity of its one row multiplier. The latter is at most its support width \(2\delta+o(\delta)\), whereas the assumed order requires at least \(5\delta-o(\delta)\) beyond \(5\ell\). This final contradiction proves the theorem.

## Scope

This proof is on paper. The [Lean checks](Dec30IXFiveChecks.lean) cover the classification of possible six-index sets under the separated band inequalities, the three row identities, the split, reversal and binomial identities, and the finite comparisons of weights. The transfer to a characteristic-zero leading reduction, the asymptotic choice of primes, and the finite division argument above are distinct from the earlier formalized three-block theorem.
