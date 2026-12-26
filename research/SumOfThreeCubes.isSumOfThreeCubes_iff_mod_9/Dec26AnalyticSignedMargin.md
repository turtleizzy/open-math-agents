# A negative margin of order \(H\log H\) in the literal fixed-level row sum

Here we use Dirichlet GRH as an external input, specifically as asserted in [family 384 of the December 2026 manuscript collection](https://github.com/openai/math/blob/main/lean/docs/384.md). Let \(n\) be a fixed noncube. Keep the [full integer candidate rows](Dec26AnalyticUnweightedPrimeTest.md) with all repetitions of the same positive value, replacing a retained zero by 1. Write \(V\) for this multiset at height \(H\). Thus \(v\le 4H^2\), and a square row at any height reconstructs an ordinary integer triple. Fix \(\epsilon>0\), let \(X=H^{4+\epsilon}\), \(L=\log X\), and use the deterministic, nonnegative prime weights
\[
          w_X(p)=\frac{\log p}{\sqrt p}\left(1-\frac{\log p}{L}\right)_+.
\]
No squareclass identifications enter
\[
                    A_n(H)=\sum_{v\in V}\sum_{p>2}w_X(p)(v/p).
\]
If \(n\) is unrepresented then \(A_n(H)\le -c_{n,\epsilon}H\log H\) for all sufficiently large \(H\). If it is represented then \(A_n(H)\gg_\epsilon \sqrt X/\log X\) for all sufficiently large \(H\) (the threshold depends on \(n\)). In particular, even a lower bound \(-o(H\log H)\) on an unbounded sequence of heights would force an integral point. There is no proof of this last lower bound for every admissible target. The negative upper bound has a fixed margin for **each** nonsquare row.

## Explicit formula with one sign for every nonsquare

If \(v\) is nonsquare, let \(\chi\) be the primitive real Dirichlet character of its positive squarefree kernel and \(q\le4v\) its conductor. Apply the explicit formula to \(F(t)=(1-|t|/L)_+\). Its Fourier transform on the real axis is \(L(\sin(Lu/2)/(Lu/2))^2\), including its value at zero. All zero terms therefore have the same nonnegative sign on GRH. In the standard Fourier convention this gives
\[
       2\sum_{m\le X}\frac{\Lambda(m)\chi(m)}{\sqrt m}F(\log m)
                     \le\log q+O(1),                           \tag{1}
\]
uniformly for \(L\ge1\). The gamma factor is uniformly bounded: in Fourier variables its integral is bounded using \(|\widehat F(u)|\ll\min(L,1/(Lu^2))\), the bounded digamma function on a fixed compact portion of the even-character archimedean line, and \(O(\log(2+|u|))\) on its tails. The triangle can equivalently be approached by smooth positive-definite tests. [Explicit formula for an even primitive Dirichlet character, Cohen, §7](https://journees-louis-antoine.univ-rennes1.fr/Documents/NotesCohen.pdf#page=54)

All terms at prime powers of exponent at least three have bounded total absolute value. The contribution from squares in the left side of (1) is
\[
 2\sum_{p\le\sqrt X,\ p\nmid q}\frac{\log p}{p}
          \left(1-\frac{2\log p}{L}\right)
                         =\tfrac12L+O(1+\log\log(3q)).
\]
Indeed use \(\sum_{p\le t}(\log p)/p=\log t+O(1)\) and partial summation. The sum of \((\log p)/p\) at primes dividing \(q\) is \(O(1+\log\log(3q))\) by dividing at \(\log(3q)\). Finally changing from \(\chi(p)\) to \((v/p)\) and omitting two costs \(O(1+\sqrt{\log(3v)})\). Here the extra bad primes divide \(v\), and splitting at \(\log(3v)\), Chebyshev and partial summation give \(\sum_{p\mid v}(\log p)/\sqrt p\ll \sqrt{\log(3v)}\). Consequently
\[
 \sum_{p>2} w_X(p)(v/p)
       \le \tfrac12\log(4v)-\tfrac14 L+O(1+\sqrt{\log(3v)})
       \le -c_\epsilon\log H.
\]

The absolute value of this nonsquare correlation is also \(O(\log^3(3Xqv))\): use the standard GRH explicit-formula bound \(\sum_{m\le t}\chi(m)\Lambda(m)\ll\sqrt{t}\log^2(3qt)\) and partial summation, then extract squares and higher powers as above. For each square \(v\), by PNT the primes in \((X/3,X/2]\) alone contribute \(\gg\sqrt X/L\), and exceed \(v\). The total number of retained rows is \(O_{n,\delta}(H^{1+\delta})\) for every \(\delta>0\): at each \(x\), the nonzero pair sum divides \(4(n-x^3)\), and the ordinary divisor bound applies. Hence a single square dominates all possible negative contributions for large \(H\). A fixed true point is retained for all sufficiently large \(H\).

## A linear lower bound on the number of genuine rows

For squarefree \(d\) prime to \(6n\) and the discriminant of the order \(\mathbb Z[\sqrt[3]n]\), let \(\rho(d)\) count the roots of \(x^3=n\bmod d\). A fixed positive multiple of \(H\) roots with multiplicity occur for \(H/50\le d\le H/40\). In detail, for \(K=\mathbb Q(\sqrt[3]n)\) the Dirichlet series \(\sum\rho(d)d^{-s}\) over these permitted squarefree moduli has Euler factor \(1+\rho(p)p^{-s}\). Its quotient by \(\zeta_K(s)\) has at a good \(p\) constant coefficient one, vanishing linear coefficient and uniformly bounded remaining coefficients of bounded degree, by the factorization rule for the good cubic polynomial. The finite excluded Euler factors have no zero at \(s=1\). The quotient series thus converges absolutely for real \(s>1/2\), with positive value at one. Convolve its coefficients with the ideal counts \(\#\{\mathfrak a:N\mathfrak a\le t\}\sim c_Kt\); dominated convergence gives \(\sum_{d\le t}\rho(d)\sim c'_n t\) with \(c'_n>0\). This suffices on the fixed proportional interval. An elementary weaker bound \(\gg H/\log H\) follows using only primes congruent to 2 modulo 3.

For each root modulo \(d\), take one integer \(x\) in \([-H/4,-H/8]\) in its class and with \(x\equiv n-d\bmod3\). The progression has period \(3d<H/8\). Then \(v=(4(n-x^3)-d^3)/(3d)\) is an integer in \([1,4H^2]\) for all sufficiently large \(H\). Because \(d\) is odd, \(v\equiv d^2\bmod4\). Distinct root/modulus pairs give distinct rows, as required even when discriminants repeat. This proves \(\#V\gg_n H\) and the aggregate negative bound.

## Four independent moduli at the coordinate scale

There is also a separate unweighted estimate with short primes and no completed-modulus heuristic. For \(P=H\) use independent uniform primes \(p_1,\ldots,p_4\in(P/2,P]\). If \(n\) is unrepresented then
\[
 0\le\mathbb E\sum_{v\in V}\prod_{i=1}^4(v/p_i)
    =\sum_{v\in V}\big(\mathbb E_p(v/p)\big)^4
                         \ll_{n,\delta} H^{-1+\delta}
\]
for every fixed \(\delta>0\), by the dyadic GRH prime estimate
\(\mathbb E_p(v/p)\ll H^{-1/2}\log^C H\) for any nonsquare \(v\) on the list (the finitely many imprimitive exclusions are covered by this bound). For a retained square the fourth power is \(1-o(1)\), uniformly, because an integer at most \(4H^2\) has only \(O(1)\) prime factors in this large interval. Hence a lower bound \(H^{-1+\delta_0}\) for some fixed \(\delta_0>0\) infinitely often would suffice as well. Positivity of the separate prime-square diagonals in the expanded fourfold sum gives no such bound on the full sum: on off-diagonal tuples the individual rows can have either sign.

Both statements concern the ordinary exact target. The two prime estimates and the ideal count are external analytic arguments. [Pinned arithmetic reconstruction](Dec26AnalyticFullList.lean)

## Keeping only primes with a positive complete point-count surplus

The signed margin survives on precisely the primes splitting completely in the fixed Galois field \(K=\mathbb Q(\zeta_3,\sqrt[3]n)\), where the affine ternary level has \(p^2+6p+O(\sqrt p)\) points. Take \(X=H^{6+\epsilon}\) here. No real quadratic field lies in \(K\), since the extension over \(\mathbb Q(\zeta_3)\) has odd degree. Thus every positive nonsquare kernel defines a **nonprincipal quadratic** Hecke character over \(K\) by composition with the ideal norm. Its finite conductor has norm \(\le O_K(1)q^m\), \(m=[K:\mathbb Q]\), since its conductor divides \(q\mathcal O_K\). Equivalently one can bound the relative discriminant of the base change of the quadratic order. Its GRH follows from family 384. Use the number-field explicit formula with the same triangle. The conductor term is at most \(m\log q+O_K(1)\), the archimedean contribution is bounded for this fixed field, and the zero contributions again have the desired sign.

At unramified degree-one primes of \(K\) the degree-one prime sum is \(m\) times the rational sum restricted to complete splitting. There are two positive contributions with rational prime norm \(p^2\). Above a completely split \(p\), the \(m\) prime ideals contribute their second powers with coefficient \(2m(\log p)/p\) in the doubled explicit formula. Above a \(p\) of Frobenius order two, the \(m/2\) prime ideals of degree two contribute already at their first powers, also with coefficient \(2m(\log p)/p\). For the latter, the lifted quadratic character takes \(+1\) since the base norm is \(p^2\). Exclude primes dividing \(q\) at cost \(O_K(1+\log\log(3q))\). All contributions of rational norm \(p^j,\ j\ge3\), have bounded absolute sum, and the finite primes of bad reduction for the fixed fields cost a bounded amount. Excluding imprimitive factors of \(v\) at degree one costs \(O_K(1+\sqrt{\log(3v)})\).

Let \(i_2\) be the number of elements of order two in \(\operatorname{Gal}(K/\mathbb Q)\). By fixed-field Chebotarev and partial summation, both positive contributions, including the triangle weight at \(2\log p\), sum to \(\tfrac12(1+i_2)L+o_K(L)\). Thus every nonsquare \(v\) satisfies
\[
 \sum_{p\ {\rm split\ in}\ K}w_X(p)(v/p)
 \le \tfrac12\log q-\frac{1+i_2}{4m}L
                  +o_K(L)+O_K(1+\sqrt{\log(3v)}).
\]
Here \(m=6,\ i_2=3\) for a noncube \(n\). The coefficient is \(1/6\), so \(X=H^{6+\epsilon}\) again gives a negative constant times \(\log H\), uniformly over all the literal nonsquare rows. For squares the split prime mass in \((X/3,X/2]\) remains \(\gg_K\sqrt X/L\); for nonsquares the Hecke GRH explicit prime bound gives a two-sided polylogarithmic bound exactly as over \(\mathbb Q\), subtracting the rational-norm-\(p^2\) contributions. The same dichotomy follows on these primes. In particular the all-row upper bound on an unrepresented level is \(-c_{n,\epsilon}H\log H\) **even after completely positive finite-field surplus selection**. The surviving analytic problem is a lower estimate on integer parameters in the incomplete box with its exact divisibility condition; a lower estimate on the complete finite-field count alone does not supply it.
