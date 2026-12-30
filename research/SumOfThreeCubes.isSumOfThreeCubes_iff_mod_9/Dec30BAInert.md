# Prime counts for the cubic matrix argument

This paper note gives elementary replacements for the two prime
distribution inputs in the [adelic zero entropy exclusion](Dec29FXAffineRigid.md#the-adelic-spaces-and-a-zero-entropy-exclusion).
It uses no distribution theorem for Frobenius elements. It also
gives the dyadic counts used in the [homogeneous](Dec30SCritTail.md)
and [affine](Dec30LCAffine.md) tail estimates. These arguments
are not formalized in Lean.

## Dyadic intervals

For all large real \(X\),
\[
           \#\{p:X\le p\le 2X\}\asymp X/\log X .                 \tag{1}
\]
Here and below \(p\) denotes a prime. To recall the elementary
argument put \(\vartheta(x)=\sum_{p\le x}\log p\). For integers
\(m\ge2\) the primes between \(\lceil m/2\rceil\) (excluded)
and \(m\) divide \(\binom{m}{\lfloor m/2\rfloor}\), giving
\[
     \vartheta(m)\le m\log 2+\vartheta(\lceil m/2\rceil).
\]
Iteration yields \(\vartheta(x)\le 2x\log 2+O(\log(2x))\) for
\(x\ge1\).

For a large integer \(n\), the central binomial coefficient satisfies
\[
 \frac{4^n}{2n+1}\le\binom{2n}{n}\le
       (2n)^{\sqrt{2n}}\exp\{\vartheta(2n/3)+\vartheta(2n)-\vartheta(n)\}.
\]
The lower bound uses the largest term of the binomial sum. In the
upper bound each prime contributes a power at most \(2n\), since
each prime power at most \(2n\) contributes at most one to the
exponent by the factorial formula. Use this bound for primes up to
\(\sqrt{2n}\). The larger primes have exponent at most one and
those in \((2n/3,n]\) have exponent zero. Taking logarithms gives
\(\vartheta(2n)-\vartheta(n)\ge(2/3)n\log 2-o(n)\). This proves
the lower bound in (1) by taking \(n=\lfloor X\rfloor\). The upper
bound follows from the bound on \(\vartheta(2X)\). Omission of a
fixed finite set of primes has no effect.

## A cubic with no root

Let \(f\in\mathbb Z[T]\) be monic, irreducible of degree three over
\(\mathbb Q\), and put \(\Delta=\operatorname{disc}(f)\ne0\).
We prove
\[
               \sum_{p:\ f\bmod p\ \mathrm{irreducible}}\frac1p
                                      =\infty .                  \tag{2}
\]
Only this weak conclusion will be needed. We first give two elementary
root estimates. Write \(R_F(n)\) for the number of roots of an
integral polynomial \(F\) modulo \(n\).

**Cubic root estimate.** We have
\[
                         \sum_{n\le X} R_f(n)\ll_f X .             \tag{3}
\]
Use the ring \(\mathcal O=\mathbb Z[T]/(f)\) with basis
\(1,\theta,\theta^2\) for \(\theta=T\bmod f\). A root \(a\bmod n\)
defines a kernel lattice \(I(n,a)\) by evaluating polynomials at
\(a\) modulo \(n\). Its index is \(n\) since constants map onto.
It determines the pair \((n,a\bmod n)\), by the index and testing
\(\theta-b\) for integers \(b\).

There is a nonzero \(x\in I(n,a)\) with coordinates at most
\(n^{1/3}\) in absolute value. Indeed take the difference of two
vectors in \(\{0,\ldots,\lfloor n^{1/3}\rfloor\}^3\) with equal
residue. Multiplication by \(x\) has nonzero determinant since
\(\mathcal O\otimes\mathbb Q\) is a field, and all entries are
\(O_f(n^{1/3})\). Thus \(x\mathcal O\subset I(n,a)\) has index
at most a fixed integer \(C_f\) in \(I(n,a)\). For fixed \(x\)
there are boundedly many possibilities for the kernel lattice.
It lies between \(x\mathcal O\) and \((C_f!)^{-1}x\mathcal O\),
whose quotient has fixed size. Counting \(x\) in the box for \(X\)
proves (3).

**Quadratic root estimate.** For any nonzero integer \(D\),
\[
            \sum_{p:\,D\text{ a square modulo }p}\frac1p=\infty . \tag{4}
\]
Take \(F(T)=T^2-D\) and an integer \(A\) large enough that
\(A^2-|D|>A+1\). For each large integer \(H\) there are
\(\gg H^2\) coprime pairs in
\[
                  AH\le a<(A+1)H,\qquad 1\le b\le H.
\]
Indeed noncoprime pairs are at most
\(\sum_{d=2}^H (H/d+1)H/d\), and
\(\sum_{d=2}^\infty 1/d^2\le3/4\).
The integer \(n=a^2-Db^2\) is positive and coprime to \(b\).
Thus \(a b^{-1}\bmod n\) is a root of \(F\). Two pairs producing
the same \(n\) and root have \(n\mid ab'-a'b\). But
\[
                 |ab'-a'b|\le(A+1)H^2<n ,
\]
so the positive primitive pairs are equal. Consequently
\[
                \sum_{n\le C_D H^2} R_F(n)\gg_D H^2
\]
for a fixed \(C_D\). This implies \(\sum_n R_F(n)/n=\infty\).
Otherwise splitting at a fixed large threshold and bounding the
tail by \(X\sum_{n>\text{threshold}} R_F(n)/n\) would give
\(\sum_{n\le X} R_F(n)=o(X)\).

By the Chinese remainder theorem the root count is multiplicative.
For \(p\nmid2D\), its values on powers \(p^k\), \(k\ge1\), are
zero for nonsquare \(D\bmod p\), and at most two otherwise, by
unique lifting of simple roots. The finitely many remaining primes
also have bounded counts on their powers with a constant depending
on \(D\). Indeed when \(k>e=\operatorname{ord}_p D\), a root must
have order \(e/2\), requiring even \(e\). On dividing out this
power the remaining unit is a square root modulo \(p^{k-e}\), with
\(p^{e/2}\) possible lifts of that residue in the original root.
A unit has at most two square roots modulo an odd prime power,
and at most four modulo a power of two. For the latter assertion
divide two roots to reduce to \(u^2=1\) and use the valuations of
\(u-1,u+1\). Thus if the sum in (4) converged, the products of
\(1+\sum_{k\ge1}R_F(p^k)/p^k\) over finite sets of primes would be
bounded. They dominate the partial sums of the divergent root series
when the prime set is large enough, proving (4).

**Proof of (2).** Omit primes dividing \(2\Delta\). The remaining
primes have three types for the cubic. It can split into three linear
factors, have one linear factor and an irreducible quadratic, or be
irreducible. Call the first set \(A_3\) and the last \(A_0\). The
three root counts are \(3,1,0\). The primes where \(\Delta\) is a
square are exactly \(A_3\cup A_0\) among these primes. Indeed in a
splitting field over \(\mathbb F_p\), Frobenius permutes the three
distinct roots, and a product of their pairwise differences changes
by the sign of that permutation. Its square is \(\Delta\), so
\(\Delta\) is a square in the base field exactly for the even
permutations. These have either three or zero fixed points.

Suppose \(\sum_{p\in A_0}1/p<\infty\). Then (4) with \(D=\Delta\)
gives \(\sum_{p\in A_3}1/p=\infty\). Let \(B\) consist of \(A_0\)
and the omitted primes. Squarefree integers divisible by no prime
in \(B\) have positive density
\[
                 c=\prod_{p\in B}(1-1/p)
                        \prod_{p\notin B}(1-1/p^2)>0.
\]
For fixed \(p\notin B\) the density of these integers divisible
by \(p\) is \(c/(p+1)\), by changing the local factor from
\(1-1/p^2\) to \(1/p-1/p^2\). These densities follow by the Chinese
remainder theorem for finitely many restrictions. The upper density
lost to the remaining restrictions is at most the tail of
\(\sum_{p\in B}1/p+\sum_p1/p^2\) by counting multiples, which
tends to zero.

For any finite set \(A\subset A_3\), each such squarefree integer
\(n\) has
\[
                   R_f(n)\ge1+2\sum_{p\in A,\ p\mid n}1 ,
\]
by multiplicativity. Thus the liminf of the average of \(R_f\)
is at least \(c+2c\sum_{p\in A}1/(p+1)\). This is unbounded as
\(A\) increases, contradicting (3). This proves (2).

## Use in the adelic contradiction

In [the overlap argument](Dec29FXAffineRigid.md) first use (1) at
all large integer scales \(N\), with primes in \([e^N/2,e^N]\).
This is enough for the consecutive-scale construction of a single
cubic field of commuting matrices. Take one fixed integral matrix
\(E\) from that construction with irreducible characteristic
polynomial \(f\), so that the field is \(\mathbb Q[E]\).

For any \(B\in\mathbb Q[E]\) of determinant one and any prime \(s\)
where \(f\bmod s\) is irreducible, \(B\) is integral at \(s\).
Indeed write \(B=b_0 I+b_1 E+b_2 E^2\). If a coefficient has negative
valuation, multiply by the least \(s^k\), \(k>0\), making all three
coefficients integral at \(s\). Reduction of \(s^k B\) is the value
at \(E\bmod s\) of a nonzero polynomial of degree at most two.
This polynomial is coprime to \(f\bmod s\), so the value is invertible
by Bézout and Cayley–Hamilton. This contradicts
\(\det(s^k B)=s^{3k}\).

By (2), along infinitely many integers \(N\) there are at least
\(e^{N/2}\) allowed primes \(s\le e^N\) where \(f\bmod s\) is
irreducible, omitting also the fixed prime of the Bowen balls.
Otherwise summing their reciprocals over \((e^{N-1},e^N]\) would
give a convergent geometric majorant. Use those primes for the
second overlap at each such \(N\). The ball mass \(e^{-o(N)}\)
suffices. All estimates for the resulting \(s^2t^2B\), including
commutation with the first choice at the same scale, use only
\(s,t\le e^N\) and distinctness, so this matrix still belongs to
the fixed cubic field. But the overlap forces \(B\) to be
nonintegral at \(s\), contradicting the preceding paragraph.
Here the first family of overlaps is retained at every large scale.
Only the second, restricted family needs to occur infinitely often.
