# Few integer coordinates have any integral companions on a fixed noncube level

Fix a noncube integer \(n\). For every \(\epsilon>0\) and \(Y\ge2\),

\[
 \#\{(x,y,z)\in\mathbb Z^3:x^3+y^3+z^3=n,\ |z|\le Y\}
                     \ll_{n,\epsilon}Y^{18/19+\epsilon}.
\]

There is no height bound on the two companions \(x,y\). In particular the same estimate bounds the count of signed prime coordinates with integral companions. On each of the [fixed-level positive-proportion prime families](Dec26IntegerCoordinateBSD.md), all but a relative \(o(1)\) of the selected primes therefore have no integral companions. On the families with everywhere \(\mathbb Z_p\)-integral points and positive odd rational rank this holds simultaneously with both properties. The upper bound is unconditional. The cited rank statement uses the external finiteness theorem recorded there. The noncube restriction matters because a cube \(n=a^3\) has the triples \((a,-z,z)\) for every \(z\).

## Companions of moderate height

By simultaneous negation we may assume \(n>0\). Put \(B=Y^{20/19}\). For \(\max(|x|,|y|,|z|)\le B\), the count is \(O_{n,\delta}(B^{9/10+\delta})\) for any \(\delta>0\). Apply Heath-Brown's Theorem 1 on dyadic shells to the nonsingular ternary form \(x^3+y^3+z^3\). Its hypothesis \(n\ll B^{3/13}\) holds for all sufficiently large shells since \(n\) is fixed. The finitely many small shells contribute \(O_n(1)\). For this diagonal form his theorem excludes solutions where one of the signed monomials equals \(n\), which do not occur at a noncube. One can also see the exclusion directly. An affine linear parametrization would have direction \((a,-a,0)\) up to permutation by the exponent-three Fermat theorem. The quadratic coefficient forces the two corresponding offsets to sum to zero, leaving \(n\) a cube. [Heath-Brown, *Sums and differences of three kth powers*, Theorem 1](https://arxiv.org/pdf/0806.4330#page=2)

## A uniform sieve when the companions are large

It suffices to take \(|z|\le Y\) throughout. Write \(d=x+y\ne0\), \(w=x-y\) and \(T=1+2Y/|d|\). We have

\[
 4(n-z^3)=d(d^2+3w^2),\qquad
 n-z^3=d(x^2-xy+y^2).
\]

The norm in the second factorization is at least \(\tfrac12\max(x^2,y^2)\). Therefore \(\max(|x|,|y|)>B\) implies \(|d|\ll_n Y^{17/19}\), with \(T\gg_n Y^{2/19}\). Write \(z=r+dk\) for each possible root \(r\) of \(r^3=n\bmod |d|\). The allowed \(k\) lie in an interval of length at most \(T\). A necessary condition is that

\[
          G(k)=3d\{4(n-(r+dk)^3)-d^3\}=(3dw)^2
\]

be an integer square. If \(4n=d^3\), then \(3d w^2=-4z^3\), so the sign and squareclass of every nonzero \(z\) are fixed at this \(d\), giving \(O_n(\sqrt Y)\) possibilities overall, including \(z=0\). Otherwise take all primes \(p\nmid 6d(4n-d^3)\). The cubic \(G\) is separable modulo \(p\): the invertible affine change \(k\mapsto r+dk\) reduces the assertion to the polynomial \(4n-d^3-4z^3\). The Weil bound for a nonsquare quadratic-character sum, or Hasse's bound for the smooth projective cubic \(v^2=G(k)\), gives at most \(p/2+\sqrt p+3/2\) admissible residue classes for \(k\bmod p\), counting zero as a square.

Here is the elementary larger-sieve calculation, including the dependence on \(d\). If \(J\) distinct \(k\)'s in an interval of length \(T\) meet at most \(\nu_p\) residues modulo \(p\), Cauchy–Schwarz counts at least \(J^2/\nu_p-J\) ordered pairs of distinct \(k\)'s coinciding modulo \(p\). Each pair contributes at most \(\log T\) to the sum of \(\log p\). Consequently

\[
 J\left(\sum_{p}\frac{\log p}{\nu_p}-\log T\right)
                          \le \sum_p\log p
\]

for \(J>0\). Sum just over the good primes up to \(Q\). The displayed residue bound and Mertens' estimate give

\[
 \sum_{p\le Q,\ {\rm good}}\frac{\log p}{\nu_p}
                   \ge 2\log Q-O_n(1+\log\log(3Y)).
\]

Indeed the \(p^{-3/2}\log p\) error is summable, while \(6d(4n-d^3)\) is nonzero of magnitude \(O_n(Y^4)\). For its prime divisors up to \(\log(3Y)\) apply Mertens again, and beyond that threshold bound \(\sum_{p\mid 6d(4n-d^3)}\log(p)/p\) by the logarithm of the integer divided by \(\log(3Y)\). Choosing \(Q=\sqrt T\,(\log(3Y))^{C_n}\) for a sufficiently large constant makes the parenthesis in the larger sieve at least one. Chebyshev's bound therefore gives

\[
                       J\ll_n \sqrt T\,(\log(3Y))^{C_n}.
\]

For fixed \(n\ne0\), the number of possible roots \(r\) modulo \(D\) is \(O_{n,\delta}(D^\delta)\) for each \(\delta>0\). At primes not dividing \(3n\), each prime power has at most three roots by simple lifting. For a fixed \(p\mid3n\) with \(b=v_p(n)\), exponents \(e\le b\) cost at most \(p^b\). At \(e>b\) existence requires \(3\mid b\), and after removing \(p^{b/3}\) the unit cubic equation has at most three solutions modulo \(p^{e-b}\), each with at most \(p^{2b/3}\) remaining lifts. The bound on unit solutions follows from the unit group modulo odd prime powers, and cubing permutes the units at two. Multiply these local bounds and use \(3^{\omega(D)}\ll_\delta D^\delta\).

Each \((d,z)\) contributes at most two ordered pairs \((x,y)\), since \(w^2\) is determined. Summation of the uniform bound over \(1\le |d|\ll_n Y^{17/19}\) now gives

\[
 \ll_{n,\epsilon} Y^{1/2+\epsilon}
                    \sum_{d\ll_n Y^{17/19}}d^{-1/2}
             \ll_{n,\epsilon}Y^{18/19+\epsilon}.
\]

This proves the unrestricted coordinate estimate. For every fixed run of translates in the prime-coordinate theorem, the same conclusion holds for every member simultaneously, by a finite union bound. Thus the locally soluble, positive-rank prime inputs with all the stated ordinary integral slices empty still have positive lower density. The proof does not determine the inert prime support of an individual residual. The arithmetic criterion for an integral point on a fixed slice is [kernel-checked](Dec26IntegerCoordinateDivisor.lean). The counting theorem above is a paper proof.
