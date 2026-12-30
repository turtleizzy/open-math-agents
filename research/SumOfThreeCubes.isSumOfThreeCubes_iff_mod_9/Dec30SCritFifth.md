# The logarithmic obstruction at the fifth power

This paper argument strengthens [the moment criterion](Dec30SCritMoment.md).
It has the same paper qualifications, including the affine entropy
input in [SCritSparse](Dec30SCritSparse.md). The quantitative part
for one rational center uses only the elementary argument in
[SCritUniform](Dec30SCritUniform.md).

Write \(W(q)=M(q)/q^{4/3}\), where \(M(q)\) is the least height of
an admissible representative for the local data of a row at \(n\).
Put
\[
        E_C(X)=\#\{q\le X:W(q)>C\},\qquad
        S_C(X)=\sum_{q\le X}(W(q)-C)_+^5,\qquad
        x_+=\max(x,0).
\]

**Theorem.** Suppose \(n\) has no representation as a sum of three
signed integer cubes. For every fixed row with
\(E_{C_1}(X)\ll X^\alpha\) for some \(C_1>0,\ \alpha<1\), and
every \(C>0\), all sufficiently large \(X\) satisfy
\[
                          S_C(X)\gg X^{1/3}\log X.                \tag{1}
\]
The constant may depend on the row, \(n,C,C_1,\alpha\).
Consequently each of the next conditions is equivalent to integral
representation of any signed \(n\).

* For some row and some \(C>0\), \(S_C(X)=o(X^{1/3}\log X)\).
* For some fixed probability distribution on rows at \(n\) and
  some \(C>0\), \(\mathbb E S_C(X)=o(X^{1/3}\log X)\).

The second condition requires one law independent of \(X\). It
does not require an individual row satisfying the first condition.
The existing [construction](Dec30SCritMoment.md) gives every
strictly smaller fixed moment at scale \(X^{1/3}\). Neither
of the conditions here has been constructed for all admissible
levels.

## Reduction to a single pole

By [the sparse criterion](Dec30SCritSparse.md) there is a rational
point \(P\) agreeing with the local data modulo the prime outside
a set of primes of convergent reciprocal sum. All local points
are on its tangent plane. At least one prime is active, meaning
that its local point differs from \(P\), since \(P\) has a pole.
If at least two are active,
[the several-prime bound](Dec30SCritEndpoint.md#the-number-of-active-primes)
gives \(E_{C+1}(X)\gg X^{1/3}\log X\), proving (1).

Otherwise write \(P=A/p^d\) in reduced form, \(d>0\). Its single
pole \(p\) is the only active prime. Use
[the projected pair and the phase congruence](Dec30SCritUniform.md#two-normalizations)
there, with \(B=p^e\), \(N=L^3\sqrt B\), and one fixed choice of
pair for each \(e\). Thus \(L>0\) is fixed for this row, and
there are \(\theta=\theta_e\in\mathbb R\) and
\(\gamma=\gamma_e\in\mathbb Z_p\), with
\(v_p(\gamma)\le e/2+O(1)\). For every integer \(b>0\) and
\(1\le G\le N\), \((G,M)=1\), with \(M=3|n|p\), we have for
all sufficiently large \(e\)
\[
  W(BG)\le D,\quad D\ge1
   \quad\Longrightarrow\quad
  \left\|\frac{b\gamma\overline G}{p^d B^2}\right\|_{\mathbb R/\mathbb Z}
   \le K D\big(\|bG\theta\|_{\mathbb R/\mathbb Z}+bG/N\big)(N/G)^{2/3}.
                                                                    \tag{2}
\]
The positive constant \(K\) is fixed, and the bar denotes modular
inverse. This follows by taking a minimizing representative in (5)
of the linked argument and using its vector bound (4). In particular
the size comparison holds uniformly in \(b,D\), since the only
additive contribution there comes from the fixed point \(P\).

## Quantitative inverse sums

For \(1\le b\le B^{1/1000}\), any real \(\lambda\), and any
subinterval \(I\) of \([1,N]\),
\[
 \sum_{\substack{G\in I\\(G,M)=1}}
       \exp\left(2\pi i\left(\frac{b\gamma\overline G}{p^d B^2}
                                               +\lambda G\right)\right)
                             \ll N B^{-1/4000}.                   \tag{3}
\]
Here and below real phases use any residue of a local numerator.
After cancellation the effective modulus is \(p^m\), \(e\le m\le2e+d\).
Use the progressions of the
[inverse sum proof](Dec30SCritDensity.md#an-elementary-inverse-sum),
with \(r=\lfloor e/30\rfloor\), \(a=\lceil(m-r)/5\rceil\) and
step \(p^a M/p^{v_p(M)}\). There are \(O(B^{2/5})\) such
progressions, since \(d\) is fixed. Those containing fewer than
\(B^{1/12}\) terms in \(I\) cost together
\(O(B^{2/5+1/12})\), which suffices.

On any remaining progression of length \(J\), the phase is a
polynomial of degree five with leading denominator between
\(p^{r-4}\) and \(p^r\), by expansion through degree five.
Use four differencings with positive shifts at most
\(H=\lfloor B^{1/200}\rfloor\). The resulting linear coefficient
is nonintegral, since the order of \(5!\) times the product of
the shifts is at most \(4e/200+O(1)<r-4\).
The denominator is at most \(B^{1/30}\), giving the same bound
up to a constant for the absolute geometric sum.

For completeness, let \(u_i\) be the largest absolute sum over
the same \(J\) consecutive arguments, divided by \(J\), after
\(i\) such differences. Averaging a sum over shifts \(1,\ldots,H\)
costs \(O(H/J)\) in the normalized sum. Cauchy–Schwarz and expansion
give
\[
                      u_i^2\ll H^{-1}+u_{i+1}+H/J ,
\]
where translating any resulting interval back to the original
one also costs \(O(H/J)\). Since \(u_4\ll B^{1/30}/J\),
\(u_0\ll B^{-1/3200}\), proving (3) after summation.

## Logarithmically many scales

Take \(B_0\) the largest power of \(p\) with
\(L^3 B_0^{3/2}\le X\), and put \(R=X^{10^{-8}}\).
For every \(j\ge1\) with \(p^j\le R\) use the data of (2) for
\[
                     B=B_0p^{2j},\qquad N=L^3\sqrt B .
\]
Then
\[
       p^{-3j}\le X/(BN)<p^{3/2-3j},
       \qquad N\asymp X^{1/3}p^j .                               \tag{4}
\]
There are \(\gg\log X\) such indices and the moduli \(BG\) with
\((G,M)=1\) at different indices are disjoint.

First suppose for any one of these indices there exists an integer
\[
         1\le b\le M R^{12},\qquad
                     N\|b\theta\|_{\mathbb R/\mathbb Z}\le R^{12}.
\]
Use \(D=R^{60}\) in (2) and
\(G/N\in[R^{-240},2R^{-240}]\). Then \(BG\le X\) by (4).
The right side of (2) is \(O(R^{60+12-80})<1/6\).
The number of coprime \(G\) in this interval is
\(\gg N R^{-240}\). By (3) with zero twist, the cosine of
\(2\pi\) times the left phase has sum \(o(N R^{-240})\), since
\(B\gg X^{2/3}\) and \(b\le B^{1/1000}\) for all large \(X\).
Every success has cosine at least \(1/2\), so
\(\gg N R^{-240}\) of the moduli have \(W(BG)>D\).
These alone give
\[
                S_C(X)\gg R^{300}N R^{-240}\gg X^{1/3}R^{60},
\]
which is more than needed.

In the remaining case, at every selected index use \(b=1\) and
\(D=A_0p^j\) with fixed \(A_0\ge2(C+1)\). Restrict to
\[
      G/N\in[c D^{-3},2c D^{-3}],\qquad
      w(G\theta)=\max(0,1-\|G\theta\|_{\mathbb R/\mathbb Z}/\delta),
                     \qquad \delta=c' D^{-3}.
\]
Choose \(c>0\) small, then \(c'>0\) small, both fixed, so that
\(BG\le X\) by (4) and the right side of (2) is less than \(1/6\)
on the support of the weight.

This periodic tent has Fourier coefficients
\(\delta(\sin(\pi h\delta)/(\pi h\delta))^2\), with value
\(\delta\) at zero. This follows by convolving two interval
indicators and dividing by \(\delta\). They are nonnegative
and sum to one by absolute convergence and evaluation at zero.
The sum at \(|h|>R^{12}\) is \(O(1/(\delta R^{12}))=O(R^{-9})\).
For \(1\le |h|\le R^{12}\) the excluded case gives
\(N\|Mh\theta\|_{\mathbb R/\mathbb Z}>R^{12}\).
Therefore geometric summation on the fixed reduced classes modulo
\(M\) bounds the contribution of each such frequency before its
coefficient by \(O_M(N R^{-12})\). The constant Fourier term gives
\(\gg N D^{-6}\gg N R^{-6}\) in the total weight. Both errors
are negligible. By (3) and absolute summation, the weighted
cosine sum for the inverse phase is \(O(N B^{-1/4000})\),
also negligible.

Thus \(\gg N D^{-6}\) of these moduli have \(W(BG)>D\).
Their contribution to \(S_C(X)\) is \(\gg N/D\gg X^{1/3}\)
for this index by (4). Summing over the disjoint families proves
(1) in the remaining case.

## The probabilistic version

Suppose a fixed law on rows has
\(\mathbb E S_C(X)=o(X^{1/3}\log X)\). Since
\(E_{C+1}(X)\le S_C(X)\), Markov's inequality at \(X=2^j\) gives
\[
       \sum_{j\ge1}\Pr\{E_{C+1}(2^j)>2^{j/2}\}<\infty .
\]
By the union bound on tails and monotonicity, almost every row
satisfies \(E_{C+1}(X)=O(X^{1/2})\). Under nonrepresentation, (1)
then gives a strictly positive liminf of
\(S_C(X)/(X^{1/3}\log X)\) almost surely. Fatou's lemma contradicts
the assumed expectation bound. Here one can use integer \(X\),
and all counts are measurable since each depends on finitely many
residue data. The deterministic condition is a special case, and
constant solutions prove both converses.
