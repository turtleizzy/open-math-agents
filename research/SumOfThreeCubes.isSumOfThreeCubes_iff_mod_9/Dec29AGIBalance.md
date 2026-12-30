# Balanced odd-rank rows and columns at every fixed admissible noncube level

Fix a noncube integer \(n\not\equiv4,5\bmod9\). Consider the two
families of curves on \(x^3+y^3+z^3=n\) obtained by fixing \(x+y\)
or \(z\), called rows and columns, respectively. Rank refers to
the smooth projective elliptic curve in each case.
Write \(\rho(s)=\#\{a\bmod s:a^3\equiv n\bmod s\}\).

**Theorem.** For every finite set \(S\) of primes and all sufficiently
large \(Y\), there are
\[
                        \gg_{n,S} Y
\]
integer pairs \(Y<s\le2Y,\ -z\asymp Y\) with the following properties.

* The row \(x+y=s\) and column \(z\) both have odd rational rank,
  so each has infinitely many rational triples. Each has integral
  triples over every \(\mathbb Z_p\).
* Their intersection gives a triple with \(x,y\) conjugate algebraic
  integers in a real quadratic field split at \(S\). All three absolute
  values are comparable to \(Y\). Over this quadratic field both
  curves have rank at least three.
* We may take \(s\) squarefree and prime to \(6n\). There are
  \(\gg_{n,S}Y/(\log Y)^{1/3}\) distinct such \(s\), each admitting
  \(\gg_{n,S}\rho(s)\) of the indicated \(z\)'s, with
  \(\rho(s)\ge(\log Y)^{9/50}\).

Both orders of magnitude are optimal up to constants. Merely requiring
an intersection pair of conjugate algebraic integers forces
\(s\mid n-z^3\) by the trace and norm identity. For \(s\asymp Y\) and
\(|z|\ll Y\) there are \(O(\rho(s))\) possible \(z\)'s. Moreover
\(\sum_{s\le2Y}\rho(s)\ll_n Y\), as recalled below. For the count of
\(s\)'s use the upper bound in
[the preceding row theorem](Dec29AGIRows.md#4-optimal-order-of-the-row-count),
which only uses \(\rho(s)>0\).

In fact fix any \(m,r\ge1\). There are fixed distinct positive squares
\(c_1=1,c_2,\ldots,c_m\), and fixed distinct integers
\(h_1=0,h_2,\ldots,h_r\), such that the same bounds hold simultaneously
for the rows and columns
\[
                     s_i=c_i s,\qquad z_j=z+h_j s .
\]
All the constants may now depend on \(m,r\). All \(mr\) intersections
give triples as above. The \(mr\) real quadratic fields are independent,
meaning that their compositum has degree \(2^{mr}\). Twisting any of
these curves by a product of a subset of the \(mr\) quadratic
characters gives odd rational rank exactly when the subset contains
an **even** number of intersections on that curve. Over the compositum,
the rows have rank at least \(2^{mr-1}+2r\) and the columns at least
\(2^{mr-1}+2m\).

The comparison of heights here is uniform in \(Y\). The
[earlier result](Dec29AGIRows.md) instead gives bounded ramification
at each intersection, with the height of the columns allowed to
depend on the chosen rows. The construction here forces a nonsquare at
each intersection, so leaves open a triple over \(\mathbb Z\).
As in that note, the passage from signs to ranks uses the
[external BSD rank theorem over \(\mathbb Q\)](https://math.mit.edu/~drew/openai-bsd/)
and the functional equation. The rank inputs, sign formula, local
existence, and counting estimates are paper arguments.
[Dec29AGIBalance.lean](Dec29AGIBalance.lean) checks the elimination
for intersections at different columns, two mean estimates, and
numerical margins. The [previous Lean checks](Dec29AGIRows.lean)
apply to the elliptic models, local sign arithmetic and rank summation.

## 1. The local choices

Retain
\[
 D(z)=n-z^3,\quad F(u)=4n-u^3,\quad
 \Delta_{ij}=\frac{4D(z_j)-s_i^3}{3s_i},\quad
 \alpha_i=432s_i^3 F(s_i),\quad \beta_j=-432D(z_j)^2 .
\]
The row and column models are \(E_{\alpha_i}\) and \(E_{\beta_j}\)
where \(E_A\) denotes \(Y_0^2=X_0^3+A\). For clarity we give all
changes to the local construction of
[Sections 1–3 and 5 of the previous proof](Dec29AGIRows.md).

Take \(B_0\) to contain \(S\), every prime of \(6n\), seven, and
all primes at most \(3r(m+1)+10\). Use the neighborhoods
of \((\varepsilon,z_p)\) there from that proof, in which the
discriminants are nonzero integral squares, odd at two. Choose
\(c_i=\ell_i^2\) for \(2\le i\le m\) with \(\ell_i\) distinct large
primes completely split in the splitting field of \(X^3-n\),
congruent to one to the required precision at \(B_0\).
Choose \(r\) further large distinct primes \(p_j\equiv2\bmod3\).
Take \(L=\prod_j p_j,\ s=Lt\). We impose a fixed unit progression
on \(t\) at a finite set \(B\) of primes and congruences on each
\(z_j\) at the same set.

* At \(B_0\) take \(s\) near \(\varepsilon\) and each \(z_j\)
  near \(z_p\). At \(\ell_i\) require all \(F(s_a)\) to be units
  and \(v_{\ell_i}D(z_j)=2\) for every \(j\). Then all
  \(\Delta_{aj}\) are units at \(\ell_i\).
* At \(p_j\) take \(v_{p_j}D(z_j)=2\) and
  \(v_{p_j}D(z_k)=3\) for \(k\ne j\), choosing the latter unit
  factors to avoid
  \(4D(z_k)/p_j^3\equiv(s_i/p_j)^3\bmod p_j\) for every \(i\).
  This gives valuation one in column \(j\)'s discriminants
  and two in all the other columns. The prescriptions on \(D\)
  at the primes of \(L\) and the \(\ell_i\) use simple unit roots.
* Include the primes of all discriminants and pairwise resultants
  of \(f_i(t)=4n-c_i^3 L^3t^3\). At additional primes in this step
  take \(t\) and all \(f_i(t)\) units and keep every \(D(z_j)\)
  and \(\Delta_{ij}\) a unit. Degree bounds give these choices.
* At \(m\) fresh large primes \(q_i\equiv2\bmod3\) take
  \(v_{q_i}F(s_i)=1\), with other \(F(s_a)\) units, and
  \(z_j\equiv0\bmod q_i\) for all \(j\). The \(\Delta_{ij}\) have
  valuation one on row \(i\) and zero off this row.
* At a fresh large prime \(e_{ij}\equiv2\bmod3\) for each
  intersection, keep all \(F(s_a)\) units and the \(s_a^3\)
  pairwise distinct modulo that prime. Require
  \(v_{e_{ij}}\Delta_{ij}=1\). This uses the simple unit root of
  \(4z_j^3\equiv F(s_i)\). Then \(D(z_j)\) and every other
  discriminant in this column are units. Avoid roots of all the
  other columns' \(D,\Delta\) modulo the prime.
* For each row and column choose a separate fresh large prime
  \(2\bmod3\). On the corresponding row, allow valuation zero or
  two in \(F(s_i)\). On the corresponding column, allow valuation
  zero or two in \(D(z_j)\). In either case keep all the other
  \(F,D\) and every \(\Delta_{ij}\) units. As before these choices
  use simple roots and avoidance of finitely many roots.

Take \(B\) to be the union of the listed primes. Refine at two
and three for the signs and cofactor residues as in the previous
proof. Consider \(t\) positive squarefree supported outside \(B\)
on primes with \(\rho(p)>0\), and \(z_j\) negative,
\(s\mid D(z_j)\). We will enforce
\[
\begin{aligned}
 &F(s_i),\ D(z_j) \text{ squarefree outside }B,\\
 &l\notin B,\ l\mid\Delta_{ij}
     \quad\Longrightarrow\quad l\nmid F(s_a)D(z_k)
                 \quad \text{for all }a,k .                       \tag{1}
\end{aligned}
\]
Here and below \(l\) denotes a prime. Every \(\Delta_{ij}\) is an
integer. Indeed at \(l\mid t\) each \(D(z_j)\) has valuation one,
so all the \(\Delta_{ij}\) are units there, and all remaining
denominators have already been treated in \(B\).

For large \(s\) every \(F(s_i)\) is negative and \(D(z_j)>0\).
The local sign table in the previous proof shows that the last
primes in the list allow the simultaneous choice of all root
numbers \(-1\). Outside \(B\) the row signs use the residues of \(t\)
and the absolute cofactors of \(F(s_i)\) modulo four. The column
signs use those of the cofactors of \(D(z_j)\) modulo three.
The switches by squares preserve these residues, and flip exactly
the chosen signs. The local integrality arguments there apply
unchanged.

When \(\Delta_{ij}>0\) write \(\Delta_{ij}=g_{ij}^2\delta_{ij}\)
with \(\delta_{ij}\) positive squarefree. The prime \(e_{ij}\)
occurs just in this square class, giving independence. Among the
primes in any of the \(\delta_{ij}\), the only prime with
\(3\nmid v_l(\alpha_a)\) is \(q_a\), and the only one with
\(3\nmid v_l(\beta_k)\) is \(p_k\). This follows at \(B\) from
the prescriptions and elsewhere from (1). Thus the proof of
[the ranks and twist parities](Dec29AGIRows.md#6-ranks) applies,
including the nontorsion check with \(e_{ij}\) serving as the
private prime. The integral pair is
\((s_i\pm\sqrt{\Delta_{ij}})/2\), by the same trace and norm check.

The separate conditions on the \(z_j\) can be imposed with **fixed**
shifts \(h_j\). Write \(M\) for a common modulus supported on \(B\),
sufficiently divisible at each prime to impose all these conditions
and divisible by \(L\). Require the resulting classes for
\(t,z_1,\ldots,z_r\bmod M\). Since \((s,M)=L\) and the \(z_j\)
agree modulo \(L\) by uniqueness of the cube roots there, choose
distinct \(h_j\), \(h_1=0\), to realize these classes via
\(z_j=z+h_j s\). For every root \(0\le a<s,\ a^3\equiv n\bmod s\)
we can write
\[
             z=a-k s,\qquad C\le k\le 2C,\qquad k\in\mathbb Z.     \tag{2}
\]
The class for \(z\bmod M\) fixes one class of \(k\bmod M/L\).
Here \(C\) will be a sufficiently large **constant**, chosen after
the other fixed data. This guarantees positivity of all
\(\Delta_{ij}\), and \(x,y,z_j\) all have absolute values
comparable to \(Y\) for \(Y<s\le2Y\). Indeed
\(\Delta_{ij}/s^2\) grows like \(C^3\) up to fixed positive factors.

## 2. Enough rows for two different weightings

Set
\[
 R=\log Y,\quad \gamma\in\{0,1\},\quad
 \kappa=\tfrac12+3^\gamma/6,\quad
 \mathcal M=Y R^{\kappa-1},\quad w(s)=\rho(s)^{\gamma-1}
\]
on the support \(\rho(s)>0\). We count the choices in (2) with
weight \(w(s)\) to obtain both assertions in the theorem.

Recall the prime counts used in
[the earlier sieve](Dec29AGIRows.md#3-the-rows). Outside \(6n\),
\(\rho(p)=1,3,0\) on the three Frobenius types of densities
\(1/2,1/6,1/3\), respectively. For \(j\ge1\),
\(\rho(p^j)=\rho(p)\) away from \(6n\) by Hensel. At the finitely
many other primes these counts are bounded in terms of \(n\),
by removing the valuation of \(n\) and solving a unit cube equation.
In particular at three the cube map on units modulo \(3^a\) has
kernel of size at most three. Thus
\[
 \sum_{s\le X}\rho(s)/s\ll_n\log X,\qquad
 \sum_{s\le X}\rho(s)\ll_n X\qquad (X\ge2).
\]
The first follows by an Euler product and
[Mertens for Chebotarev sets](https://arxiv.org/abs/2103.14747).
For the second, expand \(\log s\) over prime powers to bound
\(\sum_{s\le X}\rho(s)\log s\) by
\(O_n(X\sum_{u\le X}\rho(u)/u)\), using the prime power bound above.
Divide by \((\log X)/2\) for \(s>\sqrt X\) and use the first
estimate for the rest.

Take
\[
  s=L b P,\qquad R^5\le b\le Y^{1/8},\qquad
  R^{9/50}\le \rho(b)\le R^{3/5},                                  \tag{3}
\]
with \(b\) squarefree and \(P\) prime, supported outside \(B\) on
primes with roots. The decomposition is unique for \(Y<s\le2Y\).
Call these the candidate rows. Even after enforcing our progression
on \(t=bP\) and squarefreeness of all \(f_i(t)\) outside \(B\),
\[
                   \sum_s \rho(s)^\gamma \gg \mathcal M.           \tag{4}
\]
Among all candidates, the same sum is \(O(\mathcal M)\) even
before imposing the extra conditions.

Here are details. The Euler product
\(\prod(1+\rho(p)^\gamma/p)\) over allowed primes \(p\le X\)
is \(\asymp(\log X)^\kappa\). In the expansion for \(X=Y^\eta\)
with small fixed \(\eta>0\), regard the terms
\(\rho(b)^\gamma/b\) divided by the product as probabilities.
The prime indicators are independent. The variable \(\log\rho(b)\)
has mean
\[
              (3^\gamma\log 3/6)\log R+O(1)
\]
and variance \(O(\log R)\). The coefficient lies strictly between
\(9/50\) and \(3/5\) (**logs**). Thus the root restrictions retain
all but a vanishing fraction. The mean of \(\log b\) is
\(O(\eta\log Y)\), so choosing \(\eta\) sufficiently small loses
less than half the mass to \(b>Y^{1/8}\). The mass for \(b<R^5\)
is negligible by the same Euler product at \(R^5\).
Consequently the harmonic sum of the indicated weights over \(b\)
has order \(R^\kappa\). The upper bound for the candidates follows
by the prime count \(O(Y/(bR))\).

For the lower bound apply the prime step from
[Section 4 of the previous proof](Dec29AGIRows.md#4-optimal-order-of-the-row-count)
to \(P\in(Y/(Lb),2Y/(Lb)]\). For a sufficiently large fixed cutoff
the CRT and Chebotarev count is \(\gg Y/(bR)\) after avoiding the
fixed small prime squares in the \(f_i\). Each allowed unit class
of \(P\) has relative proportion at least \(1/3\) with \(\rho(P)>0\).
The local losses are bounded by \(3m/(l(l-1))\) outside \(B\),
with no loss for \(l\mid b\). Thus the lower constant is uniform
in the cutoff. The
[Brun–Titchmarsh inequality](https://ndl.ethernet.edu.et/bitstream/123456789/23715/1/Hugh%20L.%20Montgomery.pdf#page=109)
bounds the loss for primes above the cutoff through \(Y^{1/8}\)
by \(O(Y/(bR))\) divided by the cutoff. Sum with the weights
\(\rho(b)^\gamma\). The implicit constants here can depend on \(L\).

For primes \(Y^{1/8}<l\le Y R^{1/3}\) the count of all bad \(t\)
is \(O(Y^{7/8}+Y/R^{2/3})\) by counting at most \(3m\) congruence
classes modulo \(l^2\). For larger primes \(l\), use
[Helfgott, Proposition 3.5](https://arxiv.org/pdf/1112.3820#page=6)
on each separable cubic \(-f_i(t)=d l^2\), with \(t\le2Y\),
\(1\le d\ll Y/R^{2/3}\), \(\epsilon=1/24\) and \(A=2\).
This gives \(O(Y/R^{5/8})\) bad \(t\). Since the decomposition is
unique and \(\rho(s)\le3R^{3/5}\), the two losses with weight
\(\rho(s)^\gamma\) are \(o(\mathcal M)\) for both \(\gamma\).
This proves (4).

## 3. Counting the cubic roots in intervals

For use below take \(H_0=\lfloor R^{1/20}\rfloor\).
Consider the roots
\[
                   (A+D_0 u)^3\equiv n\bmod s
\]
with \(D_0\) prime to the modulus. Here \(A,D_0\) can be any
fixed integers for a given estimate. Over the candidate rows of (3)
count all integers \(u\) with \(u/s\) in a given interval of length
\(J\), giving each hit weight \(w(s)\). The bound is
\[
                        \ll (J+H_0^{-1})\mathcal M .              \tag{5}
\]
Two variants, for \(l\notin B,\ l\le Y^{1/8}\), give an extra
factor \(1/l\).

1. Require \(s\) to belong to a bounded number of nonzero classes
   modulo \(l\).
2. Require \(l\mid s\), and replace the modulus in the congruence
   and in the interval by \(s l\), still using \(w(s)\). In
   particular \(D_0\) must also be prime to \(s l\).

The bounds are uniform in the interval, \(A,D_0\), the prime and
the specified classes. It suffices to prove them on all candidates,
since the counts are nonnegative. Even when only a subset is
required the argument below bounds sums of absolute values.

To see this, denote the modulus by \(s'\) and the exponential sum
over the indicated roots, at frequency \(h\), by
\(T_h(s')=\sum_u \exp(2\pi i h u/s')\), using one copy of each class.
At zero frequency the weighted sum over rows is \(O(\mathcal M)\)
by Section 2. In variant 1 use Brun–Titchmarsh for \(P\bmod l\)
to gain \(1/l\). In variant 2 use \(l\mid b\) to gain this factor
in the Euler product. The root count remains \(\rho(s)\).

For \(1\le |h|\le H_0\) we claim
\[
              \sum_s w(s)|T_h(s')|\ll \mathcal M R^{-1/20},       \tag{6}
\]
with the same gains in the variants. Use CRT. For fixed \(b\)
bound the factors at the primes of \(L\) and at \(P\) trivially.
At a prime \(p\mid b,\ p\nmid h,\ \rho(p)=3\), apart from the
exception \(p=l\) in variant 2, the local factor has absolute
value
\[
      \left|\sum_{\xi^3=n\bmod p}
         \exp(2\pi i h(\xi-A)\overline{D_0(s'/p)}/p)\right|,
\]
where the bar in this formula denotes multiplicative inversion
modulo \(p\). As \(P\bmod p\) runs over the units the frequency
runs over all nonzero classes. Its mean absolute value is at most
\(\sqrt3\), since the second moment over all classes is three by
orthogonality and the value at zero has square nine
(**tripleMean**). At all other primes use the trivial bound.
For fixed \(b\), Brun–Titchmarsh for \(P\) in the unit classes
modulo \(b\), or \(b l\) in variant 1, costs \(O(Y/(bR))\) times
the uniform average over the classes. These moduli are at most
\(Y^{1/4}\) while \(P\gg Y^{7/8}\). In variant 1 the allowed
fraction is \(O(1/l)\), independently of the classes modulo \(b\).
In variant 2 one may use just the classes modulo \(b/l\).
By CRT the averages of the retained local factors multiply.

Thus after including the weight and summing over \(b\), the Euler
product has exponent at most
\[
      \tfrac12+3^\gamma/(6\sqrt3)
      =\kappa-\tfrac{3^\gamma}{6}(1-1/\sqrt3).
\]
In variant 2 extract the factor \(O(1/l)\) for \(l\mid b\)
before taking this product. The exceptional primes dividing \(h\)
cost at most \(\prod_{p\mid h}(1+3/p)\ll(\log(2H_0))^3\).
The saving in the exponent strictly exceeds \(1/20\) for both
values of \(\gamma\) (**margins**), proving (6).

Finally cover the interval by \(O(JH_0+1)\) intervals of length
\(1/H_0\). For each use the nonnegative kernel
\[
   H_0^{-1}\left|\sum_{0\le j<H_0}\exp(2\pi i j v)\right|^2
\]
centered at its midpoint. It is \(\gg H_0\) throughout that
subinterval by the sine formula, and all Fourier coefficients
are at most one in absolute value, supported on \(|h|<H_0\).
This proves (5) and both variants, counting integer translates
when the full interval is longer than one.

## 4. Square factors of a column

We estimate the losses from \(l^2\mid D(z_j)\) for \(l\) above
a large fixed cutoff \(K_0\) containing \(B\) below it.
Enlarge \(C\) beyond all \(|h_j|\) and beyond one. For each fixed
column, summed with weight \(w(s)\) over all (2)–(3), the loss is
\[
         O\big((C/K_0+\sqrt C+1)\mathcal M\big)
                                     +o_{C,K_0}(\mathcal M).     \tag{7}
\]
The constant in the first term is independent of \(C,K_0\).
Write \(T=R^{1/50},\ U=R^{1/6}\).

### Small primes, \(K_0<l\le T\)

If \(l\nmid s\), write \(z_j=a_0+l^2 u\) for at most three
classes \(0\le a_0<l^2\). Then \(u/s\) lies in a fixed interval
of length \(O(C/l^2)\), since \(z_j/s\) is in one of length at
most \(C+1\) and \(a_0/(l^2s)\le1/Y\). Apply (5).
If \(l\mid s\), use \(s l\mid D(z_j)\) and variant 2 with
\(u=z_j,\ A=0,\ D_0=1\) in an interval of length
\(O(C/l)\). In both cases the total per prime is
\(O(C\mathcal M/l^2)\) since \(T^2\ll H_0\). This gives the first
term of (7).

### The intermediate range, \(T<l\le U\)

If \(l\mid s\), each class \(a\) in (2) loses at most one \(k\)
for \(Y\) large, by unique lifting of its root modulo \(l\).
The zero-frequency estimate with \(l\mid b\) gives
\(O(\mathcal M/l)\). Summed over the range this is
\(O(\mathcal M)\), since the sum of reciprocals of the primes
between these two fixed powers of \(R\) is bounded.

For \(l\nmid s\) again take \(z_j=a_0+l^2 u\), with the interval
for \(u/s\) of length \(J\ll C/l^2<1\). Write \(d=Lb\) and
\(N=\rho(d)=\rho(b)\). Fix one root at \(P\). By CRT the
possible \(u/s\bmod1\) have the form
\[
           \text{a common translate of }
          \left\{\frac{\overline{l^2 P}\ \xi}{d}:
                    \xi^3\equiv n\bmod d\right\},
\]
where the bar denotes inversion modulo \(d\). The common translate
may depend on \(P\). We bound the largest number of these points in
any interval of length \(J\). If this number is \(g\), then
\(g(g-1)\) is at most the number of ordered pairs of distinct
points within circular distance \(J\).

Average over the units \(P\bmod d\). For a fixed pair of roots
\(\xi\ne\xi'\bmod d\), the difference has a uniformly random unit
numerator modulo \(d'=d/(d,\xi-\xi')>1\). The probability of
being within \(J\) of zero is at most
\[
                 2J d'/\varphi(d')\le 2J d/\varphi(d).
\]
There is no additive endpoint term here since zero is excluded.
Hence the mean of \(g\) is at most
\(1+N\sqrt{2Jd/\varphi(d)}\) by Cauchy–Schwarz (**pairMean**).
There are at most three roots at \(P\), and Brun–Titchmarsh in
the classes modulo \(d\) lets us use this mean for the upper bound.
Multiplying by \(w(s)\le N^{\gamma-1}\), summing over \(b\), and
using \(N\ge R^{9/50}\) gives the bound per prime
\[
           \ll \mathcal M\big(R^{-9/50}+\sqrt C/l\big).
\]
The extra \(\sqrt{d/\varphi(d)}\) costs only a bounded factor
in the harmonic Euler product, since its factors on primes
are \(1+O(1/p)\). Summing over \(l\) gives
\(O((1+\sqrt C)\mathcal M)\), using \(1/6<9/50\).

### Larger primes and Hooley's divisor function

For \(v\ge1\) write
\[
       \mathcal H(v)=\max_{a\in\mathbb R}
            \#\{d\mid v:\exp(a)<d\le\exp(a+1)\}.
\]
In a fixed column and at a fixed \(z_j=-u\) with \(u\asymp_C Y\),
the number of possible pairs (2) is at most
\(\mathcal H(f(u))\) with \(f(X)=X^3+n\).
Indeed \(s\mid f(u)\), \(Y<s\le2Y\), and for each \(s\)
there is at most one \(a,k\). We use the estimates
\[
 \sum_{u\asymp_C Y}\mathcal H(f(u))^2\ll_C Y R^{1+o(1)},           \tag{8}
\]
\[
 \sum_{\substack{u\asymp_C Y\\v_l(f(u))=e}}
                  \mathcal H(f(u))
           \ll_C \frac{Y}{l^e}R^{o(1)}
       \quad(U<l\le R^3,\ 2\le e\le24).                           \tag{9}
\]
All \(o(1)\)'s in (9) are uniform over this range.

Here are details to justify the uniformity. The monic polynomial
\(f\) is irreducible with no fixed prime divisor. Use
[Nair–Tenenbaum, Corollary 4](https://tenenb.perso.math.cnrs.fr/PPP/ShortSums.pdf)
with moment two to obtain (8), since \(2^2-2-1=1\).
For (9), split into at most \(3l\) residue classes
\(u=a+l^{e+1}v\), \(0\le a<l^{e+1}\),
\(v_l(f(a))=e\). Put \(G(v)=f(a+l^{e+1}v)/l^e\), an irreducible
integral polynomial, a unit modulo \(l\), with
\[
   \operatorname{disc}(G)=l^{2e+6}\operatorname{disc}(f),\qquad
   \rho_G(q)=
   \begin{cases}\rho_f(q)&l\nmid q,\\0&l\mid q.\end{cases}
\]
In this notation \(\rho_G(q)\) counts the roots of \(G\bmod q\).
Thus \(G\) has no fixed prime divisor, and the part of the discriminant
on primes admitting roots stays fixed. This is the parameter
\(\overline D\) in
[Nair–Tenenbaum, notation after (10) and Theorem 1](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6559-11511_2006_Article_BF02392880.pdf).
The coefficient size is at most a fixed power of \(R\).
Apply their Theorem 1 to \(G\) with the function
\(\mathcal H\), \(k=1\), on intervals \((X,2X]\) of scale
\(X\asymp_C Y/l^{e+1}\), using a bounded dyadic cover.
The size hypothesis is automatic and
\(\mathcal H(ab)\le\tau(a)\mathcal H(b)\) for coprime \(a,b\),
so the growth hypotheses hold with arbitrarily small positive
exponent. Here \(\tau\) counts positive divisors.

The resulting upper bound is
\[
    \ll X \prod_{p\le X}(1-\rho_G(p)/p)
                  \sum_{v\le X}\frac{\mathcal H(v)\rho_G(v)}{v}.
\]
The product is \(O(1/\log X)\) by comparison with the fixed
polynomial \(f\), differing only at \(l\). The sum is bounded
above by the one for \(f\), which is
\((\log X)^{1+o(1)}\) as an upper bound by the weighted estimate
quoted in the proof of Corollary 4 of the same paper (Section 6,
moment one). Since
\(\mathcal H(l^e G(v))\le(e+1)\mathcal H(G(v))\), summing over
the classes proves (9). In particular no uniform change of the
polynomial in the weighted estimate is being assumed.

For \(U<l\le R^3\), (9) gives total
\(O_C(Y R^{-1/6+o(1)})\) before weighting.
If \(\gamma=0\), the weight is at most \(R^{-9/50}\), and
\(1/6+9/50>1/3\). For \(\gamma=1\) no additional saving is
needed. Values with some \(v_l(f(u))\ge25\) here number
\(O_C(Y U^{-24}+R^3)\) by counting roots, so (8) and
Cauchy–Schwarz suffice to give \(o_C(\mathcal M)\) also for these.

For \(R^3<l\le Y/R^3\) the unweighted count of \(u\)'s with
\(l^2\mid f(u)\) for some such \(l\) is \(O_C(Y/R^3)\),
again by counting roots. Applying (8) gives a total contribution
\(O_C(Y R^{-1+o(1)})\).

Finally let \(l>Y/R^3\). Then \(l\nmid s\), since (3) gives
\(P\ll Y/R^5\). Consequently \(s l^2\mid f(u)\), forcing
\(l\ll_C Y\) and \(a'=f(u)/(s l^2)\ll_C R^6\).
There are \(O_C(Y/R)\) exceptional \(u\)'s by counting roots
modulo \(l^2\) and primes through \(O_C(Y)\). Each \(u\) has
at most one such prime for large \(Y\), since two would have
squared product exceeding \(f(u)\). The number of corresponding
rows is bounded by \(\tau_M(f(u))\), counting divisors at most
\(M\asymp_C R^6\) (here \(M\) is just a cutoff). We have
\[
               \sum_{u\asymp_C Y}\tau_M(f(u))^2
                      \ll_C Y(\log(2M))^{O_n(1)}.
\]
Expand over two divisors and count roots modulo their least
common multiple. Since \(M^2=o(Y)\), the count is at most a
constant times \(Y\) times the root density. The resulting
Euler product is bounded by the claimed logarithmic power,
as the root counts on prime powers are bounded and each
local factor is at most \(1+O_n(1/p)\). By Cauchy–Schwarz the
remaining loss is \(O_C(Y R^{-1/2+o(1)})\).
This completes (7).

## 5. Excluding intersections of unwanted prime factors

Suppose \(l\notin B\) divides some \(\Delta_{ij}\). Once the
square conditions in Section 4 hold, \(l\nmid s\), so we can use
\(u=z_j/s\) modulo \(l\). If \(l\mid F(s_a)\), then
\[
                   4u^3=c_a^3-c_i^3\pmod l .
\]
Thus \(s\) and \(u\) each belong to at most three classes
modulo \(l\), with \(s\) a unit.

If \(l\mid D(z_k)\), take \(b_*=h_k-h_j\) and \(c=c_i\).
Then
\[
             4(u+b_*)^3-4u^3-c^3=0,\qquad
             n=(u+b_*)^3s^3\pmod l .
\]
For \(l\mid b_*\) this is impossible, including \(k=j\).
Otherwise the first equation is quadratic. The possible \(s\)
are roots of the following fixed polynomial modulo \(l\):
\[
 \begin{aligned}
   d_0&=c^3-4b_*^3,\quad E=8b_*^3+c^3,\quad
   V=12b_*n-b_*d_0 s^3,\\
   H(s)&=12b_* V^2-12b_*^2 V E s^3-d_0 E^2 s^6 .
 \end{aligned}
\]
Indeed \(V=E s^3(u+b_*)\), and substitution gives the assertion
without dividing by \(E\). The constant \(1728 b_*^3 n^2\)
is a unit. This proves the required bounded number of classes
also in this case (**eliminate**, **atZero**, **sameRow**).

For \(K_0<l\le Y^{1/8}\) apply variant 1 of (5) to each
combination of classes. If \(z_j\equiv u_0 s\bmod l\), write
\(z_j=u_0 s+l v\). Then \((l v)^3\equiv n\bmod s\)
and \(v/s\) is in an interval of length \(O(C/l)\).
The total loss is
\[
   \ll \mathcal M\sum_{K_0<l\le Y^{1/8}}
                     (C/l^2+1/(l H_0))
       \ll C\mathcal M/K_0+o(\mathcal M).                         \tag{10}
\]
For larger \(l\), each \(s\) has only \(O(1)\) possibilities for
the prime, since it divides a fixed nonzero polynomial value
\(F(c_a s)\) or \(H(s)\) of size \(O(Y^6)\). We may discard
the finitely many roots of the polynomials. There are at most
three classes of \(z_j\) modulo \(P\) and a bounded number
modulo \(l\). They give only \(O(C)\) possible \(z_j\)'s per
row since \(Pl\gg Y\) and \(P\ne l\). For fixed \(s\) and
\(z_j\) there is at most one pair in (2). This loss is
\(O(C R^{-9/50}\mathcal M)\) using (3) and the upper bound in
Section 2. This proves the second condition of (1) outside the
cutoff, with the stated losses summed over the fixed array.

## 6. Completing the count

Use the rows from (4) and each of their \(\rho(s)\) residue
classes in (2). For each \(l\notin B,\ l\le K_0\) with \(l\nmid s\),
avoid all zeros of the \(D(z_j)\) and \(\Delta_{ij}\) modulo \(l\)
as \(k\) varies. This excludes at most \(3r(m+1)\) classes.
For \(l\mid s\) avoid the at most \(r\) classes of \(k\) giving
\(l^2\mid D(z_j)\) in any column. Then every \(\Delta_{ij}\)
is a unit at \(l\). Such primes outside \(B\) exceed
\(3r(m+1)+10\).

Together with the prescribed class of \(k\bmod M/L\) from Section 1
these conditions retain a proportion at least
\(c(\log K_0)^{-A}\) by CRT and the prime harmonic estimate, with
\(c>0,A>0\) independent of \(K_0,C\). For fixed \(K_0\), take
\(C\) sufficiently large for this lower bound with \(c/2\) over the
interval (2). Hence the initial weighted count is
\(\gg C\mathcal M/(\log K_0)^A\). Choose \(K_0\) sufficiently large
that the \(C\mathcal M/K_0\) losses in (7) and (10) cost less
than a quarter of this. Then take \(C\) sufficiently large to
handle both the CRT bound and the \(O((\sqrt C+1)\mathcal M)\)
losses. Finally let \(Y\) be sufficiently large for the remaining
errors. A weighted count \(\gg \mathcal M\) survives, with the
same choices of fixed constants for both \(\gamma\)'s.

For \(\gamma=1\) this gives \(\gg Y\) distinct pairs \((s,z)\).
For \(\gamma=0\) each \(s\) contributes at most \(O(C)\), and
there are at most \(O(\mathcal M)\) candidate rows. Discarding
all rows contributing less than a sufficiently small fixed
constant still leaves \(\gg\mathcal M\) rows, each with
\(\gg\rho(s)\) admissible choices. This proves the theorem.
