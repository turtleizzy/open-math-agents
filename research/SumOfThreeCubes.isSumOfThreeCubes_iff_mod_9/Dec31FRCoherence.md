# Coherence on random products despite omissions

Use the hypotheses and parameters of
[the finite-table theorem](Dec31FRFinite.md). Write \(\mathcal B\)
for the primes in \([Y/2,Y]\) away from \(3n\), with
\(\#\mathcal B\gg Y/\log Y\) by the elementary dyadic prime
estimate in [BAInert](Dec30BAInert.md). For a fixed \(s>0\)
write \(j(s)=\lfloor sT/\log Y\rfloor\). A uniform set of \(j(s)\)
distinct primes in \(\mathcal B\), or in any fixed positive fraction
of that band, has
\[
                   X^{s(1-1/A)+o(1)}                             \tag{1}
\]
possible values, by the binomial bounds. Its product \(G\)
is \(X^{s+o(1)}\). These statements also hold with \(O(1)\)
changes in the number of primes. We allow \(s\) to vary with
\(X\) in a compact interval bounded away from zero.

## Restoring the local points

Choose \(0<\sigma<\beta\) so
\(\sigma(1-1/A)>\alpha\). All probability errors in this section
will be \(O(X^{-c})\) for some fixed \(c>0\), which can be reduced
a bounded number of times.

Fix any prime power \(Q=\ell^u\le X^{1-\beta}\) with
\(\ell\le X^\theta,\ u\ge1\). Make a reference sample \(QG\)
using \(j(\sigma)\) primes chosen uniformly in
\(\mathcal B\setminus\{\ell\}\). By (1) and unique factorization
the probability of an omission is \(O(X^{-c})\).
There is a residue triple \(R_Q\bmod Q\) such that
\[
           \Pr\{QG\in S,\ Z_{QG}\equiv R_Q\bmod Q\}
                                      \ge 1-O(X^{-c}).            \tag{2}
\]

To see this take two independent reference sets of primes.
Replace the primes of their first difference by the primes of
the other difference one by one, using uniform independent
orders on the differences. Conditional on the sizes of the
differences, every intermediate set is uniform by permutation
invariance. The union of two successive sets is uniform among
sets with one extra prime. Attach \(Q\) to their products and
to the products of these unions. All such moduli are in
\(\mathcal N_X\), since \(1-\beta+\sigma<1\). Their total
omission probability is \(O(X^{-c})\) after summing over
\(O(T)\) steps. Along a path with none omitted the endpoint
entries agree modulo \(Q\), by coherence at the successive lcms.
Thus two independent samples agree with the stated probability,
counting an omission as a failure. The largest mass of an actual
residue is at least the sum of the squared masses. This proves
(2), uniformly in \(Q\).

These residues are coherent along powers of each prime. Indeed
two powers at that prime can use the very same reference set.
Both events in (2) hold for at least one choice, and the
corresponding entries reduce compatibly. This argument is
pairwise and does not require one reference sample working for
all primes simultaneously.

Choose \(U_\ell\in\mathbb Z_\ell^3\) of level \(F(U_\ell)=n\)
extending the residues of these powers. At the largest such
\(Q=\ell^u\), one actual entry has level \(n\bmod\ell^{2u}\).
Away from \(3n\) a derivative is a unit. At the finitely many
primes dividing \(3n\), \(u\) tends to infinity and some derivative
has valuation at most
\(\nu_\ell(3)+2\lfloor\nu_\ell(n)/3\rfloor<u\).
The lifting argument of [Finite](Dec30SCritFinite.md#coherence-on-the-range-used)
therefore preserves the residue modulo \(Q\).
At primes outside the reference range take arbitrary local
solutions, available by the same argument at later successful
cutoffs. The local system may change when \(X\) changes.

## The samples used later

Take a deterministic \(B=X^{t+o(1)}\), either 1 or a power of
a single prime \(p\le X^\theta\). Take
\[
                      s>\beta,\qquad t+s<1 .
\]
The inequalities may hold with any fixed positive margins.
Take \(G\) from \(j(s)\) primes of any subset of \(\mathcal B\)
of relative size bounded below, excluding \(p\) if \(B>1\).
Even if the subset was chosen using the local system, the
probability estimates still hold. Such conditioning costs at
most \(\exp(O(j(s)))=X^{o(1)}\).

For a fixed integer \(1\le m\le L_X\) the probability that
\(q=BGm\) is omitted is \(O(X^{-c})\), by (1) and injectivity
in \(G\). With the same error probability the entry agrees
with \(U\) modulo \(q\), in the sense of agreement at each
prime power dividing \(q\). To prove this, take a prime power
\(Q=\ell^{\nu_\ell(q)}\) exactly dividing \(q\). It is in
the reference range because \(t<1-\beta\), and the factors
from \(Gm\) cost only \(Y L_X=X^{o(1)}\) at a given prime.
If \(\ell\mid G\), remove it from \(G\). Take a uniform subset
of \(j(\sigma)\) primes of the remaining set, with product \(G_0\).
Then \(QG_0\mid q\), and (2) holds for \(G_0\) up to
\(X^{o(1)}\) in its error. More explicitly, one can condition
on whether \(\ell\) occurs in \(G\), so that \(Q\) is fixed
and \(G_0\) uniform in the selected band with \(\ell\) excluded.
This gives the claimed agreement by divisibility coherence.
There are at most \(\#\mathcal B+O(T)=X^{o(1)}\) primes to
check, including every possible band prime. Finally take the
union over all \(m\le L_X=X^{o(1)}\). Thus with probability
\(1-O(X^{-c})\) **all these entries are present and agree
with the same local system**.

## The test and the rational center

Use the primitive gradients \(P_\ell\), the line lattices
\(L(q)\), Euclidean first lengths \(\ell_1(q)\), normalized
minima \(\lambda(q)=q^{-2/3}\ell_1(q)\) and minimum hit heights
\(M(q)\) of [Cross](Dec30SCritCross.md#statement) for this
system. For a present agreeing entry \(Z_q\),
\[
  \ell_1(q)\le\sqrt3 H_q(Z_q),\qquad
             H_q(Z_q)\le |n|\ell_1(q),\qquad M(q)\le\|Z_q\|_\infty .
\]
The first two estimates follow by removing the local contents
of the gradients and using that their product divides \(|n|\).
Consequently (1) of [the finite theorem](Dec31FRFinite.md)
gives
\[
 \lambda(q)\le\eta/|n|\quad\Longrightarrow\quad
        \ell_1(q)M(q)/q^2\le (10^8|n|)^{-1}.                     \tag{3}
\]

Take \(B=1,\ s=2/3\), using the whole band. Except at a set
of samples of probability \(O(X^{-c})\), (3) holds throughout
the multiples \(Gm,\ m\le L_X\). The
[local assertion in Cusp](Dec30SCritCusp.md#obtaining-charges-uniformly-on-a-multiplicative-interval)
then gives at \(q=Gd,\ d\le L_X\), a shortest nonzero
\(v\in L(q)\) and \(z=v\cdot Z'_q\) for a minimizing row \(Z'_q\)
of this system, satisfying
\[
    \|v\|\le G^{2/3+o(1)},\quad |z|\le X^{2+o(1)},\qquad
                      z\equiv v\cdot U_\ell\bmod\ell
                         \quad(\ell\le Y\text{ prime}).           \tag{4}
\]
The first bound uses \(\ell_1(q)\ll q^{2/3}\).
As in [Finite](Dec30SCritFinite.md#uniformity-of-the-observation-step),
the local argument is uniform in these systems. Its compactness
argument uses the equivariance of each individual system in
the same adelic space. The lattice indices belong to a fixed
finite set depending only on \(n\).

For each successful \(G\), at least a fraction \(1/3-o(1)\)
of its primes have \(v\ne0\bmod\ell\), since the product of
the others divides a nonzero coordinate of \(v\). At these primes
\(J(U_\ell)\) belongs to the span of \(v\bmod\ell\).
Their union over successful samples has relative size at least
\(1/3-o(1)\) in \(\mathcal B\), by taking the expectation of the
fraction of a uniform set lying in this union. Use all the pairs
\((v,z)\) in [the finite rational recovery lemma](Dec30SCritSparse.md#recovering-one-rational-point-from-bounded-data).
Each prime in the union has its gradient in the span of the
collection of normals and satisfies (4) for every pair.
The product of the primes there exceeds every power of \(X\).
We obtain
\[
         P=a/D,\quad F(a)=nD^3,\quad D>0,\quad
         \gcd(D,a_1,a_2,a_3)=1,\qquad \|a\|,D\le X^{O_n(1)}.
\]
There is a subset \(\mathcal P\subseteq\mathcal B\) of relative
size bounded below on which \(\ell\nmid D\) and
\(U_\ell\equiv P\bmod\ell\). The excluded primes of polynomially
bounded product cost \(O_n(T/\log Y)=o(\#\mathcal B)\) primes.

In particular, **any** normals and charges satisfying (4), or just
its congruences and polynomial bounds, now satisfy \(z=v\cdot P\)
exactly. Indeed \(Dz-v\cdot a\) is divisible by the product
of \(\mathcal P\). This includes the additional charges obtained
after inserting base prime powers in the next steps.
