# Compressing the tested moduli into short lists

This paper argument supplies the tests used in
[the sparse criterion](Dec31FRSparse.md). It implements the
coherence step of [Finite](Dec31FRFinite.md) with far fewer
moduli. Fix real parameters
\[
            0\le\alpha<\sigma<\rho<\beta<1/3,\qquad
            \gamma>0,\qquad
            A>4,\qquad
            \rho(1-1/A)>\alpha+\gamma .
\]
Use \(T=\log X,\ Y=T^A,\ L=\lfloor\exp(T^{19/20})\rfloor\),
\(j(s)=\lfloor sT/\log Y\rfloor\), and the band \(\mathcal B\)
of primes in \([Y/2,Y]\) away from \(3n\), with \(n\ne0\).
Let \(\mathcal R\) be any predetermined set of primes through
\(X\), containing every prime up to \(L\). An allowed base
is \(B=1\) or \(B=p^a\le X^{1-\beta}\) for \(p\in\mathcal R\).

**Claim.** There is a set of at most
\[
                        X^{\alpha+\gamma+o(1)}\#\mathcal R
\]
moduli in \([X^\sigma,X]\) with the following property. Suppose a
table is given on these moduli with \(O(X^\alpha)\) omissions,
coherence under divisibility and the hit and gain conditions (1)
of [Finite](Dec31FRFinite.md). We may also require each present
entry to satisfy any fixed extra predicate of its residue modulo its
modulus. This predicate can depend on \(X\) and the modulus.

We obtain a single local system \(U\) as in
[Coherence](Dec31FRCoherence.md). For each allowed \(B\) and
\(s>\beta,\ \log B/T+s<1\) with fixed positive margins, take a
uniform product \(G\) on \(j(s)\) distinct band primes, omitting
the prime of \(B\) when applicable. With probability \(1-O(X^{-c})\)
for some fixed \(c>0\), the following hold for **all** \(1\le m\le L\)
at \(q=BGm\).

* The local system satisfies the test (3) of Coherence.
* If an extra predicate was imposed, \(U\bmod q\) satisfies it.

As there, one can restrict the band to any subset of relative size
bounded below, at a factor \(X^{o(1)}\) in the error. This is a
probability conclusion on the original full pool, although only the
smaller predetermined set is tested. The set can be chosen without
knowing the gain threshold.

## Choosing the lists

Write \(N=2^d\) with \(d=\lfloor(\alpha+\gamma)T/\log 2\rfloor\).
At each vertex \(i\) of the binary \(d\)-cube take an independent
uniform permutation of the band. For an allowed base \(B\), let
\(G_i(B,k)\) be the product of the first \(k\) primes, skipping
the prime of \(B\) if needed. Include the following tests.

1. Include \(B G_i(B,k)m\) for every \(i,B\),
   \(j(\rho)\le k\le \lceil2T/\log Y\rceil,\ 1\le m\le L\),
   discarding values above \(X\).
2. For every allowed prime power \(Q\) and every cube edge
   \(i,i'\), join the two sets corresponding to
   \(G_i(Q,j(\rho)),G_{i'}(Q,j(\rho))\) by replacing the primes
   of their differences one at a time, as in Coherence. Use
   independent uniform orders on the two differences.
   Include \(Q\) times the products of intermediate sets and
   of each union of two successive sets. These values are
   \(\le X^{1-\beta+\rho+o(1)}<X\).

The sizes are all \(\ge X^{\rho-o(1)}>X^\sigma\).
The number of prime powers per prime, the path length, the dimension,
the number of \(k\)'s and \(L\) are all \(X^{o(1)}\), proving the
stated bound.

We need two properties of this choice, each holding with probability
tending to one.

**Bounded repetitions.** Fix \(B,k,m\) in step 1, or fix \(Q\),
a coordinate direction of the cube and a position and type of set
on the path in step 2. Each modulus occurs at most \(C_0\) times
in that category, for a sufficiently large fixed \(C_0\).
Indeed in step 1 the variables at vertices are independent.
In step 2 each direction is a matching, hence the variables at
different edges of this direction are independent. Conditional
on the size of the intersection of the endpoint sets, each set at
a given position, if present, is uniform by symmetry. For both
steps the probability of any specified value at a vertex or edge
is \(\le X^{-\rho(1-1/A)+o(1)}\), by the binomial estimate in
Coherence. Absent positions and discarded values cannot cause
a collision. The probability of \(C_0\) specified coincidences
somewhere in a category at a specified modulus is at most
\[
        N^{C_0} X^{-C_0\rho(1-1/A)+o(1)}.
\]
There are just \(X^{O(1)}\) choices of category and modulus,
so take \(C_0\) large enough.

**Averages for all local data.** For a fixed \(B,k\) first
consider all band products \(G\) of that size. Assume
\(BGm\le X\) for every such \(G,m\le L\). For a local system,
consider the indicator of passing the test (3) of Coherence and
any fixed extra predicate at all these \(BGm\) for a particular
\(G\). The fraction of vertices where the indicator for
\(G_i(B,k)\) is one differs from its full-pool mean by at most
\(X^{-c}\). This holds simultaneously for all systems,
thresholds and eligible \(B,k\) for sufficiently small fixed
\(c>0\).

Indeed, for fixed \(B\), only the local data at primes through
\(L\) and the one base prime are needed. Their residues through
prime powers of size \(X^{O_n(1)}\) determine the indicators,
including the primitive gradients after their bounded content
is removed. In particular the minimum hit height is determined
by the prescribed triple modulo each modulus. There are at most
\(\exp(X^{o(1)})\) possibilities for these data. For fixed data
the threshold can change the indicators only at one of at most
\(X\) distinct normalized minima. For any one choice of data,
threshold and \(B,k\), independence gives an error probability
at most \(2\exp(-2N X^{-2c})\) by the elementary bounded-variable
estimate. The union bound proves the assertion for
\(2c<\alpha+\gamma\). One can also use any family of
\(\exp(X^{o(1)})\) possible extra predicates.

Fix a choice having both properties. This existence argument
does not require any knowledge of a putative table.

## Reconstructing the local system

For an allowed prime power \(Q\), use \(QG_i(Q,j(\rho))\)
as the reference at vertex \(i\). Mark an edge broken if any
modulus on its path, including the endpoint references, is
omitted. For this \(Q\) at most \(X^{\alpha+o(1)}\) edges are
broken by bounded repetitions and summing over the path categories.
At every unbroken edge the two reference entries agree modulo
\(Q\) by coherence at the successive lcms.

The cube has a component of size \(N-X^{\alpha+o(1)}\)
after these deletions. For example join each ordered pair of
vertices by changing differing bits in order. Each given undirected
edge is traversed by at most \(N\) such paths, as the bits before
the edge are fixed at the target and those after it at the source.
Thus the number of ordered pairs in different components is at
most \(N X^{\alpha+o(1)}\). Comparing the sum of squared component
sizes with the largest size times \(N\) gives the claim.
All vertices of this large component have present entries
with one common residue \(R_Q\bmod Q\). For powers of the same
prime the reference prime sets at a vertex are identical,
and any two large components intersect. This proves consistency.

As in Coherence, lift these residues to a system of level \(n\)
by using an actual hit at the largest reference power of each
prime. The finitely many primes of \(3n\) have unbounded
reference exponents. Any local points outside the tested range
can be obtained at later successful cutoffs when arguing along
a sequence, since \(L\to\infty\).

Fix \(B,k=j(s)\) as in the claim. By bounded repetitions,
\(BG_i(B,k)m\) is present for all \(m\le L\) at all but
\(X^{\alpha+o(1)}\) vertices. At such a vertex take an exact
prime power \(Q=\ell^a\) of one of these moduli. This power is
allowed since \(\log B/T<1-\beta\) by a fixed margin and at
most \(LY=X^{o(1)}\) is contributed at any one prime by the
other factors. In the common permutation at this vertex, the
first \(j(\rho)\) primes skipping \(\ell\) are all among the
first \(k\) primes skipping the base prime, with one possible
exception. The exception can only be the base prime itself,
which already divides \(B\) and is distinct from \(\ell\)
if it occurs. Thus
\[
                  QG_i(Q,j(\rho))\mid B G_i(B,k)m .
\]
There are at most \(X^{o(1)}\) possibilities for this \(Q\)
when \(B\) is fixed, including all choices of \(m\) and band
primes. Removing another \(X^{\alpha+o(1)}\) vertices leaves
the reference residue correct for every one. Therefore all
these table entries agree with the reconstructed system at
every divisor prime power. Apply the bounds of Coherence and
then the simultaneous averages. As \(N=X^{\alpha+\gamma+o(1)}\),
this proves the claim after decreasing \(c\).
