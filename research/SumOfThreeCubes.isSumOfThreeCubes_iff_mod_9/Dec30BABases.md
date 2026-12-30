# Bounded bases and observations for a cubic direction

This is a paper argument for the [two-prime obstruction](Dec30BACubic.md).
It has no Lean verification. We work with row vectors for linear forms
and column vectors for their arguments. Norms can be taken to be maximum
norms, with the induced operator norm for matrices.

Let \(K\) be a cubic number field with a fixed \(\mathbb Q\)-basis
\(b_1,b_2,b_3\). Suppose there is an embedding \(\sigma_s:K\to\mathbb Q_s\)
at a prime \(s\). Let \(P_s\) be a primitive row over \(\mathbb Z_s\)
proportional to \((\sigma_s b_i)_i\), and put
\[
 L(s^h)=\{v\in\mathbb Z^3:
             v\in\mathbb Z_s P_s+s^h\mathbb Z_s^3\}.
\]
At auxiliary primes \(t\) inert in \(K\), prescribe arbitrary primitive
rows \(P_t\) over \(\mathbb Z_t\). We allow any fixed finite set of
inert primes to be omitted.

We construct bounded normalized bases for a sequence of these lattices.
The auxiliary directions in the new coordinates have three independent
short observations at every sufficiently large dyadic scale in the
limit. We arrange this for a countable family of shifts of the
sequence with uniform bounds. The details concerning different primes
are needed because the orders of the multiplicative groups at earlier
primes can have large prime factors.

## The number field action

Write \(D(a)\) for the matrix of multiplication by \(a\in K\) on
column coordinates in the given basis. In particular
\[
 P_s D(a)=\sigma_s(a)P_s.
\]
The row space is the dual of \(K\), which is isomorphic to \(K\)
by the trace pairing. Right multiplication by \(D(a)\) acts by
multiplication by \(a\) in that model. Write \(\Lambda=\mathbb Z^3\)
for the row lattice. Over \(\mathbb Q_s\), split the space into the
distinguished line \(\mathbb Q_s P_s\) and the complementary factor
of \(K\otimes\mathbb Q_s\). Write \(\pi'\) for projection onto the
complement. For a fixed sufficiently large \(h_0\ge1\) and every
\(h\ge h_0\),
\[
 L(s^h)\otimes\mathbb Z_s
    =\mathbb Z_s P_s\ \oplus\ s^h\pi'\Lambda_s .
\]
Indeed projection of \(s^h\Lambda_s\) onto the first line takes
values in \(\mathbb Z_s P_s\) for large \(h\).

The distinguished prime ideal \(\mathfrak s\) above \(s\) has local
degree one and occurs to exponent one in \((s)\). By
[finiteness of the ideal class group](https://wstein.org/books/ant/ant/ch_classgroup.html)
choose \(\alpha\) with
\[
             (\alpha)=((s)/\mathfrak s)^H,\qquad H>0 .
\]
Thus \(\alpha\) is a unit at the distinguished place, \(\alpha/s^H\)
is a unit in the complementary local factor, and \(\alpha\) is a unit
away from \(s\). Take independent units
\(\varepsilon_1,\ldots,\varepsilon_d\) whose archimedean logarithms
span the weighted-sum-zero hyperplane, using
[Dirichlet's unit theorem](https://wstein.org/129/lectures/day10/day10.pdf).
Here \(d=1\) or \(2\). We can take fixed positive powers of all these
generators, increasing \(H\) accordingly, so that

* multiplication by every generator preserves \(\Lambda_p\) at every
  \(p\ne s\), with equality,
* \(\varepsilon_i\) and the complementary component of \(\alpha/s^H\)
  preserve \(\pi'\Lambda_s\), with equality.

For the first assertion there are only finitely many exceptional
primes since any fixed full lattice in the trace model is commensurable
with the ring of integers. In each local factor the group of units
preserving a given lattice contains an open subgroup, as is seen by
sandwiching the lattice between two powers of the local prime times
the maximal order. This proves both assertions.

For \(m=(n,j_1,\ldots,j_d)\in\mathbb Z^{d+1}\) put
\[
 a(m)=\alpha^n\prod_i\varepsilon_i^{j_i},\quad
 Q(m)=s^{h_0+H n},\quad B(m)=B_0D(a(m)),
\]
where the rows of \(B_0\) are a basis of \(L(s^{h_0})\). For \(n\ge0\)
the rows of \(B(m)\) are a basis of \(L(Q(m))\). The two lattices
agree after every completion by the preceding decomposition and local
invariance properties. In particular \(B(m)\) has integral entries and
absolute determinant \(Q(m)^2\).

Let \(A m\) be the vector of archimedean log magnitudes of \(a(m)\),
one per real embedding and complex pair, after subtracting
\((2Hn/3)\log s\) in every coordinate. Give complex pairs weight two.
The image is in the weighted-sum-zero real space of dimension \(d\).
For \(\|A m\|\le C\),
\[
 \|D(a(m))\|\ll_C s^{2Hn/3},\qquad
 \|D(a(m))^{-1}\|\ll_C s^{-2Hn/3}.                    \tag{1}
\]
Indeed the field action diagonalizes in a fixed complex basis. For
each integer \(n\) one can choose the unit exponents so that
\(\|A m\|\) is bounded by a fixed constant, by reducing modulo the
lattice of unit logarithms.

## Congruences with bounded logarithms

There exists a vector \(f\in\mathbb Z^{d+1}\) with nonzero first
coordinate such that for every
\(\zeta\in\widehat{\mathbb Z}=\prod_p\mathbb Z_p\) there are \(m_\nu\)
with
\[
 n_\nu\to+\infty,\qquad \|A m_\nu\|\le1,\qquad
 m_\nu\longrightarrow f\zeta\quad\text{in }\widehat{\mathbb Z}^{d+1}.
                                                               \tag{2}
\]
Here the last convergence means eventual agreement modulo every
positive integer. Write \(\beta=a(f)\). Every nonzero power of
\(\beta\) is nonrational because its valuations above \(s\) are
different.

To prove (2), first observe that \(A\) is injective on integer
exponents. For \(n=0\) this follows from independence of the units.
Otherwise, if \(A m=0\), at a real embedding the cube of \(a(m)\)
would equal \(\pm s^{2H n}\). This would hold in \(K\) and contradict
the valuation at the distinguished place.

Let \(V\) be the maximal vector subspace of the closure of
\(A\mathbb Z^{d+1}\). Modulo \(V\) the closure is discrete. Indeed one
can project orthogonally off \(V\), and any nonzero sequence going
to zero in this closed subgroup would yield a line by taking a
convergent subsequence of its directions and suitable integral
multiples. Since the unit logarithms span, the discrete quotient is a
lattice of rank \(d-\dim V\). The image of \(A\mathbb Z^{d+1}\) in it
is the whole lattice. Thus
\[
 G=\{m\in\mathbb Z^{d+1}: A m\in V\}
 \quad\text{has rank }\dim V+1,\qquad \overline{A G}=V .
\]
In particular \(\dim V\ge1\) by injectivity. The subgroup with
\(n=0\) in \(G\) has rank at most \(\dim V\) since the unit logarithms
are discrete. Choose \(f\in G\) with nonzero first coordinate.

For every \(M>0\), the coset \(a f+M G\), with \(a\) any integer
representing \(\zeta\bmod M\), has dense image in \(V\). One may
hit \(\|A m\|\le1\) there with \(n\) arbitrarily large and positive.
Indeed \(M G\) has nonzero elements with images arbitrarily close to
zero and with unbounded absolute first coordinate, since bounded first
coordinate and bounded image give only finitely many unit exponent
vectors. Choose their signs freely and add them to an element with
image of norm less than \(1/2\). Taking \(M=\nu!\) proves (2).

## Placing an auxiliary direction in a rational plane

Fix any integral shift \(u\in\mathbb Z^{d+1}\). At a prime \(t\ne s\)
the limiting direction obtained along (2) is
\[
 P_t B(m_\nu-u)^{-1}\ \longrightarrow\
 D_{t,u}(\zeta)=P_tD(\beta)^{-\zeta}D(a(u))B_0^{-1}.        \tag{3}
\]
All matrices on the right are automorphisms of the \(t\)-adic
integral lattice. The profinite power is defined by reduction in
each finite matrix group.

For all sufficiently large inert \(t\), put \(o_t=t^3-1\). Fix
\(\zeta\bmod o_t\), but leave \(\zeta_t\in\mathbb Z_t\) free. For any
primitive nonzero integral column \(c\), we can choose \(\zeta_t\)
so that the row in (3) lies in a rational plane and avoids the
plane \(v c=0\). More precisely, for some integer \(e=e_t\ge1\)
depending only on \(t,\beta\), with \(e\log t\ll t^3\), we can arrange
\[
 (D_{t,u})_i=b(D_{t,u})_j,\quad (D_{t,u})_j\in\mathbb Z_t^\times,
 \quad 0\le b<t^{2e+1},\quad D_{t,u}c\notin t^{2e+1}\mathbb Z_t
                                                               \tag{4}
\]
for distinct \(i,j\) and some integer \(b\). All bounds are uniform
in \(u,c,P_t\) and the given residue modulo \(o_t\).

To see this, work in the unramified cubic local field with ring of
integers \(\mathcal O_t\). For large \(t\) the fixed column basis is
an integral basis locally. Put \(\gamma=\beta^{o_t}\equiv1\bmod t\),
and let \(e\) be the largest integer for which
\(\gamma\in\mathbb Z_t+t^e\mathcal O_t\). This is finite since no
nonzero power of \(\beta\) is rational. In a fixed integral basis of
the number field beginning with \(1\), the two nonscalar coordinates
of \(\gamma\) have a common denominator dividing \(M^{o_t}\) for
some fixed \(M\), and their numerators with this denominator are
\(\exp(O(o_t))\) in absolute value. This follows by taking powers of
the fixed algebraic integer \(M\beta\). At least one numerator is
nonzero, proving \(e\log t\ll t^3\) for \(t\nmid M\). Write
\(\gamma=c_0(1+t^e d_0)\) with \(c_0\in\mathbb Z_t^\times\) and
\(d_0\bmod t\notin\mathbb F_t\).

For a representative \(a\) of \(\zeta\bmod o_t\), the parameter
\(z=-(\zeta_t-a)/o_t\) ranges freely in \(\mathbb Z_t\). Set
\[
 v=P_tD(\beta)^{-a}D(a(u)),\quad R=B_0^{-1},\quad
 W(z)=v D((1+t^e d_0)^z) R .
\]
Up to a \(t\)-adic unit this is (3), by the binomial expansion of
principal units. The three rows \(vR,vD(d_0)R,vD(d_0^2)R\) are
independent modulo \(t\). Indeed \(d_0\bmod t\) generates the
cubic field over \(\mathbb F_t\), so a nonzero polynomial of degree
at most two in this element is invertible, and \(v\) is primitive.
The first and second finite differences of \(W(0),W(1),W(2)\) at
zero are \(t^e vD(d_0)R\) and \(t^{2e} vD(d_0^2)R\). Thus for some
\(a_0\in\{0,1,2\}\), \(W(a_0)c\notin t^{2e+1}\mathbb Z_t\).

Take \(j\) with \(W_j(0)\) a unit, and \(i\) so that the minor for
\(i,j\) of \(vR,vD(d_0)R\) is a unit. On all of \(\mathbb Z_t\),
\(W_j(z)\) is a unit, and \(g(z)=W_i(z)/W_j(z)\) satisfies
\[
 \operatorname{ord}_t(g(z)-g(z'))=e+\operatorname{ord}_t(z-z')
                   \quad (z\ne z').
\]
In fact, for \(w=z-z'\),
\((1+t^e d_0)^w=1+w t^e d_0\bmod w t^{e+1}\mathcal O_t\)
by the binomial theorem for odd \(t\). For terms of index \(k\ge2\)
use \(\binom wk=(w/k)\binom{w-1}{k-1}\) and
\((k-1)e-\operatorname{ord}_t(k)\ge1\). Subtracting the two
ratios now gives the claimed valuation by the unit minor.
Consequently \(g\) maps \(a_0+t^{e+1}\mathbb Z_t\) onto
\(g(a_0)+t^{2e+1}\mathbb Z_t\). The valuation identity gives
injections of the corresponding finite residue sets of equal
cardinality at every additional depth, hence surjectivity by
compactness. Choose \(b\) to be the least nonnegative integer in the
target residue class and take a preimage. On the whole source ball
\(W(z)\equiv W(a_0)\bmod t^{2e+1}\), proving (4).

At any integer depth \(h\) with \(h>8e+6\), (4) yields a nonzero
integral row \(w\) with
\[
 w\in\mathbb Z_t D_{t,u}+t^h\mathbb Z_t^3,\qquad
 w c\ne0,\qquad \|w\|\le t^{2e+1+\lceil h/2\rceil}.           \tag{5}
\]
Indeed use \(w_i=bw_j\) and pigeonhole the two remaining coordinates
in \([0,t^{\lceil h/2\rceil}]\) by the single residue
\(w_k-(D_{t,u})_k (D_{t,u})_j^{-1}w_j\bmod t^h\), with
\(k\notin\{i,j\}\). Take a difference. If \(wc=0\), its multiplier of
\(D_{t,u}\) modulo \(t^h\) would be divisible by \(t^{h-2e}\), forcing
the whole row divisible by that power, contrary to the size bound.

## Simultaneous observations

Let \(u_0=0,u_1,u_2,\ldots\) be any fixed sequence of integral
shifts. We can choose a single \(\zeta\) so that for every sufficiently
large integer \(k\), putting \(N=2^k\), and for every \(0\le l\le k\),
there are three independent integral rows \(w_i\) at three inert
prime powers \(q_i=t_i^{h_i}\) satisfying
\[
 e^N\le q_i\le e^{1.01N},\quad \|w_i\|\le e^{0.52N},\quad
 w_i\in\mathbb Z_{t_i}D_{t_i,u_l}(\zeta)+q_i\mathbb Z_{t_i}^3 .
                                                               \tag{6}
\]

For the prime supply, the Galois group of the normal closure is
transitive on three letters and has an element of order three.
The Frobenius classes of 3-cycles give inert primes. By
[Chebotarev with natural density](https://math.mit.edu/classes/18.785/2018fa/LectureNotes28.pdf#page=8)
and the prime number theorem there are \(\gg x/\log x\) such primes
up to \(x\).

Process the scales in increasing order and the three rows for each
shift one at a time. Choose an unused sufficiently large inert \(t\)
whose \(\zeta_t\) is still free. We may always use \(t\le C(k+1)^6\)
for a fixed sufficiently large \(C\). In fact each earlier choice
freezes the component at that prime and at the primes dividing
\(t^3-1\). Up to and including scale \(k\) this excludes only
\(O(k^2\log(C(k+1)))\) primes by induction, since there are \(O(k^2)\)
choices. The prime supply suffices. One may also avoid a fixed finite
set of components prescribed in advance.

Freeze any as yet unspecified components at primes dividing \(o_t\)
by setting them to zero. Now \(\zeta\bmod o_t\) is determined and
\(\zeta_t\) is free. Choose \(c\) a primitive integral normal to a
rational plane containing all rows already selected for this triple.
Use (4) and (5) with \(h=\lceil N/\log t\rceil\), freezing \(\zeta_t\)
to the value just obtained. The size loss
\((2e_t+2)\log t=O(t^3)=o(N)\) is uniform under our polynomial
bound on \(t\), so (6) holds for large \(k\), and the new row escapes
the span of its predecessors. Start at a sufficiently large scale and
assign all still free components arbitrarily at the end. Later
choices do not affect a previous use of (3). This proves (6).
