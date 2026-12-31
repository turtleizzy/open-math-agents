# A fixed gain on at most \((\log X)^{1+\epsilon}\) prescribed moduli

This paper proof strengthens [LogTests](Dec30SCritLogTests.md).
It uses the two-dimensional argument of [Cross](Dec30SCritCross.md),
the sparse sampling of [Thin](Dec30SCritThin.md), and the
invariant probability result of [Haar](Dec30SCritHaar.md).
There is no Lean verification of the combined argument.

Use the notation of [Cross](Dec30SCritCross.md#statement), including
\[
 R(q)=\ell_1(q)M(q)/q^2=\lambda(q) M(q)/q^{4/3},
                 \qquad\epsilon_n=(10^8|n|)^{-1}.
\]
For every nonzero signed \(n\) and every \(\epsilon>0\) there
is a deterministic set \(\mathcal Q\) satisfying
\[
           \#(\mathcal Q\cap[1,X])\le(\log X)^{1+\epsilon}
                              \qquad(X\text{ sufficiently large})
\]
with the following equivalence. The level \(n\) has a representation
by three signed integer cubes if and only if there are a single row
of level \(n\) and some \(\eta>0\) such that for every sufficiently
large \(q\in\mathcal Q\)
\[
                   \lambda(q)\le\eta
                        \quad\Longrightarrow\quad R(q)\le\epsilon_n.
                                                                    \tag{1}
\]
All sufficiently large tested moduli have no prime factor greater
than \((\log q)^{1+\epsilon}\). A critical height bound on those
moduli implies (1) by decreasing \(\eta\).

## Transport on a thin set of multipliers

Fix large \(Y\) and a nonempty set \(\mathcal P\) of \(N\) primes
at most \(Y\). Put \(r=\lceil N/(\log Y)^2\rceil\).
There is a simple graph on these primes with
\(O(N(\log Y)^4)\) edges and an edge between any disjoint sets
of at least \(r\) vertices each. Indeed take
\(\lceil 4N(\log Y)^4\rceil\) independent uniform ordered pairs
and keep their undirected edges, removing repetitions and loops.
Each fixed disjoint pair of sets has failure probability at most
\(\exp(-4N)\), and there are at most \(3^N\) pairs of sets.
Use the lexicographically first graph satisfying these requirements.

For \(p\in\mathcal P\) let \(S_p,Q_p,B_p\) be the least powers of
\(p\) at least \(Y^3,Y^{40},Y^{100}\) respectively. The symbol
\(Q_p\) here denotes just this integer. Define the auxiliary set
\[
 \mathcal T=\{1\}\cup\{p^a: p\in\mathcal P,\ 1\le p^a\le B_p\}
            \cup\{B_p Q_l:\{p,l\}\text{ an edge}\},
\]
using both orders of each edge. Thus \(t'\le Y^{142}\) on
\(\mathcal T\). Write
\[
       I=\lceil110\log_2 Y\rceil,\qquad
       H=2^{\lceil1000\log_2 Y\rceil}.
\]
The tested set \(\mathcal A(Y,\mathcal P)\) consists of
\[
 \begin{array}{ll}
 h2^a3^b,& 1\le h\le Y,\quad a,b\ge0,\quad 2^a3^b\le Y^{1400},\\
 2^I t' 2^a,& t'\in\mathcal T,\quad a\ge0,\quad 2^a\le H .
 \end{array}                                                       \tag{2}
\]
All exponents are integers. The count is
\(O(Y(\log Y)^5)\), and all multipliers are \(\le Y^{1500}\).

**Transport claim.** Suppose \(b\) is a positive integer with
\[
   \lambda(b)\le Y^{-10000},\qquad
       R(bm)\le\epsilon_n\quad(m\in\mathcal A(Y,\mathcal P)).
\]
Then some \(q=bm\) tested here has a shortest nonzero
\(v\in L(q)\) such that \(a=v\cdot Z_q\) satisfies
\[
          v\cdot U_\ell\equiv a\bmod\ell
               \quad\text{at all but at most }3r
                                  \text{ primes of }\mathcal P.  \tag{3}
\]

We detail which comparisons of Cross suffice. Throughout use
\(D_n=3|n|\), the divisibility for pairings of hits at a common
divisor, and the bound
\[
                |v\cdot Z_q|\le 2\epsilon_n q^2\|v\|/\ell_1(q)
                                                                    \tag{4}
\]
at the tested multiples of \(b\).

### The grids and the isolated case

Put \(E=\lceil100\log_2Y\rceil\) and
\(J=\lceil1000\log_3Y\rceil\).
If any \(s=b2^i3^j\), \(0\le i\le E,\ 0\le j\le J\),
has \(\ell_2(s)/\ell_1(s)\ge Y^9\), the
[isolated direction proof](Dec30SCritCross.md#a-single-isolated-direction)
works there. Indeed this gap already exceeds all required extra
products of size at most \(Y^5\). The comparisons use just
\(s2^a,sh2^a\) for \(h\le Y\) and \(2^a\) up through the first
power of two at least \(Y^3\), all in (2) after removing \(b\).
This gives (3) even without exceptions.

Otherwise, by the lattice inclusions, the gap ratio is below
\(Y^{10}\) throughout the grids \(b h 2^i 3^j\), \(h\le Y\).
The plane \(A\) of the first two minima at \(b\) carries both
first minima at **every** \(bm\) with \(m\le Y^{1500}\).
Indeed \(\ell_2(b)\le Y^9\ell_1(b)\) and
\(\ell_1(b)\ell_2(b)\ell_3(b)\ge b^2\) give the required
separation as in Cross. Use \(L_A(s)=L(s)\cap A\)
and \(c_2\) as in [the local length calculation](Dec30SCritCross.md#one-plane-and-its-local-lengths).
If \(c_2\ge\nu_2(b)+E+2\log_2 Y\), the
[balanced crossing](Dec30SCritCross.md#crossing-when-the-plane-changes-at-2)
applies on precisely the grids just given. It uses the gap
ratio upper bound only on these grids. The result again holds
without exceptions.

### Linearity in the remaining case

Now \(c_2<\nu_2(b)+E+2\log_2Y\). Write \(b'=b2^I\).
At \(b't'\) for each \(t'\in\mathcal T\), take a shortest vector
\(v_{t'}\) and \(a_{t'}=v_{t'}\cdot Z_{b't'}\).
There is a rational linear functional \(\psi\) on \(A\)
with \(\psi(v_{t'})=a_{t'}\).
Here is the size check for the larger range in this proof.

The identity \(L_A(2q)=2 L_A(q)\) holds at these sites and their
doublings. Hence \(2^a v_{t'}\) remains shortest and (4) and
the pairing congruence in consecutive doublings give
\(v_{t'}\cdot Z_{b't'H}=a_{t'}\).
For an integral relation on at most three of the vectors, with
coefficients \(|m_i|\le2Y^{284}\), use \(Hv_{t'}\in L(b'H)\)
and the common reference \(Z_{b'H}\). As in
[Cross, (9)](Dec30SCritCross.md#a-linear-functional-after-the-shape-stops-changing-at-2),
\[
                   (b')^2 H\mid D_n\sum_i m_i a_{t'_i}.
\]
The right side has absolute value at most
\(12D_n\epsilon_n(b')^2Y^{568}\) by (4), so it vanishes.
These relations suffice. If all vectors are parallel they are
integral multiples of \(v_1\) with multipliers at most \(Y^{142}\).
Otherwise the signed minors with two basis vectors chosen among
the list give the required relations with any other vector.
In coordinates of a lattice basis of \(L_A(b')\), their absolute
values are at most \(2Y^{284}\) since every length is at most
\(Y^{142}\ell_1(b')\) and the plane covolume is at least
\(\ell_1(b')^2/2\). This proves the assertion.

### Comparing the primes

Use the reference vectors
\[
                         v_1,\qquad u_p=v_{S_p}\quad(p\in\mathcal P).
\]
A prime \(p\) will be called good if every reference vector \(u\)
satisfies \(u\cdot U_p\equiv\psi(u)\bmod p\).

For \(T=p^a\in\mathcal T\) and \(Tl\in\mathcal T\), suppose
\(v_T,v_{Tl}\) are independent. In \(L_A(b'T)\) their span
has index \(m\le2l\), by the plane covolume bound and
\(\|v_{Tl}\|\le l\|v_T\|\). Every reference vector \(u\) has
\(Tu\in L_A(b'T)\), so \(mTu=xv_T+yv_{Tl}\) for some integers
\(x,y\). Apply \(\psi\) and the pairing congruence at \(b'T\).
Since the two vector charges are realized at \(b'T,b'Tl\)
respectively, this gives
\[
           T\mid D_n m (u\cdot Z_{b'T}-\psi(u)).
\]
Thus \(p\) is good whenever \(T>2D_n l\).

Consequently, at every prime \(p\) which is not good, the
vectors \(v_{p^a}\) at all powers from \(S_p\) through \(B_p\)
are parallel, by taking \(l=p\). For each edge to \(l\), the
vector \(v_{B_p Q_l}\) is also parallel to these vectors, since
\(B_p>2D_n Q_l\). By linearity all the corresponding hits
therefore realize the exact pairing \(\psi(u_p)\) with \(u_p\).
In particular,
\[
   u_p\cdot Z_{B_p}\equiv\psi(u_p)\bmod B_p,\qquad
   u_p\cdot Z_{Q_l}\equiv\psi(u_p)\bmod Q_l
                                         \quad(\{p,l\}\text{ an edge}).
\]
If \(p,l\) are both not good and are adjacent in the graph,
\(u_p,u_l\) must be parallel. Otherwise they span a sublattice
of index at most \(2Y^8\) in \(L_A(b')\) by their length bounds.
Both pairings hold modulo \(Q_l\) by the preceding display and
\(Q_l\mid B_l\). Multiplying any reference vector by the index,
expressing it in those two vectors and applying \(\psi\)
would make its pairing hold modulo \(l\), since \(Q_l>2Y^8\).
That makes \(l\) good, a contradiction.

If fewer than \(3r\) primes are not good, use \(v_1\).
Otherwise the subgraph induced by the primes that are not good
has a component containing all but fewer than \(r\) of them.
Indeed two disjoint unions of components cannot both have size
at least \(r\), and if all components have size below \(r\)
one can collect between \(r\) and \(2r\) vertices in whole
components. On the large component use any \(u_p\) from it.
All its other \(u_l\)'s are parallel, so at each such \(l\)
the hit \(Z_{b'S_l}\) realizes \(\psi(u_p)\) exactly.
At the good primes the congruence for \(u_p\) holds by definition.
This proves (3).

## Building the test set

Use \(t=2^j,\ \delta=\min(\epsilon/10,1/100),\ Y=t^{1+\delta}\)
and all the bases of [LogTests](Dec30SCritLogTests.md#the-set-of-tests).
Let \(\mathcal P_j\) consist of the block primes from the three
scales \(j-1,j,j+1\). All are at most \(Y\) eventually, and
\(\#\mathcal P_j=O(t)\) since each prime has log size
comparable with \(\log t\) and the total log size is
\(O(t\log t)\).

Use \(\mathcal D=\{1\}\cup\mathcal D_1\) as in LogTests, increasing
the single-stage \(\gamma_1\) in Thin to \(100000\) and keeping
the definitions there of \(K_1,\theta\) in terms of this value.
The bounds remain \(\#\mathcal D\le t^\delta\),
\(d\le t^{10^{11}}\), with the prime factors of \(d\)
at most \(t^{o(1)}\). For each of the bases \(B\) at scale \(j\)
include all moduli
\[
              B d m,\qquad d\in\mathcal D,\qquad
                                  m\in\mathcal A(Y,\mathcal P_j).
                                                                    \tag{5}
\]
The number of tests is \(O(t^{1+2\delta}(\log t)^6)\) at this
scale, giving the claimed count and prime support by the same
summation as in LogTests.

## The implication

At a representation the constant row gives \(R(q)\to0\)
by the Minkowski bound. Assume (1) and no representation.
For each base at every sufficiently large scale there exists
\(d\in\mathcal D\) with \(\lambda(Bd)\le t^{-100000}\).
Here are the changes to
[the sampling proof in LogTests](Dec30SCritLogTests.md#a-normal-at-every-base).

If this fails use the central random \(d\) and the independent
prime in \([Y/2,Y]\), tested by the first line of (2).
The upper threshold is \(10^7\log t\), and rate \(\delta/10^8\)
suffices for the initial estimates. Thus both tails and the
invariant limit off the zero section follow exactly as there.
The limit must be Haar. The open set excluded by (1) has positive
Haar measure by
[the gain argument in Cusp](Dec30SCritCusp.md#obtaining-charges-uniformly-on-a-multiplicative-interval).
In detail, for the stable index \(D\mid3|n|\), let
\(\lambda'\) be the shortest Euclidean length of the real dual
and \(f=D^{1/3}M(q)/q^{4/3}\) the affine minimum of the point.
Then \(D^{-1/3}\lambda(q)\le\lambda'\le D^{2/3}\lambda(q)\).
The open conditions
\(\lambda'<\eta D^{-1/3},\ \lambda'f>1/4\)
give \(\lambda(q)<\eta,\ DR(q)>1/4\), impossible. This gives
the required contradiction.

For \(b=Bd\) found this way every multiplier in (2) has
\(\lambda(bm)\le m^{1/3}\lambda(b)<\eta\).
Apply the transport claim and set \(w_B=D_n v,\ a_B=D_n a\)
for its output. Then (5)–(6) of LogTests hold with the comparison
in its (5) restricted to primes of \(\mathcal P_j\) apart from
\(O(t/(\log t)^2)\) exceptions. For the sizes use the lattice
inclusions and (4), so that
\(\|w_B\|\le\exp(0.7t)\), \(|a_B|\le\exp(3t)\).
For the prime-power base the congruence of precision \(2e\)
at \(p^e\) follows from Taylor expansion, as in LogTests.

Across all bases of two adjacent scales, the total number of
exceptional primes is \(O(t/\log t)\), of log product \(O(t)\).
Omit the union of the exceptions at both scales when comparing
the two scales, and those of a single scale in its separate
recovery. The prime sets tested by both scales include every
block prime of those two scales. The lower bound (7) of LogTests
loses only \(O(t)\) from its \(0.3t\log t\). Hence the same finite
recovery and stabilization give one fixed rational point \(P\)
of level \(n\), all the equations of (8) there, and all the
reverse contacts \(J(U_p)\cdot P=n\).
In particular the fifth-power argument there gives
\(U_\ell\equiv P\bmod\ell\) for the current block primes apart
from exceptions of total log size \(O(t)\), including the ones
just removed.

## Recovering the forward contacts with only the gain

Choose a squarefree block base \(B\) with product \(G\) of
agreeing primes satisfying \(\log(B/G)=O(t/\log t)\).
Let \(W\) be the primitive integral direction of \(J(P)\),
omitting from \(G\) any fixed bad primes for this direction
or for reduction of \(P\). Then
\[
          (B/G)W\in L(B),\qquad
                G\mid v\times W\quad(v\in L(B)).
\]
Every nonparallel \(v\) thus has length \(\gg_P G\).
The shortest direction is \(W\) and its gap ratio is
\(\ge B^{1-o(1)}\) up to a fixed factor. Also
\(\lambda(B)\le B^{-2/3+o(1)}\). The comparisons of the isolated
case apply at \(B\), since the first line of (2) is present
in (5) with \(d=1\), and (1) gives the gain on the required
multiples. Consequently
\[
                  W\cdot Z_B=W\cdot Z_{Bh}\qquad(1\le h\le Y).
\]
At all agreeing primes of **all** the squarefree blocks of this
scale the left side therefore reduces to \(W\cdot P\).
Their log product is \(\gg t\log t\), whereas
\(|W\cdot Z_B|\ll_{P,n} B^2\) by (4).
This forces \(W\cdot Z_B=W\cdot P\) exactly.
Now take \(h\) any fixed prime power and let the scale increase
to get \(J(P)\cdot U_p=n\) at every prime. The exact two contacts
force integrality as at the end of LogTests. This proves (1)'s
sufficiency.
