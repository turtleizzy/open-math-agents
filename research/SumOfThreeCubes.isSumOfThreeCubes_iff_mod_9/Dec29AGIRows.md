# Odd ranks on an optimal order of pair sums at each fixed level

Fix a noncube integer \(n\not\equiv4,5\bmod9\). Work on
\(x^3+y^3+z^3=n\). A **row** fixes a positive integer pair sum
\(x+y=s\), and a **column** fixes an integer \(z\). We use the smooth
projective models when speaking about the ranks of these curves.
By local integrality we mean the existence of an affine triple
over every \(\mathbb Z_p\) and over \(\mathbb R\).

The number of \(s\le Y\) with local integrality and odd rational rank
is
\[
                        \asymp_n Y/(\log Y)^{1/3}.
\]
Even allowing arbitrary rank gives the same order of magnitude.
The lower bound holds with \(s\) squarefree and prime to \(6n\).
Each such row has infinitely many rational triples. Their common
denominators are \(q^3d^2\) with \(d\mid3s\) and \(q\ge1\).

More strongly, fix \(m,r\ge1\) and a finite set \(S\) of primes.
There are fixed distinct positive squares \(c_1=1,c_2,\dots,c_m\)
and \(\gg_{n,m,r,S}Y/(\log Y)^{1/3}\) squarefree \(s\in(Y,2Y]\)
prime to \(6n\) with the following properties.

* The \(m\) rows \(s_i=c_i s\) have odd rational rank. There are
  \(r\) distinct arbitrarily large negative integers \(z_j\) whose
  columns also have odd rational rank. Every row and column has
  local integrality.
* At every intersection \((i,j)\) there is a triple with \(x,y\)
  conjugate algebraic integers in a real quadratic field \(K_{ij}\).
  These fields split at \(S\), have boundedly many ramified primes
  depending only on \(m\), and their compositum \(K\) has degree
  \(2^{mr}\). For \(m=1\) at most **13** primes ramify in each
  \(K_{1j}\).
* For a subset \(I\) of the \(mr\) intersections take the product of
  their quadratic characters. Twisting each row or column by this
  character gives odd rational rank exactly when \(I\) contains an
  even number of intersections on that curve. For a singleton on
  the curve the twisted rank is at least two. Over \(K\) every row
  therefore has rank at least \(2^{mr-1}+2r\), and every column has
  rank at least \(2^{mr-1}+2m\).
* With \(s\) fixed one can choose the columns successively. At each
  step there are \(\gg Z/(\log Z)^{m+1}\) choices in \([-Z,0)\),
  with the constant and threshold allowed to depend on the fixed
  data and the preceding choices. In a fixed row these choices give
  distinct quadratic fields, after discarding boundedly many initial
  values.

The proof uses the [external rank theorem over the rationals](https://math.mit.edu/~drew/openai-bsd/)
and the functional equation to turn root numbers into rank parity.
The argument through the root numbers and the construction of the
quadratic integral triples do not use the rank theorem.
[Dec29AGIRows.lean](Dec29AGIRows.lean) checks the coordinate identities,
pole exponents, the table modulo nine, the local sign arithmetic and the
rank summation. The rank theorem, root number formula, local lifting,
torsion arguments, and analytic estimates are paper inputs and proofs.

The construction **forces** nonsquare discriminants at the indicated
intersections to control the twists. It does not produce \(q=d=1\)
on any row. Compare [prime pair sums on levels divisible by 27](Dec26ThuePrimePairSum.md),
[quadratic integral points](quadratic_integral_pair_fibers.md), and
[rank one for almost every level](Dec29AGIAmplify.md).

## 1. Two elliptic models and the signs

Write \(v=x-y\) and
\[
 D(z)=n-z^3,\qquad F(u)=4n-u^3,\qquad
 \Delta(u,z)=\frac{4D(z)-u^3}{3u}.
\]
For \(x+y=u\ne0\) the equation is \(v^2=\Delta(u,z)\).
The short Weierstrass models \(E_A:Y^2=X^3+A\) are
\[
\begin{array}{c|ccc}
 & A & X & Y \\ \hline
 \text{row} & 432u^3F(u) & -12uz & 36u^2 v \\
 \text{column} & -432D(z)^2 & 12D(z)/u & 36D(z)v/u .
\end{array}
\]
The maps are birational by direct inversion. Our \(u\)'s are
odd and \(n\) is a noncube, so both coefficients are nonzero.
For \(\Delta=g^2\delta\) with \(g,\delta\) positive integers and
\(\delta\) squarefree, put \(v=g\sqrt\delta\). We get rational
points \((\delta X,\delta\sqrt\delta\,Y)\) on \(E_{A\delta^3}\)
in both cases. See **pair**, **row**, **column** in the Lean file.
If \(\Delta\equiv u^2\bmod4\), the original \(x,y\) are roots of
\(T^2-uT+(u^2-\Delta)/4\), hence integral over \(\mathbb Z\).

For a rational point in the first row,
\(3s x(x-s)=n-z^3-s^3\). If either \(x\) or \(z\) has a pole
at \(p\), then both do, since \(e=v_p(3s)\) is zero or one.
Their pole orders \(B\) and \(A'\), respectively, satisfy
\(2B=3A'+e\). Thus \(A'=2k+e,\ B=3k+2e\) for \(k\ge0\),
and \(y=s-x\) also has pole order \(B\). This proves the denominator
assertion (**pole**).

For \(p\ge5\) write \(a_p=(-1/p)\), \(b_p=(-3/p)\).
For \(A\) integral the local signs of \(E_A\) by \(v_p(A)\bmod6\)
in order from zero to five are
\[
                     1,\ a_p,\ b_p,\ a_p,\ b_p,\ a_p.
\]
See [Várilly-Alvarado, Propositions 4.3–4.4 and formula (12)](https://msp.org/ant/2011/5-5/ant-v5-n5-p04-p.pdf#page=13).
The signs at two and three are locally constant away from zero,
since multiplying the coefficient by a local sixth power preserves
the model up to isomorphism and the subgroup of sixth powers is open.
The real sign is constant. For a positive squarefree integer \(\delta\)
prime to six and square locally at two and three, the global
root numbers satisfy
\[
 \frac{W(E_{A\delta^3})}{W(E_A)}
       =\prod_{\substack{p\mid\delta\\3\nmid v_p(A)}} b_p.          \tag{1}
\]
Indeed, at \(p\mid\delta\) one gets \(a_p\) if \(3\mid v_p(A)\)
and \(a_pb_p\) otherwise (**twistRatio**). The product of all the
\(a_p\) equals one since \(\delta\equiv1\bmod8\). At other tame primes
the valuation is unchanged.

## 2. Initial local data

Let \(B_0\) contain \(S\), every prime dividing \(6n\), seven,
and every prime at most \(3(m+1)\). There is a single
\(\varepsilon\in\{1,-1\}\) and at every \(p\in B_0\) a \(z_p\in
\mathbb Z_p\) with \(D(z_p)\ne0\) and \(\Delta(\varepsilon,z_p)\)
a nonzero integral square.

At three take \(\varepsilon=-1\) for \(n\equiv1,3,7\bmod9\)
and \(1\) otherwise. Use \(x=1\) in classes \(1,3\), \(x=-1\)
in \(6,8\), and zero otherwise. Then
\(n-x^3-(\varepsilon-x)^3\equiv\pm1\bmod9\) (**levelNine**),
so it has a cube root in \(\mathbb Z_3^\times\) by Hensel's
lemma. At two take \(z\equiv n-1\bmod2\) and lift \(x=0\bmod2\)
using the unit derivative \(3\varepsilon(2x-\varepsilon)\).
At \(p\ge5\) and whenever \(u\) is a unit, the row is smooth
modulo \(p\) if \(F(u)\) is a unit. The Hasse bound gives more
than one point including the unique point at infinity. If \(F(u)\)
vanishes modulo \(p\), use \(z=-3u,v=6u\) modulo \(p\), a smooth
point. Lift in either case. These constructions give infinitely
many local points by variation of the free parameter, so we can
avoid the finitely many zeros of \(D\) and \(\Delta\).

Prescribe sufficiently small congruence neighborhoods of
\((\varepsilon,z_p)\) for \((u,z)\) at \(B_0\). Throughout them
the valuations of \(D\) and \(\Delta\) are fixed, the latter
remains a square, and at two it stays odd. This also ensures
\(\Delta\equiv u^2\bmod4\) there. The neighborhoods can be
shrunk at any later step.

## 3. The rows

Let \(L_n\) be the splitting field of \(T^3-n\). It has group \(S_3\)
with maximal abelian subfield \(\mathbb Q(\sqrt{-3})\). Write
\(\mathcal P\) for the primes \(p\nmid6n\) where \(n\) is a cube
modulo \(p\). Their Frobenius elements are the identity or a
transposition, giving density \(2/3\). In every fixed reduced class
modulo a multiple of three the relative density is at least \(1/3\).
Indeed the intersection with the cyclotomic field is exactly this
quadratic subfield, and of the three elements over each permitted
cyclotomic element either one or all three work. We use the
[Chebotarev theorem](https://websites.math.leidenuniv.nl/algebra/chebotarev.pdf)
for fixed finite extensions only.

For \(2\le i\le m\) choose distinct sufficiently large primes
\(\ell_i\) splitting completely in \(L_n\) and congruent to one
modulo the product of the powers at \(B_0\) just prescribed.
Put \(c_i=\ell_i^2\) and \(c_1=1\).
Take \(r\) further distinct large primes \(p_j\equiv2\bmod3\)
outside the preceding set. Put
\[
     L=\prod_{j=1}^r p_j,\qquad s=Lt,\qquad
     f_i(t)=4n-c_i^3L^3 t^3=F(s_i).
\]
We take \(t\) squarefree with all prime factors in \(\mathcal P\)
outside a fixed set \(B\), satisfying a fixed unit progression
supported on \(B\). Include \(B_0,p_j,\ell_i\) and all primes
dividing the leading coefficients, discriminants or pairwise
resultants of the \(f_i\) in \(B\). The latter integers are nonzero
since the polynomials are separable and have no common roots.
Prescribe \(s\) close to \(\varepsilon\) at \(B_0\), so that
all rows satisfy the initial congruences. At \(\ell_i\) take \(t\)
a unit with every \(f_h(t)\) a unit, possible by size. At each
\(p_j\) every \(f_i(t)\) is a unit. At remaining fixed primes fix
unit classes of \(t\) giving fixed valuations, possible by taking
an integer representative avoiding all zeros and refining.
This also applies to the initial classes, including at two and three.

Choose \(2m\) further distinct large primes \(q_i,\rho_i\equiv2\bmod3\)
outside \(B\) and add them to \(B\). At \(q_i\) impose
\(v_{q_i}(f_i(t))=1\). At \(\rho_i\) allow either zero or two as
the valuation of \(f_i(t)\). Keep all other polynomials units at
these primes. The unique simple unit root of each cubic and their
pairwise distinctness make this possible by lifting. All these
choices give reduced progressions for \(t\).

Outside \(B\) require all \(f_i(t)\) to be squarefree. For large
\(t\) all are negative. For each row, the coefficient
\(\alpha_i=432s_i^3 f_i(t)\) has valuation three at primes of \(t\)
and one at primes of \(f_i(t)\) outside \(B\). These sets are disjoint.
The product of their local signs is determined by \(t\) and
the absolute cofactor of \(f_i(t)\) after removing its part on \(B\),
both modulo four. These residues are fixed, with enough precision
at two, and do not change on switching an exponent at \(\rho_i\)
by two. The signs at two and three are fixed by refinement.
At \(\rho_i\) changing the valuation from zero to two flips exactly
the sign of row \(i\), since \(b_{\rho_i}=-1\). Thus we can prescribe
\(W(E_{\alpha_i})=-1\) simultaneously.

All the rows have local integrality. The only additional case
beyond Section 2 is \(p\mid s_i\) with \(p\notin B_0\). Here \(p\)
is in \(\mathcal P\), and \(z^3=n-s_i^3\) admits a unit lift.
Use \(x=s_i,y=0\). Real points exist by taking \(z\) negative
of sufficiently large magnitude.

## 4. Optimal order of the row count

The following estimates justify the sieve condition on the \(f_i\).
Write \(N=Y/L\). For the lower bound take \(t=bP\in(N,2N]\),
where \(b\le N^{1/8}\) is squarefree, \(P\) is prime, and all prime
factors lie in \(\mathcal P\setminus B\). This decomposition is
unique. The sum of \(1/b\) over these eligible small factors is
\(\gg(\log N)^{2/3}\). In fact
\[
       \prod_{\substack{p\le X\\p\in\mathcal P\setminus B}}
                   (1+1/p)\asymp(\log X)^{2/3}
\]
by [Mertens for Chebotarev sets](https://arxiv.org/abs/2103.14747).
Expand the product for \(X=N^\eta\) with \(\eta>0\) sufficiently
small. Under the weights \(1/b\) the mean of \(\log b\) is at most
\(\sum_{p\le X}\log(p)/p\sim\log X\), so at least half the weight
has \(b\le N^{1/8}\).

Fix \(K_0\) exceeding every prime in \(B\). For each \(b\)
count \(P\) enforcing the fixed progression on \(bP\) and
avoiding \(l^2\mid f_i(bP)\) for all \(i\) and \(l\notin B\),
\(l\le K_0\). At \(l\mid b\) every value is a unit. Otherwise
the exclusions remove at most \(3m\) of the \(l(l-1)\) unit
classes modulo \(l^2\). Hence there are
\(\gg N/(b\log N)\) such \(P\), by CRT and Chebotarev in the
fixed progressions. The lower constant is independent of \(K_0\)
because the product of these retained proportions is positive.
The threshold for \(N\) can depend on \(K_0\), and uniformity
in \(b\) follows from the finitely many possible residue classes
and \(N/b\ge N^{7/8}\).
For \(K_0<l\le N^{1/8}\) the
[Brun–Titchmarsh inequality](https://ndl.ethernet.edu.et/bitstream/123456789/23715/1/Hugh%20L.%20Montgomery.pdf#page=109)
for the excluded unit classes of \(P\bmod l^2\) bounds the total
loss by \(O_m(N/(K_0 b\log N))\). Choose \(K_0\) sufficiently large.

For \(N^{1/8}<l\le N(\log N)^{1/3}\) count all possible \(t\)
using at most \(3m\) classes modulo \(l^2\). The loss after summing
over primes is \(O_m(N^{7/8}+N/(\log N)^{2/3})\).
For \(l>N(\log N)^{1/3}\) use
[Helfgott, Proposition 3.5](https://arxiv.org/pdf/1112.3820#page=6)
with \(x\le 2N\), the separable cubic \(-f_i\), and
\(-f_i(x)=d l^2\). We have \(1\le d\ll N/(\log N)^{2/3}\)
and \(l\ge 2N/(\log(2N))^{1/12}\) for large \(N\).
With \(\epsilon=1/12,\ A=2\) in that proposition the total loss
is \(O(N/(\log N)^{7/12})\). These last two estimates are
\(o(N/(\log N)^{1/3})\). This proves the asserted lower bound.

Conversely, local integrality for a pair sum \(s\) implies that
\(z^3\equiv n\bmod p\) for every \(p\mid s\). Thus \(s\) is
supported on \(\mathcal P\) and the primes of \(6n\).
For integers so supported, summing the divisor identity for
\(\log s\) and using \(\sum_{p^a\le T}\log p\ll T\) gives
\[
  \sum_{\substack{s\le Y\\\mathrm{supported}}}\log s
  \ll Y\!\!\sum_{\substack{u\le Y\\\mathrm{supported}}}\frac1u
  \ll_n Y(\log Y)^{2/3}.
\]
The last bound is the same Euler product estimate. Divide by
\((\log Y)/2\) for \(s>\sqrt Y\) and count the rest trivially.

## 5. Choosing the columns

Fix the rows, and suppose columns \(1,\dots,j-1\) have already
been chosen. Write \(\Delta_i=\Delta(s_i,z)\) in this step.
We seek negative \(z=z_j\), so \(D=D(z)\) and all \(\Delta_i\)
are eventually positive. Prescribe congruences on \(z\) as follows.

* At \(B_0\) use Section 2.
* At \(p_j\) prescribe \(v_{p_j}(D)=2\). At the other \(p_h\)
  take \(v_{p_h}(D)=3\), choosing the unit \(D/p_h^3\) so that
  \(4D/p_h^3\not\equiv (s_i/p_h)^3\bmod p_h\) for all \(i\).
  Our primes are larger than \(m+1\). This gives valuations of
  \(\Delta_i\) equal to one at \(p_j\) and two at the other \(p_h\).
* At each prime of \(t\) take \(v_p(D)=1\), and at \(\ell_i\)
  take \(v_{\ell_i}(D)=2\). All \(\Delta_h\) are units there.
  All prescriptions on \(D\) at primes of the pair sums are
  possible since we have simple unit cube roots of \(n\).
* At every \(q_i\) take \(z\equiv0\bmod q_i\). Then \(D\) is a
  unit, \(\Delta_i\) has valuation one and the other
  \(\Delta_h\) are units.
* At every remaining prime dividing some \(F(s_i)\), some
  preceding \(D(z_h)\) or some preceding \(\Delta(s_i,z_h)\)
  avoid all zeros of \(D\) and the \(\Delta_i\). The primes here
  exceed \(3(m+1)\) and avoid the denominators, so the union of
  the root sets is proper.
* At a fresh prime \(\rho\equiv2\bmod3\) larger than \(3(m+1)\),
  avoiding all preceding primes, take \(v_\rho(D)=0\) or two,
  keeping all \(\Delta_i\) units. The first case is the same
  root avoidance. The second uses a simple unit root of \(D\),
  where \(4D-s_i^3\) is a unit.

For either choice let \(C\) be the set of primes in these steps.
Require \(D\) to be squarefree away from \(C\).
The coefficient \(\beta_j=-432D^2\) then contributes \(b_p\)
at each prime of \(D\) outside \(C\), so the product of those
signs is given by the positive cofactor of \(D\) modulo three.
This is fixed by enough precision at three and is unchanged by
a factor \(\rho^2\). The signs at two and three are fixed by
refinement. Thus the choice at \(\rho\) can force \(W(E_{\beta_j})=-1\).

Write \(z=z_*-M k\), \(k\ge1\), where \(M>0\) is supported
on \(C\), sufficiently divisible at all those primes. For
\(G=D,\Delta_1,\dots,\Delta_m\), define \(G_C=\prod_{p\in C}
p^{v_p(G(z_*))}\). All exponents are nonnegative.
Then \(G(z_*-M k)/G_C\) is an integral cubic polynomial in \(k\).
Indeed the original denominators are supported on \(C\), the
constant term is integral, and the divisibility of \(M\) can make
every nonconstant coefficient integral and divisible by each
prime of \(C\). All these polynomials are units on \(C\).

They are pairwise distinct even up to scalars. They are irreducible
over \(\mathbb Q\), since \(n\) is a noncube and
\(v_2(n-s_i^3/4)=-2\). Their product \(H\) has no fixed prime
divisor. At primes outside \(C\) the leading coefficients are
units and the primes exceed \(\deg H=3(m+1)\). Apply
[Booker–Browning, Theorem 1.1 and Table 1](https://arxiv.org/pdf/1511.00601#page=2)
to \(H\), of degree \(3(m+1)\) with \(m+1\) irreducible factors.
There are \(\gg Z/(\log Z)^{m+1}\) choices of \(z\in[-Z,0)\)
on the progression with \(H\) squarefree and
\(\Omega(H)\le R_m\) for a constant depending just on \(m\),
with \(R_1=12\). Discard boundedly many initial \(k\) so each
factor is greater than one. This enforces the condition on \(D\)
used to prescribe its sign.

Writing \(d_{ij}\) for the normalized factor from \(\Delta_i\),
we have
\[
      \Delta(s_i,z_j)=g_{ij}^2\delta_{ij},\qquad
      \delta_{ij}=p_j q_i d_{ij}
\]
with positive integers \(g_{ij}\) and squarefree \(\delta_{ij}\).
The \(d_{ij}>1\) are pairwise coprime across all the choices,
and coprime to every \(\alpha_h,\beta_l\) and all \(p_l,q_h\).
For earlier factors this uses the avoidance in choosing each
subsequent column. At least one prime of \(H\) belongs to
the normalized \(D\) factor, so each \(\delta_{ij}\) has at most
\(R_m+1\) prime factors. In a fixed step the \(g_{ij}\) are
constant and \(\Delta_i\) increases strictly with \(-z\),
giving distinct \(\delta_{ij}\) as \(z\) varies.

Set \(K_{ij}=\mathbb Q(\sqrt{\delta_{ij}})\). The \(\delta_{ij}\)
are squares at every prime in \(B_0\) and are prime to six,
in particular \(1\bmod8\). Their prime divisors are exactly
the ramified primes of the respective fields. A prime of each
\(d_{ij}\) occurs in no other discriminant, so the square classes
are independent. This proves the degree statement and gives the
claimed integral pairs by Section 1.

Each column has integral local triples at \(B_0\) by the square
condition there. At \(p\notin B_0\), if \(D\) vanishes modulo
\(p\), lift \((1,-1)\) for \(x^3+y^3=D\). Otherwise the
projective cubic is smooth and \(p\ge11\), so Hasse gives
more points than the at most three at infinity. Lift an affine
point. Real triples are immediate.

## 6. Ranks

For a subset \(I\) let \(\delta\) be the positive squarefree part
of \(\prod_{(i,j)\in I}\delta_{ij}\). It remains prime to six
and square at two and three. For a row coefficient \(\alpha_i\),
among primes that may divide \(\delta\), only \(q_i\) has
valuation in \(\alpha_i\) not divisible by three. Indeed all
the \(p_j\) have valuation three, \(q_i\) has valuation one,
and every other possible prime has valuation zero. For a
column coefficient \(\beta_j\), only \(p_j\) has valuation
not divisible by three. Its valuation is four, the other \(p_h\)
have valuation six, and all remaining possibilities have valuation
zero. These exceptional primes have \(b_p=-1\). Moreover \(q_i\)
occurs in \(\delta\) exactly when the row has an odd number of
chosen intersections, and similarly for \(p_j\) and the column.
Equation (1) gives the asserted parity rule by the external rank
theorem and the functional equation.

All these twists have trivial rational torsion. For their
coefficients \(A'\), the displayed valuation at \(q_i\) for
rows or \(p_j\) for columns is still nonzero modulo three.
Hence \(-A'\) and \(-4A'\) cannot be cubes. This excludes
two-torsion and all three-torsion with \(X\ne0\) by the division
polynomial \(3X(X^3+4A')\). The coefficient cannot be square
either. A nonempty \(I\) has a prime from a \(d_{ij}\) with
valuation three in \(A'\). For the untwisted row use \(q_i\),
and for the untwisted column use negativity. Finally, for each
prime \(h\ge5\) choose a good prime \(l\equiv2\bmod3\) and
\(l\equiv1\bmod h\) by Dirichlet. Bijectivity of cubing gives
\(\#E_{A'}(\mathbb F_l)=l+1\), and reduction injects on
\(h\)-torsion, excluding that order.

Thus the points of Section 1 on incident singleton twists are
nontorsion. Their ranks are positive and even, hence at least two.
Over the compositum, the rational vector space obtained by tensoring
the Mordell–Weil group with \(\mathbb Q\) decomposes into the
character eigenspaces. Each is the rational group of the
corresponding twist tensored with \(\mathbb Q\), by the twisting
isomorphism and Galois descent. One may see descent after tensoring
by clearing denominators and then multiplying by the order of
the finite torsion group. Exactly half the characters contribute
odd ranks, by toggling any one incident cell. In addition each
incident singleton contributes at least two. This gives the
lower bounds in the statement (**totalRank**).
