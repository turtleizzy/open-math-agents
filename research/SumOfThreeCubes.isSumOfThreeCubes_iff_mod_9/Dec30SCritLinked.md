# Independent rows with one prime-power comparison per scale

The sparse condition of [LogGain](Dec30SCritLogGain.md) can be
localized. In particular one need not choose a single row in
advance. The output below is a paper reduction. It inherits the
dynamical inputs in LogGain and has no combined Lean verification.

Fix a nonzero signed level \(n\), \(\epsilon>0\), and **any**
sequence \(p_j\) of primes in which every prime occurs infinitely
often and \(p_j\le2^j\) eventually. Use the construction of
[LogGain](Dec30SCritLogGain.md#building-the-test-set) with the
following specifications.

* At scale \(j\) use \(t=2^j,\ \delta=\min(\epsilon/10,1/100)\)
  and \(Y=t^{1+\delta}\). Take the same \(\lceil\log t\rceil\)
  squarefree bases, each a product of primes of \([Y/8,Y/4]\)
  with log size \(t+O(\log t)\). Use \(p=p_j\) in the one
  additional base \(B=p^{\lceil t/\log p\rceil}\).
  Call this the tower base.
* Write \(\mathcal B_j\) for the union of the prime divisors
  of the squarefree bases. In the construction of the multiplier
  set (2) of LogGain take
  \[
               \mathcal P_j=\mathcal B_{j-1}\cup\mathcal B_j
                                \cup\mathcal B_{j+1}\cup\{p_j\}.
  \]
  Add all graph edges from \(p_j\) to the other vertices. Use
  exactly the same tests \(Bdm\) of (5) in LogGain, with this
  modified multiplier set. The bounds on their number and size
  are unchanged. Up through \(X\) there are at most
  \((\log X)^{1+\epsilon}\) tests eventually, even counting them
  with their base and scale tags.

For each base at each scale allow a **separate row** as defined in
[LogTests](Dec30SCritLogTests.md#statement). Its local values will
be written \(U_{j,B,\ell}\). At this base require only its own
tests, either the critical bound with one constant or, more
generally, the implication
\[
      \lambda(q)\le\eta\quad\Longrightarrow\quad
          R(q)\le (10^8|n|)^{-1},\qquad q=Bdm,                  \tag{1}
\]
with one \(\eta>0\), in the notation of
[Cross](Dec30SCritCross.md#statement). The parameters in (1)
are calculated using this row. Require these comparisons.

1. For each \(\ell\in\mathcal B_i\), all rows at the three
   scales \(i-1,i,i+1\) agree modulo \(\ell\).
2. At scale \(j\), the tower row and all squarefree-base rows
   agree modulo \(p^{f_j}\), with
   \[
          f_j=\lfloor\log_p Y\rfloor,\qquad p=p_j.
   \]
   One may replace \(f_j\) by any integers in \([0,f_j]\)
   tending to infinity along occurrences of each fixed prime.

All requirements can begin at an arbitrary sufficiently late
scale. No coherence between rows at other local arguments
is imposed.

**Theorem.** Existence of such rows is equivalent to representation
of \(n\) by three signed integer cubes. Requiring the critical
bound on the same tests gives the same equivalence.

The last part of this note constructs two choices of row which
give \(q^{1+o(1)}\) at *every* required test, satisfy comparison 1
throughout, and leave only comparison 2 at occurrences of a
single fixed prime. The occurrences can be prescribed to be as
sparse as desired.

## Keeping one specified prime in the transport

We record a strengthening of the
[transport claim](Dec30SCritLogGain.md#transport-on-a-thin-set-of-multipliers)
there. In addition to (3) of that claim, its output \(q,v,a\)
can be chosen such that for \(W\) the primitive integral direction
of \(v\), writing \(v=cW\),
\[
                      W\cdot U_p-a/c\in p^{f_j}\mathbb Z_p.       \tag{2}
\]
At this point all comparisons concern a single row.

In the isolated and balanced-grid cases the proof in Cross
gives exact equality \(v\cdot Z_s=a\) for some multiple \(s\)
of \(p^{f_j}\), by using \(h=p^{f_j}\le Y\). Divide by \(c\)
and use compatibility. It remains to detail the flat case,
retaining its notation \(b',S_l,Q_l,B_l,\mathcal T,\psi\)
and reference vectors \(v_1,u_l=v_{S_l}\).

Strengthen the definition of a good vertex \(l\) to require
\[
               u\cdot U_l-\psi(u)\in
                    l^{\nu_l(b')+\lfloor\log_lY\rfloor}\mathbb Z_l
                                  \quad\text{for every reference }u .
                                                                    \tag{3}
\]
The proof comparing \(v_T,v_{Tk}\) for \(T=l^a\) works with
this definition. Indeed, in the independent case its index
\(m\le2k\) gives before discarding the base factors
\[
        (b')^2 T\mid D_n m(u\cdot Z_{b'T}-\psi(u)),
                                  \qquad D_n=3|n|.
\]
The input congruences are integral since \(\psi(u)\) is one
of the charges. Thus (3) holds as soon as \(T>2D_n kY\), by
compatibility at \(b'T\). This applies at consecutive powers
from \(S_l\) onwards for \(k=l\), and on edges at \(T=B_l\)
for \(k=Q_{l'}\).

It follows that at a vertex \(l\) which is not good the vectors
from \(S_l\) through \(B_l\) and at the extra edge sites from
\(B_l\) are parallel to \(u_l\), as before.
For adjacent such vertices \(l,l'\), both \(u_l,u_{l'}\) have
their exact pairings on hits at multiples of \(b'Q_{l'}\).
If independent, their index at \(b'\) is at most \(2Y^8\).
By linearity every reference then has (3) at \(l'\), since
\(Q_{l'}>2Y^9\). This is a contradiction. Hence those adjacent
directions are parallel.

If \(p\) is not good, choose \(v=u_p\). Every other vertex
which is not good is adjacent to it, so the block-prime
congruences all hold. The exact equality at \(b'S_p\)
gives (2) by division.
If \(p\) is good, choose \(v\) as in the last paragraph of
[the graph argument](Dec30SCritLogGain.md#comparing-the-primes),
using only \(v_1\) or \(u_l\) with \(l\ne p\).
The chosen vector is shortest in \(L(q)\) for \(q=b'\) or
\(q=b'S_l\). Therefore \(|c|\mid q\), since \(qW\in L(q)\)
and \(v\) generates the intersection with its line. In particular
\(\nu_p(c)\le\nu_p(b')\). Now (3) gives (2).
This proves the strengthening.

## Stabilization and the direction of a block normal

Assume the rows exist and \(n\) has no representation.
The sampling proof of [LogGain](Dec30SCritLogGain.md#the-implication)
is uniform over the rows. It only uses a single base at a time.
Its contradiction is by a sequence of failures, for which
all the tail bounds and invariance hold even with changing
local points. Apply it and the strengthened transport to each
base. With \(w_B=D_n v,\ a_B=D_n a\), the normal and charge
satisfy
\[
  0<\|w_B\|\le e^{0.7t},\qquad |a_B|\le e^{3t},\qquad
                   w_B\in L(B) .
\]
Each equation holds modulo the block primes from the three
indicated scales with \(O(t/(\log t)^2)\) exceptions per base.
By comparison 1 these are equations on the **same residues**
wherever the block-prime sets of neighboring scales are used.
At a prime of its own squarefree base where \(w_B\not\equiv0\),
the local gradient is in the span of this normal modulo that prime.

Consequently [the two-scale argument of LogTests](Dec30SCritLogTests.md#recovering-a-fixed-point-from-the-disjoint-blocks)
gives a fixed rational point \(P=A/D\) of level \(n\) with
\[
                            w_B\cdot P=a_B                        \tag{4}
\]
at each sufficiently late base. Explicitly, delete the union of
all the congruence exceptions in each application to one scale
or two neighbors. Their total log weight is \(O(t)\), whereas
the log product from the surviving nonzero normals is
\(\gg t\log t\). The other losses in finite recovery have log
weight \(O(t)\) as before. In particular at a single scale,
outside log weight \(O(t)\), a prime \(\ell\) in a squarefree
block \(B\) satisfies
\[
        w_B\equiv0\bmod\ell
              \quad\text{or}\quad U_{j,B,\ell}\equiv P\bmod\ell .
                                                                    \tag{5}
\]
Only reduction away from the fixed denominator is needed here.

This disjunction already suffices. Write \(W_0\) for the
primitive integral direction of \(J(A)\). In **either** case
of (5) one has
\[
                          w_B\times W_0\equiv0\bmod\ell .
\]
For the second case use \(w_B\in L(B)\), discarding the fixed
finite set of bad primes for this direction. The blocks are
disjoint, so some \(B\) has loss of log size \(O(t/\log t)\).
Its remaining prime product is at least \(\exp(t-o(t))\),
whereas \(\|w_B\times W_0\|\ll_P e^{0.7t}\).
Thus \(w_B\) is parallel to \(W_0\) exactly. This avoids any
assumption that the auxiliary local values themselves persist
across scales.

## Using the single prime-power comparison

Fix a prime \(p\) and let \(j\) run through scales with \(p_j=p\).
Write \(U_j\) for the tower row's local value there.
For the squarefree base just found, (2) and (4) give
\[
                       W_0\cdot(U_j-P)\longrightarrow0
                                                \quad\text{in }\mathbb Q_p
\]
by comparison 2. For the tower base \(B=p^e\), (4) and the
Taylor congruence at that base give
\[
                       w_B\cdot(U_j-P)\in p^{2e}\mathbb Z_p.
\]
Indeed the charge is realized by a hit at a multiple of \(B\)
in its own row, and \(w_B\in D_n L(B)\).
Write \(w_B\equiv mP_{j,p}\bmod p^e\) with \(P_{j,p}\) the
primitive gradient of \(U_j\). As in LogTests,
\(\nu_p(m)\log p\le0.7t\). Since \(P\) is fixed,
\[
                         J(U_j)\cdot(U_j-P)\longrightarrow0
                                                 \quad\text{in }\mathbb Q_p.
\]
Pass to a subsequence with \(U_j\to U\in\mathbb Z_p^3\).
The two conclusions give \(J(P)\cdot U=J(U)\cdot P=n\)
and \(F(P)=F(U)=n\).
The [fifth-power identity](Dec29BlockCoefficient.lean) gives
\(P=U\) as at the end of LogTests, since \(n\) is a noncube.
Thus \(P\) is integral at each prime, a contradiction.

Conversely a constant row of integral solutions works
throughout. Its normalized product \(R\) tends to zero by the
upper bound on the homogeneous minimum. This proves the theorem.

## All the tests and all but one type of comparison

Use any admissible signed noncube \(n\). The construction in
[Pair](Dec30SCritPair.md#the-complementary-pair) gives a prime
\(p_0>2\) and two rows agreeing everywhere except there.
The pole is genuine and their local values there are distinct.
It invokes the prime-value theorem for binary cubic forms
cited in Pair. Write
\[
                b=p_0^{\nu_{p_0}(q)},\qquad g=q/b .
\]
The first row has \(M_1(q)\ll q\sqrt b\), and the second
\(M_2(q)\ll qg\). Give every base the first row except
at the tower bases for \(p=p_0\), where the second is used.
For every sufficiently late test of the first row \(b\) is
at most the multiplier, hence polynomial in \(t\). For every
test of the second row the same holds for \(g\). Therefore
\[
                        M(q)\le q^{1+o(1)}
\]
uniformly on all required tests. Since their only disagreement
is at \(p_0\), comparison 1 holds everywhere eventually.
Comparison 2 is also satisfied except at the indicated tower
bases, where it fails eventually by distinctness.

For any prescribed nondecreasing function of \(X\) tending to
infinity there is a schedule \(p_j\) such that the number of
scales with this failure and \(e^{2^j}\le X\) is eventually
bounded by that function. Indeed set \(p_j=2\) except on an
increasing sequence \(j_k\) on which the value of the function
at \(e^{2^{j_k}}\) is at least \(k\). On that sequence run
through a list containing every prime infinitely often,
enlarging \(j_k\) if needed for the size condition on \(p_j\).

In particular a condition allowing the prime-power comparison
to fail on an infinite set of scales just because its counting
function grows slowly would require an argument beyond this
criterion. The construction explicitly leaves a failure at
one fixed prime. It supplies no integral solution at a new level.
