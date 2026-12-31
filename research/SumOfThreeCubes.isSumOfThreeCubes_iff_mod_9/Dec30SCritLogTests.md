# A prescribed set of at most \((\log X)^{1+\epsilon}\) tests

This is a paper reduction for the general signed three-cubes
problem. It uses the sparse sampling of [Thin](Dec30SCritThin.md),
the finite rational recovery of
[Sparse](Dec30SCritSparse.md#recovering-one-rational-point-from-bounded-data)
and the invariant probability obstruction of
[Joint](Dec30SCritJoint.md). The combined implication has no
Lean verification. It requires no finiteness theorem for rational
points on higher-genus curves.

## Statement

Fix a signed integer \(n\) and \(\epsilon>0\).
There is a deterministic set \(\mathcal Q\) of positive integers,
depending just on \(n,\epsilon\), such that
\[
      \#(\mathcal Q\cap[1,X])\le(\log X)^{1+\epsilon}
                   \qquad\text{for all sufficiently large }X,    \tag{1}
\]
and the following two conditions are equivalent.

1. There are integers \(x,y,z\) with \(x^3+y^3+z^3=n\).
2. There is a single row of level \(n\) with
   \(M(q)\ll q^{4/3}\) for all sufficiently large \(q\in\mathcal Q\).

Here a row assigns a point \(U_\ell\in\mathbb Z_\ell^3\) with
\(F(U_\ell)=n\) at each prime, \(F(X)=\sum X_i^3\).
The minimum \(M(q)\) is over integer triples \(Z\) with
\(Z\equiv U\bmod q\) and \(q^2\mid F(Z)-n\), using the maximum
norm. These minima exist by CRT, and taking any minimizers gives
representatives compatible under reduction at divisors. There is
no other height condition in the criterion. All sufficiently large
elements of \(\mathcal Q\) have all prime factors at most
\((\log q)^{1+\epsilon}\).

The zero level can use the empty set. For the other levels the
construction below contains a small number of squarefree bases
and one prime power at each scale. The prime powers run through
each fixed prime infinitely often. Only polylogarithmic
multipliers of these bases occur.

## The set of tests

Write
\[
     \delta=\min(\epsilon/10,1/100),\qquad
     t=2^j,\qquad Y=t^{1+\delta},\qquad j=1,2,\ldots .
\]
Make the following choices at all sufficiently large scales.
Ineffective cutoffs in the later proof need not be found.
A scale can be omitted when the listed finite choices are
unavailable.

1. From the primes in \([Y/8,Y/4]\) take \(\lceil\log t\rceil\)
   disjoint blocks, using increasing order and stopping each
   block as soon as its product \(B\) has \(\log B\ge t\).
   These are the squarefree bases. The elementary dyadic count
   of [BAInert](Dec30BAInert.md#dyadic-intervals) gives total
   log product \(\gg Y\), more than the \(O(t\log t)\) required.
2. Let \(p\) be prime number \(1+\nu_2(j)\) in increasing order,
   using \(2\) if this prime exceeds \(t\). Take the additional
   base \(B=p^{\lceil t/\log p\rceil}\). Every fixed prime occurs
   infinitely often, and all bases satisfy
   \[
                           t\le\log B\le t+O(\log t).             \tag{2}
   \]
3. Use \(\mathcal D=\{1\}\cup\mathcal D_1\) of
   [Thin](Dec30SCritThin.md#the-other-multipliers)
   with \(k=1\), its \(\epsilon_0=\delta\) and its scale \(t\)
   as above. No prime tuple from that note is used.
   For every base at this scale include in \(\mathcal Q\)
   all the moduli
   \[
                          B d h,\qquad
                   d\in\mathcal D,\quad 1\le h\le Y .             \tag{3}
   \]

The costs proved there give
\(\#\mathcal D\le t^\delta\) eventually and \(d\le t^{10^8}\).
In detail the log count from its sparse layers is at most
\((200+o(1))\theta\,100\gamma_1\log t\), with
\(\theta=\delta/(10^{10}\gamma_1)\), and the rest is
\(o(\log t)\). The largest log prime of a sparse layer is
\(O((\log t)^{1-1/L})=o(\log t)\) for the fixed \(L\) there.
All other primes of \(\mathcal D\) are smaller eventually.
Thus the bound on the prime factors holds. The number of tests
at a scale is \(O(t^{1+2\delta}\log t)\). Summing over the
dyadic \(t\le\log X\) gives (1).

## A normal at every base

The constant row proves the first implication. For the converse
suppose the height bound holds with constant \(C\) and \(n\)
has no representation. In particular \(n\) is a noncube.
Use \(J(X)=(X_i^2)_i\), \(D_n=3|n|\), minimum representatives
\(Z_q\), and the primitive gradient lattice \(L(q)\) of
[Cross](Dec30SCritCross.md#statement).
Write \(\lambda(q)\) for its minimum Euclidean length divided
by \(q^{2/3}\).

For every sufficiently large scale and every base \(B\) of that
scale there is a \(d\in\mathcal D\) with
\[
                             \lambda(Bd)\le t^{-100}.            \tag{4}
\]
Here are the details needed to apply the estimates of Thin.
If (4) fails, use its random product \(d\) on the one stage,
followed by a uniform prime from \([Y/2,Y]\) independently.
This last prime is included as \(h\) in (3). Take \(K=10^4\log t\).
At the parent \(Bd\) and every endpoint \(Bdh\) the two first
gaps are at most \(K/10\) by (4)'s failure and the lattice
inclusions of Cross. This holds throughout the intermediate
layer sizes. At the parent there is at most one label of size
\(\exp(-K)Y^{4/3}(Bd)^{4/3}\), by the difference-lattice bound
in [WeakTail](Dec30SCritWeakTail.md). Such a label is necessary
for an endpoint of normalized size at most \(\exp(-K)\).
Its discrepancy from \(n\) is nonzero and has log absolute
value \(O(t)\) by (2). The final prime must divide that
discrepancy, at cost \(O(t\log Y/Y)\le t^{-\delta/2}\)
in probability. Thus (8) of
[Thin](Dec30SCritThin.md#passing-from-a-large-threshold-to-a-smaller-one)
holds at the upper threshold, for instance with rate
\(\delta/10^5\). The sparse-layer and fair-bit iterations there
apply unchanged. The factor \(u\) supplies all-prime invariance
and the bound (3) holds at every endpoint. A sequence of failures
therefore contradicts Joint as in the limit step of Thin. This
proves (4) uniformly over the indicated bases.

Take \(q=Bd\) as in (4), a shortest nonzero \(v\in L(q)\),
and put \(w_B=D_n v,\ a_B=w_B\cdot Z_q\). We have
\[
 \begin{gathered}
       0<\|w_B\|\le \exp(0.7t),\qquad |a_B|\le\exp(3t),\\
       w_B\in L(B),\qquad
       w_B\cdot Z_h\equiv a_B\bmod h\qquad(1\le h\le Y).           \tag{5}
 \end{gathered}
\]
Indeed \(w_B\cdot Z_{qh}\equiv a_B\bmod q^2\) by
[Cross, (3)](Dec30SCritCross.md#basic-comparisons).
Both sides have absolute value \(O_{n,C}(q^2t^{-100}Y^{4/3})\),
so equality holds and implies (5). Also at a tower base \(B=p^e\)
we have
\[
                     w_B\cdot U_p\equiv a_B\bmod p^{2e}.          \tag{6}
\]
Use the same pairing congruence with \(Z_{q p^a}\) for arbitrary
\(a\) and pass to the local limit. This step uses the congruence
classes only.

## Recovering a fixed point from the disjoint blocks

Let \(S_j\) be the union, over squarefree bases of the scale,
of their prime factors \(\ell\) where \(w_B\not\equiv0\bmod\ell\).
All such primes are away from \(3n\) eventually. At each of them
\(J(U_\ell)\) is in the span of the normals modulo \(\ell\)
since \(w_B\in L(B)\). For a single block the omitted primes
have product at most \(\|w_B\|\) since they divide every coordinate.
Consequently
\[
                      \sum_{\ell\in S_j}\log\ell
                                           \ge 0.3t\log t .       \tag{7}
\]
Every pair \((w_B,a_B)\) at the scale has its equation valid
at these primes by (5). The finite recovery statement of
[Sparse](Dec30SCritSparse.md#recovering-one-rational-point-from-bounded-data)
with \(X=\exp(t)\) gives a rational point \(P_j\) of level \(n\),
of log height \(O_n(t)\), congruent to \(U_\ell\bmod\ell\)
on \(S_j\) except at primes of total log size \(O_n(t)\).
The recovery uses either three independent equations, a repeated
root on a line, or prescribed coordinate squares, according to
the rank. Its constants are independent of the number of pairs.

Apply the same finite statement to the union of two adjacent
scales, with \(X=\exp(2t)\) and \(S_j\cup S_{j+1}\).
Indeed the larger prime cutoff on the blocks is
\((2t)^{1+\delta}/4<Y\), so (5) still holds on the union for
every pair. The resulting rational point agrees with \(P_j\)
and \(P_{j+1}\) exactly, by comparing at the common good primes
of each set separately. The log products in (7) after exclusions
dominate the \(O_n(t)\) log heights of nonzero cross-multiplied
differences. Thus \(P_j=P\) is fixed for all sufficiently large
\(j\). Write \(P=A/D\) reduced with \(D>0\).

For every such scale let \(V_j\subset\mathbb Q^3\) be the span
of its normals, including the one from the prime power. Then
\[
        w_B\cdot P=a_B\quad\text{for every base},\qquad
                                 J(P)\in V_j .                    \tag{8}
\]
The first equality follows from (5) at the agreeing primes of
(7) and the size bounds. For the second take up to three basis
normals and a nonzero maximal minor \(\Delta_j\) on them.
Its log size is \(O(t)\). Outside the prime divisors of the minor
these normals still span every \(w_B\) modulo the prime. At
the remaining agreeing primes the gradient belongs to their
span modulo the prime. Every larger minor with \(J(A)\) appended
therefore vanishes by the prime product. This proves (8).

## Two contacts

Fix any prime \(p\). Along the tower bases \(B=p^e\) for this
prime, the first part of (8) and (6) imply
\[
                w_B\cdot(U_p-P)\equiv0\bmod p^{2e}
\]
in the valuation sense. Write \(w_B\equiv m P_p\bmod p^e\)
with \(P_p\) the primitive direction of \(J(U_p)\). By the
size of the nonzero \(w_B\),
\(\nu_p(m)\log p\le0.7t\) eventually. Hence
\(P_p\cdot(U_p-P)\) has valuation tending to infinity, since
\(P\) is fixed and \(e\log p\ge t\).
This proves the exact reverse contact
\[
                             J(U_p)\cdot P=n
                                      \qquad\text{for every }p.  \tag{9}
\]

Return to a single large scale. At every prime \(\ell\le Y\)
outside the divisors of \(D\Delta_j\), (5) and (8) imply
\[
                         J(P)\cdot U_\ell\equiv n\bmod\ell.
\]
Indeed one can express \(J(P)\) in the selected basis with
denominators dividing \(D^2\Delta_j\). Together with (9) and
the two level equations, this gives
\[
                       U_\ell\equiv P\bmod\ell                    \tag{10}
\]
outside a further fixed finite set. To check this put
\(W=A-DU_\ell\). One obtains
\(J(A)\cdot W=J(W)\cdot A=F(W)=0\bmod\ell\) by expansion
of the two contacts. The
[fifth-power identity](Dec29BlockCoefficient.lean) then gives
at each cyclic index \(i\)
\[
        F(A)(F(A)-A_{i+1}^3)(F(A)-A_{i+2}^3) W_i^5=0\bmod\ell.
\]
The coefficient is nonzero by the noncube hypothesis. Exclude
its prime divisors and use that the residue field has no nonzero
nilpotents. This proves (10).

The log product of all exceptions to (10) at this scale is
\(O(t)\). The squarefree bases are disjoint, so at some such
base \(B\) the product \(G\) of its agreeing primes satisfies
\[
                            \log(B/G)=O(t/\log t).
\]
Take \(Z=Z_{Bh}\) for any \(h\le Y\). This is a tested modulus
since \(1\in\mathcal D\). Then \(G\mid DZ-A\) and
\[
                       G^2\mid 3J(A)\cdot(DZ-A)
\]
by cubic expansion and the level congruence. The absolute value
on the right is \(O_{P,C}((BY)^{4/3}+1)=o(G^2)\) by (2).
Thus \(J(A)\cdot Z=nD^2\) exactly. Reduce at every fixed prime
power \(h\), taking \(j\) sufficiently large, to get
\[
                            J(P)\cdot U_p=n
                                       \qquad\text{for every }p. \tag{11}
\]

The exact contacts (9) and (11) give \(U_p=P\) at each prime
by the same fifth-power calculation over the local field.
Thus \(P\) is integral at every prime and is a representation,
contrary to the assumption. This proves the criterion.
