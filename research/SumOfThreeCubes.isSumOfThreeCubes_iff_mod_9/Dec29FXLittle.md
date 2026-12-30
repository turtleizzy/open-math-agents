# A strict improvement over the typical logarithmic exponent

This paper argument is conditional on the rational-point,
empty-boundary Vojta hypothesis in
[Derivative](Dec29FXDerivative.md). It combines a lattice
of derivatives, a metric estimate in dimension five, and
a high moment estimate on a two-torus. The single-factor
spectral estimates used in the latter are specified in
[Horocycle](Dec29FXHorocycle.md).
The earlier [upper bound with exponent \(2/5\)](Dec29FXCritical.md)
does not require the Vojta hypothesis.

**Theorem.** For every signed integer \(n\) outside \(4,5\bmod9\)
there is one family of integral triples \(T(q)\) at every positive
integer, satisfying, with \(F(X)=\sum_i X_i^3\),
\[
 q\mid q'\ \Longrightarrow\ T(q)\equiv T(q')\bmod q,\qquad
 F(T(q))\equiv n\bmod q^2,\qquad
              |T(q)|=o\big(q^{7/5}(\log q)^{2/5}\big).                    \tag{1}
\]
For a noncube use the prime-denominator center and the one
variable \(t\) of [Critical](Dec29FXCritical.md).
The set of \(t\)'s giving (1) has Hausdorff dimension one in the
variable disk, although by Critical it has Haar measure zero.
One can require \(\mathbb Q\)-linear independence of the three
squared coordinates of the variable local limit.
The argument gives no fixed power saving in \(\log q\).
It does not settle integral representability at level \(n\).

## The two tests

For a cube use a constant solution. Otherwise fix the prime \(p\),
the chart \(g(t)\), and the restricted disk \(\mathcal B\) from
[GradientCell](Dec29FXGradientCell.md). For fixed \(h\) put
\(B=p^h,\ S=\sqrt B\). Use \(1\le L\le h^{2/5}\); later \(L=L(h)\)
will increase to infinity. Discard the following two events.
\[
 \begin{split}
   &\rho(B)<S/L^{5/4},                                                        \tag{2}\\
   &1\le G\le B^{1/4}L^{5/8},\quad p\nmid mG,\quad
       j\equiv mt,\quad k\equiv Gm g(t)\pmod B,\\[-2pt]
   &\hspace{45mm}
       \max(|m|,|j|,|k|/G)<B^{3/5}G^{-2/5}/L
                     \quad\text{for some integers }G,m,j,k.                \tag{3}
 \end{split}
\]
Here \(\rho(B)\) is the minimum norm of a nonzero integral
\((m,j)\) satisfying the displayed planar congruence at \(B\).
Both tests are measurable modulo \(B\).

For nondecreasing \(L(h)=o(h^{2/5})\), exclusion of (2) and
(3) for all sufficiently large \(h\) implies (1).
Here are details of the passage. Write \(q=GB\), \(p\nmid G\).
For \(G\ge B^{1/4}L(h)^{5/8}\) use the plane rounding argument of
[Seven](Dec29Seven.md#applying-the-estimate) together with (2).
This gives
\[
             |T(q)|\ll qB/\rho(B)\ll q S L(h)^{5/4}
                                      \le q^{7/5} L(h).
\]
For smaller \(G\) a nonzero vector in the gradient lattice of that
argument has transformed coordinates \((Gm,Gj,k)\) satisfying
the congruences in (3). If \(m=j=0\) then \(|k|\ge B\), sufficient
for a lower bound \(\gg q^{3/5}/L(h)\). Otherwise divide \(m,j,k,B\)
by \(d=(m,B)\); divisibility of \(j,k\) follows from the congruences.
At \(B'=B/d=p^{h'}>1\), use (3) if
\(G\le (B')^{1/4} L(h')^{5/8}\) and otherwise use (2), which gives
\[
         G\rho(B')\gg G\sqrt{B'}/L(h')^{5/4}
                               \ge(GB')^{3/5}/L(h').
\]
Bounded \(B'\) use \(G\max(|m|,|j|)/d\ge G\).
Restoring the divisor gives the required minimum bound by
monotonicity. The three-dimensional rounding in Seven thus gives
\(|T(q)|\ll q^{7/5}L(h)\) once \(h\) is large; use \(O(q)\) for
bounded \(B\) by plane rounding. Minima over all representatives
retain the same local data. This proves the implication.

## Conditioning near the last digit

Fix \(0<\delta\le\delta_0\) sufficiently small and put
\[
         s=\lfloor\delta h\rfloor,\qquad P=p^s,\qquad
               D=B/P,\qquad R=\sqrt D.
\]
We work first at fixed \(\delta\) and let \(h\) tend to infinity.
Call the residues \(t\bmod D\) the parents.
There are constants \(C>0\) independent of \(\delta\) and
\(c_\delta>0\) such that the following holds, uniformly for the
allowed \(L\) at the given level. Apart from a set of parents
of unconditional probability \(O_\delta(B^{-c_\delta})\),
on **each** parent with
\[
                            \rho(D)\ge R/h                                 \tag{4}
\]
the conditional probability of (2) or (3) is at most
\[
                            C L^{-5/2}.                                    \tag{5}
\]
The exceptional set can depend on \(L,h,\delta\).

Choose on each parent satisfying (4) a basis of its planar lattice
with determinant \(D\) and entries \(O(Rh)\), both first coordinates
units at \(p\). Indeed take a shortest vector, necessarily primitive
in the lattice, extend to an oriented basis and reduce the other
vector along it. The length bound follows from the determinant and
(4), since \(\rho(D)\ll R\) by pigeonhole. At least one first
coordinate is a unit since the lattice contains \((1,t_0)\)
for an integer lift \(t_0\) of the residue. Add that row to the
other if needed.

For (2), put \(Y=S/L^{5/4}<B\). A nonzero witness has \(m\ne0\).
Divide it by \(d=(m,B)\). If \(d>P\), multiplying the reduced
vector by \(d/P\) gives a nonzero parent vector of size
\(<Y/P<R/h\), impossible. Otherwise the reduced vector is in
the parent lattice, so \(d\le hY/R\). Counting parent lattice
vectors of that size costs
\(O((Y/d)^2/D+h^2)\) by translating a fundamental cell of the
chosen basis. Each reduced pair prescribes the lift modulo \(B/d\)
and has conditional probability \(d/P\). The sum over
\(d\le hY/R\) that are powers of \(p\) is
\[
                       \ll Y^2/B+h^3/\sqrt P.
\]
This is sufficient for (5).

For (3), work in dyadic ranges \(U\le G<2U\) up to the stated
cutoff. Put
\[
              H=B^{1/10} U^{-2/5}/L,\qquad
                   \eta=H U^2/S .
\]
We have \(H\ge L^{-5/4}\ge h^{-1}\).
The unconditional probability in one range is
\[
                   \ll H^2\eta+B^{-c_0},\qquad
             H^2\eta=H^{-2}L^{-5}                                          \tag{6}
\]
for some fixed \(c_0>0\), by [Cluster, (5)](Dec29FXCluster.md#probability-estimate).
For odd \(h\) reduce first to \(p^{h-1}\); this increases the
permitted radii in that argument by at most a fixed factor depending
on \(p\), harmless in its lattice bounds. The cutoff is within
the range of Cluster for large \(h\).
Thus the ranges \(H>P^{1/1000}\) in total have probability
\(O_\delta(B^{-c'_\delta})\) for some \(c'_\delta>0\).
By Markov's inequality they contribute at most
\(B^{-c'_\delta/2}\) conditionally outside a set of parents of
probability \(O_\delta(B^{-c'_\delta/2})\).

It remains to treat \(h^{-1}\le H\le P^{1/1000}\). Write the
chosen basis as \((m_1,j_1),(m_2,j_2)\), in a matrix \(RM\) of
rows, with \(\det M=1,\ |M|\ll h\).
Let \(t_0\) be any lift of the parent. Define integers \(K_i\)
in \([0,B)\) by
\[
        K_i\equiv m_i g(t_0)+(j_i-m_i t_0)g'(t_0)\bmod B,
                      \qquad z=(K_1,K_2)^{\mathsf t}/B .
\]
These residues are independent of the lift by Taylor expansion,
using \(B\mid D^2\).
Every pair \((m,j)\) in (3) is \(v RM\) for a nonzero integral
row \(v\) with \(|vM|\le H\sqrt P\). This pair determines at most
one lift of \(t\) modulo \(B\), since \(p\nmid m\). At that lift
\[
                m g(t)\equiv v(K_1,K_2)^{\mathsf t}\bmod B
\]
again by Taylor expansion.
Consequently a successful pair satisfies
\[
                        \|G v z\|_{\mathbb T}\le 2U H/S .
\]
This step counts a row just once even if it works for several \(G\).

Divide each coordinate of the unit torus into
\(\lceil B h^2/R\rceil\) equal intervals. If \(z'\) lies in the
same resulting cell as \(z\), the last bound holds with \(4\)
in place of \(2\) and \(z'\) in place of \(z\) for all large \(h\).
Indeed \(|v|\ll hH\sqrt P\), and \(\sqrt P R=S\).
By [Horocycle, (3)](Dec29FXHorocycle.md#a-concentration-estimate)
we can therefore bound the number of successful pairs by
\[
                          O(\eta P H^2+P^{99/100})                          \tag{7}
\]
on every parent whose cell contains even one point outside the
exceptional set in that estimate. The number of cells contained
entirely in that exceptional set is
\[
                         \ll P^{-6} (B h^2/R)^2.
\]
Here the simultaneous estimate for all allowed \(M\) is important.

To pass from area to parents, apply
[GradientCell](Dec29FXGradientCell.md) with
\(\epsilon=\delta/2\) and \(C_0=4\). Remove its exceptional
parents, a set of probability \(O_\delta(B^{-c''_\delta})\).
Every cell then contains at most \(O_\delta(D^{\delta/2})\)
parents satisfying (4). Indeed \(K_i\equiv m_i g(t)\bmod D\)
and the intervals for \(K_i\) have length at most \(R/h^2\).
Round their left endpoints to integers for the targets of that
lemma; they have size \(\le B\le D^4\). The proportion of
remaining parents whose cells lie entirely in the exceptional set
of Horocycle is therefore
\[
             \ll_\delta P^{-6}\frac{(B h^2/R)^2}{D}D^{\delta/2}
             \ll_\delta P^{-3}
\]
for large \(h\). This is a power saving at fixed \(\delta\).

Finally, divide (7) by \(P\), the number of lifts per parent.
The sum of \(H^2\eta=U^{4/5} B^{-1/5}/L^3\) over the dyadic ranges
is \(O(L^{-5/2})\) by the cutoff. The total conditional error
\(O(h P^{-1/100})\) is negligible. All the unconditional exceptional
probabilities above, summed over \(O(h)\) ranges where needed,
are still \(O_\delta(B^{-c_\delta})\) with a smaller positive
exponent. This proves (5).


## Choosing the loss and retaining paths

Choose a nonincreasing positive staircase \(\delta(h)\to0\)
sufficiently slowly that (5) holds for this choice, with
exceptional probability at most
\[
                             \exp(-(\log h)^3).                            \tag{8}
\]
For example take successive fixed values \(2^{-j}\delta_0\),
moving to the next one only beyond its threshold for all
subsequent \(h\), including the threshold for (8).
One can also require \(\delta(h)h\to\infty\) by making the
thresholds sufficiently large.
Write \(s_h=\lfloor\delta(h)h\rfloor\), and put, at large integers,
\[
   w(h)=\min\{\delta(h)^{-1/5},(\log h)^{1/5}\},
   \qquad L(h)=\max_{i\le h}\frac{i^{2/5}}{w(i)} .
\]
Take \(w=1\) at the initial indices, keeping it nondecreasing.
Then \(L\) is nondecreasing, \(1\le L(h)\le h^{2/5}\), and
\(L(h)=o(h^{2/5})\) since \(w\to\infty\).
Put \(u_h=C_* w(h)^{5/2}/h\) with a sufficiently large constant
so (5) is at most \(u_h\).
The unconditional probability of either test is also at most
\(u_h\) by (6), summed geometrically, and the ordinary planar
pair count of [Critical](Dec29FXCritical.md#uniformity-in-an-initial-cylinder).
We have
\[
             \sum_{h-s_h\le i<h} u_i
                   \ll \delta(h)w(h)^{5/2}\longrightarrow0,
 \qquad
             \sum_{i\le h}u_i\ll (1+\log h)^{3/2}.                         \tag{9}
\]

Fix any \(0<\gamma<1\). Begin both exclusions at a sufficiently
large index \(h_0\) and allow further arbitrary deletions of
residue disks of radii \(p^{-i}\), \(i\ge h_0\), with
\[
                 \sum_{\rm deleted\ disks}p^{-\gamma i}\le1 .
\]
At level \(h\) the additional deletions have unconditional
probability at most \(C_{\mathcal B}p^{-(1-\gamma)h}\).
Let \(A_j\) be the uniform probability surviving all exclusions
and deletions through level \(j\), with \(A_j=1\) for \(j<h_0\).
We prove
\[
                         A_h\ge(1-3u_h)A_{h-1}.                            \tag{10}
\]
Suppose this holds up to \(h-1\). On a surviving parent at level
\(h-s_h\ge h_0\), (4) holds by the exclusion of (2) there,
since \(L(h-s_h)^{5/4}\le\sqrt h\). Removing a set of parents of
total probability at most (8), the total probability newly lost
to the two tests is at most \(u_h A_{h-s_h}\), counting all their
bad descendants irrespective of intermediate exclusions.
If \(h-s_h<h_0\), apply the unconditional bound with
\(A_{h-s_h}=1\). By (9) and the induction hypothesis,
\(A_{h-s_h}\le(3/2) A_{h-1}\) for large \(h_0\). Also
\[
                       A_{h-1}\ge\exp(-O((1+\log h)^{3/2})).
\]
Thus (8) and the additional deletions together cost less than
\(u_h A_{h-1}\) for sufficiently large \(h_0\). This proves (10).

Every finite stage is nonempty, and compactness of the disk gives
a surviving parameter. The arbitrary deletions show that the set
before these additional deletions has dimension at least \(\gamma\):
it cannot be covered by residue disks of radii \(\le p^{-h_0}\)
and total \(\gamma\)-cost at most one. In the \(p\)-adic metric
arbitrary positive-diameter sets lie in disks of the same diameter,
and singletons can be covered at arbitrarily small cost.
Taking \(\gamma\) arbitrarily close to one proves the dimension
claim for (1). The countable union of exceptional sets for rational
linear dependence of \(1,t,g(t)\) has dimension zero, since each
relation is a nonidentity equation in the rational chord parameter.
The invertible linear change of Seven transfers this exclusion to
the three squared coordinates.

The estimates here concern only the choice of one local parameter.
The constant implicit in (1) before passage to the little-oh
bound can depend on the chosen center and the starting index.
The argument does not generate an effective sequence of thresholds
for \(\delta(h)\).


## Lean coverage

[DerivativeSlice](Dec29FXDerivativeSlice.lean) checks independence
of the character on the choice of the parent lift, given integer
representatives satisfying the Taylor congruences.
[LittleTree](Dec29FXLittleTree.lean) verifies the recurrence for
survival probabilities. With
\(B_i=\prod_{j<i}(1-3u_j)\), \(A_0\ge1\), \(0\le3u_i<1\),
\(p_i\le i\), \(B_{p_i}\le2 B_i\) and
\(A_i-A_{i+1}\le u_i A_{p_i}+u_i B_i\), it proves
\(A_i\ge B_i>0\) and \(A_i/B_i\) nondecreasing.
The index shift corresponds to using \(i+1\) as the next exclusion
level and \(p_i\) as its conditioning level, with losses zero before
the start. The separate notes on
[Derivative](Dec29FXDerivative.md#lean-coverage),
[GradientCell](Dec29FXGradientCell.md#lean-coverage)
and [Horocycle](Dec29FXHorocycle.md#lean-coverage)
record their precise scope. The Vojta input, conditional estimates
and asymptotic result (1) have not been verified in Lean.
