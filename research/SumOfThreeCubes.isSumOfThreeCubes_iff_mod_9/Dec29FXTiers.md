# Removing every fixed logarithmic power by successive conditioning

Assume the rational-point, empty-boundary Vojta input of
[Derivative](Dec29FXDerivative.md). For every signed integer
\(n\not\equiv 4,5\bmod9\) there is **one** family of integer triples
\(T(q)\) at all positive moduli satisfying
\[
 \begin{aligned}
 q\mid q' &\ \Longrightarrow\ T(q)\equiv T(q')\pmod q,\\
 F(T(q))&\equiv n\pmod {q^2},\qquad F(X)=\textstyle\sum_j X_j^3,\\
 |T(q)|&\ll_\epsilon q^{7/5}(\log(2q))^\epsilon
                                   \qquad\text{for every }\epsilon>0 .
 \end{aligned}                                                        \tag{1}
\]
For a noncube use the prime-denominator center of
[Critical](Dec29FXCritical.md) and the parameter disk of
[GradientCell](Dec29FXGradientCell.md). The set of parameters giving (1)
has Hausdorff dimension one, with or without requiring linear independence
over \(\mathbb Q\) of the three squared coordinates at the variable prime.
It has Haar measure zero by Critical.

The [first argument with this hypothesis](Dec29FXLittle.md) gave a
little-oh gain on \((\log q)^{2/5}\). This note removes every fixed
power of \(\log q\), without obtaining either \(O(q^{7/5})\) or a
smaller exponent of \(q\). Neither this theorem nor the cited inputs
gives an integral point at level \(n\). The argument is on paper, with
the finite steps specified at the end.

## The loss at one step

Use a constant solution for a cube. For a noncube take the chart
\(t,g(t)\) at the one variable prime \(p\ge5\) of the rational center.
All probabilities for \(t\) initially use Haar probability on the
fixed residue disk of GradientCell. Take
\(B=p^h,\ S=\sqrt B\) and \(1\le L=L(h)\le h^{2/5}\).
Use maximum norms for real vectors and distance to the nearest
integer for \(\|\cdot\|_{\mathbb T}\). We seek to exclude the two
events [Little, (2) and (3)](Dec29FXLittle.md#the-two-tests),
\[
 \begin{aligned}
  &\rho(B)<S/L^{5/4},                                                    \tag{2}\\
  &1\le G\le B^{1/4}L^{5/8},\qquad p\nmid mG,\\
  &j\equiv mt,\quad k\equiv Gm g(t)\pmod B,\qquad
       \max(|m|,|j|,|k|/G)<B^{3/5}G^{-2/5}/L                           \tag{3}
 \end{aligned}
\]
where \(\rho(D)\) is the minimum length of a nonzero pair in
\(\mathcal P_t(D)=\{(m,j)\in\mathbb Z^2:j\equiv mt\bmod D\}\).
A nondecreasing \(L\) growing more slowly than every fixed positive
power of \(h\), with (2) and (3) excluded for all sufficiently large
\(h\), suffices for (1) by the rounding argument in Little.

Write \(U\le G<2U\) for a dyadic interval meeting the range of (3),
taking \(U\) a power of two, and put
\[
              H=B^{1/10} U^{-2/5}/L,\qquad
      \eta=H U^2/S,\qquad H^2\eta=H^{-2}L^{-5}.                         \tag{4}
\]
We have \(H\ge L^{-5/4}\ge 1/h\).
The unconditional probability of (3) in this interval is at most
\(C(H^2\eta+B^{-c})\), by [Little, (6)](Dec29FXLittle.md#conditioning-near-the-last-digit).
Here and below "unconditional probability" means without conditioning
on a prefix of \(t\). Summing geometrically, the total probability
of (2) or (3) is \(O(L^{-5/2})\).

Fix an integer \(J\ge2\) and a small constant \(\delta>0\) to be chosen
in terms of \(J\). For large \(h\) use the \(J+1\) integers
\[
 r_0=\lfloor\delta h\rfloor,\qquad
 r_i=\lfloor h^{1-i/(J+1)}\rfloor\quad(1\le i\le J),
 \qquad P_i=p^{r_i},\quad D_i=B/P_i.
\]
Prefixes at step \(i\) are residues modulo \(D_i\). Thus there are
\(P_i\) possible extensions of such a prefix to precision \(B\).
Call a prefix regular if
\[
                         \rho(D_i)\ge \sqrt{D_i}/h.                     \tag{5}
\]
For a regular prefix a basis with determinant \(D_i\) can be chosen
with entries at most \(C h\sqrt{D_i}\), by the planar argument in Little.
All prefixes at depth \(h-r_i\) surviving (2) at that depth are regular.

We will show the following three assertions, with constants allowed to
depend on \(J,\delta\), except for the leading constant \(C\) in (6).

* A set of initial prefixes (modulo \(D_0\)) of probability
  \(O_J(B^{-c_J})\), \(c_J>0\), can be discarded.
* At each retained regular prefix modulo \(D_i\), \(0\le i<J\),
  a proportion \(O_J(P_{i+1}^{-1/3})\) of its children modulo
  \(D_{i+1}\) can be discarded. Only chains of regular retained
  prefixes are considered in this assertion.
* In a dyadic range with \(H\le P_i^{1/1000}\), the conditional
  probability of (3) on every regular retained prefix at \(i\)
  in such a chain is at most
  \[
                      C\big(H^2\eta+P_i^{-1/100}\big).                 \tag{6}
  \]
  The conditional probability here uses **all** \(P_i\) extensions
  of the prefix, before any later exclusions.

The argument for the first assertion uses the cell count of
GradientCell and hence the Vojta hypothesis. The new part is that
a single application of that count, at a fixed \(\delta\), supplies
(6) down to the much shorter final window \(r_J\).

## How the slopes partition the trials

Fix a regular initial prefix and a basis of \(\mathcal P_t(D_0)\)
whose rows \((m_l,j_l)\), \(l=1,2\), make the matrix
\(\sqrt{D_0}\,M\) with determinant \(D_0\) and \(|M|\ll h\).
Choose an integral representative \(t_0\) of the prefix.
As in Little, define
\[
 K_l\equiv m_l g(t_0)+(j_l-m_l t_0)g'(t_0)\pmod B,\qquad
  0\le K_l<B,\qquad z_0=(K_1,K_2)^{\mathsf t}/B .
\]
A basis row or a linear combination \(v=(v_1,v_2)\) of the rows
with resulting pair \((m,j)=\sqrt{D_0}\,vM\), \(p\nmid m\),
specifies exactly one \(t=j/m\bmod B\) over the prefix.
Taylor expansion gives \(m g(t)\equiv B v z_0\bmod B\), since
\(B\mid D_0^2\). A trial for (3) thus requires
\[
                 |v M|\le H\sqrt{P_0},\qquad
                  \|G v z_0\|_{\mathbb T}\le 2 U H/S.                 \tag{7}
\]
Each successful \(v\) costs at most one extension, regardless of the
number of choices for \(G\).

For every \(i>0\) partition the integer rows \(v\) primitive at \(p\)
by their projective class modulo \(R_i=P_0/P_i\).
Use a single class at \(i=0\). This partition is independent of the
initial prefix and basis. Among the \(v\) for which \(p\nmid m\) it is
exactly the grouping by prefix modulo \(D_i\). Indeed the two columns
with entries \(m_l,(j_l-m_l t_0)/D_0\) make a unimodular matrix.
Multiplying \(v\) by this matrix and taking the ratio of second entry
to first gives \((t-t_0)/D_0\) modulo \(R_i\). In particular the
projective classes above one actual prefix with \(p\nmid m\) correspond
bijectively to its intermediate extensions. For \(i>0\), a projective
class contains either no such rows or consists of such rows.
There are \(P_i/P_{i+1}\) children of every class at step \(i\),
except at step zero where there are \((1+1/p)P_0/P_1\).
This follows by normalizing a unit coordinate. We use the whole
projective partition in the probability estimate.

Round the entries of \(M\) with mesh \(h^{-3}\) to \(M'\). As in
[Horocycle](Dec29FXHorocycle.md#a-concentration-estimate), the original
domain in (7) is contained in \(|v M'|\le2 H\sqrt{P_0}\), itself
contained in \(|v M|\le3 H\sqrt{P_0}\) for large \(h\).
There are \(O(h^{16})\) choices of the rounded matrix.
All rows of the enlarged domain have
\(|v|\ll hH\sqrt{P_0}\). Divide each axis of the two-torus into
\(\lceil B h^2/\sqrt{D_0}\rceil\) equal intervals.
For any \(z\) in the cell of \(z_0\) the second bound in (7)
holds with 4 in place of 2, by the row size bound.

Take a range with \(H\le P_i^{1/1000}\). In an actual regular
class at step \(i>0\), every row of the enlarged domain comes from
a nonzero point of \(\mathcal P_t(D_i)\) of size \(\le3HS\).
At step zero we may include all rows in that lattice primitive
at \(p\) regardless of the condition on \(m\).
Write \(v=\pm d w\) with \(d>0\) and \(w\) primitive over \(\mathbb Z\)
of chosen sign. Necessarily \(p\nmid d\).
For each \(d\) the number of such \(w\) is
\[
                      \ll H^2 P_i/d^2+h^2,\qquad
                     d\ll hH\sqrt{P_i}.                               \tag{8}
\]
Indeed the pair corresponding to \(w\) also belongs to
\(\mathcal P_t(D_i)\), and (5) gives the second bound. Translating
a fundamental cell of the short basis over these pairs gives the
first bound by area. In particular \(d>P_i^{1/50}\) costs
\(O(P_i^{986/1000})\) rows for large \(h\), since
\(2/1000-1/50<-14/1000\) and \(h=P_i^{o(1)}\).
There are \(O(H^2P_i)\) rows in total, by the same area estimate
without division.


## Centered moments at successive depths

Keep \(i,U,M'\) fixed, and fix one \(d\le P_i^{1/50}\)
prime to \(p\). For each terminal class \(\gamma\) at step \(i\)
take its rows \(d w\) in the enlarged domain, with \(w\) primitive
of chosen sign, setting the list to empty if its size exceeds
\(P_i^{101/100}\). This cutoff does not affect a regular class
we need, by (8). All rows over all the terminal classes are
pairwise nonparallel.

Take \(T=(S/H)^{1/2}\) and the real test \(f\) of Horocycle,
\(0\le f\le1,\ \mu(f)\ll\eta\), of uniformly bounded norm.
For each of our rows \(v=d w\) use the centered test
\[
              X_v(z)=f(a_T u(vz)x_0)-\mu(f).
\]
It satisfies \(X_v(z)+\mu(f)=1\) if (7) holds at \(z_0\) and \(z\)
is in the same cell. In fact the lattice has a nonzero vector
of length at most \(5\sqrt\eta\). The same statement applies
to the opposite sign of \(v\) since (7) is symmetric.

First regard the \(X_v\) as independent copies of
\(f-\mu(f)\) under Haar probability on the modular surface. Write
\(\mathbb E\) for this model expectation. Define nonnegative
polynomials in the \(X_v\) down the tree, starting at the leaves,
\[
 \begin{array}{ll}
  Z_{i,\gamma}=\left(\displaystyle\sum_{v\ {\rm at}\ \gamma}X_v\right)^2,
                  & C_i=P_i^{101/100},\\[4pt]
  Z_{l,\gamma}=\left(\displaystyle\sum_{\beta\ {\rm child\ of}\ \gamma}
          (Z_{l+1,\beta}-\mathbb E Z_{l+1,\beta})\right)^2,
                  & C_l=(P_l/P_{l+1}) C_{l+1}^2\quad(0\le l<i).
 \end{array}                                                            \tag{9}
\]
The constants \(C_l\) in this calculation depend on the terminal
index \(i\). For any fixed \(a\in\mathbb Z_{>0}\),
\[
                 \mathbb E Z_{l,\gamma}^{\,a}\ll_{J,a} C_l^a.          \tag{10}
\]
At a leaf, any monomial of the expanded \(2a\)-th power involving
a row just once has expectation zero. The others use at most \(a\)
rows, giving the bound since \(|X_v|\le1\). For the induction,
the distinct children involve disjoint variables. The centered
child quantities have absolute moments of integral orders \(b\le2a\)
bounded by \(O_{J,a}(C_{l+1}^b)\) by induction. The same count of
monomials without singletons now gives (10), allowing the factor
\(1+1/p\) in the number of children at the first step.

At the root, the bound (10) with \(a=16\) still holds with the
actual common \(z\) uniform on the two-torus in place of the model.
Here are details on uniformity since the number of rows varies.
The degree of the polynomial \(Z_0^{16}\) is at most \(16\cdot2^{J+1}\).
Its sum of absolute coefficients is \(O_J(P_0^{C(J)})\) for some
fixed \(C(J)>0\). Indeed a leaf begins with at most \(P_i^{101/100}\)
summands, each polynomial has model mean bounded by its sum of
absolute coefficients, each summation uses at most \(2P_0\)
terms, and squaring at most squares the coefficient bound.
Group repeated directions in a monomial into powers of \(f-\mu(f)\).
The powers have norms bounded in terms of \(J\) and all distinct
directions are nonparallel, with \(|v|\le P_0\) for large \(h\).
Also \(T\ge B^{1/5}\). Thus
[Horocycle, (1)](Dec29FXHorocycle.md#joint-equidistribution)
bounds the difference of the two expectations of each monomial
by \(O_J(P_0^{-C(J)-1})\), on taking \(\delta\) sufficiently
small for the finitely many orders. We henceforth fix such
a positive \(\delta<1/4\). This proves the asserted root estimate.

Call a class satisfactory for (9) if \(Z_{l,\gamma}\le C_l\sqrt{P_l}\).
The root fails this test on a set of torus measure \(O_J(P_0^{-8})\).
There are \(O_J(h^{17}P_0^{1/50})\) choices of \(i,U,M',d\)
under consideration, so the union of failures has measure
at most \(P_0^{-6}\) for large \(h\).

At any satisfactory class, the sum of the child values of \(Z\)
is at most
\[
       O_J((P_l/P_{l+1})C_{l+1})+
                    C_{l+1}(P_l/P_{l+1})^{1/2} P_l^{1/4}
                \ll_J (P_l/P_{l+1}) C_{l+1}.                          \tag{11}
\]
Here we used (9), (10) and \(P_{l+1}\le P_l^{1/2}\).
Since the child values are nonnegative, a proportion
\(O_J(P_{l+1}^{-1/2})\) of the children can fail to be satisfactory.
This estimate for a fixed \(z\) needs no independence.
For a given chain we take a union only over the tests going
to depth \(i\ge l+1\), so \(d\le P_{l+1}^{1/50}\).
It follows that a proportion \(O_J(P_{l+1}^{-1/3})\) can fail
any required test on the next step. This holds also for actual
prefixes, since at worst we retain only \(p/(p+1)\) of the
classes at the first step before making this comparison.

At a satisfactory terminal class the centered sum for this
\(d\) has absolute value at most \(P_i^{755/1000}\).
Sum over \(d\le P_i^{1/50}\), allow both signs, and use (8)
for the other \(d\). The mean term costs \(O(\eta H^2 P_i)\).
Thus (7) succeeds on at most \(O(\eta H^2 P_i+P_i^{99/100})\)
rows in that terminal class when regular, provided all the
relevant tests are satisfactory. Dividing by \(P_i\) proves (6).
The constants here can be taken independent of \(J\).

## Applying the cell estimate only once

For each regular initial prefix, a single \(z\) in the cell
of \(z_0\) outside the exceptional set of torus measure \(P_0^{-6}\)
suffices for (9) through (11), simultaneously for all the required
tests. The exceptional set was defined independently of the
prefix. The use of the entire projective partition, the rounded
matrix grid and the cutoff in defining the lists ensure this.
At most
\[
                      O\big(P_0^{-6}(Bh^2/\sqrt{D_0})^2\big)
\]
cells lie entirely within that exceptional set. Use
[GradientCell](Dec29FXGradientCell.md) with \(C_0=4\) and
\(\epsilon=\delta/2\), exactly as in Little. The basis can have
both \(m_l\) units at \(p\) and
\(K_l\equiv m_l g(t_0)\bmod D_0\). The cell intervals for the
\(K_l\)'s have length at most \(\sqrt{D_0}/h^2\), and the
integer parts of the endpoints are of size at most \(B\le D_0^4\).
After discarding prefixes of probability \(O_J(B^{-c'_J})\),
each cell receives \(O_J(D_0^{\delta/2})\) initial prefixes.
Consequently cells entirely within the exceptional set cost a
further proportion
\[
           \ll_J P_0^{-6}(B h^2/D_0)^2 D_0^{\delta/2}\ll_J P_0^{-3}.
\]
On every remaining regular initial prefix choose one such \(z\),
discarding children as specified after (11). This proves all
three assertions.

## Exclusions and the length of the last window

Take \(L\) nondecreasing with \(1\le L(h)\le h^{2/5}\).
For a given large \(h\), working with a fixed \(J\ge2\), assume
\[
                   L(b)\ge b^{\,4/(5(J+1))}\qquad(1\le b\le h).         \tag{12}
\]
Let \(A_b\) be the probability that a parameter survives every
exclusion at depths from a large \(h_0\) through \(b\), with \(A_b=1\)
for \(b<h_0\). These exclusions include (2) and (3) at each depth.
For a Hausdorff dimension estimate also allow deletion of any
collection of disks of radii \(p^{-b},\ b\ge h_0\), of total
\(\gamma\)-cost at most one for a fixed \(0<\gamma<1\).
Thus their total probability at \(b\) is \(O(p^{-(1-\gamma)b})\).
The discards made for (6) enter the proof at the single step \(h\)
only and are not permanent exclusions.

Set \(u_b=C_* L(b)^{-5/2}\) for \(b\ge h_0\), zero earlier,
with \(C_*\) a sufficiently large fixed constant independent
of \(J\). Induct on \(h\) to prove \(A_h\ge(1-3u_h)A_{h-1}\).
By the induction hypothesis and (12),
\[
 \begin{aligned}
  A_{h-1}&\ge\exp\big(-O(h^{1-2/(J+1)})\big),\\
  A_{h-r_i}/A_{h-1}
     &\le\exp\big(O(r_i h^{-2/(J+1)})\big)
       =\begin{cases}
          P_{i+1}^{o(1)},&i<J,\\
          1+o(1),&i=J .
         \end{cases}                                                    \tag{13}
 \end{aligned}
\]
These estimates hold uniformly as \(h\to\infty\) for fixed \(J\)
once \(3u_b\le1/2\) at all included indices.
The same upper bounds hold for ratios of products
\(\prod_{h_0\le b\le j}(1-3u_b)\) at the two indices.

For the start of the induction use \(L(b)=b^{2/5}\)
for \(1\le b\le 2h_0\). Take every \(\delta=\delta(J)\) so small
in terms of \(C_*\) that
\(\exp(12 C_*\delta)\le 3/2\).
If \(h-r_0<h_0\) then \(h<2h_0\), and
\(1/A_{h-1}\le\exp(12 C_*\delta)\) by the product bound using
\(u_b=C_*/b\) on the active indices. The unconditional
\(O(L^{-5/2})\) estimate at \(h\) then suffices for the induction
step, with room for the additional deletions.


Otherwise all the surviving prefixes used for this \(h\) are
regular. The ranges \(H>P_0^{1/1000}\) cost \(O_J(B^{-c''_J})\)
in total by (4) and the unconditional bound, for some positive
\(c''_J\). By the first inequality of (13), these ranges, the
initial exceptional set for (6), and the additional deletions
together cost \(o(u_h A_{h-1})\), using \(u_h\ge C_*/h\).
The discarded children at intermediate steps cost at most
\[
              \sum_{i<J} O_J(P_{i+1}^{-1/3}) A_{h-r_i}
                            =o(u_h A_{h-1}) .                           \tag{14}
\]
Indeed we need count only the discards over surviving prefixes.
On the remaining chains, use (6) at step \(i<J\) when
\(P_{i+1}^{1/1000}<H\le P_i^{1/1000}\). By (4) this costs at most
\[
       O\big(P_{i+1}^{-2/1000}+P_i^{-1/100}\big) A_{h-r_i}
\]
per range, also \(o(u_h A_{h-1})\) in total by (13).
For the remaining ranges use (6) at step \(J\) and sum geometrically
as in (4), getting \(O(L^{-5/2})A_{h-r_J}\) with a constant
independent of \(J\) once \(h\) is sufficiently large. For (2)
apply the conditional planar count of
[Little](Dec29FXLittle.md#conditioning-near-the-last-digit)
with \(P=P_J\); the error \(O(h^3/\sqrt{P_J})\) is negligible
and this adds at most another \(O(L^{-5/2}) A_{h-r_J}\).
Equations (13) and (14) prove the induction step for \(C_*\)
sufficiently large in terms of the leading constants alone.

## One family

For each fixed \(\gamma\), choose an increasing sequence of thresholds
at which the argument works for \(J=2,3,\ldots\), uniformly in
\(h_0\) and all the choices of loss satisfying the bounds used at
that step. Increase the thresholds as necessary so that in the
range assigned to \(J\), \(3 C_* h^{-2/(J+1)}\le1/2\) and
\(h^{4/(5(J+1))}\ge J\).
Take \(J(h)\) to increase by one at each threshold, starting
with two at the earlier indices. Set
\[
 L(b)=\max_{1\le i\le b}
       \begin{cases}
           i^{2/5}, &i\le 2h_0,\\
           i^{4/(5(J(i)+1))}, &i> 2h_0 .
       \end{cases}
\]
This satisfies (12) at every \(h\ge h_0\) with \(J=J(h)\).
It is nondecreasing and grows to infinity more slowly than any
fixed positive power of \(b\). Take \(h_0\) beyond the first
threshold. All the survival bounds follow. Compactness gives
a surviving parameter and the arbitrary extra deletions give
Hausdorff dimension at least \(\gamma\) for the parameters of
(1), as in [Little](Dec29FXLittle.md#choosing-the-loss-and-retaining-paths).
Taking \(\gamma\) arbitrarily close to one proves the dimension
claim. The parameters with rational dependence of the squared
coordinates form a countable set by the no-conic argument of
GradientCell.

The dependence of the threshold on the number of moment steps
prevents this proof from reaching a constant loss. The proof
uses a single fixed \(\delta\) for a fixed number of steps,
and does not estimate the Vojta constants, the number of steps
permitted at a given \(h\), or the first surviving parameter.


## Lean scope

The following four files were checked sequentially with Lean, using
`-j1` and `#print axioms` on the stated lemmas. The only reported
axioms are `propext`, `Classical.choice`, and `Quot.sound`.

* [TiersPartition](Dec29FXTiersPartition.lean) proves the determinant
  identity for two linear combinations of basis rows, the equivalence
  between agreement of their slopes modulo \(D R\) and projective
  coincidence modulo \(R\) under the unit hypotheses, and the transfer
  of a Taylor congruence to the linear combination in (7).
* [TiersMoment](Dec29FXTiersMoment.lean) proves one step in (10) with
  explicit constants, given vanishing of singleton products and
  suitable individual moments. The expectation is a positive linear
  functional on all functions on the sample space. This directly
  applies to finite probability models. For the independent bounded
  tests on paper one may round the original tests to a mesh tending
  to zero, recompute the means at each step, and take limits in
  these finite polynomial moments.
* [TiersChild](Dec29FXTiersChild.lean) proves the upper bound for a
  sum of child values from a parent centered square and the bound
  for the number exceeding a threshold, as in (11).
* [TiersSurvival](Dec29FXTiersSurvival.lean) proves the induction
  retaining a positive proportion through any finite number of steps,
  with arbitrary nonnegative deletion costs charged to earlier
  survival proportions, given the corresponding inequalities for
  the model products.

The construction of the lists of trials, analytic and arithmetic
inputs, recursive use of the finite lemmas, estimate of the costs,
choice of parameters, infinite limit, dimension and (1) are paper
arguments. None of these four files formalizes the conditional
theorem as a whole.
