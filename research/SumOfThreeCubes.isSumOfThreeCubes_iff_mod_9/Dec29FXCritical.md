# A sharp logarithmic bound on a set of full dimension

Let \(n\ne0\) and \(F(X)=X_1^3+X_2^3+X_3^3\). Use the
[finite-prime construction](Dec29Seven.md). Thus \(P=A/D_0\) is
a rational point of level \(n\), with \(|D_0|>1\) coprime to
\(6n A_1 A_2 A_3\), and \(E\) is the set of its \(r\ge1\) distinct
denominator primes. The independent parameters \(t_p\) at \(p\in E\)
range over fixed residue classes modulo \(p\) in \(\mathbb Z_p\).
Use uniform digits and the maximum of the \(p\)-adic distances.
They specify \(U_p\) on the tangent curve of \(P\), and we take
\(U_p=P\) at \(p\notin E\). Let \(M_q\) be the least maximum norm of
an integer triple \(T\) with
\[
                    T\equiv U\bmod q,\qquad F(T)\equiv n\bmod q^2 .
\]
One can choose a minimizing representative at each \(q\) independently,
since all choices give a compatible family.

**Theorem.** For every \(J>0\) the parameter set with
\[
          J\ \le\ \limsup_{q\to\infty}
                   \frac{M_q}{q^{7/5}(\log q)^{2r/5}}\
             <\ \infty                                                    \tag{1}
\]
has Hausdorff dimension \(r\). One can additionally require the
squared coordinates of \(U_p\) to be linearly independent over
\(\mathbb Q\) for every \(p\in E\).

In contrast, for each nondecreasing function
\(f:[1,\infty)\to[1,\infty)\), almost surely
\[
   \limsup_{q\to\infty}\frac{M_q}{q^{7/5}f(\log q)}
      =
   \begin{cases}
    0 & \displaystyle\sum_{h=1}^{\infty} h^{r-1} f(h)^{-5/2}<\infty,\\
    +\infty & \text{otherwise}.
   \end{cases}                                                            \tag{2}
\]
In particular the ratio in (1) has infinite limsup almost surely.
For \(f(h)=h^{2r/5}(\log(2h))^\beta\) at sufficiently large \(h\),
the change in (2) is at \(\beta=2/5\), with divergence at equality.

**Corollary.** For every signed \(n\) outside \(4,5\bmod9\) there is
one compatible family at all positive moduli with
\[
                 \|T(q)\|\ll q^{7/5}(2+\log q)^{2/5}.                       \tag{3}
\]
At a cube use the constant family. For a noncube use \(r=1\).
Indeed the integral pencil in [Moving](Dec29FXMoving.md#choosing-a-node)
has an irreducible binary cubic denominator. Its first and last
coefficients are coprime, hence the form is primitive and has some
odd value. By the [binary cubic prime-values theorem of Heath-Brown
and Moroz](https://www.cambridge.org/core/journals/proceedings-of-the-london-mathematical-society/article/abs/primes-represented-by-binary-cubic-forms/A92ABF8E3B88DC25288DC435E311803B)
it represents infinitely many positive primes. The input pairs are
primitive by homogeneity. The three resultants with the numerators
are nonzero as explained in Moving. Thus every sufficiently large
prime so obtained is coprime to \(6n A_1 A_2 A_3\), as needed.
One may exclude any prescribed finite set of denominator primes.

This sharpens the [almost sure upper bound](Dec29FXCluster.md) for
an exceptional choice of parameters and the
[almost sure logarithmic exponent](Dec29FXLog.md) for typical ones.
It does not reach a bound implying existence of an integral solution.

## Two tests for an upper bound

Write \(L(x)=f(\max(1,\log x))\), assuming for now
\(f(h)\le C(2+h)^{2r/5+1}\). All integers \(B,N\) in the tests have
their prime factors in \(E\). Constants in the proof may depend on
the center and \(E\). Use \(0<c\le1\), and fix
\(C_0\ge\prod_{p\in E}p\). The two bad events are as follows.

* At \(B\), use the planar minimum of [Cluster](Dec29FXCluster.md),
  with \(j\equiv mt\bmod B\). The bad event is
  \[
                 \rho(B)<Y=c\sqrt B/L(\sqrt B)^{5/4}.                       \tag{4}
  \]
* At \(N\), the bad event is the existence of integers \(G,m,j,k\)
  satisfying
  \[
  \begin{split}
      &1\le G\le C_0\sqrt N L(N^2)^{5/8},\quad (mG,N)=1,\\
      &j\equiv mt,\quad k\equiv Gm g(t)\pmod{N^2},\\
      &\max(|m|,|j|,|k|/G)<c N^{6/5}G^{-2/5}/L(N^2).                       \tag{5}
  \end{split}
  \]
  The function \(g\) specifies the last gradient ratio of
  [Seven](Dec29Seven.md#the-local-directions).

If both events are absent for all sufficiently large indices, then
\[
                            M_q\ll_c q^{7/5} L(q).                         \tag{6}
\]
Here is the application, including the two different arguments of
\(L\). Write \(q=GB\) with \(G\) prime to \(E\). For
\(G\ge B^{1/4} L(\sqrt B)^{5/8}\), planar rounding as in
[Moving](Dec29FXMoving.md#applying-the-count-at-all-moduli) gives
\[
 M_q\ll q B/\rho(B)\ll_c q\sqrt B L(\sqrt B)^{5/4}
                             \le q^{7/5} L(q)
\]
up to the implied constants. The last comparison uses
\(G^{2/5}\ge B^{1/10}L(\sqrt B)^{1/4}\).
Otherwise use the gradient lattice of that note. After the fixed
linear change, a vector has coordinates \((Gm,Gj,k)\) satisfying
the congruences in (5) at precision \(B\). If \(m=j=0\), any nonzero
vector has size at least \(B\), which suffices for the required
lower bound \(\gg_c q^{3/5}/L(q)\) since \(G\le B^{1/4+o(1)}\).

Divide the three coordinates and \(B\) by \((m,B)\) in the remaining
case, keeping \(G\) unchanged, and use primes on the reduced variables.
If \(G\ge(B')^{1/4}L(\sqrt{B'})^{5/8}\), (4) at \(B'\) gives
\[
 G\max(|m'|,|j'|)\gg_c G\sqrt{B'}/L(\sqrt{B'})^{5/4}
                       \ge (GB')^{3/5}/L(B')
\]
up to constants. Otherwise write \(B'=N^2 b\), with
\(b\mid\prod_{p\in E}p\). For large \(N\),
\(\sqrt{B'}\le N^2\le B'\), so \(G\) is in the range of (5) and
that test gives the same lower bound for the full vector. Bounded
exceptional \(B'\) in this latter case have bounded \(G\), at a cost
only in the constant. Restore the cancelled divisor, using
monotonicity of \(L\), to obtain the required minimum bound.
The transference and rounding argument of Moving gives (6).

## Uniformity in an initial cylinder

At \(B\) we may prescribe the residue of \(t\bmod L_0\), where
\(L_0\mid B\) and \(L_0\le B^{1/1000}\). At \(N\) we may instead
prescribe \(t\bmod L_0\) for any \(L_0\mid N^2\) with
\(L_0\le N^{1/1000}\). All prescriptions in the proof are compatible
with the original local classes. The conditional probabilities of
(4) and (5) are, respectively,
\[
 \ll c^2 L(\sqrt B)^{-5/2}+B^{-1/4},\qquad
 \ll c^3 L(N^2)^{-5/2}+N^{-1/14}.                                     \tag{7}
\]
These bounds are for sufficiently large indices and the implied
constants are independent of the prescribed residues and \(c\).

For (4) reduce by \(u=(m,B)\). For \(Y<B\) a nonzero pair has
\(m\ne0\), so \(u\le Y\). Put \(d=(B/u,L_0)\). The number of pairs
after division is at most a constant times
\((Y/u)^2/d+Y/u\), by counting \(j/u\) in its prescribed residue
modulo \(d\) after fixing \(m/u\). Each compatible pair has conditional
probability \(\ll_E d/(B/u)\) since \(m/u\) is a unit there.
Sum the first contribution using
\(\sum_{u\mid B}1/u\ll_E1\). The second costs
\(O_E(Y L_0 \tau(B)/B)\), where \(\tau\) counts the divisors.

For (5) repeat the rank estimates in
[Cluster, (5)](Dec29FXCluster.md#probability-estimate) in dyadic ranges
\(U\le G<2U\) up to the stated cutoff. Use \(D=1\) there,
\(R=cN^{6/5}U^{-2/5}/L(N^2)\), and write \(\tau\) again for the
residue of \(t\bmod N\). The point-count estimate comes from
the lattice (8) of [Log](Dec29FXLog.md#lattice-bounds-for-the-witnesses).
There are at most \(N/d\) choices of \(\tau\), where \(d=(N,L_0)\).
For the prescribed \(t\equiv t_*\bmod L_0\), impose the additional
linear condition
\[
                         j\equiv m t_*\bmod L_0 .
\]
It has index exactly \(L_0/d\) in the Taylor lattice. Indeed write
\(j=m\tau+Nu\) with \(m,u\) free. For each \(m\) the residue of \(u\)
is fixed modulo \(L_0/d\), since the prescribed classes agree modulo
\(d\). The rank-three term from the volume is divided by this index.
Multiplying by the number of available \(\tau\) gains altogether
\(L_0\), offsetting the factor \(L_0\) in the probability of a
single residue modulo \(N^2\). Thus this term costs
\[
        \ll \frac{R^3 U^2}{N^4}=\frac{c^3 U^{4/5}}{N^{2/5} L(N^2)^3}
\]
per dyadic range, which sums to the bound in (7).
In lower ranks we may use the original minimum and cross product
bounds, since we count a sublattice. Hence their conditional cost
is \(O_E(L_0 N^{-1/11})\) per range by Cluster, totaling
\(O_E(N^{-1/14})\). The cutoff lies below \(N^{51/100}\) for large
\(N\). These estimates apply also when conditioning on longer prefixes
at primes not occurring to those precisions, since the unused digits
are independent of both tests.

## A matching event for lower bounds

We give a version of the lower bound of [Log](Dec29FXLog.md)
uniform over growing initial cylinders. Fix a sufficiently large
integer \(A_0\), let \(A_0\le a_p<2A_0\) independently at each
\(p\in E\), and use
\[
    N=\prod_{p\in E} p^{a_p},\quad B=N^2,\quad Y=\nu N,\qquad
    U_*=\sqrt{B/Y},\quad K=2B/U_*,\quad
                A_0^{-r/2-2}\le\nu\le1/4.
\]
We may prescribe \(t\bmod L_0\) for any \(L_0\) divisible by
\(\prod_{p\in E}p\), dividing every such \(N\), and satisfying
\(L_0\le N^{1/1000}\) throughout the range. There is an event
measurable using only the residues \(t\bmod N^2\) in this block
with conditional probability at least
\[
                         c_1\min(1,A_0^r\nu^2),                          \tag{8}
\]
such that throughout the event
\[
        M_q\ge c_2 q^{7/5}\nu^{-4/5}
         \quad\text{for some }q,\qquad
                    c_3 A_0 \le \log q\le c_4 A_0.                      \tag{9}
\]
All \(c_i>0\) are independent of \(A_0,\nu,L_0\) and of the
prescribed residues.

Here are the details of the uniformity argument. In Log take
\(D=1,t_*=0,s=t\), so the local function there is now \(g\).
Call \(N\) successful for a primitive pair with
\(1\le m\le Y,\ |j|\le Y,\ (m,N)=1,\ j\equiv mt\bmod B\).
The number of pairs compatible with the prescribed classes is
\[
    \frac{2Y^2}{L_0}\prod_{p\in E}(1-1/p)
                        \prod_{p\notin E}(1-1/p^2)+O_E(Y\log(2Y)).
\]
Indeed the error for the count before imposing primitivity is
\(O_E(Y)\), by fixing \(m\) coprime to the product of the fixed
primes. Invert over common divisors, which are prime to \(L_0\).
The main term dominates uniformly. Distinct such pairs give distinct
residues modulo \(B\) since \(2Y^2<B\). Thus success has conditional
probability comparable to \(\nu^2\). For \(N'\ge N\) the conditional
probability of success at \(N'\), given also a particular success
at \(N\), is
\[
                      \ll_E \nu^2+(N,N')^2/(N')^2 .
\]
Indeed, the determinant of the two pairs is divisible by \((N,N')^2\).
The zero determinant gives at most one primitive pair and the
nonzero ones give \(O((\nu N')^2/(N,N')^2)\) possibilities as in
[Log, (4)](Dec29FXLog.md#a-short-planar-pair). The initial residue
is already determined by that at \(N\). As there, summing the
second terms over \(N'\ge N\) costs \(O_E(1)\) at fixed \(N\).
Thus the number of successes has conditional second moment
\(O_E(A_0^r\nu^2+(A_0^r\nu^2)^2)\).

At a successful \(N\) use the multiplier \(1\le G\le U_*\),
\(|k|\le K,\ k\equiv Gm g(t)\bmod B\) from Log. Write \(G_0\) for
\(G\) with the primes of \(E\) removed. Fix a constant \(0<\delta<1/10\)
and discard any success with a multiplier for which either
\[
       G_0<\delta U_*,\qquad
       \text{or}\qquad
       \left\|
       \frac{3G\overline{G_0}^{\,2}mH(j/m)}{B^2}
       \right\|_{\mathbb R/\mathbb Z}\le\delta .
\]
Here \(H\) is the phase function of Log and the bar denotes an
inverse modulo \(B^2\). This discards conditional probability
\[
                 O_E(\sqrt\delta\,\nu^2)+o_{E,\delta}(\nu^2)                \tag{10}
\]
at each \(N\). To verify this, restrict \(\tau\bmod N\) in
[Log, (8)–(11)](Dec29FXLog.md#lattice-bounds-for-the-witnesses)
to the \(N/L_0\) allowed residues. Each point determines at most
one residue modulo \(B\), of conditional probability \(L_0/B\).
All subpower estimates there are uniform here since
\(\nu=N^{o(1)}\) and \(E\) is fixed.

* For irregular \(G\), defined by \(G_0<U_*N^{-1/100}\), use the
  unrestricted total \(N^{2-1/200+o(1)}\) from Log. This costs
  \(o(\nu^2)\) even after multiplication by \(L_0/B\).
* At regular \(G\), the main term in (11) of Log is divided by
  \(L_0\), since the rank-three volume bound is uniform in \(\tau\).
  Keep the \(O(N^{7/5})\) error unchanged. The error costs
  \(O(U_* L_0 N^{7/5}/B)=o(\nu^2)\) after summation. For
  \(G_0<\delta U_*\) the main term costs \(O_E(\sqrt\delta\,\nu^2)\),
  using (6) of Log and \(U_*K=2B\).
* Discarding \(\tau\) with the dual minimum \(\mu<N^{1+1/20}\)
  costs \(o(\nu^2)\), since the unrestricted rank-three bound on
  them gains \(N^{-11/100}\), sufficient even with the factor \(L_0\).
  On the remaining \(\tau\), the shift in Log preserves \(\tau\)
  and hence the initial prescription. For \(G_0\ge\delta U_*\)
  the same degree-100 shift calculation bounds the proportion of
  shifts passing the small-phase test by \(O(\delta)+o_{E,\delta}(1)\).
  Indeed replace \(A_0^{-\delta}\) of that calculation by the fixed
  \(\delta\), so \(G/G_0\le1/\delta\) and the nonzero frequencies
  in the kernel are bounded in terms of \(\delta\) only. The leading
  denominator remains \(N^{1/100+o(1)}\), uniformly in the starting
  point and multiplier. The constant on the \(O(\delta)\) term is
  absolute, by using the same kernel of length
  \(\lfloor1/(8\delta)\rfloor\) for small \(\delta\).
  Double counting in the enlarged box at these fixed \(\tau\) and
  summing its volume and error bounds proves (10).

Choose \(\delta\) sufficiently small so that the remaining successes
have conditional expectation \(\gg A_0^r\nu^2\) in the block for all
large \(A_0\). Cauchy–Schwarz with the second moment above proves
(8) for the event of at least one remaining success. For any such
success \(q=B G_0\) satisfies the size condition in (9).
[The phase implication](Dec29FXLog.md#size-of-every-representative)
gives
\[
   \frac{1+M_q}{q^{7/5}}\gg\delta\frac{q^{3/5}}{U_* Y}
              \ge\delta^{8/5}\nu^{-4/5}.
\]
This proves (9), absorbing the fixed constants and the additive one.

## Proof of the almost sure statement

In the convergence case of (2), we may first replace \(f\) by
a nondecreasing \(f_1\ge1\) which is \(o(f)\), still satisfies the
convergence condition and is at most \((2+h)^{2r/5+1}\). To see
this, \(f\to\infty\), so choose \(T_j\ge2^j\) with
\(T_{j+1}\ge2T_j\) and
\[
              \sum_{h:\,f(h)\ge T_j} h^{r-1} f(h)^{-5/2}\le 2^{-j^2}.
\]
Set \(u(x)=1\) up to \(T_1\), \(u(T_j)=j\) and interpolate linearly.
Then \(x/u(x)\) is nondecreasing, since each linear piece of \(u\)
has nonnegative intercept. Take the minimum of \(f/u(f)\) and
the stated polynomial bound. Convergence follows by summing in
these ranges and by convergence for the polynomial bound itself.

For \(f_1\), (7) without conditioning is summable over \(B,N\).
Indeed the number of tuples of exponents with the logarithm of the
modulus in \([h,h+1)\) is \(O_E((1+h)^{r-1})\), by fixing all but
one coordinate, and scaling the argument of the monotone \(f_1\)
by \(1/2\) or \(2\) preserves convergence. Almost surely (6) holds
for \(f_1\), proving the zero limsup.

For divergence, group the logarithms dyadically using \(A_0=2^j\).
For every fixed \(C\ge\max(1,c_4)\),
\(\sum_j A_0^r f(C A_0)^{-5/2}=\infty\) by monotonicity and index
shifting. Discard the \(j\) for which
\(f(C A_0)>A_0^{2r/5+4/5}\), costing a convergent sum. On the
remaining indices set \(\nu=c_* f(C A_0)^{-5/4}\) for any fixed
\(0<c_*\le1/4\). This is in the required range for large \(j\).

Fix \(C_5\ge4\max_{p\in E}\log p\). Write \(\mathcal F_j\) for the
finite partition by the digits at each \(p\in E\) up to precision
\[
                  \left\lfloor\frac{C_5\,2^j}{\log p}\right\rfloor .
\]
The event in (8) is measurable on this partition. Choose a fixed
integer \(T\) sufficiently large that \(rC_5 2^{-T}<1/1000\).
Then for all large \(j\) the joint modulus of \(\mathcal F_{j-T}\)
meets every initial-cylinder requirement for (8). The lower bound
there is therefore uniform on each atom of \(\mathcal F_{j-T}\).
Its sum diverges on some residue class of \(j\bmod T\).
Along that class, repeated conditioning shows that the probability
of no event in any finite stretch of retained indices is bounded by
the product of one minus their lower bounds. In every infinite tail
this product tends to zero. Thus (9) occurs infinitely often almost
surely, giving a limsup at least \(c_2 c_*^{-4/5}\) by monotonicity
of \(f\). Let \(c_*\) decrease to zero along a countable sequence.

## A full-dimensional exceptional set

For (1) take \(f(h)=h^{2r/5}\) and keep the partitions and \(T\)
from the previous section. Let \(\mathcal B_j\) be the event that
(4) or (5) occurs with respectively \(\log B\) or \(\log N\)
in \([2^j,2^{j+1})\). These events are measurable on
\(\mathcal F_j\). In conditioning on \(\mathcal F_{j-T}\) for
either test, retain just the digits used by that test, giving the
appropriate \(L_0\) in (7). The number of tuples in the block is
\(O_E(2^{jr})\), so
\[
             \Pr(\mathcal B_j\mid\mathcal F_{j-T})\ll_E c^2+o(1).          \tag{11}
\]
In particular this probability is at most any prescribed
\(\epsilon>0\) on every atom, by first taking \(c\) small and then
\(j\) large.

For \(\nu=c_* A_0^{-r/2}\), \(A_0=2^j\), let \(\mathcal S_j\) be
the event of (8). With \(c_*\) sufficiently small depending on \(J\)
and the fixed data, (9) gives a ratio at least \(J\) in (1).
Moreover
\[
           \Pr(\mathcal S_j\mid\mathcal F_{j-T})\ge
                              \eta=c_1\min(1,c_*^2)>0                    \tag{12}
\]
on every atom at all large \(j\). Choose \(\epsilon\) in (11)
small enough that
\((T+1)\sqrt\epsilon+\epsilon<\eta/2\).
Both conditional bounds also hold on every earlier partition.

Call an atom at level \(j\) good if the sum of the conditional
probabilities on it of \(\mathcal B_{j+1},\ldots,\mathcal B_{j+T-1}\)
is at most \(\sqrt\epsilon\). At any sufficiently large starting
level there exists a good atom, by (11) and averaging. From a good
atom at \(j\) pass to atoms at \(j+T\). The proportion failing
goodness there is at most \(T\sqrt\epsilon\), by taking the
expectation of the defining sum with (11) and applying Markov's
inequality. The proportion encountering any \(\mathcal B_i\)
for \(j<i\le j+T\) is at most \(\sqrt\epsilon+\epsilon\).
By (12) we can thus retain a fraction at least \(\eta/2\) of the
new atoms which are good, encounter none of these bad events,
and satisfy \(\mathcal S_{j+T}\). Repeat from every retained atom.
Every resulting parameter satisfies (6) and infinitely many
instances of (9), proving both inequalities in (1).

For completeness, distribute mass uniformly among retained children
at each step, starting with mass one at one good atom. This defines
a probability measure by the compatible finite distributions, or
by independently choosing a uniform child at each vertex of the
tree. At the \(l\)-th step the mass of any atom of the partition
is at most \((2/\eta)^l\) times its original uniform mass relative
to the starting atom. If \(C_5 2^j\le R<C_5 2^{j+T}\) at successive
retained levels, a ball of radius \(e^{-R}\) for the maximum metric
is a union of atoms of the next partition, except possibly for one
digit at each prime. In that case enlarge it to the cylinders with
\(\lfloor R/\log p\rfloor\) digits, still a union of those atoms.
Its mass is at most
\[
                 O_E\big((2/\eta)^{O(\log(2+R))} e^{-rR}\big)
\]
with the starting atom fixed. For each \(s<r\) this is
\(O_s(e^{-sR})\), so every covering of the surviving set by sufficiently
small balls has sum of \(s\)-powers of radii bounded below by a
positive constant. This gives dimension at least \(r\), and the
ambient product has dimension \(r\) by the same cylinder sizes.

For one variable prime a specified rational linear relation among
the squared coordinates holds at only finitely many values of \(t_p\).
Indeed it amounts to an affine relation on \(1,t_p,g(t_p)\), and
\(g''\) is a unit there. On the rational chord parameter this is
a nonidentity rational function equation. The union over all
nonzero relations and primes therefore has dimension at most
\(r-1\), by covering the remaining \(r-1\) coordinates with cylinders.
Deleting it preserves the dimension asserted in (1).

## Lean coverage

[CriticalIndex](Dec29FXCriticalIndex.lean) verifies the additional
linear condition and the corresponding determinant factor in (7),
given the decomposition by the common divisor.
[CriticalPairs](Dec29FXCriticalPairs.lean) checks the short-pair
collision bound used for (8). For any primitive row in a box of
radius \(Y'\) with positive first coordinate, at most
\(1+12(Y')^2/Q\) primitive rows in the same box with positive first
coordinate have determinant divisible by \(Q>0\) with that row.
[CriticalTree](Dec29FXCriticalTree.lean) checks the finite counting
step retaining at least half the successful children, for uniform
finite refinements and \(\epsilon=1/w^2\), with the supplied
probability bounds expressed as cardinalities. The analytic counts,
passage to infinite parameter sets, dimension, logarithmic laws and
prime-denominator corollary are on paper. Related finite calculations
are detailed in the scope sections of [Log](Dec29FXLog.md) and
[Cluster](Dec29FXCluster.md).
