# Four rounds with a constant fraction of answers omitted

Here is a robust form of the [four-batch theorem](Dec31FRGame.md).
The moduli in each copy of the game will all contain a common
large prime. This extra factor is present even in the tests used
to exclude a pole of the rational center. We detail how to allow
for it. This paper reduction inherits the inputs of
[Window](Dec31FRWindow.md).

Fix a signed integer \(n\) and numbers
\[
          0<\alpha<1/27,\qquad 0<\sigma<1/3-6\alpha .               \tag{1}
\]
Use moduli in \([X^\sigma,X]\), and allow the answerer to omit
up to \(\lfloor X^\alpha\rfloor\) distinct moduli over the
whole play. Repeated requests receive the same answer or omission.
Use rule (1) of Game on all present answers, including coherence
under divisibility across batches.

**Theorem.** Representation of \(n\) by three integral cubes is
equivalent to existence of some fixed \(\eta>0\) such that, for
each fixed \(k\), the answerer has a winning strategy at arbitrarily
large cutoffs for four batches with total size at most
\(k X^\alpha\). One sufficiently large \(k=k(n,\alpha,\sigma)\)
suffices. The same holds with the gain implication replaced by a
uniform \(O(q^{4/3})\) height bound.

The query exponent \(\alpha\) here is the smallest possible
in the elementary sense that up to \(X^\alpha\) queries can all be
omitted. In particular no auxiliary power or logarithmic factor
is needed in this comparison. The theorem does not supply the
strategy on a general admissible level.

## A game with a common prime factor

Choose parameters
\[
 \begin{gathered}
    \max(3\alpha,\sigma)<\beta_0<1/3-6\alpha,\quad
    \beta=\beta_0-\alpha,\qquad
    \beta_0/2<\theta<1/3,\\
    \max(0,\sigma-\alpha)<\sigma_1<\rho<\beta'<\beta .
 \end{gathered}                                                     \tag{2}
\]
Let \(R\) be any prime of size \(X^{\alpha+o(1)}\). For now require
all answers in this copy of the game, with each queried modulus
divisible by \(R\).

Use Window with the following changes.

* Require (1) of Window at \(q=R B G m h\le X\) with the same
  \(G,m,h,B\) there. Use
  \(Q_p=p^{\lfloor(1-\alpha-\beta')T/\log p\rfloor}\) in
  place of its earlier value and \(p^{\nu_p(q/R)}\le Q_p\)
  for the power restriction.
* Record a residue at \(R\) in the first batch, besides the
  \(M_\ell\) for \(\ell\le Y\). For the system \(p=R\) use
  the higher precision \(RQ_p\) at that prime. For the other
  systems the single residue at \(R\) suffices. The auxiliary
  primes are eventually all \(<R\).

To obtain these data use the batches of Game with \(\sigma_1\)
in the role of \(\sigma\), multiplying every queried modulus by
\(R\). Include also the least common multiples of the first-batch
moduli with its first modulus to force agreement modulo \(R\)
there. Include the least common multiple of the third-batch
modulus with that same first modulus as well. The second batch
already uses its least common multiples with the first batch.
The fourth bridges are constructed before multiplying by \(R\).
Their comparisons now include the extra factor \(R\), so the
indicated higher precision is forced even when \(p=R\).
Every query lies in the required range since
\[
     R X^{\sigma_1}\ge X^\sigma,\qquad
     R X^{2\rho}\le X,\qquad R Q_p X^\rho\le X
\]
for large \(X\), and \(Q_p>X^{1-\alpha-\beta'-\theta}>X^{\sigma_1}\).
There are still only a bounded number of queries in a copy.

## Recovering a center and comparing the two lattices

Every use of the charged vector assertion (3) of Window is now at
\(b=R B G\). The log cost of all extra factors remains \(o(T)\).
They satisfy the power restriction for \(\log b/T\) bounded away
from one, since \(\log B/T<1-\alpha-\beta\) by a fixed margin.
The same assertion therefore holds with the new \(b\).
For the center take \(B=1\) and \(\log G/T=2/3+o(1)\).
Then \(\log b/T=2/3+\alpha+o(1)<1\), and the fraction of primes
of \(G\) at which the normal does not vanish is at least
\[
           1-\frac{(2/3)(2/3+\alpha)}{2/3}-o(1)
                        =1/3-\alpha-o(1).
\]
This stays bounded away from zero. Thus taking \(A\) large as
in Window gives the same recovery \(P=a/D\), the common
agreeing pool and exact charges.

In [Index](Dec31FRIndex.md) take the full base \(B_*=RB\).
At every prime \(l\mid B_*\) impose the condition
\[
                 3n\,v\cdot(P-U_l)\in B_*^2\mathbb Z_l
\]
in addition to \(v\cdot P\in\mathbb Z\). The ordinary lattice is
\(L(B_*)\). The index, denoted here by \(I_*\), satisfies
\[
          I_*\mid B_*^2D,\qquad
          I_*\ge \frac{D}{3|n|}
                         \prod_{\substack{l\mid B_*\\l\mid D}}
                               l^{\nu_l(B_*)}.
\]
Indeed the local calculation of Index applies separately at each
prime of \(B_*\), using the trivial lower bound one at any prime
not dividing \(D\). This gives positive index exponent whenever
the denominator has positive exponent or a pole divides the base
to positive order. As \(G\) avoids all these primes, (3) and (4)
of Index and the comparison of minima apply without change.

We record the polar conclusions at a pole \(p\) when \(B=p^e\)
has exponent \(t_p=\lim\log B/T>0\). Use the order, \(f,r\),
\(\xi,\omega,\rho_*\) of [Contact](Dec31FRContact.md), with
\(\rho_*\) denoting the perpendicular length exponent for \(B_*\)
to distinguish it from the packing parameter in (2).
Write \(t=\alpha+t_p\) for the exponent of \(B_*\).
All base exponents are computed for \(B_*\).

* In the direction case, \(f\ge t_p-o(1)\) and
  \(\omega\ge t_p+m_0\), where \(m_0=\lim\log\|W\|/T\).
  In detail the charged generator on the line of \(W\) differs
  by a factor \(X^{o(1)}\) from the ordinary generator. The
  multiplier of \(W\) for the latter divides \(B_*\). Thus
  cancellation at \(p\) in the charged congruence loses at most
  the order of \(B_*\) there plus \(o(1)\), proving the stated
  bound on \(f\). The nonparallelism at the pole in Contact
  gives the lower bound on \(\omega\).
* In the plane case, \(f\ge t_p-o(1),\ r\ge t_p-\rho_*-o(1)\).
  The primitive plane normal \(N_0\) satisfies
  \(\operatorname{ord}((a-DU_p)\times N_0)
          \ge t_p+\operatorname{ord}(D)-o(1)\).
  Indeed Index gives the charged condition on \(I B_*u\)
  for each integral \(u\perp N_0\), with \(I=X^{o(1)}\).
  Use \(u=W\) and the coordinate cross products.
  For the reverse bound let \(cN_0\) be the ordinary generator
  as there and take \(V\) perpendicular to \(N_0\), congruent
  to \(cP_p\) at the full \(p\)-part of \(B_*\) and to zero on
  the other part. The prescribed classes are perpendicular
  locally, so CRT and primitivity give \(V\). Apply the charged
  condition to \(IV\) as in Index.
* In the inherited case \(r\ge t_p-\xi-o(1)\), and there is a
  nonzero \(v'\in L(B_*)\) of size \(X^{\xi+o(1)}\) with
  \(\operatorname{ord}(v'\cdot(P-U_p))\ge2t_p-o(1)\).
  Here \(\xi<(2t-s)/3\) as before, \(s=\lim\log G/T\).
  Take the shortest charged vector at \(B_*\).

These bounds use just the order contributed by \(B\); when
\(p=R\) the extra order can be retained as well.

## The size of the pole

Use the contradiction setup of [Pole](Dec31FRPole.md).
Pass to limits and write \(\ell_0\) for the exponent of a shortest
nonzero integral vector perpendicular to \(W\). We claim
\[
                    m_0\le2\beta_0/3\quad\text{or}\quad
                    \ell_0\le\beta_0/3 .                         \tag{3}
\]
For positive denominator exponent use \(B=1,\ t=\alpha\)
and \(s>\beta\) close to \(\beta\). The inherited term cannot
win since \(s>2\alpha\), and the strict generic term is excluded
by the positive index exponent. This gives (3) by the ordinary
minimum formula. For denominator exponent zero use any pole
and an arbitrarily small fixed \(t_p>0\), as at the end of Index.
The same contradiction to failure of (3) works, taking
\(s>2(\alpha+t_p)\).

Every pole \(p\mid D\) has \(d=\lim\operatorname{ord}(D)
\le\beta_0/2\), so it is available in the game. Indeed if
\(d>0\) and \(m_0>2\beta_0/3\), the first calculation at
\(B=1\) gives a plane normal \(N_0\) of exponent
\(\le\beta_0/3\) by letting \(s\downarrow\beta\).
For \(p\ne R\) we have
\(\operatorname{ord}(a\times N_0)\ge d-o(1)\)
from integrality of \(I R u\cdot P\).
For \(p=R\) the charged congruence gives even the alignment of
\(a-DU_p\) through order \(d+\alpha-o(1)\). In both cases
the expansion of \(F(N_0)\) and the zero-case exclusion in
Pole prove \(2d\le\beta_0\). Otherwise the bound is immediate.

## Two powers and the remaining margins

Choose such a pole and use its system from now on.
Write \(\pi=\lim\log p/T\le d\).
If \(\pi>0\), take \(\tau\) the greatest multiple of \(\pi\)
strictly below \(1/3-\alpha\). If \(\pi=0\) take \(\tau\)
sufficiently close to that upper endpoint from below.
We have
\[
 \begin{gathered}
      \tau+\alpha<1/3,\qquad
      \tau>2\beta_0/3,\qquad \tau>2\alpha,\qquad
      \tau>\alpha+\beta_0/3,\\
                      \tau+6d>\beta_0+5\alpha .                  \tag{4}
 \end{gathered}
\]
For \(\pi>0\), \(\pi\le\beta_0/2<(1/3-\alpha)/2\)
gives \(\tau\ge2(1/3-\alpha)/3\). Use also
\(\tau\ge1/3-\alpha-\pi\) and (2) to obtain (4).

Take \(B\) of exponent \(\tau\) and \(s>2(\tau+\alpha)\)
sufficiently close to \(2(\tau+\alpha)\). Then \(s>\beta\)
and \(s+\tau+\alpha<1\). The inherited case is impossible,
so \(f\ge\tau-o(1)\). As before avoid the finitely many ties
at each base. Next take \(B\) of exponent \(t_p\) the greatest
multiple of \(\pi\) strictly below \(1-\beta_0\), or any fixed
\(t_p\in(2/3,1-\beta_0)\) if \(\pi=0\). Take \(s<1-t\)
sufficiently close to \(1-t\), so \(s>\beta\).
The direction is excluded by
\(t_p+m_0>2/3\) using \(m_0\ge2\pi\).
In the plane case \(t_p-\rho_*>1/3-\pi\) since
\(\rho_*<(t+s)/3\) and \(t_p>2/3-\pi\).
In the inherited case \(t_p-\xi>1/3-\alpha-o_s(1)\)
with the error arbitrarily small by the choice of \(s\).
Both bounds give \(r\ge\tau-o(1)\), using discreteness in
multiples of \(\log p/T\) in the first case if \(\pi>0\).

Thus [the modular line](Dec31FRPole.md#the-modular-line)
applies at precision \(\tau\). It gives \(m_0\ge\tau\) and
excludes any aligned perpendicular normal of exponent
strictly below \(\tau\). In particular (3) and (4) give
\(\ell_0\le\beta_0/3\).

Revisit the first base. We claim
\[
                         m_0\le\tau+\alpha+\beta_0/3 .            \tag{5}
\]
Otherwise take \(s>2(\tau+\alpha)\) sufficiently close to
that endpoint. The direction term is too large, since
\(\tau+m_0>2(\tau+\alpha)\) by \(\beta_0>3\alpha\).
A plane normal has exponent at most \(\rho_*<(t+s)/3\)
and \(\rho_*+\ell_0<m_0\). Hence it is parallel to the shortest
integral perpendicular by taking cross products. Its primitive
length exponent is therefore \(\ell_0<\tau\), and its alignment
is ruled out by the modular line. This proves (5).

Finally use this same base at \(s<2\tau-\alpha\) sufficiently
close to \(2\tau-\alpha\). This lies above \(\beta\) by (4),
and \(t+s<3\tau<1\). The direction is too large since
\(\tau+m_0\ge2\tau\). A plane would have \(\rho_*<\tau\),
again impossible. The inherited case gives
\[
      \xi<(2(\tau+\alpha)-s)/3,\qquad
            2\xi<\tau,\qquad 2\tau-\xi+3d>3m_0/2.                 \tag{6}
\]
Indeed the first upper bound can be made arbitrarily close to
\(\alpha\), and the last two inequalities follow from (4) and
(5). Also \(m_0/2<\tau\) by the same bounds.
These are exactly the margins in
[the final axis argument](Dec31FRPole.md#finishing-at-the-first-scale).
The vector \(v'\) above is on the gradient line modulo the
\(p\)-part of the base and has the required charge precision
\(2\tau-o(1)\). That argument forces two coordinates to vanish
and then gives the impossible divisibility of the remaining
nonzero cube difference. Thus every such copy with all answers
present implies representation along any unbounded sequence.

## Combining the games

The elementary dyadic prime estimate gives more than
\(2X^\alpha/\alpha\) distinct primes \(R\) of size
\(X^{\alpha+o(1)}\), for example in a dyadic interval with
lower endpoint \(X^\alpha(\log X)^2\).
Run \(\lceil2X^\alpha/\alpha\rceil\) copies in parallel by batches.
Each modulus \(\le X\) belongs to at most \(1/\alpha\) of them,
since it must be divisible by their respective primes.

For clarity, if \(n\) is unrepresented then for all sufficiently
large cutoffs **every** such copy admits a winning questioning
strategy without omissions. Otherwise take an unbounded sequence
of successful answering strategies for single copies and apply
the contradiction above, allowing the common prime to vary.
The games are finite and of perfect information, so the absence
of a winning answering strategy implies a winning questioning
strategy by backward induction. Use these questioning strategies
independently in the parallel copies, abandoning a copy upon
its first omission. At least one copy has none, because
\(\lfloor X^\alpha\rfloor\) distinct omissions can spoil at most
\(X^\alpha/\alpha\) copies. This contradicts the answering
strategy. The total number of queries is \(O_{n,\alpha,\sigma}(X^\alpha)\).
The converse and the passage between the gain and height versions
follow as in Game.
