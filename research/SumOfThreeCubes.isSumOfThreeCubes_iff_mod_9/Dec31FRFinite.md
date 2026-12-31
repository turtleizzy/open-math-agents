# Finite tables and every exceptional exponent below one third

This paper argument is a reduction of the signed three-cubes problem.
It strengthens [Finite](Dec30SCritFinite.md), allowing tables that
change at each cutoff, and uses the local test of
[Cusp](Dec30SCritCusp.md). It depends on the paper results on
affine sampling and on [Cross](Dec30SCritCross.md). There is no
Lean verification of the combined argument.

Use \(F(Z)=\sum_i Z_i^3,\ J(Z)=(Z_i^2)_i\). Put
\[
 H_q(Z)=\min\{\|v\|_\infty:0\ne v\in\mathbb Z^3,\
             v\equiv cJ(Z)\bmod q\text{ for some }c\in\mathbb Z\},
 \qquad \epsilon_n=(10^9\max(1,|n|))^{-1}.
\]

**Theorem.** Fix any signed integer \(n\) and any real
\(0\le\alpha<1/3\). The following are equivalent.

* The integer \(n\) is a sum of three integer cubes.
* For some \(C,\eta>0\) and arbitrarily large integers \(X\)
  there are a subset \(S\subseteq\{1,\ldots,X\}\) and a table
  \(Z_q\in\mathbb Z^3\) for \(q\in S\) with
  \[
  \begin{gathered}
     X-|S|\le C X^\alpha,\qquad
     q^2\mid F(Z_q)-n,\qquad
     Z_q\equiv Z_r\bmod r\quad(r,q\in S,\ r\mid q),\\
     H_q(Z_q)\le\eta q^{2/3}\quad\Longrightarrow\quad
                      H_q(Z_q)\|Z_q\|_\infty\le\epsilon_n q^2.
                                                              \tag{1}
  \end{gathered}
  \]
* The same table condition holds with the implication replaced
  by \(\|Z_q\|_\infty\le C q^{4/3}\).

A solution gives constant entries in the third condition. The
third gives (1) by decreasing \(\eta\). There are no conditions on
omitted moduli or on pairs of entries at different cutoffs. This
remains true if the bound on the number of omissions holds along
a subsequence only, as already reflected in the quantifiers.
At \(\alpha=0\) boundedly many omissions are allowed.

## A smaller set of moduli suffices

Fix real parameters
\[
       \alpha<\beta<1/3,\quad \beta/2<\theta<1,\qquad
       A>4,\qquad \beta(1-1/A)>\alpha .
\]
Write \(T=\log X,\ Y=T^A,\ L_X=\lfloor\exp(T^{19/20})\rfloor\).
In both table conditions one may replace the full set by
\[
 \mathcal N_X=\{q\le X:q=B G m,\quad
     B=1\text{ or a power of a single prime }p\le X^\theta,\
     G\text{ squarefree on primes in }[Y/2,Y],\
     1\le m\le L_X\}.
\]
Then the first inequality of (1) reads
\(|\mathcal N_X\setminus S|\le C X^\alpha\).
All the displayed integer factors are positive. They need not be
pairwise coprime. In particular one can take \(\theta\) arbitrarily
close to \(\alpha/2\) from above by choosing \(\beta\) accordingly.

In fact \(|\mathcal N_X|\le X^{1-(1-\theta)/A+o(1)}\).
Group \(B\) dyadically with lower endpoint \(X^t\). There are
\(\le X^{\min(t,\theta)+o(1)}\) choices. The number of factors of
\(G\) is at most \((1-t)T/\log(Y/2)\). Summing binomial coefficients
with upper index \(\lfloor Y\rfloor\) gives at most
\(X^{(1-t)(1-1/A)+o(1)}\) choices by
\(\binom{N}{k}\le(eN/k)^k\). The error is uniform since
\(u\log(1/u)\) is bounded on \(0<u\le1\). The factor \(m\)
costs \(X^{o(1)}\), and the maximum occurs at \(t=\theta\).

## Structure of the proof

Suppose \(n\) is unrepresented, so it is a nonzero noncube.
Work along successful cutoffs in the smaller set of moduli.
The four steps all use the same fixed parameters above.

1. [Coherence and recovery](Dec31FRCoherence.md). Replacing one
   prime at a time restores a single system of local points on
   almost every required sample, even when all small moduli are
   missing. The argument of Cusp then gives a rational point
   \(P=a/D\) of polynomial height agreeing with this system at
   many primes of \([Y/2,Y]\). The point can vary with \(X\).
2. [Minima under multiplication](Dec31FRProfile.md). Given a
   base \(B=X^{t+o(1)}\), multiply by a random product \(G\)
   of agreeing primes of size \(X^{s+o(1)}\), with
   \(s>\beta,\ t+s<1\). The two shortest lengths, one for
   the gradient line and one for its dual, follow explicit
   piecewise linear functions on the logarithmic scale. The
   possibility of both at the generic scale with strict margins
   contradicts the same Haar argument as in Cusp.
3. [Contact estimates](Dec31FRContact.md). The other possibilities
   give a short direction parallel to \(J(a)\), a plane of
   short directions containing \(J(a)\), or a short direction
   divisible by \(G\). The resulting exact charges control
   \(J(P)\cdot U_p\) or \(J(U_p)\cdot P\) at a denominator prime.
   In the plane case we transport two independent charges.
4. [Excluding a pole](Dec31FRPole.md). The case \(B=1\) first
   bounds every denominator prime by \(X^{\beta/2+o(1)}\).
   Testing powers of one such prime gives both polar contacts
   to high precision. An elementary calculation with binary forms
   then excludes every remaining case, including a center of
   large height having a short integral vector perpendicular
   to its gradient.

This proves the equivalences. In particular the improvement over
the prior finite criterion concerns the allowed omissions and
the growth test. Existence of the required tables at all levels
outside \(4,5\bmod9\) is still open.
