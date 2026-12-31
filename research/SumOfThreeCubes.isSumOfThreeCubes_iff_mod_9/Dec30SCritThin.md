# A sparse set of tests above a lacunary sequence of prime powers

This paper argument refines [One](Dec30SCritOne.md) and
[PowerBits](Dec30SCritPowerBits.md). It uses the product
obstruction of [Joint](Dec30SCritJoint.md). The argument,
including that obstruction, has no combined Lean verification.
Use positive integer moduli, the local points of [One](Dec30SCritOne.md),
and the minima and primitive gradient lines of
[Cross](Dec30SCritCross.md). Logarithms are natural.

## Statement

Fix a signed level \(n\), a positive integer \(k\), and
\(\epsilon>0\). There are constants \(C_k>0,\ 0<\zeta<1/2\)
and deterministic finite sets of multipliers \(\mathcal M(t)\),
depending only on these data, with the following properties for
large real \(t\).
\[
 \begin{gathered}
  \#\mathcal M(t)\le t^{1+\epsilon},\qquad
  m\le t^{C_k},\qquad
  \omega(m)\le(\log t)^\epsilon\quad(m\in\mathcal M(t)).
                                                               \tag{1}
 \end{gathered}
\]
Here \(\omega\) counts distinct prime divisors. The exponent
\(C_k\) can be chosen independently of \(\epsilon\).

Representation of \(n\) as a sum of three signed integer cubes
is equivalent to existence of \(k\) rows of level \(n\), with
repetitions allowed, and of one prime \(p\) at which all the
rows have the same local point, satisfying both tests below with
a fixed constant \(C\). One can prescribe \(p\) in advance.

* For \(B=r^{\lfloor(3/2)^j\rfloor}\), \(j\) a positive integer,
  \(r\) a prime, \(t=\log B\) large, \(\log r\le t^{1-\zeta}\),
  require
  \[
       \min_i M_i(Bm)\le C(Bm)^{4/3}
                         \quad(m\in\mathcal M(t)).               \tag{2}
  \]
* Let \(A\) be either \(r^{2^j}\) with \(r\) prime and
  \(\log r\le(\log A)^{1-\zeta}\), or the product of all
  primes through \(2^j\). Here \(j\ge0\) is an integer.
  For large \(A\) and primes \(\ell\) with
  \(\log\ell\le(\log A)^{1-\zeta}/10\), put
  \[
      h=\ell^{\lfloor(\log A)^{1-\zeta}/(10\log\ell)\rfloor}.
  \]
  Require, for each row separately,
  \[
         M_i(Ah)\le C(Ah)^2\exp[-(\log(Ah))^{1-\zeta}].          \tag{3}
  \]

In particular the individual height bound \(O(q^{2-\delta})\)
for any fixed \(\delta>0\) suffices at the indicated moduli.
All the tests combined use at most
\(\exp(O((\log X)^{1-\zeta}))\) distinct moduli up to \(X\),
by the prime restrictions, (1), and the elementary prime count
in [BAInert](Dec30BAInert.md#dyadic-intervals).

Constant rows give the direct implication. We can use any sets
satisfying (1) at \(n=0\). For the proof of the other implication
assume no integral solution, so \(n\ne0\) and \(n\) is a noncube.

## The prime tuples

Put
\[
 \epsilon_0=\min(\epsilon,1/4),\qquad
 \alpha=\epsilon_0/8,\qquad \rho=\alpha/(8k),\qquad
 \mathcal P_t=\{\ell\text{ prime}:\ell\le t^{1+\alpha}\},
 \qquad J=\#\mathcal P_t .
\]
Thus \(J\gg t^{1+\alpha}/\log t\). Use an ordered list of
\(N=\lceil t^{1+2\alpha}\rceil\) tuples from \(\mathcal P_t^k\),
allowing repetitions of tuples or coordinates. Require the
following properties.

1. For any subsets \(S_1,\ldots,S_k\) each of size at least
   \(Jt^{-\rho}\), at least \(Nt^{-k\rho}/2\) entries of the
   list lie in \(S_1\times\cdots\times S_k\).
2. Each prime occurs in the first coordinate at most \(2N/J\)
   times.

Such lists exist for large \(t\). Indeed for independent uniform
tuples the lower-tail failure for each rectangle has probability
at most \(\exp(-Nt^{-k\rho}/8)\) by the binomial bound, and
there are at most \(2^{kJ}\) rectangles. The first-coordinate
failures together cost at most \(J\exp(-N/(3J))\).
Both estimates tend to zero. Take the lexicographically first
admissible list, for example. Whenever conditioning on one such
rectangle, the chance that the first coordinate belongs to any
fixed set of \(O(t)\) primes is at most
\[
                         O(t^{1+k\rho}/J)\le t^{-\alpha/2}       \tag{4}
\]
for large \(t\). Write \(V\) for the product of the coordinates
of a tuple. Its size is at most \(t^{k(1+\alpha)}\).

## The other multipliers

There are \(k\) stages. Use
\[
 \gamma_k=100k,\qquad \gamma_j=10^8\gamma_{j+1}\ (j<k),\qquad
 \tau_j=10^6\gamma_j,\qquad
 R=\log t,\qquad K_j=100\gamma_j R .
\]
Choose a fixed integer \(L>10/\epsilon_0\) and set
\(\theta=\epsilon_0/(10^{10} k\gamma_1)\).
At stage \(j\) form a random product \(d_j\) of the following
independent factors. For this stage write
\[
               H_a=K_j^{1-a/L}\qquad(0\le a\le L-1).
\]

* Use \(u_0=\prod_{\ell\mid3n}\ell^{1+2\nu_\ell(3n)}\),
  multiplied by independent uniform powers of every prime
  \(\le\log R\), each exponent from zero to
  \(\lfloor\log R\rfloor\). Denote this factor by \(u\).
* Use independent fair bits on all primes away from \(3n\)
  through \(2H_{L-1}^{1+1/10}\), including the product of the
  activated primes.
* For each \(a=1,\ldots,L-1\) put
  \[
    H=H_{a-1},\quad h=H_a,\quad s=h/100,\qquad
    d=\lfloor e^{\theta s}\rfloor,\quad D=\lfloor100 H/s\rfloor .
  \]
  From the first \(d\) primes of \([e^s,2e^s]\), take the
  product over a uniform subset of size \(D\). In the support
  for the test, also allow any size \(D'\in[D/2,2D]\), always
  using a uniform subset of the stated size in the corresponding
  probability calculation. The dyadic count supplies the primes,
  and \(H/h=K_j^{1/L}\to\infty\), \(D=e^{o(s)}\).

Let \(\mathcal D_j\) denote this full support. Put
\[
           \mathcal M(t)=
               \bigcup_{j=1}^k
                   \{d_1\cdots d_j V:d_i\in\mathcal D_i,\
                                  V\text{ from the tuple list}\}.
                                                               \tag{5}
\]
Overlapping prime factors are allowed throughout. Values below
the required asymptotic range may be defined arbitrarily, for
instance by using an empty set whenever a choice cannot be made.

Here are the costs. The first factor has log size
\(O_n(1+(\log R)^3)\), the second
\(O(H_{L-1}^{1+1/10}\log H_{L-1})\). Both are \(o(R^{\epsilon_0})\).
Each sparse layer has at most \(2D=O(K_j^{1/L})\) active primes
and log cost at most \(2D(s+1)\). Summing gives
\(\log d_j\le(200+o(1))K_j\le\tau_j R\). Thus
\(C_k=2\cdot10^6\gamma_1\) works, and the number of prime factors
in (1) follows as well. For the count of possible choices,
the first two log counts are \(o(R)\). Each sparse layer
contributes at most \(2D\log d+O(\log D)\), whence
\[
          \log\#\mathcal D_j\le(200+o(1))\theta K_j+o(R).
\]
Adding over \(j\), and allowing the \(k\) prefixes and the
\(N\) tuples, gives (1).

## A conditional observation before the tuple

Let \(B\) now be any large positive integer with \(t=\log B\).
At stage \(j\), fix any preceding factors \(d_1,\ldots,d_{j-1}\)
and put \(b=Bd_1\cdots d_{j-1}\). Require the tuple to lie in any
one rectangle allowed in the first condition on the list.
Assume a nonempty sublist of the rows has critical minimum with
constant \(C\) at all the moduli
\[
               q=b d_j V,\qquad d_j\in\mathcal D_j,\quad
                          V\text{ from the restricted tuples}.   \tag{6}
\]
Then some \(d_j\in\mathcal D_j\) and some row of that sublist
have
\[
                         \lambda_i(bd_j)\le t^{-\gamma_j}.       \tag{7}
\]
This concerns the parent **before** multiplication by \(V\).
In particular no critical minimum at the parent is assumed.

Suppose to the contrary that (7) fails everywhere. Write
\(K=K_j\). By inclusion the normalized minimum after the tuple
is at least \(t^{-\gamma_j} V^{-2/3}\).
Thus, in each row, the maximum \(G\) of the two first gaps in
[Tail](Dec30SCritTail.md) is at most \(K/10\), both before and
after the tuple. This follows from (1) there and the dual minimum
bound \(\gg\lambda_i^2\), as in
[PowerBits](Dec30SCritPowerBits.md#a-power-sized-observation).

At any specified layer sizes take the random law above and an
independent uniform entry among the restricted tuples. Suppress
the row index, and write
\[
        F(y)=\Pr(G(q)\ge y),\qquad
        f(y)=\Pr(M(q)\le e^{-y}q^{4/3}).
\]
Uniformly in all the sizes, \(F(K)=0\) and
\(f(K)\le e^{-\beta K}\) for
\(\beta=\alpha/(1000\gamma_1)\).
Indeed a label realizing the latter event has normalized size
at the parent at most \(e^{-K}t^{4k(1+\alpha)/3}\).
By the difference-lattice bound of [WeakTail](Dec30SCritWeakTail.md)
there is at most one such label at the parent. Its discrepancy
from \(n\) is nonzero, with log absolute value \(O(t)\).
The first coordinate prime of the tuple must divide it, so
(4) proves the assertion. These estimates do not need independence
between the coordinates within a tuple.

## Passing from a large threshold to a smaller one

For completeness, we prove the sparse-layer iteration.
At the step \(H=H_{a-1}\) to \(h=H_a\), use exact central
sizes in earlier layers. Assume
\[
                         F(H),f(H)\le e^{-\beta H}               \tag{8}
\]
for some fixed \(0<\beta<1\), uniformly at all allowed sizes
in this and the later layers. Use the symbols \(s,d,D\) for
this layer. Set
\[
       z=\min(\theta,\beta)/100,\quad
       U=\lfloor d e^{-zs}\rfloor,\qquad
       b_0=\lceil4H/s\rceil .
\]
We have \(U/D\to\infty\) and \(b_0\le D/10\). Freeze all
variables apart from the current layer in the incidence counts.
The ratios below are uniform in the frozen choices, so one may
average before applying (8).

First use a source size \(D'\in[0.8D,1.2D]\) and a threshold
\(h'=h/4\) or \(h\). Fix the primal or dual lattice whose
gap is at least \(h'\). Its shortest line is unique.
Use the matches of [Tail](Dec30SCritTail.md#motion-of-the-two-gaps),
relative to the frozen base, including any overlapping factors.
In either lattice deleting an active nonmatch or adding an
inactive match shortens the length along this line by at least
a factor \(\exp(s/3)\). Thus \(b_0\) such moves give \(G\ge H\)
by the bounded initial length and (1) of Tail.

1. With at least \(D'/2\) active nonmatches, delete \(b_0\)
   of them. The ratio of normalized reverse degree to the
   lower bound on forward degree is at most
   \[
      \frac{\binom d{D'-b_0}}{\binom d{D'}}
      \frac{\binom{d-D'+b_0}{b_0}}{\binom{\lfloor D'/2\rfloor}{b_0}}
       =\frac{\binom{D'}{b_0}}{\binom{\lfloor D'/2\rfloor}{b_0}}
       \le 3^{b_0}.
   \]
   This costs \(\exp(-\beta H+o(H))\) by (8).
2. With at least \(U\) inactive matches, add \(b_0\) of them.
   The corresponding ratio is at most
   \[
                   \frac{\binom{d-D'}{b_0}}{\binom U{b_0}}
                    \le \exp((4z+o(1))H).
   \]
   The cost is at most \(\exp(-\beta H/2)\) by (8).
3. Otherwise delete
   \(b_1=\lfloor(h'-1)/(s+1)\rfloor\) active matches.
   There are at least \(D'/2\) to choose from. The shortest
   line remains unique at the destination since the product
   of the removed primes is less than \(e^{h'}\), by the
   two lattice inclusions as in PowerBits. The line there
   has at most \(U+b_1\) inactive matches whenever such a
   source exists. Hence the cost is at most
   \[
      \frac{\binom d{D'-b_1}}{\binom d{D'}}
          \frac{\binom{U+b_1}{b_1}}{\binom{\lfloor D'/2\rfloor}{b_1}}
      \le (6U/d)^{b_1}\le e^{-zh/6}.
   \]
   Here \(b_1\ge23\) eventually, \(s=h/100\), and \(b_1\)
   is bounded.

The first two destination sizes lie in \([D/2,2D]\).
Including both choices of lattice, \(H/h\to\infty\) now gives
\(F(h'),F(h)\le e^{-zh/10}\).

For the affine count use source size \(D\). Choose one minimizing
label at every source counted by \(f(h)\), and use matching of
labels as in [WeakTail](Dec30SCritWeakTail.md#counting-matches-of-distinct-labels).
With at least \(U\) inactive matches add \(b_0\) of them.
The same label is available at the destination, with normalized
size at most \(e^{-H}\). The second degree calculation and
\(f(H)\) of (8) give cost at most \(\exp(-\beta H/2)\).
Otherwise delete \(b_2=\lfloor3h/(8(s+1))\rfloor\) active
primes. The label at the destination has normalized size at
most \(e^{-h/2}\). At destinations with \(G\le h/4\) there
is at most one such label by the difference-lattice bound.
Its inactive matches number at most \(U+b_2\) whenever a source
exists. The cost is at most
\[
           \frac{\binom{U+b_2}{b_2}}{\binom{d-D+b_2}{b_2}}
                         \le(4U/d)^{b_2}\le e^{-zh/4}.
\]
For the remaining destinations use the full reverse degree.
The normalized ratio is one, so they cost at most \(e^{-zh/10}\)
by the bound just proved at size \(D-b_2\in[0.8D,1.2D]\).

This proves (8) at \(h\) with rate \(z/20>0\), central size in
this layer and unrestricted later sizes. After the fixed number
of steps there is a fixed rate \(\beta_*>0\) at \(H_{L-1}\)
for both tails.

## Limit and row elimination

Apply the fair-bit iteration of
[WeakTail](Dec30SCritWeakTail.md#large-initial-thresholds-at-sublinear-cost)
from \(H_{L-1}\) downwards with
\(\eta_0=\min(1/10,\beta_*/100)\).
The required bands through \(2H_{L-1}^{1+\eta_0}\) are present.
The rates at the upper threshold exceed both required starting
rates. This proves tightness of the linear shapes and negligible
probability of arbitrarily small normalized affine minima.
As in [Digits](Dec30SCritDigits.md#the-product-limit), the
factor \(u\) gives asymptotic invariance under every fixed
prime, and the fixed factor \(u_0\) stabilizes content. Failure
of (7) along a sequence therefore gives a probability limit
invariant under the simultaneous actions, off every zero section,
with the minimum of the affine observables bounded by
\(C(3|n|)^{1/3}\) by (6). Pass to a fixed sublist if necessary.
This contradicts [Joint](Dec30SCritJoint.md) and proves (7).

Suppose (2) holds at all the multipliers of (5) for a given
large \(B\). Start with the entire prime tuple list. At stage
\(j\), use (7) in the remaining rows to select \(d_j\), a row
\(i\) and a shortest nonzero \(v\in L_i(q_j)\), where
\(q_j=B d_1\cdots d_j\). Put \(w=3|n|v\) and let \(a\) be
the centered residue of \(w\cdot Z_i(q_j)\bmod q_j^2\).
We have
\[
                      \|v\|\le t^{-\gamma_j}q_j^{2/3}.
\]
For every later tested multiple \(q_j U'\), including the
current prefix with any tuple, if this row satisfies the
critical bound there then
\[
                         w\cdot Z_i(q_j U')=a.                   \tag{9}
\]
Indeed (3) of [Cross](Dec30SCritCross.md#basic-comparisons)
gives the congruence. The absolute value is \(o(q_j^2)\) since
\[
             \log U'\le
              (k(1+\alpha)+\textstyle\sum_{s>j}\tau_s)R
                                                       <\gamma_j R/4.
\]

If \(w\cdot Z_i(\ell)\equiv a\bmod\ell\) fails at fewer than
\(Jt^{-\rho}\) primes of \(\mathcal P_t\), stop. Otherwise
restrict coordinate \(j\) of the final tuple to these failing
primes and remove row \(i\). At **every** subsequent endpoint
that row is excluded by (9) and compatibility. Earlier exclusions
are preserved by the other coordinate restrictions. The rectangle
always remains allowed, so (6) follows at the next stage. Removing
the last row would contradict (2) at \(q_k V\) for a tuple in
the final rectangle. Thus some row supplies the indicated
observation with fewer than \(Jt^{-\rho}\) failures.

In particular, at a tested base \(B=r^e\) we obtain
\[
 \begin{gathered}
    0<\|w\|\le e^{0.7t},\qquad |a|\le e^{3t},\qquad
    w\in L_i(r^e),\qquad
    \operatorname{ord}_r(w\cdot U_{i,r}-a)\ge 2t,                 \tag{10}\\
    w\cdot Z_i(\ell)\equiv a\bmod\ell\quad
    \text{at all but }O(t^{1+\alpha-\rho})\text{ primes }
                                      \ell\le t^{1+\alpha}.       \tag{11}
 \end{gathered}
\]
Use \(\operatorname{ord}_r=\nu_r\log r\) and pass to higher powers
as in (4) of [One](Dec30SCritOne.md). The height bounds follow
from (1) and the choice of \(a\).

## Amplification on the second test set

Write
\[
 \eta=\rho/10,\qquad d_0=4k+2,\qquad
 \sigma=\eta/(100d_0),\qquad \zeta=\sigma/(100d_0).
\]
These fix all constants in the statement. For rational tuples
use the logarithm of the maximum reduced height, bounded below
by zero. We use the elementary precision and height rules and
the three recovery facts of
[One](Dec30SCritOne.md#precision-and-height).

Let \(A\) be one of the bases of (3), \(E=\log A\to\infty\).
Suppose \(Q=C_0/D\) is a reduced rational point of level \(n\),
\(D>0\), and for some \(G\mid A\)
\[
          D Z_i(A)\equiv C_0\bmod G,\qquad
        \log\operatorname{ht}(Q)+\log(A/G)=o(E^{1-\zeta}).
\]
Then for every prime \(\ell\) with
\(\log\ell\le E^{1-\zeta}/20\) one has
\[
         \operatorname{ord}_\ell(J(C_0)\cdot U_{i,\ell}-nD^2)
                                            \ge E^{1-\zeta}/20.  \tag{12}
\]
Indeed choose \(h\) as in (3). For \(Z=Z_i(Ah)\), expansion at
\(C_0\) gives \(G^2\mid 3J(C_0)\cdot(DZ-C_0)\). The absolute
value is at most
\[
      O_C\big(\exp(o(E^{1-\zeta})) A^2
                           \exp(-4 E^{1-\zeta}/5)\big)=o(G^2).
\]
Thus \(J(C_0)\cdot Z=nD^2\) exactly. Compatibility and
\(\log h\ge E^{1-\zeta}/20\) prove (12), also for
\(\ell\mid A\).

## Recovery at two scales of prime powers

Use the observation argument of
[One](Dec30SCritOne.md#a-stable-set-of-rational-equations)
with these changes. For \(T\to\infty\) use a prime \(r\) with
\(\log r\le T^{1-\sigma}\). Choose any \(R_1\to\infty\) with
\(R_1\le T^{\eta/d_0}\), and upper scales
\[
                 T,\ TR_1,\ \ldots,\ TR_1^{d_0}.
\]
Take (10)–(11) at each \(s=e\log r\) in this range with
\(e=\lfloor(3/2)^j\rfloor\), using \(t=s\) in the observations.
We allow an adjoined equation in each row of log height \(o(T)\)
valid modulo all primes through \(T^{1+\alpha}\).
Use \(K\) the product of primes through the largest power of
two at most \(T^{1+\alpha}\). Then \(\log K\gg T^{1+\alpha}\).
Any four observations and adjoined equations hold simultaneously
modulo every prime of \(K\) outside a set whose product has log
size
\[
       O(T^{(1+\eta)(1+\alpha-\rho)}\log T)
                      =o((\log K)^{1-\zeta}).                    \tag{13}
\]
This uses \((1+\eta)(1+\alpha-\rho)<1+\alpha-\rho/2\).
The entries have log size \(O(T^{1+\eta})\), also
\(o((\log K)^{1-\zeta})\).
Consequently all the augmented spans project injectively to
normals by the minor argument of One, which uses at most four
equations at a time.

Choose two successive scales \(y,yR_1\) with unchanged total
rank over the \(k\) rows. This is possible since the rank is
at most \(3k\). For observations at
\[
                 L_1=yR_1^{1/3}\le s\le H_1=yR_1^{2/3},          \tag{14}
\]
use the low bases through \(y\), their spaces of normals
\(V_i\), and rational solutions \(Q_i\) of log height \(O(y)\).
The deductions (6)–(7) of One use only (10), the low bases and
\(y=o(s)\), so they give
\[
 \begin{gathered}
     w\cdot Q_i=a,\qquad
     \operatorname{ord}_r(w\cdot(U_{i,r}-Q_i))\ge2s,\qquad
     \operatorname{ord}_r(J(U_{i,r})\cdot Q_i-n)\ge s/4,\\
     \operatorname{ord}_r(N_i\cdot J(U_{i,r}))\ge s/4
 \end{gathered}                                                    \tag{15}
\]
for normals \(N_i\) to \(V_i\) of log height \(O(y)\).

When \(\dim V_i=3\), remove from \(K\) the prime divisors of
the basis determinant and the exceptions of its equations.
The remaining divisor \(G\) satisfies
\(\log(K/G)=o((\log K)^{1-\zeta})\) by (13). At its primes
\(Q_i\) reduces to \(U_{i,\ell}\). Their product forces
\(F(Q_i)=n\), and (12) with \(A=K\) gives
\(\operatorname{ord}_r(J(Q_i)\cdot U_{i,r}-n)\gg s\)
since \(s=O(T^{1+\eta})=o((\log K)^{1-\zeta})\).
Thus the third recovery fact of One and (15) give
\[
                        \operatorname{ord}_r(U_{i,r}-Q_i)\gg s.  \tag{16}
\]

For the first use, take \(r=p\), \(R_1=T^{\eta/d_0}\), and
no adjoined equation. All \(U_{i,p}\) are one point \(U\).
The [first use of One](Dec30SCritOne.md#first-use-at-the-common-prime)
now gives rational points \(P\) of level \(n\) such that
\[
       \operatorname{ord}_p(U-P)\ge E,\qquad E\to\infty,\qquad
                1+\log\operatorname{ht}(P)\ll E^{1-20\sigma}.     \tag{17}
\]
We detail the changes for sparse exponents and the power in
the height estimate. The successive scales \(s\) in (14)
have ratio at most \(3/2+o(1)\), with first scale \(\le2L_1\)
and last \(\ge H_1/2\). At rank one or three use (15) and
the first recovery fact, or (16) respectively. These give
log height \(O(y)\) and \(E\gg L_1\). If all the ranks
appearing in (14) are two, independent orthogonality constraints
from \(N_i,Q_i-Q_j\) also give these estimates, using their
cross product and the first recovery fact. Otherwise there is
one common plane \(V\) and one common restriction of \(w\cdot Q_i\)
on it. With independent consecutive normals at \(s,s'\), the
minor solving for pairings of two low normals loses log
precision at most
\[
                  0.7(s+s')\le(1.75+o(1))s .
\]
From \(2s\) this still leaves \(\gg s\), so use the second
recovery fact with log height \(O(y)\) and \(E\gg L_1\).
When no adjacent normals are independent the first high
direction has log height \(O(L_1)\) and the final observation
gives \(E\gg H_1\) by the first recovery fact. In each case take
\(E\) a fixed positive multiple of the stated lower scale.
The recovery facts use bounded-degree arithmetic, so the
indicated log height upper bounds carry through them. The
ratio of that upper bound to \(E\) is \(O(T^{-\eta/(3d_0)})\).
Since \(E\ll T^{1+\eta}\), this proves (17).

For the second use write \(P=C_0/D\) reduced. If \(D=1\) we
are done. Otherwise take \(r\mid D\). At the common prime \(p\)
choose \(A=p^{2^j}\) with \(E/2<\log A\le E\). Then (17)
allows (12) with \(G=A\) in every row. In particular
\[
          (W,a_0)=(J(C_0),nD^2)
\]
may be adjoined in every row, with its congruence holding at
\(r\) to precision \(\gg E^{1-\zeta}\).
Use \(T=E^{1-5\sigma}\), \(R_1=E^{\sigma/d_0}\), so
\[
    \log r\ll E^{1-20\sigma}\le T^{1-\sigma},\quad
    R_1\le T^{\eta/d_0},\quad
    TR_1^{d_0}=E^{1-4\sigma}=o(E^{1-\zeta}).
\]
For sufficiently large \(E\) the upper bound
\(\log r\le T^{1-\sigma}\) follows even with the implicit
constant. All required prime congruences of the adjoined
equation are available from (12).

Take one observation in (14). The
[second use of One](Dec30SCritOne.md#second-use-at-a-pole)
excludes \(w\) parallel to \(W\), since \(r\mid D\) and
\(W\) has a unit coordinate there. In rank two the same
minor calculation gives precision \(\gg s\) for the second
low equation at \(U_{i,r}\), using \(s=o(E^{1-\zeta})\)
in the pairing with \(W\). Apply the second recovery fact.
In rank three use (16). Thus in either case there is
a rational point \(Q\) of level \(n\) with
\[
   W\cdot Q=a_0,\qquad
   \operatorname{ord}_r(U_{i,r}-Q)\gg s,\qquad
   \log\operatorname{ht}(Q)\ll y=o(s^{1-\zeta}).
\]
The last estimate uses
\(y/s\le E^{-\sigma/(3d_0)}\) and \(s\le E\).
Choose \(A=r^{2^j}\) with \(\log A\asymp s\)
small enough for the approximation and use (12) with \(G=A\).
Here \(\log r=o(s^{1-\zeta})\) by the choice of \(T\).
At the common prime \(p\) we get
\(\operatorname{ord}_p(J(Q)\cdot U-n)\gg s^{1-\zeta}\).
By (17) the same holds with \(P\) in place of \(U\).
The log heights of \(P,Q\) are \(o(s^{1-\zeta})\), so
\(J(Q)\cdot P=n\) exactly. We already have \(J(P)\cdot Q=n\).
These points differ because only \(P\) has a pole at \(r\).
Their joint contacts force an entire rational line on the
surface, contrary to the
[no-line argument](Dec30SCritDensity.md#the-center-and-the-pole).
This completes the proof.

## An unconditional limitation on rational centers

For a **noncube** \(n\), take any fixed \(k\) rows with rational
points \(P_i\) of level \(n\) such that
\(U_{i,\ell}=P_i\) at all but finitely many primes in each row.
Suppose at a fixed prime \(p\) all rows satisfy
\[
                  U_{i,p}\ne P_i,\qquad J(P_i)\cdot U_{i,p}=n.
\]
Then, whether or not \(n\) has an integral representation,
\[
      \max_{m\in\mathcal M(e\log p)}
         \min_i\frac{M_i(p^e m)}{(p^e m)^{4/3}}
                      \ \longrightarrow\ \infty\qquad(e\to\infty).
                                                               \tag{18}
\]
This uses every positive exponent \(e\). There is no individual
height assumption and no required common point at \(p\).

Indeed if the ratio were bounded along a subsequence, apply the
observation proof through (11) at those bases. Its only use of
nonrepresentation was the initial label test (4). For this
application use instead the nonzero vector \(DZ-C_0\) for the
parent label \(Z\), writing \(P_i=C_0/D\). Unless \(Z=P_i\),
all matching first-coordinate primes outside the finite
exceptions divide this vector, giving the same \(O(t)\) count.
The case \(Z=P_i\) is excluded at all large exponents by
\(U_{i,p}\ne P_i\) and the parent residue condition at \(p^e\).
The initial estimate therefore holds unchanged.

For the resulting observation, (11) forces \(w\cdot P_i=a\)
exactly by the prime product and (10). The last pairing of (10)
and the gradient line imply
\(\operatorname{ord}_p(J(U_{i,p})\cdot P_i-n)\ge t/4\)
as in (15). Pass to a fixed row on a subsequence to get
\(J(U_{i,p})\cdot P_i=n\). The two exact contacts give a line
over \(\mathbb Q_p\) through the rational point \(P_i\).
The fifth-power identity in recovery fact 3 of One excludes it
even over this field since \(n\) is a noncube. This proves (18).

This obstruction applies in particular to
[Jet](Dec30SCritJet.md) at the denominator prime and to any
fixed finite list built there from the same center. At all other
bases \(B=r^e\), \(r\ne p\), the bound
\(M(Bm)\ll Bm\sqrt{p^{\nu_p(m)}}\) gives the critical estimate for
every multiplier in (1). Thus the obstruction is concentrated on
a single prime tower for that construction.
