# Sharp additive defect with a small third coordinate

Fix a signed integer \(n\) which is not a cube, so \(|n|\ge2\).
Consider integral rows
\[
        Y^3-n=d\,Q(X,Z),\qquad Q(X,Z)=X^2-XZ+Z^2,\qquad
                       \Delta=X+Z-d.                                \tag{1}
\]
An exact return \(\Delta=0\) gives the three cubes \(Y,-X,-Z\).
Set
\[
    \lambda=(3+\sqrt5)/2,\qquad
    \gamma=(\lambda-1)/\sqrt5,\qquad
    \theta=1/(2\lambda-1)=\sqrt5-2.
\]

**Theorem.** Along every sequence of rows with
\(|Y|\to\infty,\ |Z|=o(|Y|^{2/3})\),
\[
             \liminf \frac{|\Delta|}{|Y|^\theta}
                        \ \ge\ 3\left(\frac3{|n|^{2\gamma}}\right)^\theta.
                                                                         \tag{2}
\]
There is a sequence in this sector attaining equality as a limit.
On the constructed rows \(d/Y\to1\) and
\(|Z|=|Y|^{(\sqrt5-1)/2+o(1)}\). The defect is nonzero and the
estimate applies to inadmissible \(n\) too.

The [one-flex construction](Dec29ICN.md) already gives the exchange,
divisibility by three, sharp exponent on the slice \(X-Y=\Delta/3\),
and a stronger restriction on possible repairs. Under our notation
its coordinates \(X,Y,z,d\) are \(-X,-Z,Y,-d\). The additional
conclusions here are the reduction from the entire sector to that
slice whenever the defect could threaten (2), and the exact
multiplicative constants in (2) and (5). The independent verification
below uses finite-state injectivity. For restrictions on varying
the output using a fixed rational or algebraic rule, see the
[common-divisor](Dec29ICNGCD.md) and [Runge](Dec29ICNRunge.md)
arguments.

The [marked approximation](Dec28Marked.md) achieves arbitrary
relative accuracy with congruence control in a different regime
\(Y/d\to\infty\). Here the absolute error is a specified power and
the third coordinate is small. This restriction leaves out the
main region of the three-cubes problem.

## Reduction to a cubic with a nodal boundary

Use the identity
\[
   W^3-(W-a-u)Q(W+a,a-u)=a^3+u^3+3auW .                              \tag{3}
\]
On a subsequence with \(|\Delta|=O(|Y|^\theta)\), set
\[
          a=\Delta/3,\quad u=a-Z,\quad W=X-a .
\]
We have \(d=W-a-u\). Since \(a=O(|Y|^\theta)\) and
\(u=o(|Y|^{2/3})\), the equation and (3) force \(W=O(|Y|)\).
Indeed if \(|W|/|Y|\) were unbounded, division by \(W^3\) along a
subsequence tending to infinity in that ratio gives a contradiction.
Then
\[
             W^3-Y^3=a^3+u^3+3auW-n=o(|Y|^2)
\]
since \(\theta+2/3<1\). As \(W^2+WY+Y^2\ge3Y^2/4\) and
\(3(W-Y)\) is integral, we get \(W=Y\) eventually. Thus \(a,u\)
are integers with
\[
                      n=a^3+u^3+3auY.                               \tag{4}
\]
Neither \(a\) nor \(u\) is zero, and both tend in absolute value to
infinity. For example bounded \(a\) forces bounded \(u\) by
\(u\mid n-a^3\ne0\), and then \(Y\) is bounded.

Our main estimate on (4) is
\[
                \limsup_{|a|\to\infty}\frac{|u|}{|a|^\lambda}
                               = |n|^\gamma .                        \tag{5}
\]
This limsup ranges over integral solutions. The upper bound also
holds with \(3Y\) replaced by any integer. Conversely the construction
attains the limit in (5) with \((a,u)=(au,n)=1\) and \(Y\) integral.

From the upper bound,
\[
  3|Y|\le \frac{|u|^2}{|a|}+\frac{|a|^2}{|u|}+\frac{|n|}{|au|}
          \le (|n|^{2\gamma}+o(1))|a|^{2\lambda-1}.
\]
This proves (2), since bounded ratios suffice for a finite liminf.
Along the sequence attaining (5), the first term gives the asymptotic
equality \(3|Y|\sim |n|^{2\gamma}|a|^{2\lambda-1}\). Take
\(X=Y+a,\ Z=a-u,\ d=Y-a-u\) in (3) to obtain the sharp construction
and the assertions about \(d,Z\).

The method concerns Mordell–Schinzel surfaces \(xyz=f(x)+g(y)+c\).
For prior results on the congruence modulo \(xy\), see
[Schinzel, Theorem 4 and Lemma 14](https://www.impan.pl/shop/publication/transaction/download/product/83755).
For the cubic case and periodic congruences on orbits, see
[Kollár–Li, Theorem 3 and §§7–9](https://www.impan.pl/shop/publication/transaction/download/product/116625).
[De Saint Germain–Zhang, Proposition 5.17](https://arxiv.org/pdf/2611.03036#page=28)
obtain an irrational logarithmic growth ratio for positive coefficients.
Below we keep the varying coefficients in the recurrences, obtain
the multiplicative constant and upper bound on **all** rows of (4)
for signed \(n\), and impose the factor of three.

## The integral recurrence

Write \(c_0=c_1=n\) and
\[
      c_{i-1} c_{i+1}=-c_i^3,\qquad r_i=c_i/c_{i-1}
                             \quad (i\ge1).
\]
These are nonzero integers, since \(r_1=1\),
\(r_{i+1}=-r_i c_i,\ c_{i+1}=r_{i+1} c_i\).
Writing \(|c_i|=|n|^{e_i}\) gives
\[
       e_0=e_1=1,\qquad e_{i+1}=3e_i-e_{i-1},\qquad
            \lim_{i\to\infty}\lambda^{1-i} e_i=\gamma.              \tag{6}
\]
In fact \(e_i=F_i-F_{i-1}\) for \(i\ge1\), with
\(F_i=(\lambda^i-\lambda^{-i})/\sqrt5\).
Modulo three the exponents repeat \(1,1,-1,-1\), so none of the
\(c_i\) is a cube. Indeed a prime valuation of \(n\) not divisible
by three remains nonzero modulo three.

Start with a solution of (4), or one with \(3Y\) replaced by an
arbitrary integer. At index \(i=1\) put \(x_0=u,\ x_1=a,\ L_1=-3Y\).
The state at index \(i\) satisfies
\[
             r_i x_{i-1}^3+x_i^3-c_i=L_i x_{i-1}x_i .
\]
Advance it by
\[
   x_{i+1}=L_i x_i-r_i x_{i-1}^2,\qquad
               L_{i+1}=L_i x_{i+1}-r_i x_{i-1}x_i^2 .
\]
Expansion gives the same relation at the next index, as well as
\[
                   x_{i-1} x_{i+1}=x_i^3-c_i.                       \tag{7}
\]
Thus (7) continues integrally even when the original \(a,u\) are
not coprime. Every \(x_i\) is nonzero by the noncube property.

## The upper bound on every solution

Put \(s_i=\log|x_i|\ge0\), \(D_i=s_{i-1}-\lambda s_i\).
Then (7) gives
\[
           D_i=\lambda^{-1}D_{i+1}+b_i,\qquad
                b_i=\log|1-c_i/x_i^3|.                              \tag{8}
\]
At the first \(j\ge1\) with \(|x_j|^3<|c_j|\), if there is one,
\[
                      D_j\le\log(2|c_j|),
\]
since \(|x_{j+1}|\ge1\). Up to, but excluding, that index,
\(b_i\le\log 2\). Thus
\[
              D_1\le \sum_{1\le i<j}\lambda^{1-i}\max(b_i,0)
                      +\lambda^{1-j}\log(2|c_j|).                   \tag{9}
\]
If there is no such index, the infinite sum alone is an upper bound.
Indeed otherwise (8) gives \(D_i\ge\epsilon\lambda^{i-1}\) for
some \(\epsilon>0\) and all \(i\), impossible since then the
nonnegative \(s_i\) would decrease by at least \(\epsilon\) per step.

As \(|a|\to\infty\), every \(|x_i|\) with fixed \(i\ge1\) goes
to infinity, by \(|x_{i-1}|\le|x_i|^3+|c_i|\) and induction.
Consequently the first index \(j\), if present, tends to infinity.
The sum in (9) tends uniformly to zero, by truncating the geometric
bound and using \(b_i\to0\) at each fixed index. The remaining term
is at most \(\gamma\log|n|+o(1)\) by (6).
This proves the upper bound in (5).

## Reversing (7)

Choose \(k\) arbitrarily large and prescribe \(x_k,x_{k+1}\)
independently in \(\{1,-1\}\). Run (7) backwards to \(x_0\).
This gives nonzero integers, each prime to \(n\), with consecutive
entries coprime. To see the inductive step, suppose \(x_i,x_{i+1}\)
are coprime and prime to \(n\), with
\[
       x_{i+1}\mid x_i^3-c_i,\qquad x_i\mid x_{i+1}^3-c_{i+1}.
\]
Then \(x_{i-1}=(x_i^3-c_i)/x_{i+1}\) is integral, prime to \(n\)
and prime to \(x_i\). Furthermore,
\[
   x_{i-1}^3 x_{i+1}^3\equiv -c_i^3
              \equiv c_{i-1} x_{i+1}^3 \pmod {x_i}.
\]
Cancellation gives \(x_i\mid x_{i-1}^3-c_{i-1}\), completing
the induction. In particular
\[
                L_1=(x_0^3+x_1^3-n)/(x_0 x_1)
\]
is integral. The integral recurrence above now reproduces the
chosen chain from \(x_0,x_1,L_1\) by uniqueness in (7).

### Ensuring \(3\mid L_1\)

When \(3\nmid n\) the recurrence on the five entries
\((x,y,L,r,c)=(x_{i-1},x_i,L_i,r_i,c_i)\) is invertible modulo
three on states with \(r c\ne0\) in \(\mathbb F_3\). More precisely,
from the next state \((y,z,L',r',c')\), satisfying the state relation,
one recovers the original state by
\[
        c=c'/r',\qquad r=-r'/c,\qquad
        x=(L'y-z^2)/r',\qquad L=(y^2z-L'x)/c .
\]
These identities follow by expansion of the recurrence on the
original state. Injectivity on the finite set of states satisfying
the relation suffices.

Choose \(\alpha\in\{1,-1\}\) congruent to \(-n\bmod3\).
The state \((\alpha,\alpha,0,1,n)\) satisfies the relation modulo
three, so it comes back after some positive number of steps.
Take \(k\) any positive multiple of this period and prescribe
\(x_k=x_{k+1}=\alpha\). The final state at index \(k+1\) of the
constructed chain agrees with the periodic state modulo three.
Indeed \(r_{k+1},c_{k+1}\) depend only on the initial \(1,n\),
and \(L_{k+1}\) is forced by the relation because both final entries
are units. Invertibility then gives \(L_1\equiv0\bmod3\).
One may use multiples of 24 in both unit cases, by the finite
iteration check.

For \(3\mid n\), all \(x_i\) are units modulo three and all
\(c_i\equiv0\bmod3\). Modulo three the recurrence is
\(x_{i+1}=x_i x_{i-1}\), invertible and of period dividing three.
For \(k\) a multiple of three, prescribe \(x_k=1,\ x_{k+1}=-1\).
Then \(x_0\equiv1,\ x_1\equiv-1\bmod3\), so again \(3\mid L_1\).
This proves that (4) holds with \(u=x_0,\ a=x_1,\ Y=-L_1/3\)
and all variables integral.

### Attaining the constant

Let \(M=|c_k|\). Then \(|x_{k-1}|=M+O(1)\). For large \(k\)
the absolute values increase strictly going back from there.
Indeed if \(|x_i|\ge M-1,\ |x_{i+1}|\le|x_i|\), then
\[
        |x_{i-1}|\ge(|x_i|^3-M)/|x_i|\ge|x_i|^2/2 .
\]
Thus \(|a|\to\infty\), and \(|b_i|\ll M^{-2}\) uniformly in
\(1\le i<k\) in (8). Since \(s_k=0\), (8) yields
\[
      D_1=\lambda^{1-k}D_k+O(M^{-2})
          =\lambda^{1-k}(\log M+O(1/M))+O(M^{-2}).
\]
By (6) this tends to \(\gamma\log|n|\). This proves (5).

The constructed points are Zariski dense on (4). Indeed the ratio
\(\log|u|/\log|a|\to\lambda\) is irrational, so in any nonzero
polynomial in \(a,u\) a unique monomial eventually dominates.
Projection to \(a,u\) is an isomorphism onto the corresponding
open set on \(au\ne0\), dense since (4) is irreducible. In particular
the obstruction to returning exactly in (1) persists on a
Zariski-dense family of the auxiliary cubic.

## Why a different orientation of the norm fails here

Keep \(Y,d,Q(X,Z)\) fixed and allow any new integers \(X',Z'\)
with the same \(Q\). A return \(X'+Z'=d\) requires
\[
     (X'-Z')^2=\frac{4Q-d^2}{3}=(Y+a+u)^2-4au                      \tag{10}
\]
on (4). On the sharp sequence, \(|au|=o(|Y|)\) since
\(\lambda>2\). Thus the last expression differs nontrivially from
a square by less than the distance to the adjacent squares.
This rules out a return even on allowing every orientation at once.
It leaves open other divisors of the same residual and the
unrestricted question.

## Formal verification

The `Dec29FXRec` modules, after `Dec29FXCriticalPairs`, are
`Base`, `Back`, `Growth`, `Reduce`, `Orbit`, `Signs`, `Estimate`,
`Sector`, `ReduceSector`, in this order. The namespace is
`ThreeCubesResearch.FX.Rec`. The modules check the integral exchange,
backward integrality, existence of arbitrarily long orbits with the
required sign pair and divisibility by three, and quantitative finite
bounds as follows.

* `large_cubic` constructs (4) for each \(|n|>1\), with
  \(\gcd(n,a)=\gcd(n,u)=1,\ |a|^5\le|u|^2\) and \(|a|\) at least
  any prescribed integer. The argument uses finite-state repetition
  in place of the explicit periods.
* `small_coordinate` constructs, for every \(|n|>1\) and every
  positive integer \(H\), a row of (1) with
  \[
    |Y|>H,\qquad |\Delta|>H,\qquad |\Delta|^4\le486|Y|,
    \qquad H |Z|^3 < |Y|^2,\qquad H |Y-d|<|Y|.
  \]
  At the same \(Y,d\) and norm, no orientation gives a return.
* `reduce_sector` gives the exact reduction of (1) to (4) whenever
  \[
   |27n|+|A^3|+|U^3|+|9AUY|+|3AU|<6Y^2,
         \qquad A=\Delta,\quad U=\Delta-3Z .
  \]
  This condition holds eventually on the subsequences used for (2).
  The proof uses (3) with \(V=3W\), moving the term in \(AU(3Y-V)\)
  to the left before estimating the quadratic factor.

The sharp irrational exponents, asymptotic constants, and density
argument are proved in the text. They are outside the Lean statements.
The listed finite theorems print only `propext`, `Classical.choice`,
and `Quot.sound` as axioms.
