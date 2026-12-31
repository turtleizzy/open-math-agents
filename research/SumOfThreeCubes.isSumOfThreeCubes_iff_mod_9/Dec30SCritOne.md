# One common local point suffices for a finite list

This is a paper consequence of
[PowerBits](Dec30SCritPowerBits.md) and elementary rational
recovery. In particular it inherits the product probability
argument in [Joint](Dec30SCritJoint.md). The combined theorem
has no Lean verification.

**Theorem.** An integer \(n\) is a sum of three signed integer
cubes if and only if there are a fixed finite nonempty list
of rows of level \(n\), constants \(C>0,\ \delta>0\), and
one prime \(p\), satisfying
\[
 \begin{gathered}
       \min_i M_i(q)\le C q^{4/3},
          \qquad M_i(q)\le C q^{2-\delta}\quad\text{for all }i,q,\\
       U_{i,p}=U_{j,p}\qquad\text{for every }i,j.                 \tag{1}
 \end{gathered}
\]
Here \(q\) ranges over positive integers, and we use the
representatives \(Z_i(q)\), their minima \(M_i(q)\) and local
limits \(U_{i,p}\) as in [PowerBits](Dec30SCritPowerBits.md).
The agreement concerns all digits at just one prime. There
are no conditions relating the rows at any other prime.
The agreement can be imposed at any prescribed prime, even
one dividing \(3n\).

The constant row gives the easy direction. For the rest of
the proof assume there is no representation. In particular
\(n\ne0\) and \(n\) is a noncube. We can decrease \(\delta\)
so \(0<\delta\le1\). Put \(D_n=3|n|\), \(k=\#\{\text{rows}\}\).
We first record several quantitative facts, then apply them
at the common prime and at a denominator prime.

## Precision and height

Use logarithmic precision
\[
                    \operatorname{ord}_r(x)=\nu_r(x)\log r
\]
at a prime \(r\), with value \(+\infty\) at zero, and minimum
over entries for vectors. In estimates along sequences with
scale \(s\to\infty\), the prime may vary with \(\log r=o(s)\).
Call a bounded-length tuple of rationals small at \(s\) if
the logarithms of their reduced heights are \(o(s)\).
Every nonzero such rational has absolute logarithmic valuation
\(o(s)\) at every prime, by its numerator and denominator.
Boundedly many arithmetic operations, including divisions by
nonzero elements, preserve smallness. We will use these facts
also with \(O(t)\) in place of \(o(s)\) when \(t=o(s)\).

We use the following three recovery facts for \(U\in\mathbb Z_r^3\)
with \(F(U)=n\). A precision stated as \(\gg s\) always means
a positive constant times \(s\). The assertions hold along
sequences for sufficiently large parameters.

1. Suppose \(v\ne0\) and \(Q\) are small rational vectors and
   \[
       \operatorname{ord}_r(v\times J(U))\gg s,\qquad
       \operatorname{ord}_r(J(U)\cdot Q-n)\gg s .
   \]
   Then there is a small rational point \(P\) of level \(n\)
   with \(\operatorname{ord}_r(U-P)\gg s\).

   Indeed, with \(a=v\cdot Q\) we have \(aU_i^2=n v_i\)
   up to precision \(\gg s\), by the two displayed tests.
   In particular \(a\ne0\), by a nonzero coordinate of \(v\).
   Put \(b_i=n v_i/a\). The sign product
   \[
          \prod_{\sigma\in\{\pm1\}^3}
                         (n-\textstyle\sum_i\sigma_i\sqrt{b_i}^{\,3})
   \]
   is a rational polynomial expression in the \(b_i,n\).
   It has precision \(\gg s\) at zero by substitution of
   \(U_i^2\) for the \(b_i\), and hence vanishes exactly.
   The [rank-one argument of Sparse](Dec30SCritSparse.md#recovering-one-rational-point-from-bounded-data)
   gives a unique triple \(P_i^2=b_i,\ F(P)=n\) and it is
   rational. Indeed a sign ambiguity on nonzero entries
   would force two cubes to cancel and the remaining entry's
   rational square to have cube \(n^2\), making \(n\) a cube.
   Galois conjugation preserves the unique triple.
   Its height is small by its squares. At \(r\) each \(U_i\)
   is close to a choice of sign of \(P_i\), by factoring the
   difference of the squares. The precision loses at most
   a factor of two. This choice of signs must preserve the
   level exactly by smallness, so it gives \(P\).

2. Suppose there are two independent small rational normals
   \(w_1,w_2\), two small rational scalars \(a_1,a_2\), and
   \[
      \operatorname{ord}_r(w_j\cdot U-a_j)\gg s,\qquad
      \operatorname{ord}_r((w_1\times w_2)\cdot J(U))\gg s .
   \]
   Then there is a small rational point \(P\) of level \(n\)
   on **both** exact planes, with
   \(\operatorname{ord}_r(U-P)\gg s\).

   Parametrize their intersection as \(Z(t)=B+tV\) with one
   coordinate equal to \(t\) using any nonzero minor. At the
   corresponding coordinate \(t_0\) of \(U\) we have
   \(\operatorname{ord}_r(Z(t_0)-U)\gg s\) by solving the
   two equations. For \(f(t)=F(Z(t))-n\) both \(f(t_0)\)
   and \(f'(t_0)\) have precision \(\gg s\) at zero.
   This polynomial is nonzero by
   [the no-line argument](Dec30SCritDensity.md#the-center-and-the-pole)
   and cannot be a nonzero constant. Its resultant with its
   derivative is small and vanishes exactly, by the determinant
   identity expressing the resultant as a polynomial combination
   at \(t_0\). Thus it has a unique repeated root \(t_*\),
   rational since the degree is at most three. The root is
   small by the rational root test after clearing denominators.
   The gcd of \(f,f'\) is a power of \(t-t_*\) of degree at
   most two. Its Bézout coefficients are small by the Euclidean
   algorithm of bounded degree. Hence
   \(\operatorname{ord}_r(t_0-t_*)\gg s\), proving the assertion.

3. Suppose \(P=A/D\) is a small rational point of level \(n\),
   written reduced with \(D>0\), and
   \[
       \operatorname{ord}_r(J(P)\cdot U-n)\gg s,\qquad
       \operatorname{ord}_r(J(U)\cdot P-n)\gg s .
   \]
   Then \(\operatorname{ord}_r(U-P)\gg s\).
   Indeed the [fifth-power identity](Dec29BlockCoefficient.lean)
   applied modulo powers of \(r\) of logarithmic size
   \(\gg s\) gives this precision at zero for
   \[
       F(A)(F(A)-A_{i+1}^3)(F(A)-A_{i+2}^3)(A_i-DU_i)^5
   \]
   at each cyclic index. To apply the identity one may use
   integral representatives of \(U\) to those powers.
   For \(V=A-DU\), the level equations and the two contacts
   imply \(J(A)\cdot V\equiv J(V)\cdot A\equiv F(V)\equiv0\)
   by expansion at this precision. These are the three
   hypotheses of the coordinate identity with multiplier one.
   The initial three factors are nonzero by the noncube
   hypothesis, and small. The assertion follows.

## Amplifying congruence with a rational point

Suppose in one row \(i\) we have a reduced rational point
\(P=A/D\) of level \(n\), small at scale \(E\to\infty\),
and an integer \(G\) with \(\log G\ge E\) such that
\[
                     D Z_i(G)\equiv A\pmod G.
\]
For every \(h\le\exp(\delta E/10)\) we have
\[
                     J(A)\cdot Z_i(h)\equiv nD^2\pmod h.           \tag{2}
\]
In fact take \(Z=Z_i(Gh)\). Expansion gives
\(G^2\mid3J(A)\cdot(DZ-A)\), using the level congruence at
\(Gh\). Its absolute value is
\[
                  O_C(e^{o(E)}(Gh)^{2-\delta})=o(G^2).
\]
Thus \(J(A)\cdot Z=nD^2\), and reduce modulo \(h\).
This works without coprimality of \(G,h\).
In particular an approximation
\(\operatorname{ord}_r(U_{i,r}-P)\gg s\) with \(P\) small
at \(s\) and \(\log r=o(s)\) gives (2) for every
\(h\le e^{c_1s}\) with some fixed \(c_1>0\).
Take \(G\) a suitable power of \(r\). In this application
\(r\nmid D\), since \(U_{i,r}\) is integral locally.

## A stable set of rational equations

We specify an observation procedure used twice below.
Let \(T\to\infty\) and take any prime \(r\), possibly varying
with \(\log r=o(T)\). For every positive exponent \(e\) in
\[
                   T\le s=e\log r\le T^{4k+3}
\]
apply [PowerBits, (7)](Dec30SCritPowerBits.md#eliminating-a-row-by-a-single-multiplier)
with parameter \(s\), \(B=r^e\), \(\tau=1/100\).
Choose one resulting row \(i\) and observation at each exponent.
Writing \(w=D_n v\) and \(a\) for the scalar, we have
\[
 \begin{gathered}
     0<\|w\|\le e^{0.7s},\qquad |a|\le e^{3s},\\
       w\cdot Z_i(h)\equiv a\bmod h
                                  \quad(1\le h\le e^{cs}),        \tag{3}\\
       w\in L_i(r^e),\qquad
          \operatorname{ord}_r(w\cdot U_{i,r}-a)\ge2s             \tag{4}
 \end{gathered}
\]
with \(c=10^{-8k}/100\).
For (4), \(a\) is the residue of \(D_n v\cdot Z_i(q)\)
modulo \(q^2\) with \(r^e\mid q\), by the choice in the
elimination proof. Taylor expansion at \(U_{i,r}\), or
(3) of [Cross](Dec30SCritCross.md#basic-comparisons) on
higher powers and passage to the limit, gives (4).

In either use we may adjoin a known integral equation in each
row, of log height \(o(T)\) and valid modulo every
\(h\le e^{cT}\). Consider the cumulative spans in each row
of the augmented vectors \((w,a)\) over \(\mathbb Q\), including
any adjoined equation. The projection to normals is injective
throughout. Indeed if a maximal set of independent normals
failed to give a compatible equation for another pair, a
nonzero augmented minor witnessing this has log size
\(O(T^{4k+3})\). The congruences force it to vanish modulo all
primes up to \(e^{cT}\), of product with logarithm
\(\gg e^{cT}\), impossible. This uses only the elementary
dyadic count of [BAInert](Dec30BAInert.md#dyadic-intervals).

At the successive upper scales \(T,T^2,\ldots,T^{4k+3}\)
the sum of these dimensions is nondecreasing and at most \(3k\).
Choose two consecutive upper scales \(t,tT\) for which the sum
is unchanged. In each row the span of all equations through
\(tT\) therefore has a basis chosen at scales \(\le t\).
Call this the low basis of that row. Its entries have log
sizes \(O(t)\). Consider the high observations
\[
                 L=tT^{1/3}\le s=e\log r\le H=tT^{2/3}.           \tag{5}
\]
There are consecutive exponents throughout this interval since
\(\log r=o(T)\). For every row appearing here let
\(V_i\subset\mathbb Q^3\) be its nonzero space of normals and
choose \(Q_i\in\mathbb Q^3\) solving its low basis equations.
By a nonzero minor we may take \(Q_i\) of log height \(O(t)\).
Define \(U=U_{i,r}\) in a high observation of this row.
We then have
\[
       w\cdot Q_i=a,\quad
       \operatorname{ord}_r(w\cdot(U-Q_i))\ge 2s,\qquad
       \operatorname{ord}_r(J(U)\cdot Q_i-n)\ge s/4 .              \tag{6}
\]
For the last assertion write
\(w\equiv m P_{i,r}\bmod r^e\) with \(P_{i,r}\) the primitive
local gradient. Since the common power in \(m,r^e\) divides all
entries of the nonzero \(w\),
\(\operatorname{ord}_r(m)\le0.7s\).
Substitute into the preceding pairing, allowing \(O(t)=o(s)\)
for denominators, and use \(J(U)\cdot U=n\).
The same reasoning gives
\[
              \operatorname{ord}_r(N_i\cdot J(U))\ge s/4          \tag{7}
\]
for any rational normal \(N_i\) to \(V_i\) of log height \(O(t)\).

If this row has rank three, its \(Q_i\) has level \(n\)
and in fact
\[
                          \operatorname{ord}_r(U-Q_i)\gg s.      \tag{8}
\]
To see this, at all primes up to \(e^{cT}\) away from a nonzero
low-basis determinant, \(Q_i\) reduces to the local point
by (3) and the adjoined congruence if present. The log size
lost by the determinant is \(O(t)\). Thus the prime product
forces \(F(Q_i)=n\) exactly. It also gives a \(G\) supported
on these primes as in (2), with \(\log G\gg e^{cT}\).
Use (2), including at powers of \(r\) of log size \(\gg s\).
Together with (6) this gives (8) by recovery fact 3.

## First use at the common prime

Take \(r=p\) and no adjoined equation. Now \(U=U_{i,p}\)
is independent of the row. We claim there exist rational points
\(P\) of level \(n\) approximating \(U\) with
\[
    \operatorname{ord}_p(U-P)\ge E,\qquad
         E\to\infty,\qquad \log\operatorname{ht}(P)=o(E).          \tag{9}
\]
All statements along sequences can use subsequences, of which
only one is needed for (9).

If any row appearing in (5) has rank three, use (8).
If one has rank one, its high observation is parallel to its
low basis normal \(v_0\). Since \(w\equiv m P_{i,p}\bmod p^e\)
and \(\operatorname{ord}_p(m)\le0.7s\),
\(\operatorname{ord}_p(v_0\times J(U))\ge s/4\), by taking
the cross product with \(v_0\). Apply (6) and recovery fact 1
with \(Q_i\).

It remains to treat the case in which every row appearing in
(5) has rank two. For each choose a nonzero integral normal
\(N_i\) of its plane \(V_i\) of log height \(O(t)\).
Equations (6)–(7) imply that \(J(U)\) annihilates every
\(N_i\) and every \(Q_i-Q_j\) to precision at least \(L/4\).
If two of these vectors are independent, their cross product
\(v_0\ne0\) is parallel to \(J(U)\) to this precision up to
\(O(t)\), by the vector triple product. Recovery fact 1 with
any of the \(Q_i\) again applies, at scale \(L\).

Otherwise all the \(V_i\) are the same plane \(V\), and
\(Q_i-Q_j\) is perpendicular to it. Write \(Q\) for any one
of the \(Q_i\). The high observations in all the rows satisfy
\[
          w_e\in V,\qquad
              \operatorname{ord}_p(w_e\cdot(U-Q))\ge2e\log p .    \tag{10}
\]
If two consecutively chosen \(w_e,w_{e+1}\) are independent,
then every low basis normal in \(V\) pairs with \(U-Q\)
to precision \(\gg s\), \(s=e\log p\). Indeed solve in those
two vectors by a nonzero minor. The denominator has log size
at most \(1.4s+o(s)\), the numerators are integral for integral
low normals, and (10) supplies precision \(2s\).
Use two independent low normals with their pairings at \(Q\)
and (7) to apply recovery fact 2.

If no such adjacent pair exists, the entire interval (5)
uses one rational direction. Take \(v_0\) the first such
vector, of log height \(O(L)=o(H)\).
At the final observation \(w_e\), with \(s=H-o(H)\),
take the cross product with \(v_0\) just as in rank one.
This gives alignment to precision \(\gg H\), and (6) gives
the other test of recovery fact 1. This proves (9) in all
cases. No stabilization to one fixed rational approximation
is required.

## Second use at a pole

Write a point from (9) as \(P=A/D\) in reduced form.
If \(D=1\) there is already a representation. Otherwise
choose any prime \(r\mid D\), which differs from \(p\).
By (2) applied to **each** row using the common local point
in (9), the equation
\[
                    W\cdot Z_i(h)\equiv a_0\bmod h,\qquad
                   W=J(A),\quad a_0=nD^2                         \tag{11}
\]
holds simultaneously for \(h\le e^{c_2 E}\) with a fixed
\(c_2>0\). In particular for every row
\(\operatorname{ord}_r(W\cdot U_{i,r}-a_0)\ge c_2 E-o(E)\).

Choose \(T,R\to\infty\) with \(R\le T\) so that
\[
      1+\log\operatorname{ht}(P)=o(T),\qquad TR^{4k+2}=o(E).
                                                                    \tag{12}
\]
Take, for example, \(H_0=1+\log\operatorname{ht}(P)\),
\(T=\sqrt{E H_0}\), and \(R=\min(T,(E/T)^{1/(8k+6)})\).
Use the observation procedure with the upper scales \(T^j\)
replaced by \(T R^{j-1}\). Thus \(tT\) becomes \(tR\),
and \(L,H\) become \(tR^{1/3},tR^{2/3}\) respectively.
All the arguments require just the divergent ratios and
an upper scale at most \(T^{4k+3}\), both guaranteed here.
We have \(\log r=o(T)\), and (11) is valid on all required
moduli. Adjoin \((W,a_0)\) to the equation list of every row.

Take any high observation in any appearing row \(i\) and
write \(U'=U_{i,r}\). Its \(w\) cannot be parallel to \(W\).
Otherwise \(J(U')\) is parallel to \(W\) to precision at least
\(s/4\) by the cross-product argument from rank one.
Some entry of \(W\) is a unit at the pole. Thus
\(J(U')\equiv zW\) to that precision with \(z\in\mathbb Z_r\).
Pair with \(U'\) and use (11). We would have
\(n(1-zD^2)\) of precision at least \(s/4\), impossible since
\(r\mid D\) and \(n\ne0\). This excludes rank one.

In rank three, (8) gives a small rational point \(Q\) of
level \(n\) with \(\operatorname{ord}_r(U'-Q)\gg s\),
lying on \(W\cdot Q=a_0\). In rank two choose another low
equation \(N\cdot Z=a'\) with \(N,W\) independent.
Write \(w=xW+yN\) and \(a=xa_0+ya'\).
Here \(y\ne0\), and
\[
             \operatorname{ord}_r(x)\ge-O(t),\qquad
             \operatorname{ord}_r(y)\le0.7s+O(t)
\]
by the two-by-two minors with the nonzero numerator of \(y\).
By (4), (11) and \(s=o(E)\), we get
\(\operatorname{ord}_r(N\cdot U'-a')\gg s\).
Use (7) with \(W\times N\) and then recovery fact 2.
Thus also in rank two we obtain a small rational point \(Q\)
of level \(n\) with \(\operatorname{ord}_r(U'-Q)\gg s\)
on \(W\cdot Q=a_0\).

Use (2) once more in this row, now with \(Q\) and a large
power of \(r\). At powers of the common prime \(p\) it gives
\(\operatorname{ord}_p(J(Q)\cdot U_{i,p}-n)\gg s\).
By (9), \(s=o(E)\) and smallness of \(Q\) at \(s\),
this forces \(J(Q)\cdot P=n\) over the rationals.
But \(W\cdot Q=a_0\) gives \(J(P)\cdot Q=n\).
The points differ, since \(P\) has a pole at \(r\) and
\(Q\) is integral there. The two contacts put the entire
line through them in the cubic, impossible for a noncube
by the no-line argument. This proves the theorem.
