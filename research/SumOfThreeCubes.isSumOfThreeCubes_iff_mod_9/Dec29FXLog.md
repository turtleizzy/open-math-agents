# The exact logarithmic exponent at typical tangent parameters

Use the notation of [Moving](Dec29FXMoving.md) and
[Cluster](Dec29FXCluster.md). A row \(T(q)\) for \(U\) means
\(T(q)\equiv U\bmod q,\ F(T(q))\equiv n\bmod q^2\).
At each \(q\), let \(M_q(U)\) be the minimum maximum norm of such
an integer representative.

**Theorem.** For the [finite-prime construction](Dec29Seven.md)
with \(r_0\ge1\) distinct primes of the denominator, almost surely
\[
  \limsup_{q\to\infty}
  \frac{\log(1+M_q(U))-\frac75\log q}{\log\log q}
                        =\frac{2r_0}{5}.                             \tag{1}
\]
For the [positive-density construction](Dec29FXMoving.md) the same
limsup is almost surely \(+\infty\), even when the departure
exponents are chosen to give the arbitrarily slowly growing upper
bound of Cluster. In both cases the limsup is a property of the
specified class of local data. In particular it makes no assertion
that every possible \(U\) at the same level has large representatives.

The upper bound in (1) is [Cluster, (1)](Dec29FXCluster.md).
We prove that any fixed finite subset \(E\) of the variable primes
of size \(r\ge1\) gives a lower bound \(2r/5\) on the limsup.
For the second construction we then take a countable sequence
of subsets of increasing size. Throughout the proof constants may
depend on \(E\). A factor \(N^{o(1)}\) is uniform over the indicated
ranges with \(E\) fixed.

## The local phase

Write \(P=A/D_0\) and \(M\) for the three-row matrix of Moving.
For the finite-prime version use the same notation with \(h_p=0\)
for every variable prime. In either case set
\[
 D=\prod_{p\in E}p^{h_p}.
\]
Choose a fixed integer \(t_*\) representing at each \(p\in E\)
the residue of \(t_0\bmod p^{h_p}\), with \(t_0\) as in Moving.
Use a local parameter \(s=(t-t_*)/D\). Then \(f(s)=D g(t_*+Ds)\)
has integral Taylor coefficients about each allowed point.
Its derivative is an isometry on the allowed set and \(f''\)
is a unit. At each \(p\) the parameter \(s\) is uniform in a
union of nonempty residue classes modulo \(p\). These facts follow
from the corresponding claims for \(\xi\) in Moving since the
parameters differ by a translation. With \(a=[e,U_p]\),
\[
 M J(U_p)=a(1,t_*+D s,f(s)/D)^{\mathsf t},\qquad v_p(a)=h_p .       \tag{2}
\]

Write \(R(s)=D_0 U_p-A\) and
\[
        (\alpha(s),\beta(s),0)^{\mathsf t}
                      =\operatorname{adj}(M)^{\mathsf t}R(s).
\]
The last coordinate vanishes by the fixed plane
\([U_p,P]=n\), since the last column of \(\operatorname{adj}(M)\)
is \(X^2 Z J(A)\). Define
\[
                  H(s)=\alpha(s)+(t_*+Ds)\beta(s).
\]
In dot products we identify row and column vectors. All these
functions have integral Taylor coefficients. By (2) and the
constant level, \(\alpha'+(t_*+Ds)\beta'=0\), so
\[
                      H'(s)=D\beta(s).
\]
Furthermore \(v_p(H''(s))=v_p(D_0D^2)\). Indeed, in the original
parameter \(t\), the derivative \(dU_p/dt\) is primitive. At the
primes of \(D_0\) this follows by differentiating the identity
\(t=[u,U_p]/[e,U_p]\) with unit denominator. At the other primes
it follows from the simple zero of the radial parameter \(r\)
and the unit derivative of the parameter change in (2) of Moving.
Since \(M\) is invertible locally, the vector
\(\operatorname{adj}(M)^{\mathsf t} dU_p/dt\) is primitive.
Its last entry is zero and its first is minus \(t\) times the
second. This proves the valuation formula. In particular the
quadratic Taylor coefficient of \(H\) has a fixed finite
valuation at each prime of \(E\), since these primes are at
least five.

## A short planar pair

Fix \(0<\alpha_0<r/2\) and \(0<\delta<1/10\).
For a large integer \(A_0\) take
\[
 \mathcal N=\left\{N=\prod_{p\in E}p^{a_p}:
                 A_0\le a_p<2A_0\right\},\qquad
 B=N^2,\quad Y=N A_0^{-\alpha_0},\quad
 U_*=\sqrt{B/Y},\quad K=2B/U_* .
\]
Thus \(K=2U_* Y\) and \(\log N\asymp_E A_0\).
Call \(N\) successful if some relatively prime integers \(m,j\)
satisfy
\[
       1\le m\le Y,\quad |j|\le Y,\quad (m,N)=1,\qquad
                       j\equiv m s\bmod N^2 .                       \tag{3}
\]
At most one pair is possible for large \(A_0\), since
\(2Y^2<N^2\).

Condition on any fixed allowed residue classes for \(s\) at
each prime of \(E\), of precision at least one digit and
independent of \(A_0\). For all sufficiently large \(A_0\),
the probability of success is comparable to
\(Y^2/N^2=A_0^{-2\alpha_0}\), with constants independent of the
fixed classes. To see this, let \(J_0\) be the product of their
moduli, and \(s_0\) the combined residue. Before the coprimality
of \(m,j\) the number with \(j\equiv m s_0\bmod J_0,\ (m,N)=1\)
is
\[
       \frac{2Y^2}{J_0}\prod_{p\in E}(1-1/p)+O_{J_0}(Y+1).
\]
Möbius inversion over common divisors prime to \(J_0\) multiplies
the leading term by \(\prod_{p\notin E}(1-p^{-2})\) with error
\(O_{J_0}(Y\log(2Y))\). Each surviving pair corresponds to a
distinct allowed residue of conditional probability \(J_0/N^2\).

If \(N\le N'\) in \(\mathcal N\), condition additionally on a
successful residue at \(N\) with pair \(m,j\). Write
\(Q=(N,N')^2,\ Y'=N'A_0^{-\alpha_0}\). A pair \(m',j'\) at
\(N'\) must satisfy \(Q\mid m j'-j m'\). The zero determinant
gives at most one primitive pair. For each nonzero multiple of
\(Q\) there are \(O(Y'/\max(m,|j|))\) pairs, since they lie
on a translate of the integer line generated by \((m,j)\).
There are \(O(\max(m,|j|)Y'/Q)\) possible nonzero multiples.
Each consistent pair has conditional probability \(Q/(N')^2\)
by digit independence. Hence the conditional probability is
\[
             \ll A_0^{-2\alpha_0}+\frac{(N,N')^2}{(N')^2}.           \tag{4}
\]
For fixed \(N\) the sum of the second terms over \(N'\ge N\)
is bounded independently of the exponents. In fact, writing
\(b_p=v_p(N'/N)\) and \(t=\sum_{b_p>0}b_p\log p\), the term is
\(e^{-2t}\) and the total of the negative parts weighted by
\(\log p\) is at most \(t\). The number of integer vectors in
each unit range of \(t\) is \(O_E((1+t)^r)\).

It follows that the number of successes has conditional mean
\(\gg A_0^{r-2\alpha_0}\) and second moment
\(O(A_0^{2r-4\alpha_0}+A_0^{r-2\alpha_0})\). Both bounds are
uniform in the conditioning classes, once \(A_0\) is large enough
depending on them.

## The multiplier and the phase test

At a successful \(N\), the elementary approximation principle
gives some integers \(1\le G\le U_*,\ |k|\le K\) such that
\[
                       k\equiv G m f(s)\bmod B.                    \tag{5}
\]
Use the residues of the first \(\lfloor U_*\rfloor+1\) nonnegative
multiples of \(m f(s)\), partitioned into \(\lfloor U_*\rfloor\)
equal intervals modulo \(B\).
To define \(G_0\), delete from \(G\) the full powers of the
following primes.
* Delete the primes of \(E\) and every prime of \(D_0\).
* In the positive-density construction, at any other selected
  split prime \(p\), delete its power if \(v_p(G)>h_p\).

Then \((G_0,B D_0)=1\) and the local limits are congruent to
\(P\bmod G_0\). The set \(\mathcal D\) of possible deleted factors
has \(\sum_{d\in\mathcal D}d^{-1/2}<\infty\), by the Euler product
and \(h_p\to\infty\). Thus for \(0<\eta\le1\),
\[
 \#\{G\le U_*:G_0<U_*\eta\}\ll U_*\eta^{1/2}.                       \tag{6}
\]
For each \(d\) use
\(\min(U_*/d,U_*\eta)\le U_*\eta^{1/2}/\sqrt d\).

We will show that the following exceptions to success together
have probability \(o(A_0^{-2\alpha_0})\), **before conditioning**,
uniformly in \(N\in\mathcal N\).

1. There is a witness to (3), (5) with \(G_0<U_* A_0^{-\delta}\).
2. There is one with \(G_0\ge U_* A_0^{-\delta}\) and
   \[
        \left\|\frac{3D G\overline{G_0}^{\,2}\,m H(j/m)}{B^2}
                                      \right\|_{\mathbb R/\mathbb Z}
                                  \le A_0^{-\delta}.               \tag{7}
   \]
   Here \(\overline{G_0}\) is the inverse modulo \(B^2\);
   the numerator uses the CRT evaluations at all \(p\in E\).
   The argument \(j/m\) belongs to the allowed classes.

The phase uses no extra digits of \(s\). Its significance is
that failing the smallness condition (7) forces a large
representative at the very same modulus, without the extra
multiple used in [SevenLower](Dec29SevenLower.md).

## Lattice bounds for the witnesses

In this section the first factor \(D\) in (6) of Moving is
**one**, since the parameter is now \(s\). Thus for
\(\tau=s\bmod N\), with fixed allowed lifts, use
\[
 \begin{split}
 \mathcal L_{\tau,G}=\{(m,j,k/G):\;&j\equiv m\tau\bmod N,\\
 &k\equiv G(m f_\tau+(j-m\tau) f'_\tau)\bmod N^2\},\\
 \mathcal D_{\tau,G}=\{(a,b,c):\;&G\mid c,\quad b+c f'_\tau\equiv0\bmod N,\\
                  &a+b\tau+c f_\tau\equiv0\bmod N^2\}.
 \end{split}                                                       \tag{8}
\]
The unscaled variables in these definitions are integers. The
first lattice contains every witness, by Taylor expansion.
In fact \(s\equiv j/m\bmod B\), so \(k\) is determined modulo \(B\).
As always, each lattice point with \((m,N)=1\) supplies at most
one residue of \(s\bmod B\). The covolumes \(N^3/G,N^3 G\)
and duality \(\mathcal D=N^2\mathcal L^*\) hold whether or not
\(G\) is coprime to \(N\), directly from (8).
Put \(G_1=G/\prod_{p\in E}p^{v_p(G)}\) and write
\(\lambda,\mu\) for the minima of \(\mathcal L,\mathcal D\).

We use the following bounds, uniformly for \(1\le G\le U_*\),
\[
 \sum_\tau \mu^{-1}\ll N^{o(1)}(G_1^{-1/3}+N^{-1/2}),\quad
 \sum_\tau \lambda^{-1}
       \ll N^{o(1)}G^{1/3}(G/G_1)^{1/2}.                            \tag{9}
\]
For the first, enlarge the dual to that with \(G_1\) and apply
(3) of Cluster. For the second the determinant divisibility
in the primal calculation of Cluster uses
\((1,G f'_\tau,N)=1\), which is automatic. The only change is
division by \(G\) in the noncollinearity test. For fixed
\(l=(m,N)\), \(p^e\parallel N/l\), take the argument
\(x=j/m\) exactly. Then \(x\equiv\tau\bmod p^e\), and
\(k/(Gm)-f(x)\) has valuation at least \(2e-v_p(G)\)
by (8). Hence at most two residues are possible at precision
\(\max(0,e-\lceil v_p(G)/2\rceil)\), by the same test.
The lift cost beyond the previous count is at most
\(\prod_{p\in E}p^{\lceil v_p(G)/2\rceil}\ll_E(G/G_1)^{1/2}\).
As before, \(m=0\) forces size at least \(N\) here for a nonzero
vector, since \(G\le U_*<N\) for large \(N\).

For any \(G\) the number of pairs with (3), (5) is at most
\(N^{3/2+o(1)}\). We detail the box bound for use when \(G\)
is small. At each \(\tau\) take the box of radii \(Y,Y,K/G\)
in \(\mathcal L\). Rank three costs \(O(Y^2 K/N^3)\) by the
volume argument in Moving. Rank two costs \(O(YK/(N\mu))\)
since a plane section of the enlarged box has area
\(O(Y K/G)\) by projection and the least area is at least
\(N\mu/G\). Here \(K/G\ge Y\). In rank one, if a vector
with \(m\ne0\) occurs, projection to \((m,j)\) is injective on the
line and the count is \(O(1+Y/\rho_\tau(N))\), with the planar
minimum for the residue \(\tau\). Summing and using (9) and
\(\sum_\tau1/\rho_\tau(N)\ll N^{1/2+o(1)}\) proves the claim.

Call \(G\) regular when \(G_0\ge U_* N^{-1/100}\).
For irregular \(G\) the preceding count and (6) give in total
\(N^{2-1/200+o(1)}=o(Y^2)\) possible pairs.
For regular \(G\), (9) gives
\[
             \sum_\tau\mu^{-1}\ll N^{-4/25},\qquad
             \sum_\tau\lambda^{-1}\ll N^{9/50}                      \tag{10}
\]
for large \(N\), as \(G_1\ge G_0\) and \(G/G_1\le N^{1/100}\).
In the enlarged box of radii \(2Y,2Y,2K/G\) the total count is
\[
                     O(Y^2 K/N^2)+O(N^{7/5}).                       \tag{11}
\]
In fact the rank-three estimate gives the first term.
Rank two summed over \(\tau\) costs
\(O(YK N^{-1-4/25})\), and rank at most one now costs
\(O(N+(K/G)N^{9/50})\) by (10), proving the second term.
It follows from (6) with \(\eta=A_0^{-\delta}\) that the first
exception costs \(o(Y^2)\) pairs, including the irregular ones.

At regular \(G\) we can additionally discard all \(\tau\)
with \(\mu<N^{1+1/20}\). There are at most
\(N^{1+1/20-4/25}\) of them by (10). The rank-three term then
gains a factor \(N^{-11/100}\) and the other terms remain
\(O(N^{7/5})\). Summed over \(G\le U_*\), this again costs
\(o(Y^2)\) pairs.

## A shift of the lattice point

Fix a regular \(G\) with \(G_0\ge U_* A_0^{-\delta}\) and a
remaining \(\tau\). The lattice \(\mathcal L\) has three independent
vectors of size \(O(N^{1-1/20})\), since its dual has minimum
\(z=\mu/N^2\ge N^{-1+1/20}\).
To recall the transference argument for a general lattice of
covolume \(\Delta\), a box of radius \(R\) contains
\(\gg R^3/\Delta\) points by averaging translates of a half-sized
box and taking differences. In particular the shortest size
\(b\ll\Delta^{1/3}\) and \(z\ll\Delta^{-1/3}\). At radius
\(C\sqrt{\Delta/b}\) this count exceeds the number on a shortest
line, for large \(C\). Taking a cross product with a shortest
vector gives \(\Delta z\ll\sqrt{\Delta b}\). Thus at a radius
\(C'/z\), for sufficiently large \(C'\), the lower count exceeds
the bounds for rank at most two,
\(O(1+R/b+R^2/(\Delta z))\). This proves the assertion.

For \(x=(m,j,k/G)\in\mathcal L\) put \(u=(j-\tau m)/N\).
Separate the points with \((m,N)=1\) by the residue of
\((m,u)\bmod P(N)\), a bounded number of classes. For one such
class we can find \(w=(v,w_2,w_3)\in\mathcal L\) of size
\(O_E(N^{1-1/20})\), with
\[
            d=(w_2-\tau v)/N,\qquad
                       (v(d m-vu),N)=1 .
\]
Indeed projection of (8) to the integer coordinates \((m,u)\)
is surjective, so we may take \(v=1,\ d\equiv u/m+1\bmod P(N)\)
initially. Round this vector using \(P(N)\) times the three
short independent vectors. This preserves both residues.

Put
\[
        b_p=\lfloor199a_p/10000\rfloor,\qquad
        W=\prod_{p\in E}p^{b_p},\qquad
        I=\lfloor N^{1/50}\rfloor .
\]
Then \(I W\|w\|=o(Y)\). For any \(x\) in our class in the original
box, \(x-lW w\) lies in the same class in the enlarged box for
every \(1\le l\le I\). We will show that for any \(x\) in this class
the proportion of the \(I\) shifts \(x+lW w\) satisfying (7) is
\(O(A_0^{-\delta})\). This proves the needed count by double
counting. Each point satisfying (7) in the original box is
counted exactly \(I\) times using the enlarged box as a set of
starting points. The shifts are not required to preserve the
bounds on \(m,j,k\) in the direction from the enlarged box.

For the phase calculation take the starting point \(x\) and put
\[
          \Phi(y)=(m+v y)H\left(\frac{j+w_2 y}{m+v y}\right).
\]
For \(y\in p\mathbb Z_p\) its argument of \(H\) equals
\[
                \frac jm+\frac{N(d m-vu)y}{m(m+v y)}.
\]
For every \(i\ge2\), the \(i\)-th Taylor coefficient of \(\Phi\)
at zero is
\[
        \frac{H''(j/m)}2\frac{N^2(d m-vu)^2}{m^3}
                  \left(\frac{-v}{m}\right)^{i-2}
                                        +O_p(N^3).                 \tag{12}
\]
Here \(O_p(N^3)\) means an element of \(N^3\mathbb Z_p\).
The constant and linear parts of \(H\) give only an affine
polynomial after multiplication by \(m+vy\), and every higher
part beyond the quadratic has at least three factors of \(N\).
Both denominator expansions have integral coefficients.
In particular, for large \(A_0\) the valuation is exactly
\(2a_p+v_p(D_0D^2)\) for all \(i\ge2\).

After \(y=lW\), the phase
\(3D G\overline{G_0}^{\,2}\Phi(lW)\) modulo \(B^2=N^4\)
is therefore a polynomial in \(l\) of degree \(100\).
Indeed \(101b_p\ge 2a_p\) for all large \(a_p\).
On dividing by \(N^4\), even after multiplying by any integer
frequency \(1\le z\le A_0^\delta\), the leading coefficient
modulo one has reduced denominator \(Q=N^{1/100+o(1)}\).
More explicitly its \(p\)-part has exponent
\[
        2a_p-100b_p-v_p(3 D G z D_0 D^2)
                        =a_p/100+O_E(1+\log A_0).
\]
We used \(G/G_0\le A_0^\delta\) here. The error is uniform over
all the points and multipliers under consideration.

### Cancellation in the shifts

For such a real polynomial \(P_*(l)\) of degree \(k=100\) the
mean of \(\exp(2\pi i P_*(l))\) on \(1\le l\le I\) is \(O(N^{-c})\)
for some fixed \(c>0\). Here is the elementary differencing
argument to make clear the uniformity in all lower coefficients.
After raising the absolute mean to \(2^{k-1}\), repeated
Cauchy–Schwarz bounds it by a constant times the average over
\(|h_i|<I,\ 1\le i<k\) of
\[
        \min\!\left(1,\frac1{I\|k!\,c_k h_1\cdots h_{k-1}
                                  \|_{\mathbb R/\mathbb Z}}\right),
\]
where \(c_k\) is the leading coefficient, with value one at
integral frequency. At each step expand the squared interval
sum by the difference of two indices, obtaining a sum of shorter
interval sums of a first difference. Apply Cauchy–Schwarz to the
outer indices and repeat. The last sum is on an interval with
linear phase, giving the displayed bound by the geometric
progression formula. At nonintegral frequency this costs at most
\(Q/I=N^{-1/100+o(1)}\). Otherwise, some \(h_i\) has valuation
at least \((v_p(Q)-v_p(k!))/(k-1)\) at any one fixed \(p\in E\).
The proportion of such tuples is \(O(N^{-c'})\) for some \(c'>0\)
since \(a_p\gg_E\log N\). This proves the cancellation.

Use the nonnegative kernel
\[
           \frac1J\left|\sum_{b=1}^J \exp(2\pi i b x)\right|^2,
                 \qquad J=\lfloor A_0^\delta/8\rfloor .
\]
It has constant term one, all coefficients bounded by one and
is \(\gg J\) where \(\|x\|\le A_0^{-\delta}\), for large \(A_0\).
The cancellation at every nonzero frequency gives the claimed
proportion \(O(A_0^{-\delta})\).

By (11), summing the resulting bound over regular \(G\) and
adding back the discarded \(\tau\) costs
\(O(A_0^{-\delta}Y^2)+o(Y^2)=o(Y^2)\) possible pairs. This proves
the second exception estimate, since each successful pair determines
a single residue of \(s\bmod B\), of probability \(O_E(1/B)\).
The first exception was bounded by the same argument after (11).

## Keeping a good success

After any fixed conditioning on initial digits the unconditional
bounds for the two exceptions still give \(o(A_0^{-2\alpha_0})\)
for each \(N\), by division by the fixed positive probability
of the conditioning. Consequently the number of successes outside
both exceptions has conditional expectation
\(\gg A_0^{r-2\alpha_0}\), with constant independent of the
conditioning once \(A_0\) is sufficiently large. Its second
moment is bounded by the previous second moment. Thus
Cauchy–Schwarz gives positive conditional probability, uniformly
bounded below, of at least one such success. Taking \(A_0\) along
powers of two, the event of infinitely many such blocks has the
same uniform lower bound under every fixed initial condition.
It has probability one. Indeed any event in the digit product
can be approximated in measure by a finite union of digit
cylinders, by the monotone class argument. A positive-measure
complement would violate the lower bound on one such union.
We may take countable sequences \(\alpha_0\uparrow r/2\) and
\(\delta\downarrow0\) simultaneously.

## Size of every representative

Take any good success and its multiplier and form
\[
 v=\operatorname{adj}(M)
       (D G m,\;D G(t_*m+D j),\;k)^{\mathsf t},\qquad
 q=B G_0 .
\]
Then \(\|v\|\ll U_*Y\) and \(v\) is a local multiple of \(J(U_p)\)
modulo each prime power in \(B\), by (2), (3), (5).
Indeed \(D G m/a\) is integral at the local prime. Modulo \(G_0\)
the vector is a multiple of \(J(A)\) by the last column formula.

For any representative \(T=T(q)\) set \(z=v\cdot(D_0 T-A)\).
Then \(G_0^2\mid 3z\), since \(D_0 T-A\equiv0\bmod G_0\) and
\[
      F(D_0 T)-F(A)\equiv 3[D_0 T-A,A]\equiv0\bmod G_0^2 .
\]
At the primes of \(B\) we have
\(3[T-U_p,U_p]\equiv0\bmod B^2\) in local notation by the same
expansion. Hence by (2) and the definition of \(H\),
\[
 \begin{split}
     3z&\equiv 3v\cdot R(s)\\
        &=3D G \left(m H(s)+ (j-sm) H'(s)\right)\\
        &\equiv 3D G m H(j/m) \pmod{B^2}.
 \end{split}
\]
Thus \(3z/G_0^2\) has precisely the residue tested by (7).
Its failure implies
\[
               3|z|>q^2 A_0^{-\delta}.
\]
Since \(q\ge B U_* A_0^{-\delta}\), this forces
\[
  \frac{1+\|T\|}{q^{7/5}}
    \gg\frac{q^{3/5}}{U_* Y} A_0^{-\delta}
    \ge A_0^{4\alpha_0/5-8\delta/5}.
\]
Here \(U_*=\sqrt{B/Y}\) and \(Y=\sqrt B\, A_0^{-\alpha_0}\).
Finally \(\log q\asymp_E A_0\). The lower bound for the limsup
follows, since the choice of representative at the successful
modulus was arbitrary.

## Lean coverage

[LogSupport](Dec29FXLogSupport.lean) checks the gradient lift
and the phase congruence and size implication at finite precision.
The hypotheses include the chart congruences to precision \(DB\)
in the first two entries, the level and plane congruences, and
the first-order Taylor congruence for \(H\) at precision \(B^2\).
[LogShift](Dec29FXLogShift.lean) checks the shift quotient, geometric
series expansion and top coefficient in (12) modulo \(N^4\), using
the four supplied Taylor coefficients and arbitrary fourth-order
remainder. In its notation take \(k=98\) in `expansion`,
\(k=97\) in `split`, \(b=m^{-1}\), and \(a=(dm-vu)b\).
The exact order of the lifted leading coefficient before the
shift \(y=Wl\), and the elementary inequalities for the choice
of \(b_p\), are also checked. The local analytic inputs, counting,
differencing estimates, probability statements and asymptotic
conclusion are on paper.
