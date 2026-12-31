# Two minimum lengths as agreeing primes are added

Continue with the local system and rational center \(P=a/D\)
from [Coherence](Dec31FRCoherence.md).
Let \(W\) be the primitive integral vector in the direction of
\(J(a)\), obtained by dividing by its positive content.
At every prime in \(\mathcal P\) the primitive local gradient
line is the reduction of \(W\). Here the content divides \(|n|\)
by primitivity of the presentation of \(P\) and \(F(a)=nD^3\).

In addition to the unnormalized line lattice \(L(q)\) use
\[
   K(q)=\{u\in\mathbb Z^3:u\cdot P_\ell=0\bmod \ell^e
                                      \text{ for }\ell^e\Vert q\},
      \qquad K(q)=q L(q)^* ,
\]
where \(P_\ell\) is the primitive local gradient as in
[Cross](Dec30SCritCross.md) and the star denotes the Euclidean
dual. Write \(h(q),k(q)\) for the logarithms of the first
Euclidean lengths of \(L(q),K(q)\), respectively. For \(r=\log q\)
we have
\[
 \begin{aligned}
    h(q)&\le 2r/3+O(1), & k(q)&\le r/3+O(1),\\
    g_L(q)&=r+k(q)-2h(q)+O(1),&
    g_K(q)&=h(q)-2k(q)+O(1).                                  \tag{1}
 \end{aligned}
\]
The gaps \(g_L,g_K\) are the logarithms of second over first
minima. These formulas follow from the determinants \(q^2,q\)
and duality as in [Tail](Dec30SCritTail.md#statement-for-arbitrary-congruence-lines).

Fix a base \(B=X^{t+o(1)}\) and \(s>\beta,\ t+s<1\)
as in Coherence. At this base put
\[
 \begin{array}{ll}
    x=h(B), & y=k(B),\\
    w=\log\min\{\|v\|:0\ne v\in L(B),\ v\parallel W\},
    & l=\log\min\{\|u\|:0\ne u\in K(B),\ u\cdot W=0\}.
 \end{array}
\]
Choose \(j(s)\) primes of \(\mathcal P\) uniformly in order
without replacement, excluding the base prime if \(B>1\).
Here \(j(s)=\lfloor sT/\log Y\rfloor\) in the sampling notation
of Coherence. Below \(G\) can denote the product at any prefix
of this sequence. At \(q=BG\), write \(u=\log G\) and
\(r=\log q\). Define
\[
 \begin{aligned}
  \mathcal H(r,u)&=\min\{x+u,\ w,\ (r+l)/2,\ 2r/3\},\\
  \mathcal K(r,u)&=\min\{y+u,\ l,\ (x+u)/2,\ w/2,\ r/3\}.         \tag{2}
 \end{aligned}
\]

**Length estimates.** With probability \(1-o(1)\), simultaneously
at all prefixes,
\[
              h(BG)=\mathcal H(r,u)+O(\log Y),\qquad
              k(BG)=\mathcal K(r,u)+O(\log Y).                  \tag{3}
\]
A version of the lower bound allows any fixed multiplier \(m\le L_X\)
coprime to the sampled band. Use \(q=BmG,\ r=\log q\) and the
same four inputs at \(B\). With \(K_0=T^{9/10}\), the bounds
\[
           h(q)\ge\mathcal H(r,u)-K_0/100,\qquad
           k(q)\ge\mathcal K(r,u)-K_0/100                       \tag{4}
\]
hold outside probability at most \(\exp(-10^{-5}K_0)\), uniformly
in \(m\). We only need this assertion separately for each \(m\),
so it also holds for a random \(m\) independent of the band sample.

## Proof of the estimates

For \(m=1\) the first two terms in each minimum in (2) are
immediate upper bounds. Multiplying a base vector by \(G\) puts
it in the new lattice. A base vector on the distinguished line
in \(L\), or in the distinguished plane in \(K\), stays in the
new lattice without rescaling. The remaining upper bounds
follow from (1) and nonnegative gaps.

For the lower bound let \(m\) be arbitrary as above. At every
step mark a failure if a chosen shortest vector of the current
line lattice, not parallel to \(W\), is parallel to \(W\) modulo
the next prime. Also mark a failure if a chosen shortest vector
of the current dual congruence lattice, not perpendicular to
\(W\), is perpendicular to \(W\) modulo that prime. Choose
vectors deterministically from the current data. The conditional
failure probability is \(O(T^{1-A})\). Indeed a nonzero cross
product coordinate or dot product has logarithmic size \(O(T)\)
by (1) and the polynomial height bound on \(W\). It has
\(O(T/\log Y)\) prime factors in this band. There remain
\(\gg Y/\log Y\) primes to choose from.

Consider the maximum deficit
\[
     \Delta=\max(0,\mathcal H-h(q),\mathcal K-k(q)).
\]
Initially this is zero by lattice inclusion at \(B\mid Bm\).
The upper slopes of both target functions along a step of length
\(\log p\) are at most one. Both actual lengths are nondecreasing.
Also
\[
        2\mathcal H\le r+\mathcal K+O(1),\qquad
        2\mathcal K\le\mathcal H+O(1).                            \tag{5}
\]
For the first inequality the term \(y+u\) uses
\(2x\le\log B+y+O(1)\), and the terms \((x+u)/2,w/2\)
use \(\mathcal H\le2r/3\) and twice those terms as bounds for
\(\mathcal H\). The others are immediate. For the second
inequality use \(2\min(l,r/3)\le(r+l)/2\) and the other terms.

If \(\Delta>6\log Y\), every deficit within \(\log Y\) of this
maximum comes from a lattice with gap \(>\log Y\). For example
a first deficit \(d\ge\Delta-\log Y\) gives
\(g_L\ge 2d-\Delta-O(1)\) by (1) and (5), and likewise for
the dual. Its shortest vector cannot be on the distinguished
line or plane, respectively, because the corresponding target
is bounded by \(w\) or \(l\). At a step without failure the
shortest length therefore increases by exactly \(p\). In fact
the gap keeps the shortest direction unchanged, and the least
nonzero multiple satisfying the new congruence is \(p\) times
the old generator. Thus no deficit can surpass the old maximum.
For smaller \(\Delta\), or on failure, its increase is at most
\(\log Y\). In particular after \(j\) failures at most,
\(\Delta\le(7+j)\log Y\).

The probability of any failure is \(O(T^{2-A})=o(1)\).
The probability of at least \(j\) is at most
\((C T^{2-A})^j\) by conditioning at specified steps.
Taking \(j=\lfloor K_0/(200\log Y)\rfloor\) proves (4) since
\(A>4\). This finishes the estimates.

## Excluding the generic range

Pass to a subsequence on which
\[
          (x,y,w,l)/T\longrightarrow(\xi,\upsilon,\omega,\rho).
\]
These quantities are bounded, using \(B W\in L(B)\) and
a polynomial-size vector perpendicular to \(W\) multiplied by
\(B\) in \(K(B)\). We exclude the strict inequality
\[
        2(t+s)/3 < \min\{\xi+s,\ \omega,\ (t+s+\rho)/2\}.         \tag{6}
\]
We give the details to explain the dependence on the paper
results [WeakTail](Dec30SCritWeakTail.md) and
[Haar](Dec30SCritHaar.md).

Under (6) the last terms of both minima in (2) are strictly
smallest at the final prefix, by margins \(\gg T\). For \(y+u\)
this uses \(2\xi\le t+\upsilon\). The conclusion holds with
all the extra factors used below because their logarithms are
\(o(T)\). Thus (4) and (1) give
\[
       \Pr(\max(g_L,g_K)>K_0/10)\le\exp(-10^{-5}K_0).             \tag{7}
\]

Take the following independent factors making up \(m\).

* Include \(3|n|\), to stabilize the content at exceptional primes.
  Include a factor with independent uniform exponents from
  \(0\) through \(\lfloor\log T\rfloor\) at primes up to \(\log T\).
* Use independent fair bits at primes away from \(3n\) up to
  \(2K_0^{1+1/40}\), as in WeakTail with \(\delta=1/10\).
* Use one uniform prime in \([\exp(K_0/4),2\exp(K_0/4)]\).

The product is at most \(L_X\) and is disjoint from the
sampled band for large \(X\). Therefore (7) holds before and
after adjoining the last prime.

For clarity, (7) replaces the everywhere bound in WeakTail.
Its one-step homogeneous inequality (5) holds for unconditional
fractions on this sample, by freezing all choices outside the
band of bits for the particular step and averaging. The same
backward iteration starts at \(K_0\) using (7) in place of
zero. In the details of WeakTail one may replace the interval
\([\eta/100,\eta/10]\) of allowed positive exponents in that
homogeneous estimate by \([b/4,b]\) with
\(0<b<10^{-5}\). The threshold \(R\) still exceeds \(L/s\)
there by a power of the scale variable, since this only makes
the upper exponent smaller. The geometric sum of rate losses
is still \(O_b(1/\log h)\) at a starting threshold \(h\), so
the resulting homogeneous rate is positive.

For the affine starting estimate the parent in (7) can fail
with probability \(\le\exp(-10^{-5}K_0)\). Otherwise the
same separation argument of WeakTail forces any hit of
normalized size \(\le e^{-K_0}\) at the child to coincide
with the fixed parent minimizer. Its nonzero cubic discrepancy
has logarithmic size \(O(T)\) and admits the uniform extra
prime with probability \(O(T e^{-K_0/4})\). This gives a
positive affine starting rate, and the affine recursion (3)
there again yields a positive rate after decreasing its initial
constant if needed. Consequently the real linear shapes are
tight and every invariant limit gives zero mass to the affine
zero section.

The exponent choices at the small primes make the law
asymptotically invariant under every fixed prime multiplication.
On the adelic affine space of [Digits](Dec30SCritDigits.md#the-product-limit)
the relevant action multiplies the modulus by the cube of the
prime, so invariance follows there as well. The index of the
normalized difference lattice over the primitive dual is
constant for the sample and divides \(3|n|\). One can take a
subsequence fixing the index when the local system changes.
As in [Cusp](Dec30SCritCusp.md#obtaining-charges-uniformly-on-a-multiplicative-interval),
tightness and Haar then give a Haar subsequential limit.
But (3) of [Coherence](Dec31FRCoherence.md) holds with
probability \(1-o(1)\) at the sampled moduli. It excludes the
open test region of positive Haar measure used in Cusp,
with its \(\eta\) replaced by \(\eta/|n|\). This contradiction
proves the exclusion of (6).
