# Which rational points determine the size of a gain test?

This paper result concerns the gain test in
[Finite](Dec31FRFinite.md), with **no** extra affine congruence or
multiplicity of hits. It identifies the threshold exponent for the
number of tests with the growth exponent of a finite set-cover problem
on rational points. The latter exponent has bounds but its exact
numerical value is open. [Sparse](Dec31FRSparse.md) closes the
numerical comparison when a small affine congruence is imposed.

Fix a signed noncube integer \(n\). Use Euclidean lengths below.
For a rational point \(P=A/D\) in reduced form with \(F(P)=n,\ D>1\)
put
\[
      W=J(A)/\gcd_i A_i^2,\qquad
      w=\|W\|,\qquad
      l=\min\{\|N\|:0\ne N\in\mathbb Z^3,\ W\cdot N=0\}.
\]
Take the following two classes at a parameter \(H\ge2\).

* In class I require \(w^2/l\le H^3\).
* In class II require some primitive integral \(N\ne0\) with
  \[
     W\cdot N=0,\quad D\mid A\times N,\quad
     \|N\|\le H,\qquad
     \|N\|\,\|\operatorname{proj}_{N^\perp}P\|^2\le H^9 .          \tag{1}
  \]
  The divisibility is coordinatewise.

Define \(\tau_n(H)\) as the minimum number of primes such that
every point in the two classes has at least one of these primes
in its reduced denominator. This is a finite calculation, as shown
below. The definition also makes sense at a represented level.

**Theorem.** Put \(0\le\alpha<\sigma<1/3\). Test moduli only in
\([X^\sigma,X]\), as in item 1 of Sparse, using the gain implication
there and \(O(X^\alpha)\) arbitrary omissions. For any sufficiently
small fixed \(\epsilon>0\), the following hold.

1. There are predetermined sets of at most
   \[
          X^{\alpha+\epsilon}(1+\tau_n(X^{\sigma/3+\epsilon}))
   \]
   moduli such that existence of tables for arbitrarily large cutoffs
   is equivalent to integral representation.
2. For every set of at most
   \[
                     X^{\alpha-\epsilon}\tau_n(X^{\sigma/3-\epsilon})
   \]
   moduli, the tables exist for all sufficiently large cutoffs with
   \(o(X^\alpha)\) omissions. On the present moduli the product
   \(H_q(Z_q)\|Z_q\|_\infty/q^2\) even tends to zero uniformly,
   without any restriction on the minimum \(H_q(Z_q)\).

Consequently define
\[
                    \kappa_n=\limsup_{H\to\infty}
                       \frac{\log(1+\tau_n(H))}{\log H}.
\]
For admissible noncube \(n\), \(2/3\le\kappa_n\le3/2\).
Item 1 permits test sets of size
\(X^{\alpha+\sigma\kappa_n/3+\delta}\) for any fixed \(\delta>0\).
For every choice of sets of size
\(\le X^{\alpha+\sigma\kappa_n/3-\delta}\), item 2 supplies tables
along an unbounded subsequence by taking \(X^{\sigma/3-\epsilon}\)
just above a sequence realizing the limsup, with \(\epsilon\)
sufficiently small in terms of \(\delta\).
This is a matching exponent comparison even when the class of
rational points yielding an integral point is unknown.

## Finiteness and explicit hits

The content removed in \(W\) divides \(|n|\). Thus
\(\|A\|\asymp_n\sqrt w,\ D\ll_n\sqrt w\). The plane lattice
\(W^\perp\cap\mathbb Z^3\) has covolume \(w\) by primitivity.
In particular \(l\ll\sqrt w\) and it has two independent
directions of length \(O(w/l)\) by planar reduction.
Class I therefore has \(w\ll H^2\), hence \(D,\|A\|\ll_n H\).
Conversely the points from [Pencil](Dec31FRPencil.md) with
parameter \(c_n H\), for a sufficiently small fixed \(c_n>0\),
are in class I. Indeed their two independent directions of
length \(O_n(c_n H)\) bound the second minimum, while
\(w/l\) is bounded by that minimum up to an absolute factor.
Their distinct prime denominators give the claimed lower
bound for \(\kappa_n\) using the binary cubic prime input.

In class II, \(A=uN+DE\) with \(E\in\mathbb Z^3\) and
\((u,D)=1\), by (1) and primitivity. Since
\(J(A)\cdot E=nD^2\), expansion of \(F(A-DE)\) gives
\[
                                D^2\mid F(N).                     \tag{2}
\]
If \(F(N)=0\), Fermat's theorem at three gives up to sign and
permutation \(N=(1,-1,0)\). Then \(A_1^2=A_2^2\), so
\(A_1=A_2\) since the other possibility would make \(n\)
a cube. From the congruence to \(uN\) we get \(D\mid2\).
At \(D=2\) the first two entries are odd and equal, and the
third is even, contradicting \(8\mid F(A)\). Thus (2) gives
\(D\ll H^{3/2}\), proving the upper exponent bound by taking
all primes up to this size.

Write \(P=P_0+tN,\ P_0\perp N\). Tangency gives
\[
        F(N)t^2+2(J(N)\cdot P_0)t+J(P_0)\cdot N=0 .
\]
By \(|F(N)|\ge1\) and the elementary quadratic root bound,
\(|t|\ll H^2\|P_0\|\). Thus \(\|P\|\ll H^{15/2}\) and
\(\|A\|\ll H^9\), proving finiteness.

Now let \(q\ge1\) be coprime to \(D\) and use residues of \(P\)
at each such modulus. In class I, [rounding in the tangent plane](Dec31FRPencil.md#rounding-in-the-tangent-plane)
gives hits \(Z_q\) of size \(\ll_n q w/l\).
Moreover \(H_q(Z_q)\ll_n w\), so the gain product is
\(O_n(H^3/q)\).

In class II choose on the line \(E+\mathbb Q N\) a point
\(Z_q=E+kN\) with \(Dk\equiv u\bmod q\), rounding \(k\)
in this progression to minimize the component on \(N\).
Then
\[
           \|Z_q\|\le\|P_0\|+q\|N\|/2,\quad
           Z_q\equiv P\bmod q,\quad q^2\mid F(Z_q)-n .
\]
The last condition follows by the tangent equation.
Within \(N^\perp\cap\mathbb Z^3\) the vectors on the line
of \(W\bmod q\) form a lattice of index \(q\). Indeed the
integral plane maps onto the kernel modulo \(q\) by
primitivity of \(N\), and \(W\) generates a cyclic subgroup
of order \(q\) there. The minimum is therefore
\(O(\sqrt{q\|N\|})\). Multiplying by the removed content places
these vectors on the actual gradient line. Thus
\[
     \frac{H_q(Z_q)\|Z_q\|_\infty}{q^2}
          \ll_n (H^3/q)^{3/2}+(H^3/q)^{1/2} .
\]

## The construction for short lists

Take \(H=X^{\sigma/3-\epsilon}\). Select a maximal subfamily of
points in the two classes with pairwise coprime denominators.
The union of their denominator prime sets meets all denominators,
so this subfamily has size \(\gg_n\tau_n(H)/\log H\) when
\(\tau_n(H)>0\). Each \(q\le X\) shares a factor with at most
\(\log_2 X\) members. Therefore for a list as in item 2, some
member has denominator coprime to every tested modulus apart
from \(O_n(X^{\alpha-\epsilon}\log^2 X)=o(X^\alpha)\) exceptions.
Use this point and the preceding explicit hits. If
\(\tau_n(H)=0\), the list in item 2 is empty.

## Why the two classes suffice

Choose a small \(\delta>0\) and \(\beta>\sigma\) close to
\(\sigma\), with \(\beta<1/3\) and
\(\beta/3+\delta<\sigma/3+\epsilon\).
Use [Pack](Dec31FRPack.md) with \(0<\gamma<\epsilon/3\)
sufficiently small. Take as supporting primes the union of
all primes through \(X^{\epsilon/3}\) and a minimum set
for \(\tau_n(X^{\sigma/3+\epsilon})\). All are at most \(X\)
for large \(X\) by the finiteness bounds if \(\epsilon\) is
small. Pack gives the required list size.

Suppose successful tables occur along a subsequence without an
integral representation. Obtain \(P=A/D\) and the positive fraction
\(\mathcal P\) of agreeing band primes by [Coherence](Dec31FRCoherence.md)
as in Sparse. Use the base-one results of [Profile](Dec31FRProfile.md),
[Contact](Dec31FRContact.md) and [Pole](Dec31FRPole.md).
In particular **no** prime dividing \(D\) can be a supporting
prime along a subsequence. If one were available, the two
scales of Pole at precisely that prime would give a contradiction.
The first size estimate in Pole uses just base one, so no other
denominator prime need be tested.

Pass to limits \(m=\lim\log w/T,\ \ell=\lim\log l/T\).
If \(2m-\ell\le\beta\), we have class I at
\(H=X^{\sigma/3+\epsilon}\), already impossible by the choice of
support. Suppose \(2m-\ell>\beta\).
The base-one exclusion of a strict generic region gives
\(m\le2\beta/3\) or \(\ell\le\beta/3\). The former also forces
\(\ell<\beta/3\) here. Thus at \(s>\beta\) sufficiently close
to \(\beta\) the plane is strictly smallest in the profile.
Take such \(s\) with \(s/3<\sigma/3+\epsilon\).
Choose a shortest integral \(N\perp W\).
The plane argument gives
\(D\mid I(A\times N)\) with one \(1\le I\le X^{o(1)}\),
as in [Sparse](Dec31FRSparse.md#controlling-the-whole-denominator).
Every prime through \(X^{\epsilon/3}\) is supported.
Consequently \((I,D)=1\) and the alignment is exact.

Finally the two independent charged directions \(v_1,v_2\)
of that same plane argument have
\[
    \|v_j\|\le X^{(s+\ell)/2+o(1)},\qquad
    v_j\cdot P=v_j\cdot Z'_j,\qquad
    \|v_1\times v_2\|\ge X^{s+\ell-o(1)} .
\]
The last bound is the planar covolume at the shorter prefix.
The \(Z'_j\) are minimizing hits at moduli of size \(X^{s+o(1)}\)
where the normalized first minimum tends to zero by a power.
The corresponding unnormalized minimum is
\(X^{(s+\ell)/2+o(1)}\) by Profile and lattice inclusion.
The gain test therefore gives
\(\|Z'_j\|\le X^{(3s-\ell)/2+o(1)}\).
Solving these two equations on \(N^\perp\), with sine of their
angle at least \(X^{-o(1)}\), gives
\[
         \sqrt{\|N\|}\,\|P_0\|\le X^{3s/2+o(1)} .
\]
This is class II at the chosen \(H\), again impossible by the
prime set. This finishes the argument.
