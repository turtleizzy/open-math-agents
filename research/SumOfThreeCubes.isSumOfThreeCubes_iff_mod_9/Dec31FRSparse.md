# Sparse finite tests and a sharp exponent with one congruence

This paper argument compresses [Finite](Dec31FRFinite.md).
It gives a matching construction for one version of the finite test.
It inherits the paper inputs of Finite for the implication toward
an integral point. The quantitative construction also invokes the
prime-values theorem cited in [Pencil](Dec31FRPencil.md).
The separate [Lean test](Dec31FRStar.md) uses three hits at each
modulus and requires none of those inputs.

Fix a signed integer \(n\), and real parameters
\[
             0\le\alpha<\sigma<1/3,\qquad\epsilon>0.
\]
Let \(T=\log X,\ \Lambda=\lfloor\exp(\sqrt T)\rfloor\).
At each cutoff the tests are selected before any table is given.
All tested moduli belong to \([X^\sigma,X]\). We allow
\(O(X^\alpha)\) omissions, and require divisibility coherence,
the hit condition and the gain implication of
[Finite, (1)](Dec31FRFinite.md) on the remaining table.
The same gain threshold \(\eta>0\) must work across cutoffs.

**Theorem.**

1. One can select at most \(X^{\alpha+\sigma/2+\epsilon}\)
   moduli so that existence of such tables for arbitrarily large
   cutoffs is equivalent to representation of \(n\) by three
   signed integer cubes.
2. One can select at most \(X^{\alpha+2\sigma/9+\epsilon}\)
   moduli for the same conclusion if we also require the following
   congruence at each present modulus \(q\). There must be integers
   \(b\in\mathbb Z^3\setminus\{0\},d\in\mathbb Z\) with
   \[
   \begin{gathered}
          \max(\|b\|_\infty,|d|)\le\Lambda,\qquad
                            b\cdot Z_q\equiv d\bmod q,\\
          F|_{b^\perp}\text{ a squarefree binary cubic},
               \qquad F(Z)=\sum_i Z_i^3 .                         \tag{1}
   \end{gathered}
   \]
   Here squarefree means three distinct projective zeros over
   the algebraic closure, and \(b,d\) can vary at each modulus.
3. For every admissible \(n\) outside \(4,5\bmod9\) and every
   choice of at most \(X^{\alpha+2\sigma/9-\epsilon}\) tested
   moduli in that interval, the table conditions of item 2
   can be met for all sufficiently large cutoffs, even with
   \(o(X^\alpha)\) omissions and hits of height \(o(q^{4/3})\)
   uniformly for the present moduli.

In items 1 and 2 we can replace the gain test by the upper
bound \(O(q^{4/3})\) on the hits, or by \(o(q^{4/3})\).
Constant integral representatives give all these bounds and
(1) by fixing, for example, the first coordinate. Its direction
form is the sum of two cubes. Item 3 gives the matching exponent
for the construction in item 2. No assertion that a smaller
criterion is impossible is intended. If all admissible levels
are represented, even the empty test distinguishes none of them.

## Choosing the base primes

Take \(\beta>\sigma\) sufficiently close to \(\sigma\),
\(\gamma,\delta>0\) sufficiently small, then
\(\rho\in(\sigma,\beta)\), and \(A\) sufficiently large, so
the conditions in [Pack](Dec31FRPack.md) hold. We can do this
with
\[
  \beta/2+\delta+\gamma<\sigma/2+\epsilon,\qquad
  (2/3)(\beta/3+\delta)+\gamma<2\sigma/9+\epsilon .
\]
Use the lists of Pack, with \(L=\lfloor\exp(T^{19/20})\rfloor\).
Include all primes up to \(L\) in the supporting set \(\mathcal R\).

For item 1 add all primes through \(X^{\beta/2+\delta}\).
For item 2 take the following candidates, in case \(n\) is
a noncube. Enumerate all reduced rational triples \(P=A_0/D\)
of level \(n\) with
\[
 \begin{gathered}
       0<D\le X^{\beta/3+\delta},\qquad
       \max(D,\|A_0\|_\infty)\le\exp(T^2),\\
       b\cdot P=d\quad\text{for at least one pair } b,d
                       \text{ with the size and form of (1)}.
 \end{gathered}
\]
Add all prime factors of their denominators to \(\mathcal R\).
By [the plane count](Dec31FRPlane.md) the number added is
at most \(X^{(2/3)(\beta/3+\delta)+o(1)}\), since each
denominator contributes \(O(T)\). This prescription is finite,
with no restriction on its computational cost. If \(n\) is a cube
there is already the constant representation. Pack gives the two
stated bounds on the numbers of tests.

## Recovering the center

Suppose there is no integral representation and that tables work
along a sequence. Pack supplies the local data and all probability
conclusions used in [Coherence](Dec31FRCoherence.md) after the
coherent residues have been restored. Consequently the same
rational recovery gives a center \(P=A_0/D\) of height
\(X^{O_n(1)}\), in reduced form with \(D>1\), and a positive
fraction \(\mathcal P\) of the band of primes on which
\(U_\ell\equiv P\bmod\ell\).
All subsequent arguments in [Profile](Dec31FRProfile.md)
and [Contact](Dec31FRContact.md) apply for allowed base powers.
In particular [the pole argument](Dec31FRPole.md) gives a
contradiction as soon as every denominator prime belongs to
\(\mathcal R\). In detail its first step, at base one, gives
\(p\le X^{\beta/2+o(1)}\) for every \(p\mid D\). The remaining
steps only test powers of such a prime with exponent in logarithmic
scale strictly below \(1-\beta\), in addition to base one. Thus
the larger prime set in item 1 suffices.

For item 2 we prove that \(P\) itself is one of the enumerated
candidates. Take \(B=1\) and a product \(G\) at \(s=2/3\)
consisting of primes of \(\mathcal P\). With probability \(1-o(1)\)
the extra predicate holds by Pack. Hence there is a pair \(b,d\)
as in (1) with
\[
                           G\mid b\cdot A_0-dD .
\]
For each pair with nonzero right side there are at most
\(X^{o(1)}\) such products. Indeed the right side has polynomial
size, and hence only \(O_n(T/\log Y)\) different prime factors
in the band with \(Y=T^A\). Counting subsets gives the bound.
There are only \(X^{o(1)}\) pairs, and the total number of
products in this restricted pool is
\(X^{(2/3)(1-1/A)+o(1)}\). Thus \(b\cdot P=d\) for at least
one such pair exactly.

## Controlling the whole denominator

Suppose \(D>X^{\beta/3+\delta}\) along a subsequence. In the
notation of [Pole](Dec31FRPole.md), the exponent \(m\) of
the primitive gradient direction \(W\) exceeds \(2\beta/3\),
since \(\|A_0\|_\infty\gg_n D\). At base one we must therefore
have the plane case for \(s>\beta\) close enough to \(\beta\).
There is a primitive \(N\perp W\) of size \(\le X^{\beta/3+o(1)}\)
with
\[
                       D\mid I(A_0\times N)
                 \quad\text{coordinatewise},\quad
                       1\le I\le X^{o(1)} .                     \tag{2}
\]
This is the integer form of [the plane argument in Contact](Dec31FRContact.md#the-plane).
In fact for every integral \(u\perp N\) the argument gives
\(IGu\cdot P\in\mathbb Z\) with the same index \(I\) and
\((G,D)=1\). Use the cross products of \(N\) with the coordinate
vectors. The use of one index prevents accumulation of errors
over many denominator primes.

Put \(D'=D/(D,I)\). By (2),
\(A_0\equiv uN\bmod D'\) for some unit \(u\bmod D'\).
To see this, choose a Bézout row pairing to one with the primitive
\(N\), and then use primitivity of the presentation of \(P\).
It follows from \(b\cdot P=d\) that \(D'\mid b\cdot N\).
As \(\|b\|_\infty\le\Lambda\), the size bound forces
\(b\cdot N=0\). Now [the tangent height estimate](Dec31FRPlane.md)
gives \(D\le X^{\beta/3+o(1)}\), a contradiction.
Thus \(P\) is a candidate, completing the upper implication.

## Construction for arbitrary smaller lists

Use a constant point at a cube level. Otherwise put
\(H=X^{\sigma/3-\delta'}\) with
\(0<\delta'<\min(\sigma/3,\epsilon)\).
By [Pencil](Dec31FRPencil.md) there are at least
\(H^{2/3-o(1)}\) distinct prime denominators \(p\asymp_n H\)
of suitable points satisfying (1) with one fixed pair \(b,d\).
Each modulus through \(X\) has at most \(O_{\sigma,\delta'}(1)\)
prime factors of this size. By averaging, some such \(p\) divides
at most
\[
     O_{\sigma,\delta'}(X^{\alpha+2\sigma/9-\epsilon})
                H^{-2/3+o(1)}=o(X^\alpha)
\]
of the tested moduli. Omit just those. For every remaining modulus
the same rational point supplies compatible hits by planar rounding
with
\[
                      \|Z_q\|_\infty\ll_n qH
                                \le q^{4/3} O_n(X^{-\delta'}).
\]
In particular the gain condition holds for any fixed threshold
for all large \(X\). This proves item 3.

The construction gives a uniform explicit height exponent in the
size of an arbitrary list. At the matching upper exponent the
required tables remain open. The sharp comparison concerns the
test with the extra congruence. Without (1), the interval between
\(2\sigma/9\) and \(\sigma/2\) remains.
