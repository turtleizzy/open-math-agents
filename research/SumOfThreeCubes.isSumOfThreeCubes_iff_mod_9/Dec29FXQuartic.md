# Prescribing growth with independent squared coordinates at every prime

Let \(F(X)=X_1^3+X_2^3+X_3^3\), \(J(X)=(X_i^2)_i\). Fix a nonzero
integer \(n\not\equiv4,5\bmod9\). Given \(U\in\widehat{\mathbb Z}^3\)
with \(F(U)=n\), use the height function
\[
 M(q)=\min\{\|T\|:T\in\mathbb Z^3,\quad
               T\equiv U\bmod q,\quad F(T)\equiv n\bmod q^2\}
\]
with maximum norm. The minimum exists by taking any representative
modulo \(q^2\). Minimizers at all positive integers \(q\) are
automatically compatible.

**Theorem.** There is a constant \(A=A_n>0\) with the following
property. Suppose \(R\) on positive integers is positive,
nondecreasing and unbounded, with
\[
       R(q)\ll q^{2/5}/\log(2q)^A,\qquad
       R(gq)\ll g R(q)\quad(g,q\ge1).
\]
Then one can choose \(U\) such that at **every** prime \(p\) the three
entries of \(J(U_p)\) are linearly independent over \(\mathbb Q\), and
\[
               0<\limsup_{q\to\infty} M(q)R(q)/q^2<\infty .        \tag{1}
\]
In particular one can achieve the upper bound
\(O_n(q^{8/5}\log(2q)^A)\), with the order attained infinitely often,
or prescribe any exact power strictly between \(8/5\) and 2.
For the first choice take \(R(q)=q^{2/5}/\log(2q)^A\) on the increasing
tail and make it constant at the first tail value on the initial
interval.

This improves the exponent \(34/21\) of the
[seven-point construction](Dec29FXGeiser.md) under the independence
requirement. The upper bound there has additional properties for
dyadic maxima and counts of large values. The result here is about
limsup and global upper bounds. It leaves open how small the exponent
can be and gives no integral point. It uses a one-dimensional
distribution at all sufficiently large odd primes and a nested
selection of approximants at 2.

## The local points away from 2

Write \(Q(v)=v_1^2+v_2^2+v_3^2\), a quadratic form with no nonzero
rational zero. Call \(p\) good if \(p>10^4\) and \(p\nmid n\).
Let \(S\) be the finite set of remaining odd primes.

At each good prime work on the projective curve
\[
        x^4+y^4+z^4=0,\qquad x^3+y^3+z^3=n t^3.
\]
It is smooth and geometrically integral of genus 19. To see this,
project to the smooth plane quartic in \(x,y,z\). This quartic is
geometrically integral by smoothness and Bézout. Its intersection
with \(F=0\) consists of twelve simple points. Proportional gradients
would force all nonzero entries equal, impossible in this
characteristic. Away from the intersection the projection is étale
of degree three. At each intersection a local parameter is the cube
of the coordinate \(t\) in a suitable affine chart, up to a unit,
so the cover is smooth and totally ramified. A function with a simple
zero is not a cube, proving geometric irreducibility by the cubic
equation over the function field after choosing a chart there.
Riemann–Hurwitz gives \(2g-2=3(2\cdot3-2)+2\cdot12=36\).
By the [Hasse–Weil bound, Theorem 3.11](https://mathe2.uni-bayreuth.de/stoll/teaching/ArithHypKurven-SS2014/Skript-ArithHypCurves-pub-screen.pdf#page=15)
there are at least \(p+1-38\sqrt p\) points over \(\mathbb F_p\).
Discarding the points with a zero coordinate costs at most 48.
There remain at least \(p/2\) points.

Choose uniformly among those points, take \(t=1\) and lift uniformly
one digit at a time on the same smooth affine curve. At each step
there are \(p\) lifts, by the independent gradients. This gives
\(F(U_p)=n,\ Q(J(U_p))=0\). A projective gradient modulo \(p^k\)
in this support has at most 12 preimages on the affine curve modulo
\(p^k\). Each of \(x/z,y/z\) has at most two choices by the unit
square roots, and then \(z\) has at most three choices by the unit
cube roots, since \(p\nmid n\). Thus for a primitive integer vector
\(v\) the probability that it lies on the gradient line modulo \(p^k\)
is bounded by
\[
                      C p^{-k}\,\mathbf1_{p^k\mid Q(v)},\qquad C=24 .
                                                                    \tag{2}
\]
The distribution on projective gradients has no atoms. A fixed
rational linear condition cuts out at most two points of the smooth
projective conic \(Q=0\). Hence almost surely the squared coordinates
are independent over the rationals.

At every \(p\in S\) use the [open local chart](Dec29FXMeshMetric.md#local-law)
with \(z\) a unit and projective gradient
\(\lambda=(x^2/z^2,y^2/z^2)\). There are integral local points with
\(xyz\ne0\) and \(z\) a unit by the
[local construction](Dec29FXMesh.md#the-local-choices).
The Jacobian of \(\lambda\) in \(x,y\) on \(F=n\) is
\(4xy n/z^7\ne0\), so we can take an open ball of \(\lambda\)'s with
uniform measure and lift by the analytic inverse. In particular the
analogue of (2) is \(O_p(p^{-2k})\), and no rational linear relation
holds almost surely. At one fixed \(\ell\in S\) take **two** such
balls whose lifts have different first coordinates modulo \(\ell^e\)
for some fixed \(e\ge1\). These exist by varying \(x\) in the initial
open chart and shrinking. Use independent choices at all odd primes
and take both options at \(\ell\). We will select one of them at the end.

## A counting observation

For any modulus \(d\) and primitive line modulo \(d\), the number
of primitive integral triples of size at most \(H\) on that line
modulo \(d\) is
\[
                         \ll 1+H^2/d+H^3/d^2.                         \tag{3}
\]
Indeed, if all the triples are collinear with the origin there are
at most two, by primitivity. Otherwise apply the
[finite box bound](Dec29SevenRank.lean).
Every cross product is divisible by \(d\), and every triple
determinant by \(d^2\), by subtracting multiples of a fixed
representative of the line. Every nonzero difference has size at
least \(d/(2H)\), by taking its cross product with one of two
independent vectors in the set. Thus even the term coming from
successive differences on one line is \(O(H^2/d)\). Alternatively Minkowski's product
bound in the rank of the independent short vectors gives (3),
since the lattice in the span has covolume at least \(d\) in rank
two and \(d^2\) in rank three.

## The choice at 2

Take an open ball of admissible \(\lambda\)'s at 2 as for the primes of
\(S\), fixing a starting class modulo \(2^{h_0}\) with \(h_0\)
sufficiently large. We construct a single \(\lambda_2\) in the ball,
a sequence of strictly increasing positive integers \(h_j\), and
primitive vectors \(w_j\), for \(j\ge1\). Use the notation
\[
                W_j=R(2^{h_j}),\qquad D_j=\log_2 W_j .
\]
We will have \(D_j\ge h_{j-1}^2\) and \(D_j\le(2/5)h_j+O(1)\).
In fact we can require \(D_j\ge j^{12}\). The properties needed are
as follows.

* All three entries of \(w_j\) belong to \([W_j/2,W_j]\),
  the third is odd, and
  \[
       (w_{j,1},w_{j,2})\equiv w_{j,3}\lambda_2\bmod 2^{h_j}
                \quad\text{but not modulo }2^{h_j+1}.
  \]
* We have \(w_j\equiv(1,0,0)\bmod p\) for \(p\in S\) and also
  modulo \(\ell^e\). Moreover
  \[
                 \sum_{\substack{p\ \mathrm{good}\\p\mid Q(w_j)}}1/p
                                            \le D_j^{-1/8}.           \tag{4}
  \]
* If a primitive \(v\) of size at most \(2^{4k/9}\) is on the line of
  \(\lambda_2\) modulo \(2^k\), for \(k>6h_0/5\), then
  \(v=\pm w_j\) for some \(j\).
* The coordinates \(1,\lambda_{2,1},\lambda_{2,2}\) are linearly
  independent over \(\mathbb Q\).

Here is the induction. Suppose the line through precision
\(m=h_{j-1}\) is fixed. Take \(h=h_j\) arbitrarily large, with
\(W=W_j,\ D=D_j\) as above. Choose an extension of the old line
through precision \(m+1\) different, when \(j>1\), from that of
\(w_{j-1}\). Prescribe the third coordinate of \(w=w_j\) to be 1
modulo \(2^{m+1}\) and its first two coordinates to be that extension.
Prescribe \(w\equiv(1,0,0)\) at all odd primes up to \(D^{1/4}\),
taking \(D\) large enough to include \(S\), and also modulo \(\ell^e\).
The combined modulus is \(M=W^{o(1)}\), by
\(\log M=O(m+D^{1/4}\log D+1)\). Draw uniformly in this residue
class in the stated box. After successful selection use the line of
\(w\) up to precision \(h\).

The probability that \(w\) is imprimitive is \(o(1)\). At primes
\(D^{1/4}<p\le W^{1/2}\) the individual probability is \(O(p^{-3})\)
by CRT and tiling the box. For larger common primes ignore the
congruences, counting at most
\(\sum_{W^{1/2}<p\le W}O((W/p)^3)=O(W^2)\) triples, out of
\(W^{3-o(1)}\) initial choices. Likewise any fixed finite set of
rational planes through the origin costs \(o(1)\). Enumerate primitive
integral linear forms and avoid the first \(j\) of their kernels,
taking \(h\) large enough that their values have size below \(2^h\)
on the box. This proves the last property for the eventual line.

At the same intermediate primes the probability that \(p\mid Q(w)\)
is \(O(1/p)\) by counting roots in the last variable and tiling.
No prescribed odd prime divides \(Q(w)\), and only \(O(1)\) primes
above \(W^{1/2}\) can divide the nonzero integer \(Q(w)\le3W^2\).
Thus the expected sum on the left of (4) is \(O(D^{-1/4})\),
so (4) too costs only \(o(1)\).

It remains to justify the property involving \(2^{4k/9}\).
Throughout let \(m<k\le h\), \(V=2^{4k/9}\), and suppose that a
primitive \(v\) of size at most \(V\) lies on the line of \(w\bmod 2^k\).
Assume also that \(w\) is primitive.

* For \(k\le6m/5\) and \(j>1\), the cross product of \(v,w_{j-1}\)
  is divisible by \(2^m\). Its size is at most
  \(2V W_{j-1}\ll 2^{14m/15}\), so it vanishes. This would give
  \(v=\pm w_{j-1}\), excluded by the first changed digit. Require
  \(h_1\) sufficiently large to start this argument. At the initial
  step this range is excluded from the third property.
* For \(k\ge19D/10\) the cross product of \(v,w\) is divisible by
  \(2^k\) and has size at most \(2 V W <2^k\). Thus \(v=\pm w\).
* For \(6m/5<k\le D/2\), the number of candidate \(v\) on the old
  line is \(O(1+V^2 2^{-m}+V^3 2^{-2m})\) by (3). Each has odd third
  coordinate. For each \(v\), the first two entries of \(w\) are
  prescribed modulo \(2^k\) upon fixing the third. Since
  \(2^k M=o(W)\), tiling the progressions bounds the probability
  by \(O(2^{-2(k-m)})\). The total for this \(k\) is therefore
  \[
       O\big(2^{-2(k-m)}+2^{m-10k/9}+2^{-2k/3}\big).
  \]
  The sum is arbitrarily small on taking \(h_0\) large.
* For \(D/2<k<19D/10\), ignore all prescriptions and use (3) for
  \(w\) at each of \(O(V^3)\) possible \(v\). The probability,
  counting only primitive \(w\), is
  \[
      \ll W^{o(1)}\big(2^{4k/3-3D}+2^{k/3-D}+2^{-2k/3}\big).
  \]
  All three exponents are at most \(-D/3\), and summing costs
  \(o(1)\).

Hence suitable \(w_j\) exist at each stage. This completes the
construction with the indicated fixed starting cutoff. Lift the
resulting dyadic line in its open chart to \(U_2\), independently of
the choices at odd primes.

## The odd divisor estimate

Write
\[
 f(b)=\sum_{\substack{a\mid b\\a\ \mathrm{supported\ on\ good\ primes}}}
                          C^{\omega(a)},\qquad b\ge1 .
\]
Here \(\omega\) counts distinct prime factors. We have
\(f(b)\ll_\epsilon b^\epsilon\) for any fixed \(\epsilon>0\) by the
usual divisor bound, since the factors at good prime powers are
\(1+C\nu_p(b)\). For any line modulo \(2^k\) as in (3), any
\(2^k\le H^{3/5}\) and \(H\ge2\), one has with a fixed \(K\)
\[
    \sum_{\substack{0<\|v\|\le H\\v\ \mathrm{on\ the\ line}}} f(Q(v))
                   \ll \frac{H^3}{2^{2k}} \log(2H)^K.                 \tag{5}
\]

Here are details to avoid any uniformity issue for divisor estimates
in moving progressions. For \(b\le3H^2\) group the good prime factors
with multiplicity. Those above \(H^{1/8}\) are bounded in number and
give a bounded factor. Split the rest into blocks of product at most
\(H^{1/4}\), ending a block as soon as its product exceeds \(H^{1/8}\).
There are at most 20 blocks for large \(H\). As
\(f(b_1b_2)\le f(b_1)f(b_2)\),
\[
           f(b)\ll \sum_{\substack{d\mid b,\ d\le H^{1/4}\\
                         d\ \mathrm{supported\ on\ good\ primes}}}
                                   f(d)^{20}.
\]
Let \(\rho(d)\) be the proportion of triples modulo \(d\) with
\(d\mid Q(v)\). This function is multiplicative and
\(\rho(p^a)\le 3/p^a\) at the good primes. At exponent one count
roots in the last variable. The primitive part has smooth lifting
and contributes at most \(2/p^a\). For \(a\ge2\) the remaining part
contributes \(p^{-3}\rho(p^{a-2})\), proving the estimate by induction
with \(\rho(1)=1\).

Since \(d2^k\le H\), tiling and CRT give
\(O(H^3 2^{-2k}\rho(d))\) triples in the sum for each \(d\).
Finally the sum of \(f(d)^{20}\rho(d)\) is bounded by
\[
      \prod_{p\le H^{1/4},\ p\ \mathrm{good}}
               \left(1+\sum_{a\ge1}3(1+Ca)^{20}/p^a\right)
                    \ll \log(2H)^K .
\]
Indeed the inner sum is \(O(1/p)\), and \(\sum_{p\le H}1/p
\ll\log\log(3H)\) follows even by the Euler product at
\(1+1/\log H\). This proves (5). No effort is made to optimize \(K\).

## Bounding the shortest vector

Write \(\Lambda(q)\) for the lattice of integer triples on the
projective gradient line modulo \(q\), determined by CRT. We show
almost surely that
\[
        \min_{0\ne v\in\Lambda(q)}\|v\|\gg R(q)
                        \quad\text{for every }q.                      \tag{6}
\]
It suffices to treat primitive vectors. If \(v=g w\) with \(w\)
primitive, then \(w\in\Lambda(q/(g,q))\), and the second hypothesis
on \(R\) gives the result for \(v\).

First, \(w_j\) cannot lie on a gradient line modulo a prime of \(S\)
because its third coordinate vanishes there and the gradient has a unit
third coordinate. By (2) and (4), the probability that \(w_j\) lies
on even one good line modulo its prime is \(O(D_j^{-1/8})\), summable
in \(j\). Thus almost surely every sufficiently late \(w_j\) lies
in \(\Lambda(q)\) only for divisors of \(2^{h_j}\), which suffices
since \(\|w_j\|\ge R(2^{h_j})/2\). For any single fixed nonzero
primitive vector there are only finitely many possible primes, by
(2) and positivity of \(Q\). The independence of squared coordinates
bounds the exponent at each. This observation almost surely applies
simultaneously to every fixed vector and deals with any finite exceptions.

Let \(H\ge2\) be dyadic. Exclude all \(\pm w_j\), and count primitive
\(v\) with \(H<\|v\|\le2H\). For these, membership in \(\Lambda(q)\),
where
\[
              q=2^k a c,\qquad
   a\ \mathrm{supported\ on\ good\ primes},\quad c\ S\text{-smooth},
\]
implies \(2^k\ll H^{9/4}\) by the third property at 2. Put
\(Y=H^{5/2}\log(2H)^{5A/2}\), where \(A>(K+|S|+2)/5\).
We bound the expected number of occurrences at any \(q\ge Y\),
counting multiplicities. For fixed \(k,v\) with
\(v\in\Lambda(2^k)\), the upper bound by (2) and independence is
\[
  \ll_n
       \sum_{\substack{a\mid Q(v)\\a\ \mathrm{supported\ on\ good\ primes}}}
       \frac{C^{\omega(a)}}a
       \sum_{\substack{c\ S\text{-smooth}\\ c\ge Y/(2^k a)}} c^{-2}.
                                                                    \tag{7}
\]

If \(2^k\le H^{3/5}\), bound the last sum by
\(O_n(\log(2Y)^{|S|}(2^k a/Y)^2)\), using dyadic intervals
and the elementary \(O_n(\log(2X)^{|S|})\) count of \(S\)-smooth
integers up to \(X\). Since \(a\le Q(v)\le12H^2\), (5) gives for
this \(k\) a total
\[
                 \ll_n H^5\log(2H)^{K+|S|}/Y^2.
\]
The sum over \(k\) and dyadic \(H\) converges.

For \(2^k>H^{3/5}\) use the bound \(O_n(2^k a/Y)\) on the last
sum, since the reciprocals of \(S\)-smooth integers are summable.
By (3) and the subpower estimate for \(f\), the total for this \(k\)
is
\[
 \ll H^{o(1)}\,\frac{2^k+H^2+H^3/2^k}{Y}\ll H^{-1/10+o(1)} .
\]
Again the sum converges. Thus only finitely many exceptional dyadic
boxes occur almost surely. If \(q<Y\) then \(R(q)\ll H\), by
monotonicity and the first condition on \(R\), which proves (6).
Both options at \(\ell\) enjoy these conclusions simultaneously.

## Returning to representatives

The [lattice transference argument](Dec29Seven.md#three-lattice-bounds)
gives three independent integral vectors of size \(O(q/R(q))\) in
the lattice perpendicular modulo \(q\) to the gradient. Subtract \(q\)
times integer combinations of these from any representative of \(U\)
modulo \(q^2\), rounding the real coefficients. This preserves the
two congruences by Taylor expansion and gives the upper half of (1).

Put \(d=2^{h_j}\), and write \(T,T'\) for minimizing representatives
at \(\ell^e d\) for the two choices at \(\ell\). Both are congruent
to the same \(U_2\bmod d\), and their cubic sums are congruent modulo
\(d^2\). Expansion about \(U_2\) gives
\[
                        d^2\mid w_j\cdot(T-T')
\]
because \(w_j\) is a multiple of \(J(U_2)\bmod d\) and 3 is a dyadic
unit. The integer on the right is nonzero, by
\(w_j\equiv(1,0,0)\bmod\ell^e\) and the differing first coordinates.
Consequently
\[
               \max(\|T\|,\|T'\|)\ge d^2/(6 R(d)).
\]
One choice works for infinitely many \(j\), and monotonicity of
\(R\) gives the positive limsup in (1). This completes the proof.

## Verification scope

[QuarticCount](Dec29FXQuarticCount.lean) checks the primitive
count (3) with explicit constants, and equality up to sign for
primitive vectors on one line modulo a modulus exceeding twice
the product of the two sizes. [QuarticRows](Dec29FXQuarticRows.lean)
checks the nonproportionality used for the twelve simple zeros,
the positive integral quadratic form and its divisibility and size
bounds, and the final two-choice scalar lower bound at one modulus.
Both files compiled with the imports shown and printed axiom
dependencies within the three standard permitted axioms.

The curve geometry and point count, local construction, inductive
selection, divisor estimates, probability arguments, global
assembly, asymptotics and limsup assertion are on paper.
