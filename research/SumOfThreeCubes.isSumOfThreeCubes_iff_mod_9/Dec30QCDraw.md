# Six coherent rows below height exponent \(7/5\)

Let \(m\ne0\) be a signed integer. Use the maximum norm on integer
triples, \(F(X)=\sum X_i^3\) and \(J(X)=(X_i^2)_i\). A **row** assigns
an integer triple \(T(q)\) to each positive integer \(q\), subject to
\[
 q^2\mid F(T(q))-m,\qquad
 T(q)\equiv T(r)\pmod q\quad(q\mid r).
\]
The compatibility condition holds within each row.

**Theorem.** If \(m\not\equiv4,5\bmod9\), there are six rows and a
constant \(C>0\) such that at every positive \(q\) one can choose an
index \(i\) with
\[
                       \|T_i(q)\|\le Cq^{139/100}.
\]
For each fixed \(b\ge1\), a single index works at every \(q=b^j\),
\(j\ge1\). Both conclusions hold simultaneously. More generally any
height exponent strictly above \(25/18\) works with its own rows and
constant. A list of \(6r\) rows, \(r\ge1\), lets one choose a single
index for all moduli supported on **any fixed set of at most \(r\)
primes**, as well as a choice at each unrestricted modulus. These
conditions each imply admissibility by taking \(q=3\).

The index at an unrestricted modulus can depend on that modulus.
A selection across indices need not satisfy the compatibility condition.
The [single-row construction](Dec29FXMoving.md) has a different
quantifier. On a prescribed bounded number of prime factors the
[earlier list](Dec30QCRay.md) attains \(4/3\) with an exponential
row count. The [small constant needed for recovery](Dec29ICNOctant.md)
remains out of reach. No integral representation of general \(m\)
is deduced here.

## Stronger quantitative statement

Fix an integer \(M\ge1\), reals \(\beta\ge0,\ \sigma>0\) with
\(\sigma+3\beta<2\). Write \(W=q^\beta\).
Call \(x=T_i(q)\) good at \(q\) if all of the following hold.

* \(\|x\|W\le Cq^2\).
* Every nonzero \(v\) with \(q\mid3v\cdot J(x)\) satisfies
  \(W^2\le Cq\|v\|\).
* Every nonzero \(v\) with \(v_i x_j^2\equiv v_j x_i^2\bmod q\)
  for all \(i,j\) satisfies \(W\le C\|v\|\).
* There are three linearly independent integer vectors \(u\)
  with \(q\mid u\cdot J(x)\) and \(\|u\|W\le Cq\).

For admissible \(m\) there are \(C>0\) and \(M\) rows with
\(\|T_i(q)\|\le q^2\) everywhere and the following joint constraint.
Choose **any** nonempty subset \(I\) of the indices and one positive
modulus \(q_i\) per \(i\in I\) at which that row fails to be good.
Then
\[
          \left(\prod_{i\in I}q_i\right)^\sigma
            <\operatorname{rad}\left(\prod_{i\in I}q_i\right).       \tag{1}
\]
The radical is the product of the distinct prime divisors.
[Draw.Guard](Dec30QCDrawGuard.lean) and
[Draw.Family](Dec30QCDrawLimit.lean) give these definitions.
[family_iff](Dec30QCDrawIff.lean) proves the exact equivalence
to admissibility under the displayed parameter hypotheses.

At one modulus \(q\), if \(q^{|I|\sigma}\ge\operatorname{rad}q\)
then at least one row in \(I\) is good. Thus all rows work whenever
\(q^\sigma\ge\operatorname{rad}q\), including all sufficiently large
moduli on any fixed finite prime support. If \(M\sigma\ge1\) and
each row fails at some \(b^{j_i}\), the left side of (1) is at least
\(b\), and the right side is at most \(b\). See
[Family.powers](Dec30QCDrawPowers.lean).

There is also a support bound uniform in the primes. Suppose all
indices in \(I\) have chosen failures. For every nonempty \(J\subset I\),
allowing equality, take logarithms in (1). The resulting left side is
\(\sum_{i\in J}\sigma\log q_i\), and the right side is
\(\sum_{p\in S(J)}\log p\), where \(S(J)\) is the union of the prime
supports. All \(q_i>1\) by (1). Weight the summands on the left by
\(1/\log q_i\), and on the right by \(1/\log p\). For every incidence
\(p\mid q_i\) the first weight is at most the second, so we retain
the strict inequality
\[
                         \sigma|I|< |S(I)| .
\]
Indeed one can subtract the minimum left weight from both sides'
weights, remove an index reaching zero, and induct with the weak
inequality on the residual weights. The first subtraction contributes
a strict inequality. This is [weighted_cover](Dec30QCDrawCharge.lean)
and [gap_support](Dec30QCDrawLogGap.lean). Hence \(M\sigma\ge r\)
ensures the fixed-index claim for supports of size at most \(r\).
Taking \(\sigma=1/6,\ \beta<11/18\) gives
[six, six_per_prime and six_example](Dec30QCDrawMenu.lean).

## Finite sampling

First prescribe all moduli dividing some \(L\ge1\).
The [anchor](Dec30QCDrawAnchor.lean) is a rational solution
\((x,y,c)/d\) with \(c\ne0\) and a fixed \(B>0\) divisible by
\(30!,3m,2c^2x,2c^2y\), with \((d,B)=1\). It uses the existing
[finite avoidance result](UniformPrimeDenominatorTheorem.lean).
Let \(P\) be the primes dividing \(L\) outside \(B\) and
\(G=\prod_{p\in P}p\). At each \(p\in P\) there are at least
\(p^2/24\) pairs
\[
                   (a,b)=(c^2u^2/w^2,c^2v^2/w^2)\pmod p
\]
from nonzero triples \(u,v,w\) on \(F=m\).
[Counting](Dec30QCDrawCount.lean) gives at least
\((p^2+18p)/2\) triples. Removing the coordinate planes costs at
most \(9p\), and the remaining fibers have size at most twelve,
from at most three scalings and four square-root choices
([many_slopes](Dec30QCDrawSlopes.lean)).

Choose one pair at each prime independently. Use CRT to represent
these pairs by \(a,b\in\mathbb Z\) with
\((a,b)\equiv(x^2,y^2)\bmod B^4\). Add independent multiples of
\(B^4G\) with coefficients from \(0\) through \(L^2-1\).
Each resulting pair admits \(X\in\mathbb Z^3\) with
\[
       F(X)\equiv m,\quad
       c^2 X_0^2\equiv aX_2^2,\quad
       c^2 X_1^2\equiv bX_2^2\pmod{L^2}.                           \tag{2}
\]
The [composite Hensel argument](Dec30QCDrawSeed.lean) first lifts
the two squares, then the scalar in \(F=md^3\), and finally inverts
the scalar. The reserve powers of \(B\) cover the possibly nonunit
derivatives. [sampled](Dec30QCDrawBundle.lean) proves (2).

For each \(d'\mid L^2\), any specified residue pair modulo \(d'\)
occurs with probability at most
\[
               B^8\,24^{\omega(d')}/(d')^2 .                       \tag{3}
\]
Indeed the choices at \(P\cap\{p:p\mid d'\}\) are fixed, and on
each digit the residue pins down a class modulo
\(d'/\gcd(d',B^4G)\). The gcd is at most \(B^4\) times the product
of these primes. See [density](Dec30QCDrawDensity.lean).

## Short directions and choice of the rows

Call the slopes wide at \(q\) if all nonzero integer vectors in
\[
             v_0\equiv av_2,\quad v_1\equiv bv_2\pmod q
\]
have norm at least \(D=\lfloor q^\beta\rfloor\). For a shorter
vector let \(g=\gcd(q,v_2)\). Then \(g\mid v\), \(g\le D\), and
for a given \(v/g\) the pair \(a,b\) is fixed modulo \(q/g\).
There are at most \((3D/g)^3\) possibilities for \(v/g\).
Summing (3) gives
\[
  \Pr(E_q)\ \le\ 27 B^8 \tau(q)\,24^{\omega(q)}D^3/q^2,
                \qquad E_q=\{\text{failure of width at }q\}.
\]
This is [thin_count](Dec30QCDrawThin.lean). For every \(\epsilon>0\),
\(\tau(q)\,24^{\omega(q)}\ll_\epsilon q^\epsilon\) by the
[elementary factorization bound](Dec30QCDrawLoss.lean).

Choose \(t,\rho,\epsilon>0\) so
\(1+M\rho<t\) and \(\sigma t+3\beta+3\epsilon=2\).
For \(R\mid L^2\) define the score of one sample to be
\[
           Z_R=1+H
             \sum_{\substack{Q\le q,\ q\mid L^2\\
                         \operatorname{rad}(q)\mid R}}
                  1_{E_q}q^{\sigma t}.
\]
Here \(H\ge1\) is arbitrary and \(Q\) is then taken sufficiently
large, independently of \(L\). The bound just proved gives
\(q^{\sigma t}\Pr(E_q)\ll q^{-2\epsilon}\). For any finite sum,
\[
   \sum_{\operatorname{rad}(q)\mid R}q^{-\epsilon}
                  \ll_{\epsilon,\rho} R^\rho ,
\]
since \(q=u^k v\) with \(u\) maximal and \(v\mid R^k\), taking
\(k\epsilon>1\). This uses the divisor bound for \(R^k\) and a
convergent power sum ([smooth](Dec30QCDrawSmooth.lean)).
Consequently [the uniform cutoff](Dec30QCDrawEnvelope.lean)
gives \(\mathbb E Z_R\le 2R^\rho\).

Choose \(M\) independent samples. The expected sum of
\(R^{-t}\prod_i Z_R(i)\) over \(R\mid L^2\) is bounded by
\(2^M\sum_{R\ge1} R^{M\rho-t}\), a constant independent of \(L\).
Choose \(H\) strictly larger than this bound and a tuple with the sum
less than \(H\). For any nonempty \(I\) with failures \(E_{q_i}\)
at \(q_i\ge Q\), put \(R=\operatorname{rad}(\prod q_i)\).
Then \(\prod_i Z_R(i)\ge H(\prod_{i\in I}q_i)^{\sigma t}\).
Comparing with \(HR^t\) gives (1).
The finite arguments are [sieve](Dec30QCDrawSieve.lean)
and [rare](Dec30QCDrawRare.lean).

## Lattice reduction and passage to all moduli

Write \(\Lambda=\{v:q\mid v\cdot(a,b,1)\}\).
For wide slopes, \(D^3\le q^2\), and \(HD\ge16q\), there are three
independent members of \(\Lambda\) of norm at most \(H\), and all
nonzero members have norm at least \(D^2/(16q)\). Here \(H\) denotes
an integer radius. The following proof uses pigeonhole counts only.

Take a shortest nonzero member \(u\) of norm \(l\), with
\(|u_i|=l\). Cross products of members lie on the modular line
defining width. If \(D^2>16ql\), take the integer grid of side
\(h=\lfloor(D-1)/(2l)\rfloor\). Label a point \(x\) by
\(x\cdot(a,b,1)\bmod q\) and \(\lfloor x_i/l\rfloor\).
There are fewer labels than points. The difference \(v\) in a
collision is independent of \(u\) by minimality of \(l\), and
\(0<\|u\times v\|<D\), a contradiction
([smallest_lower](Dec30QCDrawLeast.lean)).
To leave a plane \(n^\perp\) containing \(u\), take the grid of
side \(H\). For \(|n_j|=\|n\|\), append the label
\(\lfloor((u\times x)_j+2Hl)/D\rfloor\). There are again fewer
labels than points. If a collision difference were in the plane,
\(u\times v\) would have maximum coordinate at \(j\), of size
strictly less than \(D\). This proves
[escape](Dec30QCDrawEscape.lean) and
[tangent_frame](Dec30QCDrawFrame.lean).

By (2), scaling the first two coordinates of this frame by \(c^2\)
gives a frame for the tangent congruence at \(X\). Reduce \(X\)
modulo \(q\) times those three vectors. The output retains the level
modulo \(q^2\) by Taylor expansion. Taking
\(H=\lceil32q^{1-\beta}\rceil\) gives the first and fourth good
bounds with a fixed constant. For the second, a tangent vector \(v\)
at the output gives \(3c^2m(v_0,v_1,c^2v_2)\in\Lambda\).
For the third, a normal vector \(v\) gives
\(m(c^2v_0,c^2v_1,v_2)\) on the modular line. These transports
require no unit-coordinate assumption. See
[guard_good](Dec30QCDrawGuard.lean).

Truncate any oversized representative by reducing it modulo \(q^2\).
At \(q<Q\) the bound \(\|T_i(q)\|\le q^2\) already gives all
four estimates upon enlarging \(C\). Therefore the joint constraint
for width failures implies (1) for the representatives at every
divisor of \(L\), with uniform constants
([batches](Dec30QCDrawBatch.lean)). Finally use \(L=N!\) and an
ultrafilter refining the tails in \(N\). Every entry stabilizes along
it because its possible values lie in a fixed finite box. The row
conditions and every instance of (1) involve finitely many entries
and pass to the resulting family ([families](Dec30QCDrawLimit.lean)).

## Lean replay

The family, estimates and selection results are proved in Lean 4.33.1
in the namespace `ThreeCubesResearch.QC.Draw`.
[Dec30QCDrawPowers](Dec30QCDrawPowers.lean) imports all 42 modules.
Their external imports are `Dec29FXMeshLevel`, `Dec30QCKitChoose`, `Dec30QCKitRow`, `Dec30QCKitUpper`, `InertPrimeCancellation`, `SplitPrimeFourierCounts`, `SplitPrimePairZero`, `SplitPrimeSpectral`.
The height exponent is stated in the equivalent product form used by
`Guard`. For example `six_example` takes \(\beta=61/100\).
Local axiom checks for the main statements list only
`propext`, `Classical.choice`, `Quot.sound`.
