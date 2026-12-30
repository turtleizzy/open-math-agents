# Logarithmically many rows attain the critical height

For a signed integer \(m\), set \(F(X)=X_0^3+X_1^3+X_2^3\) and
\(J(X)=(X_i^2)_i\). Use the maximum norm. A row is a sequence of
integer triples indexed by positive integers, satisfying
\[
 q^2\mid F(T(q))-m,\qquad q\mid r\ \Longrightarrow\
 T(q)\equiv T(r)\pmod q .
\]

**Theorem.** The condition \(m\not\equiv4,5\pmod 9\) is equivalent to
existence of one sequence \(T_0,T_1,\ldots\) of rows with this property.
For every integer \(k\ge1\) there is \(E_k>0\) such that, for every
\(j\ge1\) and every set \(S\subset[1,2^j]\cap\mathbb Z\) with
\(|S|\le k\), some **single** \(i<j\) satisfies
\[
               \|T_i(q)\|^3\le E_k q^4 \qquad(q\in S).
\]
See [ShortRows and short_rows_iff](Dec30RNShort.lean). The zero target
uses the zero row. Necessity follows by taking \(q=3\) in any row.

The same infinite sequence works as \(k,j,S\) vary. For example, the
first 100 rows suffice to find one row for any three positive moduli
up to \(2^{100}\), with the same constant \(E_3\) that applies to the
first \(j\) rows up to \(2^j\) for every other \(j\). The constant
does not depend on prime support. The selected index can vary with
the moduli. There is no assertion of one uniformly short row, a small
value for \(E_k\), or an integral solution of \(F(X)=m\).

## Distribution of the bounds

Assume \(m\ne0\) is admissible. The [stronger theorem](Dec30RNLimit.lean)
gives positive constants \(C_d\) indexed by \(d\ge0\) and rows
bounded by \(q^2\) everywhere. For each \(j\ge1\) and \(1\le q\le2^j\)
there are integers \(d_i\ge0\), \(0\le i<j\), with
\[
       \sum_{i<j}d_i<4j,\qquad
       \operatorname{Guard}(C_{d_i},2/3,q,T_i(q)).
\]
Here [Guard](Dec30QCDrawGuard.lean) at constant \(C\) and exponent
\(2/3\) makes the following four assertions for \(x=T_i(q)\).

* \(\|x\|\le Cq^{4/3}\).
* If \(0\ne v\in\mathbb Z^3\) and \(q\mid3v\cdot J(x)\), then
  \(q^{1/3}\le C\|v\|\).
* If \(0\ne v\in\mathbb Z^3\) and all two-by-two minors of
  \((v,J(x))\) vanish modulo \(q\), then \(q^{2/3}\le C\|v\|\).
* There are three linearly independent integer vectors \(w\) with
  \(q\mid w\cdot J(x)\) and \(\|w\|\le Cq^{1/3}\).

For any integer \(R\ge1\) take \(C=\sum_{d=0}^{4kR} C_d\). Among
the first \(j\) rows, **strictly fewer than \(j/R\)** fail at one or
more moduli in \(S\) with this common constant. For nonempty \(S\),
sum the level bound over \(q\in S\). Each failing index costs at least
\(4kR\), while the total is strictly less than \(4kj\). This proves
[miss_bound](Dec30RNTariff.lean) and gives the stated theorem at
\(R=1\), \(E_k=C^3\).

## Why the number of prime factors disappears

Use the [finite sampler](Dec30QCDraw.md#finite-sampling) at the
divisors of \(L\). The anchor, and in particular its integers \(B,c\),
depend only on \(m\). Each prime \(p\mid L,\ p\nmid B\) supplies a
uniform pair of slopes in \(S_p\subset\mathbb F_p^2\) of cardinality
at least \(p^2/24\). These pairs are chosen independently. Lift by CRT
with fixed residues modulo \(B^4\) and add independent multiples of
\(B^4\prod p\) with coefficients uniform modulo \(L^2\). The resulting
integers \(a,b\) admit \(X\) with
\[
 F(X)\equiv m,\quad c^2 X_0^2\equiv aX_2^2,\quad
 c^2 X_1^2\equiv bX_2^2\pmod{L^2}.
\]

For \(w=(x,y,z)\) with \((x,y)\ne(0,0)\) modulo \(p\), define
\[
  1+\eta_p(w)=
  \frac{p}{|S_p|}\#\{(s,t)\in S_p:xs+yt+z=0\bmod p\}.
\]
Otherwise put \(\eta_p=0\). The weights are nonnegative, the deviations
have absolute value at most 24 and mean zero over \(z\) for each
\(x,y\). For different pairs \((s,t)\), the centered incidence
functions \(p\,1_{xs+yt+z=0}-1\) are orthogonal over all triples.
Deleting the exceptional directions after averaging over \(S_p\)
can only decrease the sum of squares. This gives
\[
 \sum_{w\bmod p}\eta_p(w)^2\le24p^2,\qquad
 \left(\sum_{w\bmod p}|\eta_p(w)|\right)^2\le24p^5 .
\]
See [orthogonality](Dec30RNPair.lean), [variance](Dec30RNVariance.lean)
and [the local estimates](Dec30RNLocal.lean).

For \(d\mid L\), \(\gcd(d,x,y,z)=1\), the probability of
\(d\mid ax+by+z\) is at most
\[
              \frac{B^4}{d}
              \prod_{p\mid d,\ p\nmid B}(1+\eta_p(w)).               \tag{1}
\]
Indeed a hit forces \(\gcd(d,x,y)=1\). The prime tests cost the
displayed local factors divided by \(p\). In the remaining digits,
translation along a Bézout direction gives at most one hit per orbit
segment of length \(d/\gcd(d,B^4\prod_{p\mid L,p\nmid B}p)\).
See [the incidence count](Dec30RNIncidence.lean).

### Averaging (1) in a short box

For any subset \(P\) of these good primes, put \(s=|P|\).
If \(Y>1\), \(\prod_{p\in P}p\le Y^{12}\) and \(48^{4s}\le Y\),
then on a cube of \(Y\) consecutive integers per coordinate we have
\[
   \sum_w\prod_{p\in P}(1+\eta_p(w))\le 9\cdot25^{24}Y^3.          \tag{2}
\]
There are at most 24 primes with \(p^2>Y\). Bound each of those
weights by 25. Write \(s'\) for the remaining count and \(A=48^{s'}\).
Expand the product over the remaining primes. A nonempty term is a
product of deviations with period \(D\) equal to the product of its primes.

* If \(D<A^2\), every complete period in the \(z\) coordinate sums
  to zero by CRT. The remainder contributes at most
  \(Y^2D\cdot24^{s'}\le Y^3 24^{s'}/A\).
* Otherwise retain a subproduct of period \(A^2\le D'\le Y\).
  This is possible by multiplying up to the first crossing, since
  \(p A^2\le Y\). Cover the box by at most \((2Y/D')^3\) complete
  cubes of side \(D'\). The sum of absolute values in each factors
  by CRT. The first moment bound gives a saving \((D')^{-1/2}\)
  relative to the volume, at cost at most 24 per prime including
  discarded factors. This gives \((2Y)^3 24^{s'}/A\).

There are at most \(2^{s'}\) such terms. Add the empty product
and restore the large primes. See [the two cases](Dec30RNTerm.lean),
[expansion](Dec30RNExpansion.lean) and [estimate](Dec30RNEstimate.lean).

Put \(D_q=(\tau(q)24^{\omega(q)})^2\). For \(q\mid L\), \(q>0\),
\(D_q^8\le X_0\) and \(q\le X_0^6\), we get
\[
 \Pr\!\left(\exists\,0\ne w=(x,y,z),\ \|w\|\le X_0,\
                    q\mid ax+by+z\right)\le K_m X_0^3/q .          \tag{3}
\]
Take \(g=\gcd(q,x,y,z)\), divide all four numbers by \(g\), and
apply (1) at \(d=q/g\) in a cube of side \(Y=2\lfloor X_0/g\rfloor+1\).
For \(g^2\le X_0\), (2) applies since \(Y^2\ge X_0\),
\(48^{\omega(q)}\le D_q\). For \(g^2>X_0\) the crude product bound
\(25^{\omega(q)}\le D_q\le g^2/D_q\) suffices. As \(g\le X_0\), we get
a total cost at most
\[
 \frac{27 B^4 X_0^3}{q}\sum_{g\mid q}
       \left(\frac{9\cdot25^{24}}{g^2}+\frac1{D_q}\right).
\]
The sum is bounded absolutely. See [union_cost](Dec30RNProbability.lean).

### From a sample to a row

Choose an integer \(H\ge1\). Fix \(U\ge16\) so large that
\(H K_m32^3\le4U\). For all sufficiently large \(q\) we can take
an integer \(l\ge1\) with \(4U l^3\le q\le32U l^3\) and apply (3)
at \(X_0=32l\). This uses the elementary
[subpower bound](Dec30QCDrawLoss.lean) on \(D_q\).
The [exceptional fraction](Dec30RNTune.lean) is at most \(1/H\).

Outside the exceptional set every nonzero \(v\) on the line
\((a,b,1)\bmod q\) has norm at least \(l^2\). In fact choose a
coordinate where \(|v_i|\) is maximal. In \([0,Ul]^3\) record
\(ax+by+z\bmod q\) and the intervals of length \(16l\) containing
the other two coordinates. There are at most \(q(U/8)^2<(Ul+1)^3\)
records. Two points with the same record give a nonzero difference \(w\).
If \(v\cdot w=0\), its remaining coordinate would be smaller in
absolute value than \(32l\), contradicting the exclusion in (3).
Thus \(q\le|v\cdot w|\le3Ul\|v\|\).
See [escape_line and widen](Dec30RNEscape.lean).

Apply the previous [compression](Dec30QCDrawClip.lean) and
[guard](Dec30QCDrawGuard.lean) arguments with \(q^\beta=l^2\),
so \(0\le\beta\le2/3\) and \(q^{2/3}\le32Uq^\beta\).
Increasing the constant by \((32U)^2\) covers all four estimates.
The finitely many small moduli use the unconditional \(q^2\)
bound on representatives and a further fixed increase. Each new
representative at \(q\) retains the residue of the same \(X\bmod q\)
and satisfies the cubic congruence modulo \(q^2\). Thus choices at
different moduli, even with different \(H\), preserve compatibility.
See [fit_all](Dec30RNAlign.lean) and [light](Dec30RNLight.lean).

### Ordered selection and the limit

Use \(H=4^d\) for every \(d\ge0\) on the same finite sample space.
At each \(q\mid L\) take the smallest successful \(d\) for that sample.
It exists because a nonempty event in a finite uniform space has
probability bounded below. With this choice
\(\Pr(d>h)\le4^{-h}\), hence
\(\mathbb E[2^d]\le1+\sum_{h\ge0}2^{-h}=3\).
See [assignment](Dec30RNLevels.lean), [sampling](Dec30RNSampler.lean)
and [the moment estimate](Dec30RNMoment.lean).

Draw \(N\) independent samples. For each \(1\le j\le N\) and each
divisor \(q\le2^j\) of \(L\), charge
\(2^{\sum_{i<j}d_i(q)}/16^j\).
The expected total is bounded by
\(\sum_{j\ge1}(3/8)^j=3/5\). Some selection has every charge
strictly below one. This gives the desired bound on all prefix sums
[at once](Dec30RNCover.lean).

Finally take \(L=N!\) and pass to an ultrafilter limit. At each fixed
\(i,q\) the triples lie in a finite box. Every congruence and every
fixed prefix test passes to the limit by simultaneous stabilization
of its finitely many entries. [series_iff](Dec30RNLimit.lean)
formalizes this step in Lean 4.33.1. The proofs use only
`propext`, `Classical.choice` and `Quot.sound`.
