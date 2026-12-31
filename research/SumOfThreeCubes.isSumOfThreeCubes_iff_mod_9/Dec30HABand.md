# A power gap for the best member of a finite family

Write \(F(X)=\sum X_j^3\), \(J(X)=(X_j^2)_j\), and use maximum norm.
A [row](Dec29DyadicCountRow.lean) is a family of triples \(T(q)\) with
\(F(T(q))\equiv n\bmod q^2\) and \(T(b)\equiv T(q)\bmod b\)
whenever \(b\mid q\), for positive moduli. A [hit](Dec30LCHit.lean)
of \(T\) at \(q\) is any triple \(X\equiv T(q)\bmod q\) with
\(F(X)\equiv n\bmod q^2\). All triples here have integer coordinates.

## Exact signed criterion and the remaining condition

Fix \(m\ge1\), write \(R=24\cdot200^m(m+1)!\) and consider \(m\) rows.

1. They share a rational center. There are \(D\ne0\), a triple \(A\)
   and \(M>0\) with \(DT_i(1+Mt)\equiv A\bmod 1+Mt\) for all \(t\ge0\)
   and every row \(i\).
2. For some positive constant \(C\) and each \(H\), outside a set of
   at most \((CH)^{1/(3R+2)}\) positive moduli \(q\le H\), there is
   a hit in **some** row with
   \[
       \|X\|^{18R}\le Cq^{24R+1}.
   \]
   The row and hit may depend on \(q\).
3. Each individual row has subquadratic hits on each fixed progression
   \(q=B(1+Mt)\) for arbitrary positive \(B,M\). Precisely, for each
   positive integer \(C'\) there is a \(t\ge0\) and a hit there with
   \(C'(1+\|X\|)<q^2\). There is no upper bound on \(t\).

The Lean theorem [Band.menu_iff](Dec30HABandMenu.lean) proves that
such a list exists if and only if \(n\) is an integer sum of three
cubes. Constant rows give one implication. The reverse implication is
the power gap below. [Band.signed](Dec30HABandMenu.lean) treats the
actual signed problem statement and lets the list size depend on \(n\).

For **two** rows [Band.partial_pair](Dec30HABandPair.lean) supplies
conditions 1 and 2 plus condition 3 for the first row at every
\(n\not\equiv4,5\bmod9\). In fact the [complementary bounds](Dec30HAChord.md)
give exponent \(4/3\) for the best row everywhere, without exceptions,
and [exponent \(3/2\)](Dec30HABandUpper.lean) for the first row.
[Band.signed_pair](Dec30HABandPair.lean) identifies an exact missing
step. Find a pair for which the second row also satisfies condition 3,
allowing the pair to change. Any counterexample to the original theorem
forces *every* such partial pair to have a whole progression on which
*every* second-row hit costs \(\gg q^2\).

## Lower bound with different centers

The [stronger theorem](Dec30HABandCount.lean) applies to a noncube \(n\)
and \(m\) rows, potentially with different centers \(A/D\). Assume
a common prime \(p\) and a common \(M>0\). For each row assume
\[
 F(A)=nD^3,\quad D\ne0,\quad p\mid D,\quad p\nmid A_l
 \text{ for some }l,\quad DT(g)\equiv A\bmod g\quad ((g,M)=1).
\]
This forces \(p\mid M\). In place of condition 3 it suffices that for
each power \(B=p^j\) and each positive \(C'\) there exists a \(g>0\)
coprime to \(M\) with a hit at \(gB\) satisfying
\(C'(1+\|X\|)<g^2\).

**Theorem.** For every sufficiently large \(N=p^e\) there are
\(N^{2R}\le q\le N^{3R}\) and a single positive integer
\(Z\le N^{6Rm+M}\) such that for \(1\le b\le N\) with \(b\nmid Z\),
every hit in every row at \(qb\) satisfies
\[
             \|X\|>(qb)^{4/3+1/(9R)} .
\]
This [divisibility conclusion](Dec30HABandCapture.lean) leaves at
most \(N^{1/k}\) exceptional \(b\) for every fixed positive integer
\(k\), once \(N\) is large enough.

Putting \(H=N^{3R+1}\), the exceptional sets in condition 2 and this
theorem cannot cover all \(N\) distinct moduli \(qb\).
[Band.incompatible](Dec30HABandExceptions.lean) makes the comparison
with \(k=2\). For a common center in condition 1, the
[level equation](Dec29RootBarrierLevel.lean) follows by divisibility
of \(F(A)-nD^3\) by arbitrarily large \(1+Mt\). For every
\((g,M)=1\), the modulus \(g^{\varphi(M)}\) is in that progression
and is a multiple of \(g\), so the center congruence holds at \(g\).
[Denominator descent](Dec30HABandIntegral.lean) cancels common
factors of \(D,A\) and enlarges \(M\) if necessary. Any remaining
denominator prime contradicts the theorem. The cube case has a
direct representation.

## A linear form at each pole

Take \(Q=N^R\), \(B=Q^2\). In one row put \(U=T(B)\), \(W=A-DU\).
The individual subquadratic hits imply [tangency](Dec30HABandTangent.lean)
\(B\mid J(A)\cdot W\). Indeed a hit \(X\) at \(gB\) has
\(A-DX\equiv0\bmod g\), hence \(g^2\mid 3J(A)\cdot(A-DX)\) by
the cubic expansion. A sufficiently small hit forces the dot product
to vanish, and reducing modulo \(B\) gives the claim.

Use cyclic indices and put
\[
  P=A_l^2J(U)-U_l^2J(A),\qquad
  c=F(A)(F(A)-A_{l+1}^3)(F(A)-A_{l+2}^3)\ne0 .
\]
The [moment argument](Dec30HAPortMoment.lean) gives
\(B\mid aP\cdot W\Rightarrow B\mid ac\). Thus
\(c\equiv dP\cdot W\bmod B\) for some \(d\).
Pigeonholing yields nonzero \((x,y)\) with
\(|x|,|y|\le Q\) and \(xP_{l+2}\equiv yP_{l+1}\bmod B\).
Put \(L(V)=xV_{l+1}+yV_{l+2}\). The [integer mark](Dec30HABandMark.lean)
\(z=dL(W)U_l^2\) has the property
\[
 zJ(A)\cdot V+cL(V)\equiv dL(W)A_l^2 J(U)\cdot V\pmod B .
\]
Also \(B\mid aL(W)\) implies \(B\mid ajc\) for a nonzero \(j\)
of size at most \(Q\), by taking a nonzero component of \((x,y)\).

## Simultaneous approximation

For any \(m\) integer marks \(z_i\), the elementary
[simultaneous theorem](Dec30HATorusApprox.lean) gives \(u,h,w\) with
\[
 1\le u,\quad24u\le R,\quad
 N^{R-24u}\le h\le N^{R-24u+1},\quad (h,M)=1,\quad
 0<|w|\le N^{2u-1},
\]
and all \(whz_i\) have representatives \(t_i\bmod B\) of size
at most \(N^{2R-20u-1}\).

In the induction replace the final \(-1\) in the two size bounds
by \(-s\), require \(u\ge s\) and assume
\(R\ge 24\cdot200^m(m+1)!\,s\). Set \(K=N^{24s}\),
\(H=N^{R-24s}\). Test \(h_j=1+M(H+j)\) for \(0\le j<H\).
Either some \(h_jz_i\) have simultaneous centered remainders of
size \(\le B/K\), giving \(u=s,w=1\), or there is a
[short relation](Dec30HATorusSlice.lean)
\[
 z_*\equiv \sum_i v_i z_i\bmod B,\quad v\ne0,\quad
 |v_i|\le N^{73s},\qquad |z_*|\le N^{R+(96m+48)s}.
\]

For the [dichotomy](Dec30HATorusProgression.lean) let \(t=4m+1\)
and \(e(x)=\exp(2\pi i x)\). Expand
\[
 \prod_i\left(\sum_{0\le a<K^2} e(ah_jz_i/B)\right)^t .
\]
If one remainder is too large, the [geometric sum bound](Dec30HATorusArc.lean)
bounds the absolute value by the raw number of terms divided by
\(K^t\). There are at most \(D_0=(tK^2+1)^m<K^t/2\) possible vectors
of exponent sums, called codes. Multiply the expansion by the sum of
the conjugate phases of all codes, and average over \(j\) and raw
terms. Its absolute value is at most \(D_0/K^t\). Each raw term
matches exactly one code. If there is no short relation then for any
unmatched code its phase difference has average of absolute value
at most \(1/K^t\), by the same geometric sum bound along the
progression. The coefficients in the relation would be \(M\) times
a code difference. Hence the real part of the average is at least
\(1-D_0/K^t\), a contradiction.

In the relation case remove an index \(i\) with \(v_i\ne0\) and
recurse at \(s'=200(m+1)s\). Keep the resulting \(u,h\), multiply
the new \(w'\) and the surviving residues \(t'_j\) by \(v_i\),
and take the missing residue to be
\(w'hz_*-\sum_{j\ne i}v_jt'_j\). The [size margins](Dec30HATorusDrop.lean)
absorb the coefficients. The argument uses finite sums only.

## One integer for all successful multipliers

For each row use its \(t_i\) and form
\[
 f(V)=t_iJ(A)\cdot V+whcL(V),\qquad q=hB .
\]
The [bounds and congruences](Dec30HABandForm.lean) give
\(|3f(V)|\ll N^{2R-20u}\|V\|\) and \(B\nmid f(W)\).
Indeed divisibility would imply \(B\mid wc^2j\) by cancellation,
impossible by size. Each hit at \(q\) therefore has nonzero integer
label \(f(A-DX)\). For two hits at \(q\), write \(X-Y=qV\).
The cubic expansion gives \(B\mid 3J(U)\cdot V\) and
\(h\mid 3J(A)\cdot V\). The mark congruence implies \(q\mid3f(V)\),
so \(q^2\) divides three times the label difference.

Each small hit at \(qb\) descends to \(q\). Since
\(qb\le N^{3R-24u+2}\), the smallness bound
\(\|X\|^{9R}\le (qb)^{12R+1}\) gives
\(\|X\|<N^{4R-32u+3}\). The [difference bound](Dec30HABandLock.lean)
is then \(O(N^{6R-52u+3})\), smaller than
\(q^2\ge N^{6R-48u}\). Thus all these hits within one row have the
same nonzero label of size at most \(N^{6R}\). Use \(1\) if none
exist.

Every factor of a successful \(b\) coprime to \(M\) divides the
label by the center congruence. The [remaining factors](Dec30HABandTrace.lean)
are covered by multiplying by \(M^{\lfloor\log_2 N\rfloor}\).
Taking the product of the absolute labels and this one power of \(M\)
gives the claimed \(Z\). The [divisor estimate](Dec30HABandCount.lean)
finishes the proof.

All displayed Lean results were checked with Lean 4.33.1 using
only the three standard axioms. The general existence question in
condition 3 for a second row remains open.
