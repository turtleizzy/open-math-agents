# A cyclic lattice on the compressed disk

This extends the [neighboring-face method](Dec30QCJetOuter.md)
to a negative minimum of the small pair sum. Its conclusion is
about the entire monic factor belonging to the disk, including
a precision bound on its coefficients. It does not give an
isolated integral representation.

**Matrix lemma.** Let \(K\) be a complete discretely valued field
of characteristic zero, residue characteristic three. Normalize
\(v(3)=1\), and assume \(v(K^\times)=q^{-1}\mathbb Z\)
with \(3\nmid q\). Let commuting matrices \(X,W\) over \(K\)
satisfy
\[
 v(X)\ge0,\qquad W^3=3c(1+E),\qquad v(c)=0,\qquad v(E)\ge\eta>0.
\]
Here the valuation of a matrix is the minimum valuation of its entries.
Then for \(3\nmid i\) the coefficient of degree \(i\) in
\(\det(YI-X)\) has valuation at least \(\min(\eta,1)\).

## Proof

Let \(v_0\) be minimum coordinate valuation in the original basis.
Use the function
\[
             L(z)=\min_{0\le i<3}\big(v_0(W^iz)-i/3\big).
\]
It is a nonarchimedean valuation on the vector space, with
\(L(az)=v(a)+L(z)\) for scalar \(a\). Since \(1+E\) preserves
\(v_0\), the three slots rotate exactly:
\[
 L(Wz)=L(z)+1/3,\qquad L(Xz)\ge L(z),\qquad L(Ez)\ge L(z)+\eta.
\]
The latter inequalities use commutation. In particular \(W\)
is invertible.

Choose lifts \(b_j\) of a residue-field basis of
\(\{L\ge0\}/\{L>0\}\). Then \(W^i b_j,\ 0\le i<3\), are
an orthogonal basis in the sense that
\[
 L\Big(\sum a_{ij} W^i b_j\Big)=\min_{ij}(v(a_{ij})+i/3).
\]
Indeed at any finite minimum the index \(i\) is unique because
\(3\nmid q\), and the coefficients in that slice cannot cancel
by residue independence. This also shows the basis selected in
the quotient is finite. Conversely every value in
\((3q)^{-1}\mathbb Z\) belongs to one of these three cosets.
Scale a nonzero vector to value zero by a scalar and a power of
\(W^{-1}\), expand its residue and subtract the corresponding
combination after undoing the scaling. Each repetition increases
the minimum by at least \(1/(3q)\). Completeness gives spanning.

Adjoin \(\theta^3=3c\) and use the basis
\(\theta^{-i} W^i b_j\). Orthogonality over \(K\) gives, by
rescaling entries, integral matrices for \(X\) and \(\theta^{-1} W\)
and entries of valuation at least \(\eta\) for \(E\).
Reduce modulo elements of valuation at least \(\min(\eta,1)\).
The resulting ring has characteristic three and \(\theta^{-1}W\)
is the cyclic shift of the three blocks. Hence \(X\) commutes
with that shift. Its characteristic polynomial is a cube, by
[the block proof](Dec30QCJetMatrix.lean). Indeed in block form
\(X\) has rows \((A,B,C),(C,A,B),(B,C,A)\), and changing the
three block columns by the basis
\[
               (1,1,1),\quad (0,1,-1),\quad (0,0,1)
\]
triangularizes it with \(A+B+C\) on each diagonal block.
This proves the lemma, without an extraction of a cube root of
\(1+E\) to high precision.

## Application to pair sums

Keep the notation and hypotheses of the
[neighboring-face result](Dec30QCJetOuter.md). Take
\(1/2\le\rho<r\) rational. For a constant target all weights
\(\rho<r\) are allowed. In particular
\[
 v_\rho(D)=-k,\quad v_\rho(U)=-l,\quad 0\le l<k,\quad
 s=v_\rho(S)=(1-2k-l)/3 .
\]
We set \(\delta=\min(1,\rho)\) in the linear case and
\(\delta=1\) for a constant. Define
\[
 u=\min(1-k,\delta-l,\delta+s),\qquad
 \eta=\min(1,2\delta-2k-l,3u-1).
\]

**Disk theorem.** Assume \(\eta>0\). For any of the three pair
sums \(G\) let \(H(V)=G^\flat(V)=\sum G_{3i} V^i\), and let
\(P(V)=\sum_i p_i V^i\) be its monic factor of degree \(d\)
whose roots are exactly those roots of \(H\) with valuation at
least \(3\rho\), counted with multiplicity. Then
\[
               v(p_i)+(i-d)3\rho\ \ge\ \eta\qquad (3\nmid i).
\]
In particular \(9\) divides every active exponent of each pair sum,
and of \(D\). In the constant case this applies at every
\(0<k<2/3\), regardless of the valuation of \(U\). The same is
true for a linear target when \(\rho\ge1\).

Indeed the discarded terms of the two large pair sums have
valuation at least \(-k+\delta\) and those of the third have
valuation at least \(-l+\delta\). For \(S\) they have valuation at
least \(u\), by [the norm difference bound](Dec29WildNine.md#projecting-to-degrees-divisible-by-three)
and \(v_\rho(2S-U)\ge\min(s,-l)\). Write the three pair sums as
\(A,B,U\) with the ordinary plus signs. Project
\(S^3-3ABU=3(c+\epsilon T)\) to degrees divisible by three.
The moving term disappears and any term with precisely one omitted
factor disappears. Thus at weight \(3\rho\),
\[
 v_{3\rho}\big((S^\flat)^3-3A^\flat B^\flat U^\flat-3c\big)
                                                   \ge 1+\eta .
\]
For the mixed errors from the product use
\(1+2\delta-2k-l\). For \(S^3\) use \(3u\) and \(1+s+2u\),
noting that \(s+1>1-k\ge u\).
The [compression identity](Dec30QCJetAverage.lean) expresses
the same cancellation in a truncated ring, after a common scaling
of valuation \(k\). For that use, \(3\) times any product of
two scaled omissions has valuation at least \(1+2\delta\)
for the pair sums. For \(S\) the corresponding bound
\(1+2(u+k)\ge3(u+k)\) follows from \(u+k\le1\).

First suppose \(\rho=a/q,\ 3\nmid q\). In
\(K=\mathbb Q_3(\pi),\ \pi^q=3\), put \(V=\pi^{3a}Y\).
The polynomial
\(P_0(Y)=\pi^{-3ad}P(\pi^{3a}Y)\) is monic integral.
Take \(X\) to be multiplication by \(Y\) on
\(K[Y]/(P_0)\) in the power basis. Its entries are integral
and its characteristic polynomial is \(P_0\). Put
\(W=S^\flat(\pi^{3a}X)\). Since \(H(\pi^{3a}X)=0\), the
projected congruence gives the hypotheses of the matrix lemma.
This proves the claimed estimate.

For a general rational \(\rho\), approach from below by weights
of denominator prime to three. The same monic factor is selected
eventually. All minima and the error bound are continuous.
If the endpoint is \(1/2\) in the linear case, the projected
estimate continues to hold just below \(1/2\) by the very same
norm bounds with \(\delta=\rho\), provided \(\eta>0\). Thus
the inequality passes to the limit.

After rescaling and reducing the full polynomial \(H\) at weight
\(3\rho\), the exterior factor contributes a nonzero scalar,
by the strict inequality for each exterior root. The reduction
of the interior factor has exponents divisible by three by the
estimate. Restoring the original variable triples these exponents.
The difference \(2D=A-B\) has the same minimum \(-k\) as \(A,B\)
and hence inherits the support restriction.

## Verification scope

The block argument and the coefficient vanishing in characteristic
three are proved in `Dec30QCJetBlock`, `Dec30QCJetCycle` and
`Dec30QCJetMatrix`, in that order. `Dec30QCJetAverage` is
independent. They use Mathlib. The named theorems were checked
in Lean 4.33.1 with only `propext`, `Classical.choice` and
`Quot.sound`. The valuation argument, construction of the basis
and the disk theorem are on paper.
