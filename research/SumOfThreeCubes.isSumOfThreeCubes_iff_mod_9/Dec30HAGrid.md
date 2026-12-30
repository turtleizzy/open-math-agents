# A finite grid criterion for an integer solution

For an integer \(n\) let \(F(X)=X_0^3+X_1^3+X_2^3\) and use the
maximum norm. A [row](Dec30HA.md) \(T\) is compatible under divisibility
and satisfies \(q^2\mid F(T(q))-n\) at every positive modulus.
A [hit](Dec30LCHit.lean) at \(q\) for this row is any integer triple
\(X\) with
\[
                 X\equiv T(q)\pmod q,\qquad q^2\mid F(X)-n.
\]
In particular a hit descends to every divisor of \(q\).

## Statement

Fix \(m\ge1\) rows \(T_0,\ldots,T_{m-1}\). Let \(I=\{0,\ldots,m-1\}\).
Choose primes \(p_{i,s}\) for \(i\in I,\ s\subseteq I\), requiring
\(p_{i,s}\ne p_{j,t}\) whenever \(s\ne t\). Put
\[
 W=\prod_{i\in I}\left(2^m\prod_{s\subseteq I}p_{i,s}\right).
\]
For \(L\ge0\) put \(K=2^L\). The construction below gives moduli
\(q_x\) at cells \(x\in\{0,\ldots,L\}^m\), and common divisors
\(q_{xy}\) for touching cells \(\|x-y\|_\infty\le1\). They satisfy
\[
          K^m/W\le q_{xy}\le q_x\le K^m.
\]

**[Crossing theorem](Dec30HACrossing.lean).** Fix a set \(P\) of triples.
Assume each \(q_x\) admits a hit in \(P\) for at least one row, and
each \(q_{xy}\) admits at most one hit in \(P\) per row. Then some
\(X\in P\) is a hit for the same row at two coprime cell moduli.

**[Recovery theorem](Dec30HAGridCriterion.lean).** If in addition
\[
             W^4(3\|X\|^3+|n|)<K^{4m}
                     \quad\text{for every }X\in P,
\]
then \(n\) is a sum of three integer cubes. Indeed the product of
the squares of the two coprime moduli divides \(F(X)-n\), and its
size forces equality.

These hypotheses only concern one finite grid. In particular a
bound \(o(q^{4/3})\) on the best of the rows would suffice on these
grids if arbitrary hits of each fixed row at each common divisor were
separated by \(\gg q^{4/3}\). The [sharpness result](Dec30HASharp.md)
illustrates the significance of the separation scale.

## Construction of the moduli

For \(0\le j<L\) put \(s_j(x)=\{i\in I:j<x_i\}\). Let
\(w_s(x,y)\) count the levels with \(s_j(x)=s_j(y)=s\).
Define
\[
 B_i(x,y)=\prod_{s\subseteq I}
   p_{i,s}^{\lfloor\log_{p_{i,s}}(2^{w_s(x,y)})\rfloor},
 \qquad q_{xy}=\prod_{i\in I} B_i(x,y),\qquad q_x=q_{xx}.
\]
By [counting levels](Dec30HAGridWeight.lean) one obtains
\(\sum_s w_s(x,x)=L\) and \(\sum_s w_s(x,y)\ge L-m\) when
cells touch. Each coordinate can cause at most one loss.
Since \(w_s(x,y)\le w_s(x,x)\), the common divisor claim follows,
and [rounding each power down](Dec30HAGridBlock.lean) costs a factor
at most its prime. The resulting [modulus bounds](Dec30HAGridMod.lean)
have the claimed constant \(W\). If \(x_i=0,\ y_i=L\), no corner
used by \(x\) can be used by \(y\), so \(q_x\) and \(q_y\) are coprime.

## The crossing argument

Color each cell by the index of a winning row and label it by a
chosen hit. Touching cells of one color have equal labels by descent
and uniqueness. The following [cubical lemma](Dec30HAGridCover.lean)
applies to labels in any set.

*Some color \(i\) has a common label on the faces \(x_i=0,L\).*

Suppose otherwise. Call a label high for \(i\) if it appears in
color \(i\) on the upper face. At each vertex of the subdivision of
\([0,L+1]^m\) into unit cells put a bit \(f_i=1\) if its \(i\)-th
coordinate is \(L+1\), or if it belongs to a cell of color \(i\)
with a high label. Put \(f_i=0\) elsewhere. Each \(f_i\) is zero on
the lower face and one on the upper face. On a cell of color \(i\)
all corner values of \(f_i\) equal the high indicator of its label,
by the touching rule.

For completeness the Lean proof of the contradiction uses only
finite sums in \(\mathbb F_2\). On faces indexed by coordinate sets
\(S\), define
\[
   (dg)_S(x)=\sum_{i\in S}
     \big(g_{S\setminus\{i\}}(x+e_i)-g_{S\setminus\{i\}}(x)\big).
\]
Then \(d^2=0\) [by pairing the two orders](Dec30HAGridFlux.lean).
Set \(u_0=1,\ u_{j+1}=d(f_j u_j)\). If any of the first \(j\)
bits is constant on a face, [induction](Dec30HAGridFlat.lean) gives
\(u_j=0\) there. For the newest constant bit this follows from
\(du_{j-1}=0\). Yet the sum of \(u_m\) over the cells equals one.
Indeed, [telescoping](Dec30HAGridSum.lean) cancels all interior
faces. For each coordinate before the last, its bit is constant
on both boundary faces and kills \(u_{m-1}\) there. The last bit
selects the upper face, leaving the same sum in one lower dimension.
The [degree computation](Dec30HAGridDegree.lean) ends with \(u_0=1\).
This forces a cell on which no bit is constant, a contradiction.

The Lean theorems in these files use only propext, Classical.choice
and Quot.sound.
