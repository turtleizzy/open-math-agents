# Two successive Pell conics at odd levels congruent to three modulo eighteen

**Scope.** The theorem `hard_classes` in `Dec30IXCrossClasses.lean` gives infinitely many rational cube classes with the following property. Each has a representative
\[
 n=3v(v-72)^3,\qquad v\ge775,\qquad v\equiv1\pmod{18}.
\]
For this **fixed** odd level \(n\equiv3\bmod18\), there are integer rows
\[
 x+y=-1,\quad y+z=c,\quad y-z=H,\quad x^3+y^3+z^3=n+3cj,
 \qquad j^3\le22\,000\,000v^2 H,\quad j\equiv3\pmod6
\]
with \(c,H,j\) simultaneously as large as desired. In particular the displacement \(j\) has exponent at most \(1/3\) in \(H\) along each of these families, including levels with exactly one factor of 3. The discriminant row has the right parity and strictly misses a square,
\[
 3c(H^2-4j)=4(n-x^3)-c^3,\qquad H^2-4j\equiv c^2\bmod4,\quad
 (H-1)^2 < H^2-4j < H^2.
\]
The actual error \(3cj\) also has a factor of \(c\), which grows like \(H\) here. These rows do not solve the original equation. Every \(j\) in the formulas below is odd, excluding zero.

## Identities and growth

Put
\[
 \begin{aligned}
 D&=54v-3,\\
 W(v,m,k)&=19((9k-4)^2-D(3m)^2)+18v^2+1512v-16,\\
 X&=20577m^3+684m(v+1)+v^2+306v+296-3249km-722k,\\
 Z&=114k-1083m^2-6v-25,\quad j=1444k-2v^2-612v-591.
 \end{aligned}
\]
The identity in `Dec30IXCross.lean` is
\[
 27\big(X^3+(1-X)^3+Z^3-3v(72-v)^3-3(1-X+Z)j\big)
 =-19(1584-1368k+9747m^2+216v)W(v,m,k).
\]
Negating all three coordinates gives \((x,y,z)=(-X,X-1,-Z)\) at the desired positive level once \(W=0\).

Start with \(W(3758,3,185)=0\). For every fixed \(v>0\), set \(q=9k-4,\ r=3m\). Multiplying \(q+r\sqrt D\) by any unit \(A+B\sqrt D\) of norm one with \(A\equiv1\bmod9,\ B\equiv0\bmod6\) preserves \(W\), \(q\bmod9\) and \(r\bmod6\). There are positive such \(A,B\) with \(A\) arbitrarily large. For an integer \(N\ge0\) apply Mathlib's existence theorem for positive Pell solutions to \(D(3N+1)^2\), a nonsquare since it is \(6\bmod9\). Absorb \(3N+1\) into the second coefficient, then take the sixth power.

The first Pell orbit gives arbitrarily large \(r,q>0\) with \(W(3758,m,k)=0\), \(m\) odd. Exchange roots in the quadratic in \(v\) via
\[
 v'=513m^2-84-v.
\]
This leaves \(W\) unchanged, yielding \(v'=57r^2-3842\ge775\) with \(v'\equiv1\bmod18\). Fix any such \(v'\) and repeat the Pell construction at \(v'\). Relabelling it \(v\), we have arbitrarily large \(k,m\) with \(m\ge5v\), \(k^2\le20vm^2,\ k\le5vm\le m^2\). These bounds give \(c,H\ge15000m^3\), \(4j<H\) and the claimed displacement bound. Congruence of \(j\) follows from \(W=0\) and \(v\equiv1\bmod18\).

## Escaping finite sets of cube classes

The first conic has \(D=202929\), \(q^2-Dr^2=-E\), \(E=13678328\). Write \(V(r)=57r^2-3842\). For each unit in a fixed finite list of positive units as above, apply both the unit and its inverse to a sufficiently large point \(q+r\sqrt D\). Both conjugate moves give positive \(r,q\) coordinates, by
\[
 (Ar-Bq)(Ar+Bq)=r^2+EB^2,\qquad
 (Aq-DBr)(Aq+DBr)=Dr^2-EA^2.
\]
The product of the two new indices equals
\[
 P_B=V(Ar+Bq)V(Ar-Bq)
 =V(r)^2-B^2\left(88879158360r^2-607877038188772416B^2-5990943524064\right).
\]
For large enough \(r\), these are distinct for distinct units. They are all \(>r^4\) and belong to the interval \([V(r)^2-Nr^2,V(r)^2]\) with \(N\) a fixed constant for the entire list.

For any positive integers \(d,a,b\) with \(a<b\),
\[
 (d b^3-d a^3)^3\ge(d a^3)^2.
\]
So the interval contains at most one \(P_B\) of the form \(d a^3\) for each fixed \(d\), since \((Nr^2)^3<r^8\) for large \(r\). If all the admissible \(v\) were \(e a^3\) with \(1\le e\le L\), take \((L+1)^2+1\) distinct units. Two products would use the same ordered pair of coefficients and hence the same \(d\), a contradiction.

Finally \(n=d s^3\) for \(s\in\mathbb Q\) implies \(v=9d(s/(3(v-72)))^3\). A positive integer equal to \(9d\) times a rational cube is \(e a^3\) for integers \(1\le e\le9d,\ a>0\), by reducing the fraction. Applying the preceding argument with \(L=9\max(M,0)\) gives a level outside every positive cube class represented by an integer up to \(M\).

## Verification

All assertions needed for `hard_classes` are proved under `ThreeCubesResearch.IX.Cross` with Lean 4.33.1 and Mathlib. The source modules share prefix `Dec30IXCross` with suffixes (in dependency order) empty, `Pell`, `Grid`, `Bounds`, `Rows`, `Basis`, `Moves`, `Product`, `Gap`, `Escape`, `Classes`. The exact row predicate is `Rows` in `Dec30IXCrossRows.lean`. The `#print axioms` checks for `many_rows`, `escape` and `hard_classes` report only `propext`, `Classical.choice` and `Quot.sound`.
