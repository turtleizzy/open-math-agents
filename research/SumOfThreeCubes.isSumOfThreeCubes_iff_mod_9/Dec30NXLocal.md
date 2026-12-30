# A single local cube test at all admissible levels

Fix a signed integer \(n\ne0\). We use
[the toric cubic](Dec30NXToric.md) with primitive integral coordinates
\[
                 A+B+C=n,\qquad ABC=D^3,\qquad D\ne0 .
\]
Primitivity means \(\gcd(A,B,C)=1\).

**Theorem.** The condition \(n\not\equiv4,5\bmod9\) is equivalent
to the following assertion.

There exists an integer \(s\equiv1\bmod n\), coprime to \(3n\),
with \(s=1\) unless \(n\equiv\pm6,\pm12\bmod27\), such that a dense
family of these points satisfies
\[
    sA,\quad sB,\quad sC
    \quad\text{each a cube modulo }(3n)^k
    \quad\text{for every }k\ge1.                                \tag{1}
\]
Even if we exclude any finite set of classes of \(A/C\) in
\(\mathbb Q^\times/\mathbb Q^{\times3}\), the family remains dense.
Here density means infinitely many distinct negative values of
\(D/C\), each admitting infinitely many negative values of \(D/A\).

[The exact equivalence](Dec30NXHIff.lean) is
`Toric.local_iff` in `ThreeCubesResearch.NX`.
[The forward direction](Dec30NXHGrid.lean) also gives explicit
Zariski density of the pairs for each finite exclusion set.
The Lean 4.33.1 checks use only
`propext`, `Classical.choice`, and `Quot.sound`.

At each point, \(A/C\) is a cube in \(\mathbb Q_p\) for every prime
\(p\mid3n\), by compactness. This last interpretation is on paper.
Finding one point with \(A/C\) a rational cube would suffice for
a representation of \(n\) as a sum of three integer cubes. The
theorem leaves that global step open. Indeed we can include the
trivial class among the finite exclusions.

## The two branches prime to three

Change signs as needed so that \(n\equiv1\) or \(2\bmod9\).
Choose \(\ell,p\) by the table.
\[
\begin{array}{c|rr|r}
 n\bmod9&\ell&p&t=\ell p n\\ \hline
 1&3&3&9n\\
 2&1&243&243n
\end{array}
\]
In both cases \(\ell^4p=243\). Write \(V=t^2-t+1\) and take the
[degree seventeen and twenty-one integer polynomials](Dec30NXFortyTwo.lean)
\(F,G\) from the [degree forty-two identity](Dec30NXFortyTwo.md).
They satisfy
\[
          t^3V F^2+G^2-V^2 F G=243 t .
\]
Set
\[
       f=\frac{F(t)}{\ell p},\qquad g=\frac{G(t)}{243}.
\]
Writing \(F=tP-243,\ G=tQ-243\), one has \(P(0)=1459\)
and the lowest three coefficients of \(Q\) are
\(243(8,-36,113)\). Since \(9\mid t\), we get
\(P(t)\equiv1\bmod9,\ Q(t)\equiv0\bmod243\). Thus
\[
 \begin{aligned}
   f &= nP(t)-\ell^3       &\equiv1\bmod9, &\qquad f\equiv-\ell^3\bmod n,\\
   g &= t(Q(t)/243)-1      &\equiv-1\bmod9,&\qquad g\equiv-1\bmod n .
 \end{aligned}
\]
[Integrality and residues](Dec30NXHArg.lean).

The required point is
\[
    A=(pn)^3 V f^2,\qquad B=\ell^3g^2,\qquad
    C=-V^2fg,\qquad D=-tVfg.
\]
Indeed division of the polynomial identity by \(243\ell p\)
gives the sum. The product is immediate, and \(B\) is prime to \(n\).
The three factors \(V,f,-g\) are one modulo nine and are cubed
units modulo \(n\). They are therefore cubes at all powers of
\(3n\) by [elementary lifting](Dec30NXFCRT.lean).
[Point, primitivity and lifting](Dec30NXHRow.lean).

For \(n<0\), \(D/C=t/V<0\). For \(n>0\), \(A\ge27n^3>n\)
and \(B>0\) give \(C<0,\ D<0\) so use \(D/B<0\) instead.
[Sign choice](Dec30NXHSign.lean). This treats odd and even \(n\).

## The levels divisible by three

For \(9\mid n\) use the [degree fourteen point](Dec30NXFull.md).
For \(3\mid n,\ 9\nmid n\) use the
[degree forty-two point](Dec30NXFortyTwo.md), with \(n=\pm3w\),
\(w\equiv1\bmod3\). Its multiplier \(w^2+(w-1)^2\) differs from one
by \(2w(w-1)\), divisible by \(n\). For \(w\equiv1\bmod9\)
we can use \(s=1\).

In both cases being a cube at all powers of \(n\) implies the same
at powers of \(3n\), since \(3n\mid n^2\).
[Assembly of the cases](Dec30NXHBridge.lean).

Finally, (1) persists at nonzero entries throughout a
[fixed congruence class](Dec30NXFStable.lean). Apply the
[conic construction](Dec30NXToric.md) and
[the quintic gap](Dec30NXTGap.md). For the converse, if
\(n\equiv4,5\bmod9\) then \(s=1\) would be required. Reducing
the sum modulo nine gives an immediate contradiction.

## A different choice at \(\pm1\bmod9\)

Before finding the two substitutions above, we obtained the
[weaker result](Dec30NXGGrid.lean) that \(A,B,C\) can be cubes at
all powers of three while \(3A,3B,3C\) are cubes at all powers of \(n\).
The alternative proof gives a translation of unit residues by a
Pell transformation.

Write \(w=9u-1=\pm n,\ K=(w^2-w+1)/3\). Use
\[
                w^3Kf^2+27g^2-27K^2fg=w .
\]
Start from \((f,g)=(1,u)\). The
[explicit polynomials](Dec30NXGUnit.lean) \(a,b,d\) in \(u\)
satisfy \(d=a+27K^2b,\ ad+27w^3Kb^2=1\).
The transformation
\[
             f'=-af-27bg,\qquad g'=w^3Kbf-dg
\]
preserves the equation. It preserves \(f\equiv1\bmod9\)
and sends \(g\) to \(g-b\bmod9\), with \(b\equiv-1\bmod3\).
At \(w\), the relation \(9g\equiv f\) persists
and \(f'\equiv27f\). After at most eight steps both \(f,g\)
are one modulo nine. The three terms of the equation give the
weighted point. See [the step](Dec30NXGStep.lean),
[the iteration](Dec30NXGTake.lean), and
[the local conditions](Dec30NXGRow.lean).
