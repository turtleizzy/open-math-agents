# A moving level with one integer cube in the classes of twelve

For every positive integer \(j\) there is a positive level
\(n\equiv12\bmod27\) with \(v_{13}(n)=j\) and a primitive
[toric row](Dec30NXToric.md) at \(n\) having

* one coordinate equal to the integer cube \((-2n/3)^3\),
* all three coordinates cubes modulo \((3n)^k\) for every \(k\ge1\),
* a nontrivial rational cube class of the coordinate ratio.

For both levels \(n,-n\) one gets a dense grid with all three
local tests, while excluding any prescribed finite set of global
classes. The grid need not retain the exact cube of the starting
row. [Spur.powers](Dec30VTSpurPower.lean) proves these results.
The prime 13 splits in the Eisenstein integers, so whenever
\(13\mid w=n/3\) the earlier hypothesis
\(3\nmid\varphi(|w|)\) of [the two fixed slopes](Dec30NXBinary.md)
would fail. No condition on the other prime factors is needed here.

The existence of a row with trivial class at an arbitrary
admissible level remains open. In particular the new individual
starting rows are **provably insufficient** for global recovery.

## A general conic

Take \(w\equiv4\bmod9\), and let \(t,v,f,h\) be integers with
\[
 g=w h-v f,\qquad w^2t^3 f^2+v h g=3.
\]
This is a conic in \(f,h\) at fixed \(w,t,v\). Set
\[
 A=v^2 f g,\quad B=(w t)^3 f^2,\quad C=v g^2,\quad D=w t f v g.
\]
Then \(A+B+C=3w,\ ABC=D^3\).
Suppose \(A,C\equiv1\bmod9\) and \(f\) is a cube modulo \(w\).
All three entries are one modulo nine. The conic gives
\(-v^2 f h\equiv3\bmod w\), so \(v,f,g\) are units there. Since
\(A,C\equiv\mp v^3 f^2\bmod w\), their cube roots lift to every
power of \(w\), as do those of \(f\). This suffices also for \(B\).
The two sets of lifts combine by CRT.
Furthermore \(C\) is coprime to \(3w\), proving primitivity.
For \(w>0\) and either \(A<0\) or \(B<0\), the grid follows by
reordering and the [two conics](Dec30NXToric.md).
See [Data.full, Data.grid and single](Dec30VTFork.lean).

## A Pell family

Use \(f=1,t=-2,h=-1\). Write
\[
 12x^2-11y^2=1,\quad x,y>0,\quad 3\mid x,\quad y\equiv2\bmod9,
 \qquad w=2y,\quad v=6x-y,\quad g=-6x-y .
\]
The conic equation follows from \(vg=-(8w^2+3)\).
Since \(v,g\equiv7\bmod9\), both \(A,C\) are one modulo nine.
One has \(v>0,\ g<0,\ D>0\), so the order \(C,B,A\) works.
The pair \(v,g\) is coprime since \(v+g=-w\) and \((w,v)=1\).
If \(C=v g^2\) were an integer cube, \(v\) would be an integer cube,
contradicting \(v\equiv7\bmod9\).
See [Point.mixed and Point.obstruction](Dec30VTSpur.lean).

The small point \((45,47)\) gives \(w=94\).
For the prescribed valuation use
\[
\begin{aligned}
 x_0&=3386735908994317644627703752275403886703435307210945,\\
 y_0&=3537330290272322463631120857646151162747102050338047.
\end{aligned}
\]
Here \(v_{13}(y_0)=1\). The recurrence is the thirteenth power
of \(2\sqrt{3}\,x+\sqrt{11}\,y\). With \(z=11y^2\), replace
\(x,y\) by \(x M(z),y L(z)\), where
\[
 M=\sum_{i=0}^6\binom{13}{2i}(1+z)^{6-i}z^i,\qquad
 L=\sum_{i=0}^6\binom{13}{2i+1}(1+z)^{6-i}z^i.
\]
Then \((1+z)M^2-z L^2=1\) and \(L>1\).
Since \(z\equiv-1\bmod9\), one has \(L\equiv1\bmod9\).
Further \(13\mid y\) implies \(L\equiv13\bmod169\), giving
the exact increase by one in the valuation at every step.

The Lean 4.33.1 checks used only `propext`, `Classical.choice` and
`Quot.sound` in namespace `ThreeCubesResearch.VT.Fork`.
