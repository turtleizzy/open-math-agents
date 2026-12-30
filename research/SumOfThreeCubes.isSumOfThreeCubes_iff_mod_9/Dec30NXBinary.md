# A second slope for the classes of twelve

For \(n=\pm3w\), \(w\equiv4\bmod 9\), the local multiplier in
[the general construction](Dec30NXSeven.md) can also be removed when
\[
   5\nmid w,\qquad 465 \text{ is a square modulo }12w,\qquad
   3\nmid\varphi(|w|).
\]
In particular, it suffices that all prime divisors \(p\) of \(|w|\)
satisfy \(p\equiv 2\bmod3\), \(p\ne5\) and \(465\) square modulo \(p\).
These hypotheses include \(w=4\cdot64^k\), \(k\ge0\), which the
[first slope](Dec30NXSix.md) misses.

The conclusion is a [grid](Dec30NXToric.md) of primitive integral points
\(A+B+C=n,\ ABC=D^3,\ D\ne0\), where each entry \(A,B,C\) is a cube
modulo every power of \(3n\). Deleting any finite set of rational cube
classes of the quotient of the first and third coordinates still leaves
such a grid. The global triviality of one cube class remains open in
general.

The Lean 4.33.1 statements are `Split.grid` in [BGrid](Dec30NXBGrid.lean)
and `supported_grid` in [BCRT](Dec30NXBCRT.lean), both in namespace
`ThreeCubesResearch.NX.Toric.Binary`. They use only the standard axioms.

## Indefinite forms of discriminant 465

Write \([a,b,c](x,y)=ax^2+bxy+cy^2\). From \(465\equiv r^2\bmod12w\)
the form \([3w,r,(r^2-465)/(12w)]\) represents \(3w\) primitively.
[Reduce](Dec30NXBReduce.lean) over all such forms by minimizing \(|a|\).
Since 465 is nonsquare, \(a\ne0\). By a [unimodular substitution](Dec30NXBForm.lean)
center \(b\) in the range \(0\le b\le |a|\). Swapping the coordinates
shows \(|c|\ge |a|\). Replacing \((a,b,c)\) by \((-a,b,-c)\)
if necessary, we have a representation up to sign with
\(0\le b\le a\le|c|\). Hence \(c<0\), \(4a^2\le465\), and \(a\le10\).

Here is the complete [finite list](Dec30NXBClass.lean). For each row,
the indicated representative \(T\) satisfies \(T\circ M=\varepsilon[a,b,c]\),
with \(U=[1,-25,40]\), \(V=[-5,25,-8]\), and \(M\) unimodular.

| \((a,b,c)\) | \(T\) | \(\varepsilon\) | Rows of \(M\) |
| --- | --- | --- | --- |
| (1,1,-116) | U | 1 | (-1,12), (0,1) |
| (2,1,-58) | V | -1 | (1,6), (3,17) |
| (3,3,-38) | V | 1 | (11,-34), (32,-99) |
| (4,1,-29) | U | 1 | (12,-31), (7,-18) |
| (5,5,-22) | V | -1 | (-1,2), (0,1) |
| (6,3,-19) | U | -1 | (2,3), (1,2) |
| (8,7,-13) | V | -1 | (0,1), (1,2) |
| (10,5,-11) | U | 1 | (5,7), (3,4) |

Neither representative takes the value \(-3w\equiv6\bmod9\).
We [obtain](Dec30NXBStart.lean) a primitive representation
\[
   u x^2-25xy+8v y^2=e\cdot3w,\qquad
   (u,v,e)=(1,5,1)\ \text{or}\ (5,1,-1).
\]
Take \(x\) odd, applying the reflection \(x\mapsto5vy-x\) if necessary.

## A Pell move and the slope \(2/5\)

Define
\[
 A=eu x^2,\qquad B=8ev y^2,\qquad C=-25e xy,\qquad D=-10e xy .
\]
These have sum \(A+B+C=3w\) and \(ABC=D^3\).
For \(s+t\sqrt{465}=(15871+736\sqrt{465})^k\), use
[the isometry](Dec30NXBPell.lean)
\[
   (x,y)\longmapsto ((s+25t)x-16vty,\ 2utx+(s-25t)y).
\]
This preserves primitivity and the oddness of \(x\). Because
\(3w\equiv12\bmod27\), a [kernel calculation](Dec30NXBTable.lean)
shows one of \(k=0,1,2\) gives \(A,B,C\equiv1\bmod9\).
If \(xy<0\), one further [move](Dec30NXBSign.lean) with \(k=3\)
preserves these residues and makes \(xy>0\), hence \(AD<0\).

Primitivity of the pair, oddness of \(x\) and \(5\nmid w\) make
the entries \(A,B/8,C\) [units](Dec30NXBUnit.lean) modulo \(w\).
By the totient condition each unit is a cube modulo \(w\).
Lift at all powers and combine with the residues modulo nine.
Since \(A\) is a unit modulo \(3w\), the resulting point
\((C,B,A,D)\) is primitive. Apply the general two-conic argument.

For the sufficient criterion on prime divisors, [lift](Dec30NXBLift.lean)
square roots of 465 at each prime power. At two one can start with
\(x=1\) modulo eight. If \(x^2-465=8m\), replacing \(x\) by \(x-4mx\)
multiplies the difference by \(1-x^2+2mx^2\), an even integer.
Combine the lifted roots modulo \(4w\), then include the zero root
modulo three. The same prime conditions give \(3\nmid\varphi(|w|)\).
