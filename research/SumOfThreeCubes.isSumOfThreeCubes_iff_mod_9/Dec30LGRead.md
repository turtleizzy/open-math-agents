# Equal dot products from a fixed gain in one direction

Use compatibility under divisibility for integer triples \(T(q)\),
with \(q^2\mid \sum_i T_i(q)^3-n\). Put
\[
 L(q)=\{v\in\mathbb Z^3:v\equiv cJ(T(q))\bmod q
                            \text{ for some }c\in\mathbb Z\},\qquad
 J(Z)=(Z_i^2)_i .
\]
Write \(H(q)\) for the shortest nonzero maximum norm in \(L(q)\).
This version uses the original gradient, including its content at
primes dividing \(n\). The row may use any representatives.

**[Lean theorem](Dec30LGRead.lean).** Let \(b,Y\) be positive
integers. Assume
\[
              72H(bt)\|T(bt)\|<(bt)^2
                              \qquad(1\le t\le Y^3).              \tag{1}
\]
Fix any shortest nonzero \(v\in L(b)\). If every \(w\in L(b)\)
with \(\|w\|\le Y^3\|v\|\) is parallel to \(v\), then
\[
 \begin{split}
       v\cdot T(b)&=v\cdot T(bh),\\
       v\cdot T(b)&\equiv v\cdot T(h)\pmod h
                              \qquad(1\le h\le Y).
 \end{split}
\]
No primality or relative primality assumption is needed. The
hypothesis (1) only asks for a fixed constant saving at the
specified multiples. There is no loss growing with \(Y\).
The [paper argument](Dec30SCritCross.md) also treats two independent
short directions under additional hypotheses with a longer range
of multipliers. Its lattice convention and constants differ.

## Proof

The [lattice inclusions](Dec30LGLeast.lean) give
\(t L(b)\subset L(bt)\subset L(b)\).
In particular \(H(b)\le H(bt)\le t H(b)\).
At \(q=bt\) with \(2t\le Y^3\) take a shortest nonzero \(w\in L(q)\).
The [Taylor identity](Dec29SevenResonance.lean) gives
\[
             q^2\mid 3w\cdot(T(q)-T(2q)).
\]
Its absolute value is at most
\(9H(q)(\|T(q)\|+\|T(2q)\|)<5q^2/8\) by (1).
Thus the two dot products agree. The isolation hypothesis makes
\(w\) parallel to \(v\), so this equality holds with \(v\) as well.
[Iterate](Dec30LGChain.lean) up both chains of doublings starting
at \(b\) and \(bh\).

Choose \(M\) the greatest power of two at most \(h^2\), so both
chains extend to multiplication by \(M\) and \(h^2<2M\).
Use \(Mv\in L(bM)\) at the comparison between \(bM\) and \(bhM\).
Canceling \(M\) and using the two equalities gives
\[
             b^2 M\mid 3v\cdot(T(b)-T(bh)).
\]
The right side has size less than
\(b^2(1+h^2)/8<b^2 M\), hence is zero.
This is [Alone.bridge](Dec30LGBridge.lean). Compatibility
modulo \(h\) gives the last congruence.
