# A test for individual cube residues in a single Pell orbit

Write \(n=\pm3w\), \(w\equiv4\bmod9\). These are the remaining levels
from [the local grid theorem](Dec30NXSeven.md). A positive test below gives
a Zariski dense grid of [primitive toric rows](Dec30NXToric.md)
\[
  A+B+C=n,\qquad ABC=D^3,\qquad D\ne0
\]
whose entries \(A,B,C\) are individually cubes modulo \((3n)^j\)
for every positive integer \(j\). One may also exclude any finite set
of rational cube classes of \(A/C\). The tests concern the local grid.
The open global condition is that \(A/C\) be a rational cube.

The Lean theorems are in namespace `ThreeCubesResearch.Bridge.Turn`.
The dependencies of the final results use propext, Classical.choice and
Quot.sound. The final numerical experiment below is separate from the
Lean proofs.

## Two tests defined at every such level

Put \(V=w^2-w+1,\ Q=1-4w-8w^2,\ H=w+1\).
[Use either row](Dec30CBTurnSeeds.lean) at level \(3w\)
\[
\begin{array}{c|rrrr|r}
 & a& b & c & d & S\bmod w\\ \hline
1 & H^2&Vw^3&-HV^2&-wHV& x+y\\
2 & 64w^3H^2&-HQ^2&Q&-4wHQ& x-2y .
\end{array}
\]
Calculate \(\Delta=a^2-4bc\) and take the **fundamental**
unit \(x+y\sqrt\Delta\) of the ordinary Pell equation
\(x^2-\Delta y^2=1\). For the row in question, the test is
\[
                   3\nmid y,\qquad S\text{ a cube modulo }w.
\]
Either positive result suffices. For a certificate, any solution of
the Pell equation passing the test will do.

The precise necessity statement is [Anchor.iff_test](Dec30CBTurnGrid.lean).
For any integer Pell solution put
\[
 F=x-(a+2c)y,\qquad G=x+(a+2b)y .
\]
There exists a solution making the first three entries of
\[
          (aFG,\ bF^2,\ cG^2,\ dFG)                                   \tag{1}
\]
all nonzero and individually cubes modulo every \((3w)^j\)
if and only if the fundamental unit passes. In that case it or its
inverse already works. This statement concerns (1) only. A conic
can have more than one integral orbit, and another conic at the
same level may also work.

## Why the test works

For these starting rows
\((a,b,c)\equiv(7,4,1)\bmod9\) and \(\Delta\equiv6\bmod9\).
Thus \(\Delta\) is nonsquare, and it is positive by the signs
of the entries. The [update](Dec30CBTurnOrbit.lean) preserves
the level by
\[
       aFG+bF^2+cG^2=(a+b+c)(x^2-\Delta y^2)
\]
and preserves the product relation. Modulo nine,
\(F=x,\ G=x+6y,\ x^2=1+6y^2\). If \(3\mid y\), the middle
entry is four modulo nine. Otherwise one choice of sign of \(y\)
makes all three entries one modulo nine, giving all powers of three.

Modulo \(w\), both \(F\) and \(G\) equal the [scalar](Dec30CBTurnBase.lean)
\(S=x+(b-c)y\). It is multiplicative and invertible, since
\((b-c)^2\equiv\Delta\bmod w\). The starting \(a,b,c\)
are cubes modulo all powers of \(w\) and \(c\equiv\pm1\bmod w\).
Hence the last of the three conditions forces \(S^2\), thus \(S\),
to be a cube modulo \(w\). Conversely, if \(S\) is a cube modulo
\(w\), lift \(F,G\) individually as cubed units at every power of
\(w\) and use CRT. The new right entry is prime to \(3w\), which
implies primitivity. The signs allow us to reorder as needed in
the [grid construction](Dec30CBTurnGrid.lean).

Finally, the [two conditions](Dec30CBTurnCyclic.lean) are invariant under
sign and inversion, and under multiplication by the cube of any
unit. Indeed the coefficient of \(\sqrt\Delta\) in such a cube
is divisible by three, and the scalar of a cubed unit is a cube.
The group of Pell solutions is cyclic up to sign, and a cubed unit
cannot pass. This proves the necessity for the fundamental unit.

## A smaller binary certificate

For row 1 take \((P,G_0)=(-wV,H)\), and for row 2 take
\((P,G_0)=(-Q,64w^3H)\). Thus \(a=H G_0,\ bc=H P^3\).
A [sufficient condition](Dec30CBTurnPrincipal.lean) in either case is
\[
          K=P H u^2-H G_0 u v+P^2 v^2=1,\qquad u,v\in\mathbb Z.
\]
With \(\omega^2-a\omega+bc=0\), put
\[
\begin{aligned}
  \eta &= \frac{(P H u-v\omega)^3}{H\omega}=R+T\omega,\\
  R &= H^2 G_0 u^3-3P^2H u^2v+P^3v^3,\\
  T &= -H u^3+3Puv^2-G_0 v^3 .
\end{aligned}
\]
Its [norm](Dec30CBTurnNorm.lean) is \(K^3\). Since \(H,P,G_0\)
are all two modulo three, \(K\equiv(u+v)^2\) and
\(T\equiv(u+v)^3\bmod3\), so \(3\nmid T\).
Also
\[
       -H c(R-cT)\equiv(P H u+c v)^3\bmod w
\]
by the relation \(c^2+ac+bc=3cw\). Hence \(R-cT\) is a cube
modulo \(w\). Since \(a\) or \(bc\) is even and \(\eta\)
has norm one, \(2R+aT=2z\) with \(z\in\mathbb Z\).
The square \(\eta^2=2z^2-1+zT\sqrt\Delta\) is an ordinary
Pell unit with \(3\nmid zT\) and scalar \((R-cT)^2\bmod w\).

[grid39](Dec30CBTurnExample.lean) uses an explicit witness for \(w=13\),
with \(u,v\) of 871 and 869 decimal digits respectively. One can find
\(v/u\) among the continued fraction convergents of
\((a+\sqrt\Delta)/(2P^2)\).

## A limit of the two tests

A modular computation for \(w=67\) gave the following values.
The loop below uses exact integer arithmetic. This calculation
and the identification of the convergents with fundamental units
have not been formalized here.

| Row | \(\Delta\) | Iterations | \(x,y\bmod603\) |
|---|---:|---:|---:|
| 1 | 7078547166550292688 | 5544170 | 485, 279 |
| 2 | 7922161814779277864016 | 60803072 | 505, 423 |

```python
from math import isqrt

def residues(D, M=603):
    k = a = isqrt(D)
    m, l, x0, x1, y0, y1 = 0, 1, 0, 1, 1, 0
    i = 0
    while True:
        i += 1
        x0, x1 = x1, (a*x1 + x0) % M
        y0, y1 = y1, (a*y1 + y0) % M
        m = l*a - m
        l = (D - m*m) // l
        a = (k + m) // l
        if l == 1 and i % 2 == 0:
            return i, x1, y1
```

Both \(y\) values are divisible by three. Yet a different starting row
\[
            (-571787,207172,364816,-350924)
\]
already works. Its first three entries are one modulo nine and
the cubes of \(5,2,1\) modulo \(67\). The positive result
[grid201](Dec30CBTurnExample.lean) is checked in Lean independently of
the continued fraction calculation.
