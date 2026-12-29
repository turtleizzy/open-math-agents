# The divisibility test fails at order three

Let \(\pi=\sqrt3\). A tempting extension of the
[order-two theorem](Dec29WildOne.md) asks if, for \(k\ge1\),
\[
  X(0),Y(0),Z(0)\equiv \pi^k\pmod{\pi^{k+1}},
  \qquad \pi^{3k+2}\mid X^3+Y^3+Z^3
\]
force every coefficient of all three series to be divisible by \(\pi\).
This is **false for \(k=3\)**, even for polynomials over \(\mathbb Z[\pi]\).

The [Lean example](Dec29WildThreeExample.lean) proves existence in
\(\mathbb Z[\pi][[t]]\) by evaluating explicit polynomials. As usual,
divisibility of a series by a scalar means coefficientwise divisibility.
The example bears only on this stronger test. The cube sum varies with
the parameter, and the general integer conjecture remains open.

## Polynomials

Use the following integer polynomials in \(t\).
\[
\begin{aligned}
 f&=1+t^2,\quad h=t^3 f,\quad y=f^3,\quad
 K=1+h^2,\quad M=K^2,\quad L=(1+2h^2)^2,\\
 r&=t^3((2+3h^2)f^2-M-K f^6),\\
 E&=8h^3r+4Mh^2yf+Ly,\qquad B=16h^6 y+3E,\\
 A&=h^3 B+3L(2h^3 y+3r),\qquad V=-h^2 B+3h^2 Lyf .
\end{aligned}
\]
The triple is
\[
              X=\pi B+2A,\quad Y=\pi B-2A,\quad Z=2\pi(V-B).
\]
At zero it is \((\pi^3,\pi^3,-2\pi^3)\). Modulo \(\pi\), its first
entry is \(2t^{27}(1+t^2)^{12}\), which is nonzero.

## Divisibility

Define \(G=4(A^2B+V^3)-3B(B-2V)^2\) and
\[
 D=8h^3yr+12r^2-4Mh^2y^2f-Ly^2-4Kh^4 y^2 f^2.
\]
The [expansion](Dec29WildThreeIdentity.lean) gives
\[
 G=27L^2(BD+4h^6 Ly^3 f^3).
\]
To see the last factor of three, the [input identity](Dec29WildThreeInput.lean)
is
\[
   y(L(f^3-1)-M h^2 f-K h^4 f^2)-h^3r=3t^2fy(L-Mt^6).
\]
Consequently \(D+Ly^2f^3\) is divisible by three. As
\(B\equiv h^6y\bmod3\), we have \(81\mid G\).
Finally \(X^3+Y^3+Z^3=2\pi^3 G\) by
[direct expansion](Dec29WildThreeCubes.lean), proving the required
divisibility by \(\pi^{11}\).

## What distinguishes an actual section

Even the reduction of the quotient
\((X^3+Y^3+Z^3)/\pi^{11}\) is nonconstant.
Its [values at zero and one](Dec29WildThreeVariation.lean) are
\(-2\) and \(-81528623205696\), with distinct residues modulo three.
In contrast the substitution \(T=\pi t\) in a target
\(3(c+\epsilon T)\) leaves a constant after division by three and
reduction modulo \(\pi\). The example therefore leaves open a
stronger test with a prescribed quotient.
