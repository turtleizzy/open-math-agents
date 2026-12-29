# A power series obstruction at the next valuation

Let \(\pi=\sqrt3,\ \mathcal R=\mathbb Z[\pi][[t]]\). Write \(f(0)\)
for the constant coefficient of a series \(f\).

**Theorem in Lean.** Suppose \(x,y,z\in\mathcal R\) and
\(u\in\mathbb Z[\pi]\), \(\pi\nmid u\), satisfy
\[
    x(0)\equiv y(0)\equiv z(0)\equiv \pi^2u\pmod{\pi^3},\qquad
                  \pi^8\mid x^3+y^3+z^3 .
\]
Then \(\pi\) divides all three series coefficient by coefficient.
The statement is [WildOne.all_divisible](Dec29WildOneCubes.lean).
There is no assumption on any nonconstant coefficient of the quotient
by \(\pi^8\).

**Application on paper.** Take a rational polynomial triple through an
integral point at three with cube sum \(3(c+\epsilon T)\), the point at
zero, as in [the degree argument](Dec29WildNine.md). For any
\(\rho\in\tfrac12\mathbb Z\) with \(\rho\ge1/2\), the minimum Gauss
valuation cannot be \(-1\). Otherwise substitute \(T=\pi^{2\rho}t\)
and multiply all three coordinates by \(\pi^2\). They are integral at
three. Clearing the remaining coefficient denominators uses one integer
prime to three, so the new series are in \(\mathcal R\), with at least one
nonzero coefficient modulo \(\pi\). The condition on constant terms
follows from the common unit residue of the original three coordinates.
The cube sum now vanishes modulo \(\pi^8\), a contradiction.

In the linear case the [first critical weight](Dec29WildNine.md) is
greater than \(1/2\). Together with the [preceding descent](Dec29WildStop.md)
this gives a minimum at most \(-3/2\) at weight \(1/2\). This does not
exclude all polynomial triples and does not obstruct individual
integer solutions.

## Reduction to three auxiliary series

Suppose \(\pi\nmid x\). Write \(x^3+y^3+z^3=\pi^8 n\). Modulo \(\pi\)
we have \(x+y+z=0\) by Frobenius. The identity
\[
 (x+y+z)^3-3(x+y)(y+z)(z+x)=\pi^8 n
\]
then forces one pair sum to vanish modulo \(\pi\). As \(y+z\)
cannot do so, interchange \(y,z\) if necessary to get
\(\pi\mid x+y\). Write
\[
         A=x-y,\qquad B=2(x+y)/\pi,\qquad V=2(x+y+z)/\pi .
\]
The [scaled equation](Dec29WildOneRaw.lean) is
\[
  4(A^2 B+V^3)+\pi^2(-B^3+4 B^2V-4 B V^2)=\pi^5 N,\qquad N=32n.
  \tag{1}
\]
The constant coefficients of \(A,B,V\) have orders at least three,
exactly one and at least two, respectively, in powers of \(\pi\).
Also \(\pi\nmid A\).

Use the first two digits in \(\mathcal R/3\),
writing \(\bar f+\pi \dot f\) with \(\bar f,\dot f\) in the discrete
valuation ring \(K=\mathbb F_3[[t]]\). In particular
\(\dot{(fg)}=\bar f\dot g+\dot f\bar g\). The
[abstract rules](Dec29WildOneJet.lean) are explicitly realized on
[series](Dec29WildOneSeries.lean) with the [required kernel and
surjectivity](Dec29WildOneModel.lean).
The two digits of (1) give
\[
          \bar A^2\bar B+\bar V^3=0,\qquad
                    \bar A\dot B=\dot A\bar B .
\]
Since \(\dot B(0)\ne0\), this also proves \(\bar B\ne0\).

## Removing the common direction

There is an \(h\in K\) with \(h(0)=0\) such that
\[
   \bar A=h^3\bar B,\qquad \bar V=-h^2\bar B,\qquad \dot A=h^3\dot B.
\]
Indeed if \(\bar A\mid\bar V\), say \(\bar V=w\bar A\), the two
relations give \(\dot B=-w^3\dot A\), impossible at zero. Hence
\(\bar V\mid\bar A\) and \(h=-\bar A/\bar V\) works.
[Direction in the valuation ring](Dec29WildOneCusp.lean)

Lift \(h\) to a series \(H\). We can write
\[
              A=H^3 B+\pi^2 R,\qquad V=-H^2 B+\pi W.
\]
The second digit of a cube vanishes, giving the first divisibility.
At the center, \(\bar R(0)=\bar W(0)=0\) by the constant coefficient
conditions. The [expansion](Dec29WildOneExpansion.lean) after division
by \(\pi^2\) is
\[
  B^2 L+\pi^2 B Z+4\pi W^3=\pi^3 N,\qquad
  \begin{aligned}
    L&=8H^3R-(1+2H^2)^2B+4\pi(1+H^2)^2W,\\
    Z&=4(R^2-(1+H^2)W^2).
  \end{aligned}
\]
Since \(\bar B\ne0\), write \(L=\pi Y\). Then
\(\bar Y(0)=-\dot B(0)\) and \(\bar Z(0)=0\).
Taking the second digit after division by \(\pi\) and cancelling
\(\bar B\) gives
\[
                   \bar B\dot Y+2\dot B\bar Y+\bar Z=0 .
\]
At zero this says \(2\dot B(0)^2=0\), the required contradiction.
[Final calculation](Dec29WildOneFinal.lean) and
[constant coefficient tests](Dec29WildOneTest.lean).
