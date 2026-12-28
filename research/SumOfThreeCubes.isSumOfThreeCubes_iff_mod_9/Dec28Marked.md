# Simultaneous relative and congruence approximation for three cubes

[Lean statement and proof](Dec28MarkedAll.lean) ·
[The preceding unmarked result](Dec28Relative.md) ·
[Height obstruction](Dec27CREstimate.md)

For every $n\in\mathbb Z$, the following are equivalent.

1. $n\not\equiv4,5\pmod 9$.
2. There exists a sign $s\in\{1,-1\}$ such that for **every** pair
   of positive integers $M,L$ and every integer $B$ there are integers
   $Y,d,X,Z$ satisfying
   \[
   \begin{aligned}
   Y^3-sn &= d(X^2-XZ+Z^2), & d&>B, &Y&>Ld,\\
   X+Z&\equiv d\pmod M, &0&<L\,|X+Z-d|<d.
   \end{aligned}
   \]

The sign is fixed before choosing any of $M,L,B$. The error can
approach zero relative to the divisor and vanish modulo every prescribed
integer on the same sequence. For example take $M=i!$, $L=i$, $B=i$.
Yet the absolute error in that sequence is at least $i!$.

The exact identity for the candidate triple is
\[
 n-\big((sY)^3+(-sX)^3+(-sZ)^3\big)
       =s(X+Z-d)(X^2-XZ+Z^2).
\]
Taking $M=9$ gives the necessary condition by the cube table modulo nine.
The strict nonvanishing in (2) is the key limitation for the converse
direction of the original conjecture. These witnesses do not solve it.

## Constructing one row with all the properties

For nonzero $n$ choose $s$ so that $b=sn$ belongs to one of
$0,3,7,8\bmod9$. Write $\omega^2+\omega+1=0$,
$J=1+2\omega$, $\ell(x+y\omega)=x+y$,
$\Delta(x+y\omega)=x-y$ and $f(T)=|T|^2\ell(T)$.
In the [single denominator construction](Dec28Single.md), take
\[
 e=\begin{cases}1&2\mid b,\\4&2\nmid b,\end{cases}
 \qquad eC=k^4+8bk,\quad eD=4(k^3-b),\quad A=C^3+bD^3,\quad r=At .
\]
The row gives $Y^3-b=d|TV|^2$ and $X+Z=\ell(TV)$, where $V$
is the integral cubic norm from that construction.

**Prescribe the residue.** Enlarge $M$ to a multiple $M'$ containing
27 and all primes up to a suitable bound. Use a
[quadratic progression](Dec27CRTargetGuard.lean) for $k$ with split
support on $k^3-b$ and suitable exclusions on
$C^3-bD^3$. At a large initial value $c$ choose $t_0$ with parity
$b+1$ and the required vanishing at small odd primes. The
[local conditions](Dec28MarkedFree.lean) and
[residue of the norm](Dec28MarkedCube.lean) yield a multiplier $H$ with
$f(HV)\equiv Y^3-b\bmod M'$. Here $Y^3-b$ is a unit modulo $M'$.
[Local lifting](Dec28MarkedLocal.lean)

Changing $k$ by a multiple of $16M'$ and $t$ by a multiple of $4M'$
preserves $Y,V$ modulo $M'$. The two factors of four allow for $e$
and division by $D$. Hence for $T\equiv H\bmod M'$ the identity
$d|TV|^2=Y^3-b$ lets us cancel the unit $|TV|^2$ from the congruence.
This gives $\ell(TV)\equiv d\bmod M'$.
[Transport](Dec28MarkedVary.lean) · [Cancellation](Dec28MarkedMark.lean)

**Adjust the multiplier.** Start the preceding construction with
sufficiently large prime exclusions, using
[stabilization of the finite residue classes](Dec27TransferStable.lean).
This gives representatives of $H$ whose norms avoid any fixed finite
list of primes. Apply a [path of conjugate factors](Dec28MarkedAngle.lean)
to obtain $S\equiv H\bmod M'$ with
\[
             \Delta(S)\ne0,\qquad 3(2L^2)^2\Delta(S)^2\le |S|^2.
\]
The nonzero component follows from parity. The prime exclusions
also make $|S|^2$ coprime to the initial product $CDA$.

**Fit the real inequalities.** In the shifted quadratic progression
$k(j)=a j^2+a_1j+c$, $a>0$, put
\[
 j=(ui)^3,\qquad z=v(wi)^2,\qquad T=S(1+3bJz^3).
\]
Choose $v$ divisible by $4M'|S|^2$ with sign making
$b\Delta(S)v^3>0$. The [leading terms](Dec28MarkedLeads.lean) of
$k,|T|^2,\ell(T)$ are respectively $K i^6,H_0 i^{12},E i^6$, with
\[
 K=a u^6,\qquad H_0=27|S|^2 b^2 v^6 w^{12},\qquad
 E=9b\Delta(S)v^3 w^6.
\]
In particular $(2L^2)^2E^2\le H_0$. Choose $u,w>0$ so that
$(L+1)|64H_0 E-K^3|<K^3$. This uses the density of ratios of
eighteenth powers. The [coefficient estimate](Dec28MarkedCoefficient.lean)
also gives $LK^2<16H_0$. Consequently for large $i$,
\[
 LC^2<D^2|T|^2,\qquad L\,|D^3 f(T)-C^3|<C^3 .
\]

A [resultant](Dec28MarkedDilate.lean) in the same choice of $u,w$
keeps $1+27b^2 z^6$ coprime to the moving product $CDA$ on a
subprogression. Requiring $16M'|S|^2\mid i$ preserves the initial
residues. The two coprime factors of $|T|^2$ both admit
[cube and square roots](Dec28MarkedRoots.lean) of $b$ and $-3$,
respectively. These let us impose the norm transfer and denominator
conditions together with $t\equiv t_0\bmod 4M'$ by the
[Chinese remainder theorem](Dec28MarkedDraw.lean).

**Finish.** Hold $k,T$ fixed and take $t$ sufficiently large along
that progression. The [row estimates](Dec28MarkedHit.lean) give
$d>B$, $Y>Ld$ and $L|\ell(TV)-d|<d$. The second real inequality
above forces $D^3|T|^2<2C^3$, so the
[height obstruction](Dec27CREstimate.lean) proves $\ell(TV)\ne d$.
[Assembly for nonzero levels](Dec28MarkedJoint.lean)

For [zero](Dec28MarkedZero.lean) use $a=L+2$, $Q=27a^6-9a^3+1$
and a positive multiple $m$ of $M$ exceeding $B$. The tuple
\[
       (Y,d,X,Z)=m(3a^2Q,\ 27a^6,\ 3a^3Q,\ (1-3a^3)Q)
\]
has error $m(1-9a^3)$ and satisfies all the bounds directly.
