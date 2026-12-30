# A single denominator prime below exponent 7/5

Write \(F(U)=U_0^3+U_1^3+U_2^3\). A centered row of level \(n\)
consists of integer triples \(T(q)\) at all positive moduli and a
rational center \(A/D\), with \(E>0,\ D\ne 0\), satisfying
\[
\begin{aligned}
 q\mid r &\ \Longrightarrow\ T(q)\equiv T(r)\pmod q,\\
 F(T(q))&\equiv n\pmod {q^2},\\
 DT(1+Ej)&\equiv A\pmod {1+Ej}\qquad(j\ge0).
\end{aligned}
\]
In particular [the center has the same level](Dec29RootBarrierLevel.lean),
\(F(A)=nD^3\). A center is reduced if no prime divides \(D\) and
all three entries of \(A\). Write \(\|\,\cdot\,\|\) for maximum norm.

**Theorem.** Suppose \(n\) is a noncube and \(a,b\) are natural
numbers with \(5a<2b\). Assume at all sufficiently large moduli
\[
                    \|T(q)\|^b\le C q^{a+b}.
\]
For a reduced center, either \(|D|=1\) or \(|D|\) is a prime power.

[Lean proof](Dec30AxesPower.lean).
In the first case \(A/D\) itself is an integral solution.
One can [cancel the common factors](Dec30AxesPower.lean) while
keeping the same row, at the cost of enlarging \(E\).
[Consequently](Dec30AxesLast.lean), if \(n\) is not representable by
three signed cubes, every such row must reduce to a center of
denominator \(p^h,\ h>0\), and [balance](Dec30Ladder.md) must fail
at \(p\) for every cyclic rotation putting a unit first.

[The signed reduction](Dec30AxesTarget.lean) uses the type of the
original conjecture in Lean. It asks for a centered row with the
strict exponent improvement above, a reduced positive denominator
and balance **only if** that denominator is a prime power.
A constant integral row always meets this condition.
The construction for a general admissible \(n\) is open. The
[all-moduli construction](Dec29Seven.md) at \(7/5+\epsilon\) does
not give a strict improvement.

## From two axes to short bases

Suppose distinct primes \(p,\ell\) divide \(D\). For each prime at
least two of the three coordinates are units. Indeed if two coordinates
were divisible, then \(F(A)=nD^3\) forces the third to be divisible.
[Rotate a shared unit to coordinate zero](Dec30AxesPair.lean)
and enlarge \(E\) by \(p\ell\).

Let \(t=10b,\ m=t^2,\ X=p^i\ell^j,\ B=X^{4m}\). At each site use
\[
 W=T((1+EB)B),\quad R_i=A_0^2W_i^2-W_0^2A_i^2,\qquad
 \Lambda_B=\{(x,y)\in\mathbb Z^2:B\mid xR_2-yR_1\}.
\]
Use the [grid theorem](Dec30AxesGrid.md) to obtain an unbounded
connected set of sites above any fixed cutoff, each with minimum
length greater than \(X^{2m-1}\).

The [basis argument](Dec30AxesBasis.lean) works in a sublattice of
determinant \(B\). Write \((R_1,R_2)=d(a,c)\) with
\(\gcd(a,c)=1\). We may take \((a,c)=(1,0)\) when both residues
vanish. Require \(B\mid xc-ya\). This kernel has a basis
\((a,c),(Bv,-Bu)\) where \(ua+vc=1\).
[Counting pairs](Dec30AxesKernel.lean) in \([0,X^{2m}]^2\) gives
a nonzero kernel vector of size at most \(X^{2m}\).
Divide the gcd out of its **basis coefficients** and
[complete to a basis](Dec30AxesComplete.lean) of determinant \(B\).
By the minimum bound the first vector has size \(H>X^{2m-1}\).
[Reduce the second](Dec30AxesAdjust.lean) by the first in the
larger coordinate. The determinant gives the other coordinate
size at most \(2B/H\), so both vectors have size \(\le2X^{2m+1}\).

For a basis \(w,w'\), one of the shifts \(w+jw'\) with
\(j\in\{0,1,p,\ell\}\) is [primitive at both primes](Dec30AxesSelect.lean).
At each prime one of the two vectors has a unit coordinate because
their span contains \((a,c)\). Choose a shift divisible by that prime
if \(w\) already works and a unit otherwise. The \(2t+1\) samples
\[
                    w+(j+p\ell i)w',\quad 0\le i\le 2t,
\]
have [distinct directions](Dec30AxesRun.lean) and are primitive over
the integers. Any common prime divisor would divide \(B\) by the
determinant, hence would be \(p\) or \(\ell\).

## A single integer for all the horizontal coordinates

[Very short vectors are excluded](Dec30AxesPlane.lean) even on the
two axes. Choose \(h\) large enough to exclude \((0,1)\) at each
of \(X=p^h,\ell^h\). Put \(P=(p\ell)^{4mh}\), large enough to
absorb the size constants above. By dropping to these fixed powers,
neither \(p^{4mh}\) nor \(\ell^{4mh}\) can divide both \(B\) and
\(R_1\). Therefore \(\gcd(B,R_1)\mid P\), so there is an integer
\(v\) with
\[
                             v R_1\equiv P\pmod B.
\]
Also \(P\nmid x\) for every primitive sample at a sufficiently large
site. Otherwise choose one of the fixed powers dividing \(B\).
The second coordinate is a unit there, contradicting exclusion of
\((0,1)\) at that power. [Proof](Dec30AxesDen.lean)

This handles a possible nonunit first coordinate at both primes.
The [recording lemma](Dec30AxesRecord.lean) now gives all the
sample bounds of [the interpolation argument](Dec30Ladder.md),
using \(P\) for its width parameter. In particular
\[
 \begin{aligned}
 (C_0 x,C_0 y,z)&\equiv u(R_1,R_2,W_0^2)\pmod B,\qquad
 C_0=F(A)(F(A)-A_1^3)(F(A)-A_2^3),\\
 k&\equiv gz\pmod B,\qquad 0<g\le E X^{m-3t},\qquad
 |k|\le X^{3m-3t}.
 \end{aligned}
\]
At the common modulus of adjacent sites the two families satisfy
\[
        P y\equiv r x,\qquad P k\equiv g s x,\qquad
        r=vR_2,\quad s=C_0v W_0^2 .
\]
Both sites have \(X\) within a factor \(p\ell\) of the common
scale. [The determinant argument](Dec30AxesEdge.lean) applies to
the combined family. [Transport along paths](Dec30AxesLaw.lean)
gives one rational function on the component and the height
argument forces it to be linear. So there exist fixed integers
\(L>0,U,V\) and a sample at each of
[arbitrarily large moduli](Dec30AxesFrequent.lean) satisfying
\[
                           Lk=g(Ux+Vy).
\]

## Return to a pure power

We have \(B\mid g(Lz-Ux-Vy)\). The factor \(B/\gcd(B,g)\)
[tends to infinity](Dec30AxesQuotient.lean) and involves only
\(p,\ell\). Hence for any threshold one can
[drop a primitive sample to a pure power](Dec30AxesPure.lean)
\(B'=Y^{4m}\) above it, with
\(Lz-Ux-Vy\equiv0\bmod B'\). Keep its mark but discard \(g\).

Compute \(r,s\) at \(B'\), and put \(R=Ls-UP-Vr\).
Then \(B'\mid R x\) and \(B'\mid PR y\), since \(Py\equiv rx\).
Primitivity gives \(B'\mid PR\). Thus for every marked vector
\((x',y',z')\) at \(B'\) one has
\[
                    B'\mid P^2(Lz'-Ux'-Vy').
\]
This [uses both coordinates](Dec30AxesSpread.lean).
Choose a nonzero pair of size at most \(Y^{2m}\) by counting
on the square grid, and attach a mark. The constant multiplier
\(P^2 L\) and the lift \(P^2(Ux'+Vy')\) violate the
[short gradient test](Dec30AxesStop.lean). This proves the
[two-prime contradiction](Dec30AxesTwin.lean).
