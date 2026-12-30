# Testing every primitive toric row by its smallest gcd

A [primitive row](Dec30NXToric.md) at level \(n\) consists of
\[
 A+B+C=n,\qquad ABC=D^3,\qquad D\ne0,\qquad \gcd(A,B,C)=1 .
\]
Define
\[
 g_A=\gcd(D,A),\quad g_B=\gcd(D,B),\quad g_C=\gcd(D,C),\qquad
 h=\min(g_A,g_B,g_C).
\]
At a test prime \(p\) ask that some common multiplier makes
\(A,B,C\) all nonzero cubes modulo \(p\). The multiplier can vary
with \(p\).

**Theorem.** One can choose a single [universal sequence](Dec30Monitor.md)
of primes with the following property. For every signed \(n\), every
primitive row, every starting index \(k\ge0\) and every test length \(t\),
if the row passes those tests and
\[
  2\cdot3^t > 9\cdot2^k b\big((\iota(n)+2)N(n,h)\big),
  \tag{1}
\]
then \(A,B,C\) are signed integer cubes. Here \(\iota\) is
the fixed integer numbering by naturals, \(b(s)=s(d+1)(d+2)(d+3)\)
with \(d=\lfloor\log_2 s\rfloor\), and \(N\) counts an explicit
finite set defined below. The two larger gcds and the coordinates
can be arbitrarily large in this implication.

[Menu.uniform](Dec30VTUniform.lean) proves the simultaneous theorem.
[Menu.walk](Dec30VTRange.lean) supplies an arithmetic progression of
passing points on every [mixed Pell walk](Dec30VT.md) for sufficiently
late \(k\) and any \(t\). No upper bound on \(h\) for these points
has been obtained. **It remains open to construct a passing row within
(1) for each required level.**

## The finite set

Let \(V(m)\) be all signed divisors of a nonzero integer \(m\), and
let \(V(0)=\varnothing\). Let \(N(n,G)\) be the number of distinct
integers
\[
 k^2 c r,\qquad 1\le g\le G,\quad c\in V(g^3),\quad
 k\in V(n-c),\quad r\in V(k^2 c).
\]
The [explicit upper bound](Dec30VTMenu.lean) `fee n G` counts these
choices before removing repetitions.

Suppose \(h\le G\). Cycle the entries so \(g_C\le G\).
If \(C=n\), the ratio \(A/B=-1\) is already a cube and
[primitive recovery](Dec30NXKappa.lean) applies.
Otherwise put \(g=g_C\), \(c=C\). Since \(C\mid D^3\),
Bézout's identity for \(D,C\), cubed, gives \(C\mid g^3\).

Write \(A=ka,\ B=kb\) with \(k=\gcd(A,B)\), so
\(k\mid n-C\) and \(a,b\) are coprime. Let \(u=\gcd(D,a)\)
and \(D=uv\). Again \(a\mid u^3\), while \(b\mid v^3\)
by coprimality. Writing \(u^3=as,\ v^3=br\) gives \(sr=k^2C\).
Thus \(m=k^2 C r\) belongs to the finite set and
\[
                     AB^2 m=(kuv^2)^3\ne0 .
\]
This is [Menu.part](Dec30VTPart.lean). If \(A/B\) is a noncube over
the rationals then so is \(m\). At every passing prime \(AB^2\)
is a nonzero cube, so \(m\) is a cube modulo that prime.
[Menu.solve](Dec30VTInverse.lean) uses precisely this implication.

The three gcds satisfy \(g_A g_B g_C\mid D^2\). Indeed write
\(iA+jB+lC=1\) and multiply by \(D^2\). Each term on the left is
a multiple of the product. In particular \(h^3\le |D|^2\), so any
\(G\) with \(G^3\ge |D|^2\) also works.

For fixed \(n\), on paper the fee and hence \(N(n,G)\) are
\(O_{n,\epsilon}(G^{1+\epsilon})\) for any \(\epsilon>0\).
Indeed the three divisor arguments have absolute values at most
\(G^3,\ |n|+G^3,\ G^3(|n|+G^3)^2\). The usual elementary bound
\(\tau(m)\ll_\delta |m|^\delta\) for nonzero \(m\) follows by
bounding \(a+1\le p^{a\delta}\) for \(p^\delta\ge2\), and absorbing
the bounded suprema of \((a+1)/p^{a\delta}\) at the remaining primes.
Taking \(\delta=\epsilon/15\) gives the estimate. This asymptotic
bound is separate from the checked finite counts.

## Simultaneous tests and the exact signed criterion

[Menu.lookup_code](Dec30VTOrder.lean) lists the distinct integers by
their first appearance as \(G\) increases, breaking ties by the usual
integer order. All the entries up to \(G\) have indices less than
\(N(n,G)\). Applying [Index.indexed](Dec30VTIndex.lean) to this table
of levels and indices proves (1). The costs for fixed \(n,k\)
are \(O_{n,k,\epsilon}(h^{1+\epsilon})\) or
\(O_{n,k,\epsilon}(|D|^{2/3+\epsilon})\) on paper.

For a fixed \(n,G,t\) one can dispense with the logarithms and
the numbering of levels. If \(2\,\mathrm{fee}(n,G)+1<3^{t+1}\),
[Menu.gate](Dec30VTGate.lean) gives a universal sequence, with any
chosen initial bound, for which passing the first \(t\) tests and
\(h\le G\) force integer cubes.

Write `Early n` if there exist \(G,B,t\) satisfying this inequality
such that for **every** universal sequence with initial bound at
least \(B\), some primitive row passes the first \(t\) tests and
has \(h\le G\). [Menu.remaining](Dec30VTGate.lean) proves the original
signed conjecture equivalent to the following assertion.

For every nonzero admissible signed \(n\), either \(n\) is a sum of
two signed cubes or \(n=g^3m\) for \(g>0\) and `Early m`.

This criterion permits all signs and all slopes. The converse uses
the known solution to choose the finite parameters. It supplies no
uniform bound on them.

## Two restrictions on a single walk

Use the notation of the [walk](Dec30VT.md) with \(u<0<v\),
\(\ell=v^3-4u^3,\ \Delta=v\ell\), step \(U+V\sqrt\Delta\)
and nonzero neighborhood modulus \(K\). Let \(a,b,c\) be a row
at \(i\), and \(A,B,C\) a row at \(i+2j\). Write
\(x+y\sqrt\Delta=(U+V\sqrt\Delta)^j\) and
\[
 R=cx-v^2(c+2b)y,\qquad S=cx+v^2(c+2a)y .
\]
The [doubling identity](Dec30VTDouble.lean) gives
\[
 c^2 A=aR^2,\qquad c^2 B=bS^2,\qquad cC=RS,\qquad S-R=2v^2ny .
\]
Consequently \(R\mid c\gcd(A,C)\) and \(S\mid c\gcd(B,C)\).
The ordinary Pell recurrence gives \(|y|\ge3^{j-1}|V|\)
for \(j\ge1\). Therefore
\[
 2v^2 |n|3^{j-1}|V|
       \le |c|\big(\gcd(A,C)+\gcd(B,C)\big).
\]
[Root weight](Dec30VTWeight.lean) also gives this inequality for the
sum of the cubes of the gcds of the corresponding integer roots.

Secondly, put \(M=\ell v nK\). The walk has \(2M\mid U-1,V\),
hence \(2M^2\mid U-1\) by the norm equation. Substitution gives
\[
 C_i\equiv C_j\pmod{2\ell v^2nK}.
\]
Thus at most one \(C\) and one unordered pair \(\{A,B\}\) occur
within \(|C|<\ell v^2 |nK|\). See [Index.center](Dec30VTSpacing.lean).

Every mixed primitive row can be oriented so its \(C\) is in this
interval even on the reduced slope. Name the two entries of sign
opposite to \(D\) as \(A,C\). Then
\((g_Ag_C)^2\mid DAC\) by multiplying the Bézout identity for
\(A,B,C\) by \(DAC\) and using \(ABC=D^3\). Hence either
\(g_A^4\le |D|A^2\) or \(g_C^4\le |D|C^2\). In the second case
\[
              |C|\le |u|v^3<\ell v^2
\]
for every \(u/v=D/C\) with \(v>0\). In the first case exchange
\(A,C\). See [joint divisibility](Dec30VTBalance.lean) and
[Index.narrow](Dec30VTNarrow.lean).

The checked declarations lie in `ThreeCubesResearch.VT`.
The [Lean 4.33.1 audit](Dec30VTAudit.lean) reports only
`propext`, `Classical.choice` and `Quot.sound`.
