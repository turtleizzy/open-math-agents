# Three rational limits at the critical growth exponent

Let \(F(u)=u_0^3+u_1^3+u_2^3\), \([v,u]=\sum_i v_i u_i^2\),
and fix \(n\in\mathbb Z\). Consider integer triples \(T(b)\) for \(b>0\)
satisfying
\[
 b\mid d\implies T(b)\equiv T(d)\pmod b,\qquad
 b^2\mid F(T(b))-n,\qquad
 \|T(b)\|_\infty^3\le C b^4.
\]
The size bound needs to hold only for sufficiently large \(b\). Any fixed
\(C\) is allowed. A rational limit at a prime \(p\) means that for some
integer triple \(A\) and integer \(D\ne0\),
\(A\equiv DT(p^k)\bmod p^k\) for every \(k\ge0\).

**Theorem.** If \(n\) is a noncube and the limits at three distinct odd
primes are rational, there is a single \(Z\in\mathbb Z^3\) with \(F(Z)=n\)
and \(T(b)\equiv Z\bmod b\) for every \(b>0\). The rational limits may be
specified independently, including at primes dividing \(3n\).

For every signed \(n\), existence of such a row with rational limits at
three distinct odd primes is equivalent to representation by three
integer cubes. The primes can even be prescribed. Use a constant row
for the converse and the immediate representation when \(n\) is a cube.

This strengthens the [six-prime result](Dec30QCRotor.md). With three
primes the common numerator from that argument can have size \(O(X^5)\)
and each nonzero value has size \(\gg X^3\). Both bounds matter here.
We show that any two exceptional primes would give a family of linear
functionals on a grid contradicting these bounds. The proof uses the
[two-axis crossing lemma](Dec30AxesGrid.md).

## Charges on a grid of congruence lattices

Suppose \(n\) is a noncube. By [unification](Dec30QCRotorLocal.lean) the
three limits at \(s_1,s_2,s_3\) have common value \(A/D\) with
\(F(A)=nD^3\). Rotate coordinates so \(A_0\ne0\). Write \(W(U)=A-DU\).
For every \(B>0\) there is a [lift](Dec30QCRotorAnchor.lean)
\[
 U\equiv T(B)\pmod B,\qquad B^2\mid F(U)-n,\qquad [W(U),A]=0 .
\]
Any lift at a multiple of \(B\) works at \(B\) as well.

Suppose the limit differs from \(A/D\) at distinct primes \(p,q\).
Use the grid of scales \(X=p^i q^j\) for \(i,j\ge0\).
Take \(B=X^2\), a lift \(U\) at \(B\), and write
\[
 R_h=A_0^2U_h^2-A_h^2U_0^2\quad(h=1,2),\quad
 \alpha=W_1R_1+W_2R_2=A_0^2[W,U],\quad
 \Lambda_X=\{v\in\mathbb Z^2:B\mid v_1R_2-v_2R_1\}.
\]
The lattice is independent of the lift. It decreases under multiplication
of the scale, and lattices at coprime scales intersect in the lattice at
their product.

There is a [fixed positive integer](Dec30QCTunnelWeights.lean) \(K\)
such that
\[
            B\mid a\alpha\quad\Longrightarrow\quad B\mid aK.
\]
Indeed for each \(\ell=p,q\) choose \(r,e\) with
\(\ell^e\nmid W_r(T(\ell^e))\). Put
\(c_r=F(A)(F(A)-A_{r+1}^3)(F(A)-A_{r+2}^3)\), using cyclic indices.
It is nonzero since \(n\) is a noncube. The
[fifth-power identity](Dec29BlockEliminate.lean) gives
\(B\mid a A_0^2 c_r W_r^5\). If \(\ell^e\mid B\) then
\(\ell^e\nmid W_r(U)\). Thus in all cases the \(\ell\)-part of \(B\)
divides \(aA_0^2c_r\ell^{5e}\). For \(K\) take the square of the
product of the two multipliers.

Consequently [for every](Dec30QCTunnelMark.lean) \(v\in\Lambda_X\)
there is \(t\in\mathbb Z\) with \(Kv\equiv tR\bmod B\). Indeed
\(\gcd(\alpha,B)\mid K\), and \(\alpha v\equiv(v\cdot W')R\bmod B\)
for \(W'=(W_1,W_2)\). In particular \(B\mid K\det(u,v)\) for
\(u,v\in\Lambda_X\). Set
\[
               w_U(v)=3K v\cdot W'(U).
\]
This charge is [independent of the lift modulo](Dec30QCTunnelCharge.lean)
\(B^2\), by the Taylor identity [Pick.shift](Dec30QCRotorPick.lean)
on the tangent plane. For any positive integers \(m,L\) and all large
\(X\), if \(0\ne v\in\Lambda_X\), \(\|v\|_\infty\le LX\), then
\(B\nmid m w_U(v)\). Otherwise \(B\mid 3mt\alpha\) and hence
\(B\mid 3mtK\), giving \(B\mid 3mK^2v\), impossible by size.

## Lifting bounded linear relations

Fix \(L>0\), write \(S=s_1+s_2+s_3\), and set
\(\Delta=2K(Lpq)^2\). Choose \(H\ge 2S^2\) with
\(H>3\Delta S(pq)^5\). Call a vector short at \(X\) if
\(v\in\Lambda_X\) and \(\|v\|_\infty\le LX\).

Apply the [three-prime form of the compactness argument](Dec30QCRotorCenter.lean)
from the six-prime proof. Its hypothesis follows from the
[charge estimate](Dec30QCRotorEncode.lean) for the coefficients \(Kv\)
bounded by \(KLX\). In detail, for each charge \(w=w_U(v)\) there is
a \(z\) such that for every \(G\) supported on \(s_1,s_2,s_3\) there
are integers \(a,d\) satisfying
\[
 w\equiv Ga+G^2dz\pmod {X^4},\qquad |a|^3\ll GX^{11},\qquad
 |d|^3G^2\ll X^2 .
\]
All implicit constants are uniform in the site and the short vector.
There exist fixed \(m,J>0\), with \(J\) supported on the three primes,
such that for \(J\mid G\), \(X\le G\le SX\), there are centered
integers \(a_G\) with \(Ga_G\equiv mw\bmod X^4\),
\(H|a_G|<X^4\). The [same band argument](Dec30QCTunnelSharp.lean)
gives a common value \(b_X(v)=Ga_G\) at the three endpoints
\(G_h(X)=Js_h^{e_h(X)}\) minimally at least \(X\). Thus for
every short vector at every sufficiently large site
\[
 b_X(v)\equiv mw_U(v)\pmod {X^4},\qquad
 G_h(X)\mid b_X(v),\qquad H|b_X(v)|\le S X^5.
\]
This congruence holds for every lift at \(X^2\). For nonzero short
vectors the value is nonzero, hence \(X^3\le J^3|b_X(v)|\) by the
product of the three prime powers.

Suppose \(D_0\mid X,Y\) and \(X,Y\le pqD_0\), with \(D_0\) a grid scale.
Let \(u,v\) be short at \(X\), \(w\) short at \(Y\). For
\(a u+b v=c w\) with all three integer coefficients bounded in absolute
value by \(\Delta\), we have [exactly](Dec30QCTunnelExact.lean)
\[
              a b_X(u)+b b_X(v)=c b_Y(w).
\]
A common lift at \(X^2Y^2\) gives the equality modulo \(D_0^4\).
Moreover all three integers are divisible by \(G_1(D_0)\ge D_0\),
coprime to \(D_0\). A nonzero difference would therefore have size
at least \(D_0^5\), contrary to the choice of \(H\).

## Crossing the grid

Choose \(C_0>0\) with \(C_0^2>2K(pq)^2\), then \(L>C_0\) at least
\(p,q\), before choosing the constants in the preceding section.
Call a site balanced if every nonzero vector in its lattice has
norm \(>X/C_0\). Neighboring sites differ by at most one in each
exponent. At neighboring unbalanced sites any two witnesses to
imbalance are parallel. Indeed at the common scale \(D_0\) given by
coordinatewise minima their determinant multiplied by \(K\) is divisible
by \(D_0^2\) and strictly smaller in absolute value.

Parallel witnesses [cannot occur far out on both axes](Dec30QCTunnelApart.lean).
Suppose they were multiples of the same primitive vector \(v\).
On the first axis write the witness as \(dv\) at \(p^i\) and choose
\(j\) minimally with \(|d|\le p^{2j}\). Removing \(d\) from the
congruence gives \(v\in\Lambda_X\), \(X=p^{i-j}\), with
\(2(i-j)\ge i-1\) and \(\|v\|_\infty\le pX\).
Similarly obtain \(Y=q^k\) tending to infinity on the other axis.
The vector is short at both scales and belongs to \(\Lambda_{XY}\).
It stays short when walking from \(\min(X,Y)\) to \(XY\) along that
prime direction. Exact transport identifies the values along the walk,
so
\[
  \min(X,Y)^6\le (XY)^3\le J^3 |b_{XY}(v)|\ll\min(X,Y)^5,
\]
a contradiction. The [grid crossing lemma](Dec30AxesPath.lean) now gives
an unbounded connected component of balanced sites past a fixed cutoff.

Each balanced site has [two independent short vectors](Dec30QCTunnelGrid.lean).
Use pigeonholing in \([0,X]^2\) to find a nonzero lattice vector \(u\).
If its first coordinate has maximal modulus, pigeonhole on \([0,LX]^2\)
by the defining residue and by \(\lfloor C_0 x/X\rfloor\). There are
at most \(X^2(C_0L+1)<(LX+1)^2\) classes. The nonzero difference
has first coordinate of modulus at most \(X/C_0\), hence cannot be
parallel to \(u\). Interchange the coordinates in the other case.

Fix the rational linear functional agreeing with \(b_X\) on an independent
pair at one site. It [propagates](Dec30QCTunnelBlocked.lean) to all short
vectors of every site of the component. In fact for independent
\(u,v\) at one site and \(w\) at that site or a neighboring site,
the identity
\[
          \det(w,v)u+\det(u,w)v=\det(u,v)w
\]
has integral coefficients bounded by \(\Delta\) after multiplying by
\(K/D_0^2\). Apply exact transport. But a fixed functional on short
vectors has size \(O(X)\), contradicting \(X^3\le J^3|b_X(v)|\)
for nonzero short vectors in the component.

Thus at most one prime fails to have limit \(A/D\), and the
[six-prime result](Dec30QCRotor.md) finishes the proof.

## Lean scope

The 24 modules with prefix `Dec30QCTunnel` culminate in
[three](Dec30QCTunnelThree.lean), [prescribed and criterion](Dec30QCTunnelCriterion.lean).
Lean 4.33.1 reported only propext, Classical.choice and Quot.sound on
these theorems. The criterion leaves open construction of the required
rows for all \(n\not\equiv4,5\bmod9\).
