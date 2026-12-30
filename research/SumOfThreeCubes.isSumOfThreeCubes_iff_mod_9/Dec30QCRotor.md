# Six rational local limits at the critical growth exponent

Write \(F(u)=u_0^3+u_1^3+u_2^3\), \(J(u)=(u_i^2)_i\) and
\([v,u]=v\cdot J(u)\). Use maximum norms on triples. Fix \(n\in\mathbb Z\).
A compatible row \(T\) assigns integer triples to the positive integers with
\[
 q\mid r\ \Longrightarrow\ T(r)\equiv T(q)\pmod q,\qquad
 q^2\mid F(T(q))-n.
\]
The size hypothesis in this note is
\[
             \|T(q)\|^3\le Cq^4
\]
for all sufficiently large \(q\), with **any fixed constant** \(C\).
The local limit at a prime \(p\) is rational if there exist an integer
triple \(A\) and integer \(D\ne0\) such that
\(p^k\mid A-DT(p^k)\) for every \(k\ge0\). This formulation uses only
integer congruences.

**Theorem.** If \(n\) is a noncube and the local limits at six distinct
odd primes are rational, then one integer triple \(Z\) satisfies
\(F(Z)=n\) and \(T(q)\equiv Z\bmod q\) for every \(q>0\). The six rational
limits may be specified independently. Primes dividing \(3n\) are allowed.

**Equivalence.** For every integer \(n\), a compatible row of this size
with six rational local limits at distinct odd primes exists if and only
if \(n\) is a sum of three integer cubes. For the reverse implication take
the constant row. For a cube \(n\) use its immediate representation.

This removes the small-constant restriction from the denominator argument
in [the earlier critical-exponent criterion](Dec29FXMeshConverse.md)
when all moduli are available. The new proof uses products of six primes
and an auxiliary prime. It leaves open whether the six rational limits
can be forced from the size bound, and whether the required row exists
for every admissible \(n\).

## A congruence lemma

Let \(S=\{p_1,\ldots,p_6\}\) consist of six distinct odd primes.
Call a positive integer smooth if its prime factors belong to \(S\).
For fixed \(C\ge0\), there are integers \(m>0,N\) with the following
property. Take \(Y>N\) coprime to \(S\), and \(w,z\in\mathbb Z\).
Suppose for every smooth \(G\) there are integers \(L,d\) with
\[
  w\equiv GL+G^2dz\pmod {Y^4},\qquad
  |L|^3\le CGY^{11},\qquad |d|^3G^2\le CY^2.
  \tag{1}
\]
Then \(Y^4\mid mw\). The multiplier is uniform in \(Y,w,z\).
This is [Input.rigid](Dec30QCRotorRigid.lean).

### Restricted shifts

The restricted orbit method was inspired by Zhiren Wang's
[Rigidity of Commutative Non-hyperbolic Actions by Toral Automorphisms](https://arxiv.org/abs/1101.0321).
We give a self-contained argument on the solenoid needed here.

Let \(\Gamma=\mathbb Z^6\), \(\lambda(g)=\prod p_i^{g_i}\), and
\(\mathbb T=\mathbb R/\mathbb Z\). Write \(\|\cdot\|\) on \(\mathbb T\)
for distance to zero. The compact group \(K\) consists of all functions
\(x:\Gamma\to\mathbb T\) satisfying
\(x(g+e_i)=p_i x(g)\). Put \(S_a x(g)=x(g+a)\).
A character is called special when it is the sum of a torsion character
and a real wave \(W_t(g)=t\lambda(g)\bmod1\). Every torsion character is
fixed by \(S_a\) for all \(a\in k\Gamma\) for some \(k>0\). In fact,
a factor \(p_i\) can be removed from any annihilating integer by moving
one coordinate backwards, and Euler's theorem handles the remaining
integer. Special characters are therefore fixed in the limit along
\(a\in k\Gamma\) with \(\lambda(a)\to1\).

For \(k>0\), let \(D_k(x)\) consist of limits of \(S_a x\) for
\(a\in k\Gamma\) with \(\lambda(a)\to1\). This relation is closed in
the target and transitive by diagonal selection. One coordinate low
enough in the coordinatewise order determines every entry of a finite
box. Consequently a compact subset of \(K\) projecting densely at
each coordinate equals \(K\).

The main ingredient is [magnification](Dec30QCRotorBlow.lean).
Given a coordinate \(a\), \(k>0\) and \(\epsilon>0\), there are
\(b\in\Gamma\) and \(\delta>0\) such that for every \(x\in K\) which
is not a real wave and has \(\|x(b)\|<\delta\), the values
\[
   x(a+g),\qquad g\in k\Gamma,\quad |\log\lambda(g)|<\epsilon
\]
are \(\epsilon\)-dense in the circle.

To prove this, translate by \(a\) and subtract a real wave with tiny
amplitude so the resulting nonzero character \(r\) vanishes at
\((-N,\ldots,-N)\). This uses \(b=a-(N,\ldots,N)\), with \(\delta\)
small relative to the fixed \(\lambda((-N,\ldots,-N))\). There must be
a first nonzero digit \(r(-d e_i)\) on a negative axis, with \(d>N\).
Indeed if all axis values were zero, each value at \((-j,\ldots,-j)\)
would be annihilated by every \(\prod_{\ell\ne i}p_\ell^j\), whose gcd
is one. For \(A\ge d\), the order of \(r(-A e_i)\) is \(p_i^{A-d+1}\).

Choose \(A\) divisible by \(k\) so that \(h=A-d+1\) lies in a fixed
finite interval of large integers. Write \(p=p_i\) and take two other
primes \(b_1,b_2\) in the set. The multiples of this circle value by
\(b_1^{ku}\), \(u\ge0\), form a sufficiently fine net. Indeed if
\(e=v_p(b_1^{k(p-1)}-1)\) and \(l=\lceil h/2\rceil\ge e\), odd-prime
lifting gives a power of \(b_1^k\) of the form \(1+p^l c\) with
\(p\nmid c\). Its powers modulo \(p^h\) run over all
\(1+p^l t\), giving mesh \(p^{l-h}\). We may now change \(u\) by
multiples of \(\varphi(p^h)\) and add a factor \(b_2^{kv}\) for
\(v\) divisible by \(\varphi(p^h)\). For sufficiently large \(A\)
these changes give nonnegative exponents and make
\[
    -A\log p+ku\log b_1+kv\log b_2
\]
arbitrarily small at the prescribed tolerance. This follows from
irrationality of the ratio of the two positive logs. To see uniformity,
first subtract large nonnegative multiples of both logs, subject to
the residue classes, leaving a bounded remainder. A finite collection
of signed combinations approximates that compact interval. There
are only finitely many axis choices, values of \(h\), and residues
to handle when choosing \(N\). The subtracted wave remains tiny at
the resulting scale.

For nonspecial \(x\), [Vis.diff](Dec30QCRotorDifference.lean) proves
\(D_k(x)-D_k(x)=K\). Two distinct \(k\Gamma\) shifts with weights as
close to one as desired have arbitrarily close values at the required
coordinate \(b\), by compactness and the density of the weights.
Their difference cannot be a real wave. Clearing the two denominators
would give a nonzero integer multiple of \(x\) equal to a real wave,
since the two prime products differ. Magnify their difference by the
same further shift on both sides. Compactness gives all circle targets
in each coordinate, so the entire difference set is \(K\).

Next [Vis.special](Dec30QCRotorSpecial.lean) shows that \(D_k(x)\)
always contains a special point. Otherwise fix a torsion character
\(\eta\) of period \(m\), and start with \(x\in D_k(x)\).
If \(u+j\eta\in D_k(x)\) for \(0\le j\le J\), choose \(v,v+\eta\)
in \(D_{km}(u)\) by the difference result. The same shifts applied
to \(u+j\eta\) now give the string from \(v\) to \(v+(J+1)\eta\).
Arbitrarily long strings are possible. At any prescribed coordinate
there are characters of order \(2^r\) projecting to a generator there,
by evaluating the prime products modulo \(2^r\). Thus \(D_k(x)=K\),
contradicting exclusion of zero.

### The two phases

Let \(E_C\subseteq K\) consist of those \(x\) for which some \(y\in K\)
satisfies, for all \(g\in\Gamma\) and \(r=\lambda(g)\),
\[
   \exists d\in\mathbb Z,\qquad
   |d|^3r^2\le C,\qquad \|x(-g)-d y(g)\|^3\le Cr .
   \tag{2}
\]
The set is compact because at fixed \(g\) the integer \(d\) is bounded.
It also contains every limit of \(S_{a_j}x_j\) with \(x_j\in E_C\) and
\(\lambda(a_j)\to1\). Take a convergent subsequence of \(S_{-a_j}y_j\)
and use (2) at \(g-a_j\).

If \(x\) is special, restrict to shifts fixing its torsion part. By the
preceding result we can replace \(y\) by a special limit while leaving
\(x\) unchanged. Multiplying both phases by a common integer now gives
waves \(W_u,W_v\), with a larger constant. The bound on \(d\) gives
\(\|dW_v(g)\|^3\ll r\), hence \(\|u/r\|^3\ll r\).
Density and continuity give this for every \(r>0\). Taking
\(r=|u|/(j+1/2)\) forces \(u=0\).

All of \(E_C\) is consequently torsion. If \(x\) were nonspecial, it
would have a special, hence torsion, restricted limit \(y\).
The differences \(S_{a_j}x-y\) tending to zero are never real waves.
Magnify them using shifts fixing \(y\). Closure under the varying
restricted shifts gives every target at every coordinate in \(E_C\),
including the impossible wave \(W_1\) by compactness. The same argument
with distinct torsion characters converging in \(E_C\) proves finiteness,
since no nonzero torsion character is a real wave.
Thus one positive integer annihilates all of \(E_C\), as formalized
in [Good.uniform](Dec30QCRotorGood.lean).

### From limiting phases to exact divisibility

Set \(M=\max S\). For \(G=\lambda(c)\in[Y,MY]\) with \(c_i\ge0\),
consider characters
\[
 x(g)=\frac{wG^{-1}\lambda(g)\bmod Y^4}{Y^4},\qquad
 y(g)=\frac{zG\lambda(g)\bmod Y^4}{Y^4}
\]
in the circle, with inverses evaluated in the residue ring.
When \(c+g\ge0\), (1) at \(G'=G\lambda(g)\) yields (2) with \(CM\)
in place of \(C\). The error is represented by \(L/Y^4\).
Every limit as \(\min c_i\to\infty\) therefore satisfies (2).
By [compactness](Dec30QCRotorClose.lean), for some fixed \(m>0\)
and every sufficiently large minimum exponent there is a centered
integer \(a_G\) with
\[
    Ga_G\equiv mw\bmod Y^4,\qquad 2M^2|a_G|<Y^4.
\]
For \(Gq=G'p\) with \(0<p,q\le M^2\), the congruence
\(pa_G\equiv qa_{G'}\bmod Y^4\) is exact by the size bound.
Thus \(Ga_G=G'a_{G'}\).

Fix \(L_0=\prod p_i^{N_0}\) using the threshold for the exponents.
Take \(G_i=L_0p_i^{u_i}\) minimally at least \(Y\) for each \(i\).
To connect two endpoints, increase the exponent of the second prime
one step at a time, each time using the smallest nonnegative exponent
of the first prime keeping the product at least \(Y\). Consecutive
ratios have numerator and denominator at most \(M^2\), and all products
lie in the same band. The [common numerator](Dec30QCRotorLcm.lean)
is therefore divisible by \(\prod p_i^{u_i}\ge(Y/L_0)^6\) and is
\(O(Y^5)\), forcing zero for large \(Y\). This proves (1)'s conclusion.

## Applying the congruence lemma to three cubes

One rational local center \(A/D\) at \(\ell\) has \(F(A)=nD^3\).
Write \(W(Z)=A-DZ\), \(V(Z)=3[W(Z),A]\). If \(G\mid q\) and
\(G\mid W(T(q))\), Taylor expansion gives \(G^2\mid V(T(q))\).
For any fixed \(B>0\), take \(q=B\ell^h\). The size bound implies
\(|V(T(q))|^3\ll B^4\ell^{4h}\), so \(V(T(q))=0\) for large \(h\).
We obtain a [lift](Dec30QCRotorAnchor.lean) \(U\equiv T(B)\bmod B\)
with \(V(U)=0\) and \(B^2\mid F(U)-n\).

Any second rational local center \(R/E\) then satisfies
\([EA-DR,A]=0\) by taking \(B\) through powers of its prime.
The symmetric relation gives \([EA-DR,R]=0\).
For noncube \(n\) the [fifth-power identity](Dec29BlockEliminate.lean)
forces \(EA=DR\), as shown in [two_tangent](Dec30QCRotorTwo.lean).
Hence all six primes give a common \(A/D\).

Rotate the coordinates so that \(A_0\ne0\), fix another prime \(p\),
depth \(e\) and coordinate \(i\). Set
\[
 K=3 A_0^2 F(A)(F(A)-A_{i+1}^3)(F(A)-A_{i+2}^3)
\]
with indices modulo three. This is nonzero because a rational cube
which is an integer is an integer cube. First choose \(Q\), a fixed
power of \(p\) larger than \(|K|p^{5e}\). Then take \(Y=QR\) with
\(R\) a large power of \(p\), and \(B=Y^2\). At the lift \(U\) above,
put \(a_j=A_0^2 U_j^2-A_j^2 U_0^2\). A [square grid argument](Dec29RootBarrierGrid.lean)
gives integers \(t,x,y\) with
\[
  0<|t|\le R^2,\qquad |x|,|y|\le QY,\qquad
  (x,y)\equiv t(a_1,a_2)\bmod B.
\]
Put \(H(Z)=3(xW_1(Z)+yW_2(Z))\), \(w=H(U)\), \(z=BtU_0^2\).
For each smooth \(G\), set \(Z=T(BG)\). Then \(G\mid W(Z)\)
and \(BG^2\mid V(Z)\), since \(V(Z)\equiv V(U)=0\bmod B\).
The vector \((0,x,y)+tU_0^2J(A)\) is congruent to
\(t A_0^2J(U)\bmod B\). The lift and \(Z\) are congruent modulo \(B\)
and have the same cube sum modulo \(B^2\). Taylor expansion thus gives
\[
   w\equiv H(Z)+tU_0^2 V(Z)\pmod{B^2}.
\]
Now \(L=H(Z)/G\), \(d=V(Z)/(BG^2)\) satisfy (1) with a constant
depending on the row and \(A,D,Q\), independent of \(R\).
Indeed \(|H(Z)|^3\ll Y^3(BG)^4\) and \(|V(Z)|^3\ll(BG)^4\).
See [Pick.input](Dec30QCRotorEncode.lean).

Consequently \(B\mid mw\) for fixed \(m>0\). Reducing the projection
at \(U\) gives \(B\mid 3mtA_0^2[W(U),U]\). By the fifth-power identity,
\(B\mid mtK W_i(U)^5\). If \(x\ne0\), multiply by \(a_1\) to replace
\(mt\) by \(mx\), and similarly for \(y\ne0\). If \(x=y=0\) then
\(w=0\) already and we use \(m=1\) for this step. Thus there is a
[nonzero integer](Dec30QCRotorResid.lean) \(s\) satisfying
\[
 B\mid s K W_i(U)^5,\qquad |s|\le\max(R^2,mQY).
\]
The order of choices ensures \(|sK|p^{5e}<B\) for large \(R\).
Because \(B\) is a power of \(p\), this forces \(p^e\mid W_i(U)\).
Compatibility gives \(p^e\mid W_i(T(p^e))\). This proves agreement at
all primes and depths, hence at every modulus. In particular \(D\mid A\)
coordinatewise by taking the modulus \(|D|\). Cancelling \(D\) after
using the modulus \(|D|q\) proves the assertion for the integral triple
\(Z=A/D\).

## Lean verification and scope

The 48 modules from [Core](Dec30QCRotorCore.lean) through
[Criterion](Dec30QCRotorCriterion.lean) are in the namespace
`ThreeCubesResearch.QC.Rotor`. They were checked with Lean 4.33.1.
The common dynamical modules use an implicit `Arity` with at least
three prime directions. The endpoint argument here uses `sixSize`.
[Theorem six](Dec30QCRotorLocal.lean) proves the noncube statement
including agreement of all residues. `search_iff` proves the pointwise
equivalence with `SumOfThreeCubes.IsSumOfThreeCubes` and `criterion`
the equivalent existence problem for the signed theorem. The reported
axioms are `propext`, `Classical.choice` and `Quot.sound`.
External imports are Mathlib, `Dec29RootBarrierCommon`,
`Dec29FXMeshFamily`, `Dec29FXMeshRemove` and
`FormalConjectures.Wikipedia.SumOfThreeCubes`. The open conjecture
in the last import is unused.
