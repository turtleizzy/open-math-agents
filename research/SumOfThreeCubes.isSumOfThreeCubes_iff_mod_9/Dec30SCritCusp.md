# A fixed gain at small homogeneous minima

This is a paper reduction of the signed three-cubes problem.
The geometric and arithmetic inputs are
[Haar](Dec30SCritHaar.md), [WeakTail](Dec30SCritWeakTail.md),
[Cross](Dec30SCritCross.md) and the finite rational recovery
in [Sparse](Dec30SCritSparse.md).
It strengthens [Saving](Dec30SCritSaving.md).
No combined Lean verification is claimed.

Use the notation of [Cross](Dec30SCritCross.md#statement).
For \(n\ne0\), \(\epsilon_n=1/(10^8|n|)\), any row of level
\(n\) and any \(\eta>0\), put
\[
 E_\eta(X)=\#\{q\le X:\lambda(q)\le\eta,\ R(q)>\epsilon_n\},
 \qquad
 R(q)=\lambda(q) M(q)/q^{4/3}.
\]
This measures the loss against the covering radius at moduli
where a short gradient normal exists. Every row has \(R(q)\ll1\)
by the elementary covering estimate in Saving.

**Theorem.** Representation of \(n\) by three signed integer cubes
is equivalent to existence of a single row and one \(\eta>0\)
with
\[
                              E_\eta(X)=o(X^{1/3}).               \tag{1}
\]
For example, it suffices that \(R(q)\le\epsilon_n\) whenever
\(\lambda(q)\le\eta\), with no power or logarithmic rate of decay
in that region. No height condition at all is imposed outside it.

If \(n\) is unrepresented and \(E_\eta(X)\ll X^\alpha\) for
some \(\alpha<1\), there is a rational point \(P\) of level \(n\)
such that
\[
 \begin{gathered}
       U_\ell\equiv P\bmod\ell\quad
              \text{outside a set of primes of convergent
                    reciprocal sum},\\
                      J(P)\cdot U_p=n
                              \qquad\text{at every prime }p .     \tag{2}
 \end{gathered}
\]
The argument below already excludes \(\alpha<1/3\).
The last step to little-oh in (1) is the explicit estimate in
[the pole analysis](Dec30SCritCuspPole.md).

A constant row of integral solutions has bounded \(E_\eta\),
since then \(R(q)\to0\). The level zero has the constant zero row
and needs no gradient condition.

## Obtaining charges uniformly on a multiplicative interval

Assume nonrepresentation, and call the moduli counted by
\(E_\eta\) bad. Fix \(A>1\) and let
\[
       T=\log X,\qquad Y=T^A,\quad K=T^{9/10},\qquad
       L_X=\lfloor\exp(T^{19/20})\rfloor.
\]
For all sufficiently large \(X\), whenever \(X^{1/2}\le B\le X\)
and no \(Bm\) with \(m\le L_X\) is bad, there exist
\(q=Bd,\ d\le L_X\), and a shortest \(v\in L(q)\) satisfying
\[
  a=v\cdot Z_q,\qquad
  \|v\|\le X^{2/3+o(1)},\quad |a|\le X^{2+o(1)},\qquad
            a\equiv v\cdot Z_h\bmod h\quad(1\le h\le Y).         \tag{3}
\]

Indeed first there must be \(b=Bd_0\) with
\(d_0\le L_X/Y^{3000}\) and \(\lambda(b)\le e^{-K/1000}\).
Otherwise apply the sampling of
[Saving](Dec30SCritSaving.md#an-observation-with-a-very-short-normal)
with \(\delta=1/10\). The original restrictions on \(A\) there
were used for the later transport and prime counts only.
All sampled multipliers have logarithm
\(O(K^{1+1/40}\log K)=o(T^{19/20})\), so the present
\(Y^{3000}\) allowance is harmless. The same homogeneous and
affine tails of WeakTail apply. Hence the normalized adelic
affine laws tend to Haar along any sequence of failures.

To see the contradiction, if \(D\) denotes the fixed index of
the true normalized difference lattice over the primitive dual,
then \(D\mid3|n|\). The Euclidean first minimum \(\lambda'\)
of the real dual and the maximum-norm affine minimum \(f\)
at the normalized point satisfy
\[
           D^{-1/3}\lambda(q)\le\lambda'\le D^{2/3}\lambda(q),
            \qquad f=D^{1/3}M(q)/q^{4/3}.
\]
The sampled points avoid the open set
\(\lambda'<\eta D^{-1/3},\ \lambda' f>1/4\), since there
\(\lambda(q)<\eta\) and \(D R(q)\ge\lambda' f>1/4\).
This set has positive Haar measure. Use the real linear basis
\(\operatorname{diag}(a^{-1},a^{1/2},a^{1/2})\) and real shift
\((a^{-1}/2,0,0)\) with \(a>0\) small.

At the resulting \(b\), for \(t\le Y^{3000}\) we have
\(\lambda(bt)\le t^{1/3}\lambda(b)<\eta\) eventually. These
moduli are good, so [the transport lemma](Dec30SCritCross.md)
applies. This gives (3), including the size bounds by its (4).

One may alternatively use the earlier Tail and LCAffine counts
at \(K=C_A\log T\) with \(C_A\) sufficiently large, choosing
the extra prime and starting gap as in Digits. The present
version avoids the sharp homogeneous rate.

## The rational point and forward contact

Take \(0\le\alpha<1\) with \(E_\eta(X)\ll X^\alpha\).
Choose \(\rho\in(\alpha,1)\) and \(A\) large enough that
\(\rho-1/A>\alpha\).
By counting bad multiples, at most \(X^{\alpha+o(1)}\) bases
\(B\le X\) are excluded from the local assertion by bad moduli.
The [prime pools and recovery](Dec30SCritSaving.md#recovering-the-rational-center)
therefore apply using (3). They give a fixed rational point
\(P=A_0/D_0\), with \(A_0\) a vector and \(D_0>0\), in
reduced form, \(F(A_0)=nD_0^3\). For every sufficiently large
dyadic \(X\), at most \(Y^\rho\) primes up to \(Y\) away
from \(3n\) divide \(D_0\) or fail the congruence
\(A_0\equiv D_0U_\ell\bmod\ell\).
This also gives the reciprocal-sum assertion. In detail the
number of exceptions up to arbitrary \(Z\) is \(O(Z^\rho)\)
by taking the next \(Y=(\log X)^A\) at dyadic \(X\), and
dyadic summation converges.

Let \(W\) be the primitive integer vector on \(J(A_0)\), obtained
by dividing by the positive content. At all agreeing primes away
from \(3nD_0\) the primitive gradient is parallel to \(W\bmod\ell\).
Indeed the content divides \(n\) by reduction and the level
equation. In \([Y/2,Y]\) form products \(G\) of
\(\lfloor T/\log Y\rfloor\) distinct agreeing primes away from
\(3nD_0\). There are at least \(X^{\rho-1/A-o(1)}\) such
products, \(X^{1-o(1)}\le G\le X\), by the same binomial
estimate as before. Some \(G\) has all multipliers up to
\(L_X\) good.

At \(G\) the vector \(W\) is on the gradient line, and every
independent lattice vector \(v\) has \(G\mid W\times v\)
coordinatewise, hence \(\|v\|\ge G/\|W\|\).
Thus \(W\) is shortest with \(\ell_2(G)/\ell_1(G)\ge Y^{10}\)
eventually. Also \(\lambda(G)\le Y^{-10000}\), and
\(\lambda(Gt)<\eta\) for all \(t\le Y^{3000}\).
Use the isolated case of Cross at \(b=G\). Its charge
\(a=W\cdot Z_G\) satisfies
\[
           a\equiv W\cdot Z_h\bmod h\qquad(h\le Y).
\]
Consequently \(D_0a-W\cdot A_0\) is divisible by all agreeing
primes up to \(Y\) away from \(3nD_0\). Their product exceeds
every fixed power of \(X\), whereas \(|a|\le X^{2+o(1)}\)
by the radius bound. This gives \(D_0 a=W\cdot A_0\).
Reducing at each fixed prime power \(h=p^e\) and taking \(Y\)
large proves \(W\cdot(D_0U_p-A_0)=0\). This is exactly the
second assertion of (2).

## The range below the endpoint

For \(\alpha<1/3\), (2) already yields a contradiction by
the reverse-contact step of
[Saving](Dec30SCritSaving.md#two-contacts-at-a-pole).
Indeed there is a pole \(p\mid D_0\), since integral
representation is excluded. Take \(\alpha<\tau<1/3\),
a power \(Q\asymp X^{1-\tau}\) of \(p\), and
\(g\asymp X^\tau\) with \(B=Qg\in[X^{1/2},X]\) whose required
multiples are all good. Apply (3) there. The product of the
agreeing primes forces \(D_0a=v\cdot A_0\). At \(Q\) we have
\(v\equiv cP_p\bmod Q\) with \(P_p\) the primitive local
gradient. Hence
\[
                  Q\mid cP_p\cdot(D_0 U_p-A_0).
\]
As \(\gcd(Q,c)\le\|v\|\le X^{2/3+o(1)}\), the uncancelled
power tends to infinity. This gives \(J(U_p)\cdot P=n\).
Together with (2) this is impossible by
[the no-line argument](Dec30SCritDensity.md#the-center-and-the-pole)
or by the [fifth-power identity](Dec29BlockEliminate.lean).

Finally (1) implies \(E_\eta(X)=O(X^{1/3})\), so (2) still
holds. The [pole analysis](Dec30SCritCuspPole.md) excludes
little-oh and completes the implication.
