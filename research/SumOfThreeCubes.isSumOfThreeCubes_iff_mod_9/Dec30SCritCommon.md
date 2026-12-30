# How much local agreement can a list of rows retain?

Use \(F(Z)=\sum_i Z_i^3,\ J(Z)=(Z_i^2)_i\) and the maximum norm.
At an integer level \(n\), row \(i\) prescribes a point
\(U_{i,\ell}\in\mathbb Z_\ell^3\) of \(F=n\) at every prime.
Write \(M_i(q)\) for the minimum over integer triples in its
prescribed residue class modulo \(q\) with \(q^2\mid F(Z)-n\),
as in [the pair construction](Dec30SCritPair.md).
All results in this note are on paper.

## A finite criterion and a logarithmic construction

**Finite criterion.** Subject to the affine inputs of
[the sparse criterion](Dec30SCritSparse.md), representation of \(n\)
by three signed integer cubes is equivalent to existence of a
nonempty finite list of rows and a set \(S\) of primes such that
\[
 \begin{gathered}
 \sum_{p\in S}p^{-1}<\infty,\qquad
            U_{i,\ell}=U_{j,\ell}\quad(\ell\notin S,\ \text{all }i,j),\\
   M_i(q)=o(q^2)\quad\text{for each }i,\qquad
                   \min_i M_i(q)\ll q^{4/3}.                       \tag{1}
 \end{gathered}
\]
In fact the subquadratic condition can be weakened to
\[
            \#\{q\le X:M_i(q)>\epsilon q^2\}=o(X)
                   \quad(\epsilon>0,\ \text{each }i),               \tag{2}
\]
and the critical minimum bound can fail at \(o(X^{1/3})\)
moduli through \(X\). Constant rows prove the immediate direction.

**Construction with growing lists.** Independently of the affine
input, for every signed level \(n\not\equiv4,5\bmod9\) there is a
prime \(p\) outside any prescribed finite set and a single sequence
of rows \(i=1,2,\ldots\) which agree at every prime other than \(p\)
and satisfy, uniformly in \(i\),
\[
         M_i(q)\ll q^{7/5}(2+\log q)^{7/5}.                       \tag{3}
\]
Moreover, for every integer \(j\ge1\) and every \(1\le q\le 2^j\),
\[
      \frac1j\sum_{i=1}^j\log^+\!\big(M_i(q)/q^{4/3}\big)\ll 1.    \tag{4}
\]
Use \(\log^+(x)=\log\max(1,x)\). The constant is independent of
\(j,q\). In particular, for every \(k\ge1\) and \(\eta>0\), at
strictly more than \((1-\eta)j\) indices the critical bound with
one constant \(C_{k,\eta}\) holds simultaneously on any prescribed
set of at most \(k\) such moduli. Apply Markov's inequality to (4)
and take a union bound.

Thus the [logarithmic selection theorem](Dec30RN.md) has a
height-only version with agreement everywhere except at one
prime and uniformly subquadratic individual rows. This does not
give its extra bounds on homogeneous directions, nor a finite
list as required for (1). The [two-row construction](Dec30SCritPair.md)
does give a finite list with the same agreement and critical
minimum, at the cost of quadratic growth on a positive-density
set for one of the two rows at a noncube.

## The common rational point forced in the finite case

Suppose there is no integral solution. Put
\(\mathcal P=\{\ell:\ell\notin S,\ \ell\nmid3n\}\).
On moduli supported outside \(S\), all rows have identical
classes. Their common height is critical with at most
\(o(X^{1/3})\) exceptions through \(X\). The argument of
[Sparse](Dec30SCritSparse.md#stabilization) on these moduli
gives a rational point \(P=A/D\) of level \(n\), reduced with
\(D>0\), such that
\[
 \sum_{\ell\in\mathcal P,\ \ell\mid D\ \text{or}\
          U_{1,\ell}\not\equiv P\bmod\ell}\frac1\ell<\infty .      \tag{5}
\]
For clarity we specify every needed change to the prime supply
in that argument. For finite \(S\) one simply uses the cofinite
set of good primes allowed in the affine input.

1. For infinite \(S\) use only the places of \(\mathcal P\) in
   [the affine argument](Dec29FXAffineRigid.md). Its space is
   built by inverse limits over finite sets of places, using
   \(\mathbb Z[1/\mathcal P]\). Finite projections, entropy,
   equivariance and invariance use only the primes in this set.
   In the zero-entropy overlap argument one needs enough primes in
   exponential intervals, also on restriction to primes inert in a
   fixed cubic field. For each large \(H\) there is an integer
   \(N\in[H,2H]\) with \(\gg e^N/N\) eligible primes in
   \([e^N/2,e^N]\). Indeed before deletion this lower bound holds
   throughout, by the prime number theorem or
   [Chebotarev for the inert primes](https://math.mit.edu/classes/18.785/2021fa/LectureNotes28.pdf#page=8).
   Removing half the supply on every one of these disjoint
   intervals would cost a positive reciprocal sum bounded below
   independently of \(H\). This contradicts the vanishing tails.
   Take one such \(N\) for each \(H=2^j\). Consecutive choices
   differ by a ratio at most four. With \(\kappa\log p>200\)
   in that argument, the commutation test works for this ratio,
   since products have norm \(O_g(e^{20N})\) at the smaller scale
   \(N\). This gives a common cubic field. On repeating with the
   inert primes of this field one may take any eligible \(N\),
   comparing to a prior unrestricted choice in the same dyadic
   range. The contradiction with elementary divisors is unchanged.

2. In the local assertion of Sparse test only multipliers supported
   outside \(S\). The sampling needs only \(\mathcal P\). At a
   tail step of log parameter \(h\) choose
   \(s\in[\sqrt h,2\sqrt h]\) with \(\gg e^s/s\) allowed primes
   in \([e^s,2e^s]\), by the preceding observation. Include all
   fair bits through \(2\exp(2\sqrt K)\) in the sample. In
   [the homogeneous step](Dec30SCritTail.md#one-step-in-the-tail-estimate)
   every estimate still holds with this \(s\), since the number
   of bits is \(\asymp e^s/s\), \(s\asymp\sqrt h\), and
   \((1-a)s\ge10\log h\). The same applies to
   [the affine step](Dec30LCAffine.md), whose exponent has
   still more slack. Select its final prime in a good dyadic
   band with lower endpoint in
   \([T_0^{8D_0},T_0^{16D_0}]\) using the notation of Sparse.
   The total logarithmic cost of all extra factors remains
   \(T_0^{o(1)}\). In the starting separation test the final
   prime costs at most \(16D_0\log T_0+O(1)\) before multiplying
   by \(4/3\), below \(K=32D_0\log T_0\) with room for
   \(4\log Y+O(1)\). The count of primes dividing the discrepancy
   therefore gives the same upper bound as before.

3. In the observation and recovery steps use (7) of Sparse only
   at primes of \(\mathcal P\). All tested multipliers and all
   products used to obtain data are now supported outside \(S\).
   The initial prime pool through \(Y/2\) in \(\mathcal P\)
   still has \(>Y^\delta\) elements for any fixed \(\delta<1\)
   at large \(Y\). Indeed by partial summation the reciprocal sum
   over primes between \(Y^{(1+\delta)/2}\) and \(Y/2\) tends to
   a positive number before deletion. The exceptional count
   \(o(X^{1/3})\) suffices in the pool argument with any fixed
   \(1/3<\delta<1\) and large corresponding logarithmic exponent.
   Stabilization applies with no change. Within \(\mathcal P\),
   the remaining exceptional set up to \(Y\) has size
   \(O(Y^\delta)\), proving (5).

In fact **every common local point equals \(P\) exactly**, if
the set \(S\) is taken to consist just of disagreements. It
suffices to prove this at each \(\ell\notin S\). Fix such a
prime \(r\). Use squarefree \(G\) avoiding \(S\), the exceptions
in (5), \(r\) and the primes of \(3nD\), and set \(B=r^e\).
This multiplier set has positive density, with the approximation
by finite periodic conditions in
[the last step of Sparse](Dec30SCritSparse.md#from-prime-agreement-to-the-lower-bound).
For each fixed \(B\), all but \(o(X^{1/3})\) of its products
\(BG\le X\) have critical common height. The center divisibility
forces \(J(A)\cdot U_{1,r}=nD^2\) as there.

If \(U_{1,r}\ne P\), this gives
\(J(U_{1,r})\cdot (DU_{1,r}-A)\ne0\) by the no-line argument
for noncubes. Apply the projected-pair proof in
[Endpoint](Dec30SCritEndpoint.md#the-number-of-active-primes)
with the singleton \(\{r\}\) and \(b=1\). In that proof the only
required facts about the singled-out prime are tangency, a
nonzero reverse pairing and the availability of arbitrarily
large powers. The primitive normalization of \(J(A)\) there
also covers a prime dividing all coordinates of \(A\).
The resulting \(\gg X^{1/3}\) failures on the common moduli
contradict the hypothesis. This proves exact agreement.
In particular all poles of \(P\) belong to \(S\).

## The role of subquadratic growth

We have \(D>1\) by nonrepresentation. Let \(p\) be any prime
dividing \(D\). The proof of [the pair obstruction](Dec30SCritPair.md)
applies to the finite list using \(G\) coprime to the primes of
\(3nD\) and avoiding \(S\). To justify the possible infinite
restriction in that proof, first impose only a finite initial
segment. The error from the remaining primes through \(G\le N\)
is at most \(N\) times their reciprocal sum. Thus linear phase
counts in the nonresonant coordinates, the weighted nearest-integer
inverse sum (10), and the inverse-square sums all hold for the
full restriction, by finite approximation. The limiting mass
factor is strictly positive. The conclusion is that some row
\(i\) has
\[
                          J(U_{i,p})\cdot P=n .
\]
Otherwise there would be \(\gg X^{1/3}\) simultaneous failures.
Hence \(J(P)\cdot U_{i,p}\ne n\). Fix a power \(B=p^e\) detecting
this inequality after clearing denominators. On all \(q=BG\)
from the same multiplier set, the integer
\(3J(A)\cdot(DZ-A)\) for this row must be nonzero modulo \(B\)
and divisible by \(G^2\). This forces \(M_i(BG)\gg G^2\)
for all sufficiently large \(G\). Since \(B\) is fixed, we have
contradicted (2) on a set of positive density. This proves the
finite criterion.

## A random row varying at one prime

For the construction a cube has a constant row. Otherwise use the
prime-denominator center \(P\), prime \(p\), matrix \(M\), and
chart \(t,g(t)\) from [Jet](Dec30SCritJet.md#the-one-prime-setup).
Take \(t\) Haar-uniform on its residue ball. The row equals \(P\)
away from \(p\), and is tangent to \(P\) at \(p\). Write
\(q=BG,\ B=p^{v_p(q)}\). We claim the uniform estimate
\[
         \Pr\{M_1(q)>Lq^{4/3}\}\ll L^{-1/6}\qquad (L\ge1).         \tag{6}
\]

If \(G\ge\sqrt B\), the planar lattice
\(x+t y\equiv0\bmod B\) has minimum \(\ge u\sqrt B\) except
with probability \(O_p(u^2)\), for \(0<u<1\). Indeed remove
the common power \(a=(y,B)\) from a putative nonzero short
pair, noting \(a\mid x\). The reduced pair has size below
\(u\sqrt B/a\) and its second coordinate is a unit at \(p\).
The probability for each pair is at most \(pa/B\), and the sum
over \(a\) is \(O_p(u^2)\). Rounding in the plane as at
[(14) of Jet](Dec30SCritJet.md#returning-to-integer-triples)
now costs \(O(q\sqrt B/u)\), enough for (6).

For \(G\le\sqrt B\), use real and local matrices
\[
 D_\infty=G^{-1/3}\operatorname{diag}(1,1,G),\qquad
 L_p(t)=\operatorname{diag}(B^{-2/3}, B^{1/3}, B^{1/3})
 \begin{pmatrix}
 1&t&Gg(t)\\0&1&Gg'(t)\\0&0&G
 \end{pmatrix}.
\]
Fractional powers in the local diagonal specify **norm factors**
\(B^{2/3}, B^{-1/3}, B^{-1/3}\) on the three coordinates,
with their pairwise products on exterior squares. Equivalently
use the diagonal \(\operatorname{diag}(B^{-1},1,1)\)
and multiply its entire local norm by \(B^{-1/3}\).
For a primitive integral exterior vector \(w\) of rank \(a=1,2\)
use
\[
      H_w(t)=\|(\wedge^aD_\infty)w\|_\infty\,
                      \|(\wedge^a L_p(t))w\|_p .
\]
The [local estimate (4) of Jet](Dec30SCritJet.md#a-local-estimate-in-dimensions-two-and-three)
applies on the full parameter ball. Here are the normalization
details. For a primitive line the first local coordinate before
the diagonal has supremum at least \(p^{-2}\), by the same
unit Taylor matrix as in Jet, since \(G\) is a local unit.
For a primitive plane the first exterior coordinate before the
diagonal is
\[
           w_{12}+Gg'w_{13}+G(tg'-g)w_{23} .
\]
Its supremum is again at least \(p^{-2}\). Thus the suprema of
the products are at least respectively
\[
           p^{-2} B^{2/3}G^{-1/3},\qquad
           p^{-2} B^{1/3}G^{-2/3},
\]
both at least \(\rho=p^{-2}\). In the covering proof replace
the selection threshold one by \(\rho\). The relative
small-value bound is unchanged, since the lists of functions are
the same. The real and local determinant bounds remain unchanged
because the real determinant is one and the absolute local
determinant including the norm factors is one. The discarded
proportion is \(O_p((u/\rho)^{1/3})\) for \(u\) sufficiently
small. Outside it all line products are \(\ge u\).

The determinant-one real lattice
\[
 \mathcal L=(BG)^{-1/3}
      \{(x,y,G z)\in\mathbb Z^3:
                x+ty+Gg(t)z\equiv0\bmod B\}
\]
therefore has first minimum at least \(u\). Indeed each such
nonzero integral input has local norm at most \(B^{-1/3}\),
and removing integral content can only decrease the product.
Its dual has minimum \(\gg u^2\). Every nonzero vector \(v\)
of the gradient line lattice of Jet has
\[
   Mv=(Gm,Gj,k),\qquad j\equiv mt,\qquad k\equiv Gm g(t)\bmod B.
\]
Hence \((BG)^{-2/3}Mv\) belongs to \(\mathcal L^*\), by pairing
with its defining vectors. This bounds the original gradient
minimum below by a constant times \(u^2 q^{2/3}\). The
[transference and rounding step](Dec30SCritJet.md#returning-to-integer-triples)
gives \(M_1(q)\ll u^{-2}q^{4/3}\). Taking \(u\) a sufficiently
large fixed multiple of \(L^{-1/2}\) for large \(L\) proves (6).

## One infinite sequence

By [the almost sure bound](Dec29FXCluster.md), the set of
parameters satisfying (3) with some finite constant has full
measure. Restrict the law to a subset of measure at least
\(1/2\) with one fixed such constant. Bound (6) loses at most
a factor two. Sample all rows independently with this law.
For each fixed \(q\), the random variables
\[
                   Z_i(q)=\log^+\!\big(M_i(q)/q^{4/3}\big)
\]
satisfy \(\mathbb E\exp(Z_i(q)/12)\le K\), for a fixed \(K\)
independent of \(q,i\), by (6). Thus
\[
         \Pr\{\textstyle\sum_{i\le j} Z_i(q)>Aj\}
                                  \le (K e^{-A/12})^j .
\]
Choose \(A\) so large that the sum of \(2^j(K e^{-A/12})^j\)
over \(j\ge1\) is below one. A single sequence satisfying (3)
and (4) exists by the union bound. The construction uses no
distributional independence between different moduli.
