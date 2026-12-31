# The endpoint for a fixed gain at small minima

This paper calculation completes [Cusp](Dec30SCritCusp.md).
It uses the elementary inverse sums from
[Density](Dec30SCritDensity.md) and [Endpoint](Dec30SCritEndpoint.md).
The changes concern the choice of normal. Here it must be
within a fixed factor of a **shortest** vector and give a
test in an arbitrarily deep prescribed region.

Suppose \(n\) is a noncube and the row admits the center in
[Cusp, (2)](Dec30SCritCusp.md). Write \(P=A/D\) in reduced form,
\(D>1\), and call a prime \(r\) active if \(U_r\ne P\) over
\(\mathbb Q_r\). Every pole is active. Fix \(\eta>0\).

**Claim.** We have
\[
                  \limsup_{X\to\infty} E_\eta(X)/X^{1/3}>0 .      \tag{1}
\]
Moreover \(E_\eta(X)=O(X^{1/3})\) holds exactly when there is
just one active prime \(p\) and the two-dimensional minimum in
(3) below satisfies \(L_B\gg\sqrt B\) at all sufficiently
large powers \(B\) of \(p\). In this case
\(E_\eta(X)\asymp X^{1/3}\) for every \(\eta>0\).
All constants can depend on the row and \(\eta\).

## Projecting the exact short-vector problem

Let \(D_n=3|n|\), \(W=J(A)/\gcd_i A_i^2\), and
choose an integral unimodular column basis \(E_1,E_2,W\).
Fix any finite set \(S\) of active primes containing one
pole \(p\). For each \(r\in S\) the primitive gradient \(P_r\)
of [Cross](Dec30SCritCross.md) satisfies
\[
        P_r\cdot(D U_r-A)\ne0,\qquad W\cdot(D U_r-A)=0.
\]
The first follows from the second by
[the no-line argument](Dec30SCritDensity.md#the-center-and-the-pole).
Thus at least one of its first two entries in our basis is
nonzero. Write \(a_r\) for their minimum valuation. Using the
simultaneous shear of [Endpoint](Dec30SCritEndpoint.md#the-number-of-active-primes)
we may take the first entry of valuation \(a_r\) at every
\(r\in S\). With \(K=\prod_{r\in S}r^{a_r}\),
\[
             P_r=u_r(K E_1+K\beta_r E_2+s_r W),
 \quad u_r\in\mathbb Z_r^\times,\quad \beta_r,s_r\in\mathbb Z_r .
\]
For \(a_r>0\) we have \(s_r\) a unit by primitivity.

Take \(B\) supported on \(S\) with
\(e_r=\nu_r(B)\ge\max(1,a_r)\), write \(B=p^e b\) with
\(p\nmid b\), and require \(b\le B^{1/100}\).
Let \(\mathcal G\) be the squarefree numbers prime to \(3nD\)
and to \(S\), supported on primes with \(U_\ell\equiv P\bmod\ell\).
This set has positive density and periodic approximations with
arbitrarily small upper density error, by
[the elementary sieve in Sparse](Dec30SCritSparse.md#from-prime-agreement-to-the-lower-bound).
Put \(C_B=B/K\).

For \(G\in\mathcal G\) the vectors of \(L(BG)\) are precisely
\[
 \begin{gathered}
      V=G V_0+jW,\quad V_0=K(xE_1+yE_2),\\
      y\equiv\beta_r x\bmod r^{e_r-a_r},\qquad
      j\equiv s_r Gx\bmod r^{e_r-a_r}
                                       \quad(r\in S).             \tag{2}
 \end{gathered}
\]
In fact the two coefficients off \(W\) are divisible by \(G\)
and by \(K\), by the local lines. After division their ratio
condition is the first congruence. The scalar in the local
multiple of \(P_r/u_r\) can be any lift of \(Gx\) modulo
\(r^{e_r-a_r}\). Thus exactly the indicated values of \(j\)
are possible, since \(a_r=0\) or \(s_r\) is a unit.

Let \(\pi\) denote orthogonal projection off \(W\).
The projected vectors \(\pi V_0\) allowed by (2) form a planar
lattice of area \(K^2 C_B/\|W\|=KB/\|W\|\). Write
\[
     L_B=\min_{(x,y)\ne(0,0)}\|\pi V_0\|,\qquad
           1\ll L_B\ll\sqrt B,\qquad S_B=C_B\|W\| .               \tag{3}
\]
The area follows from the column determinant and the congruences
of index \(C_B\). The lower bound uses the fixed discrete plane
lattice before imposing them. All norms on these vectors are
Euclidean. The shortest length on the line \(W\) is \(S_B\).
For a nonzero pair in (2), the shortest lift over that projection
has length
\[
 \left(G^2\|\pi V_0\|^2
              + S_B^2\|G\theta\|_{\mathbb R/\mathbb Z}^2\right)^{1/2},
 \qquad
 \theta=\frac{z+V_0\cdot W/\|W\|^2}{C_B},\quad
        z\equiv s_r x\bmod r^{e_r-a_r}.                           \tag{4}
\]
This is nearest-integer rounding of the remaining coefficient.

## A phase test for a nearly shortest vector

For a pair with \(\|\pi V_0\|\le C\sqrt B\), \(C\) fixed,
we have \(|x|,|y|=O_C(\sqrt B)\). In particular \(x\ne0\)
for large \(B\) when the pair is nonzero, since otherwise
\(C_B\mid y\). There is a residue \(\gamma\) modulo \(DB^2\),
depending only on the pair and \(B\), for which every allowed
lift and every representative \(Z=Z_{BG}\) give
\[
    I=\frac{D_n V\cdot(DZ-A)}{G^2}\in\mathbb Z,\qquad
                  I\equiv\gamma\bar G\bmod DB^2 .                 \tag{5}
\]
At \(G\) we have \(G\mid DZ-A\) and
\(G^2\mid3J(A)\cdot(DZ-A)\) by expansion. Its content divides
\(n\), coprime to \(G\), so (2) gives the integrality.
At \(r\in S\) the primitive-gradient Taylor argument in
[Cross, (3)](Dec30SCritCross.md#basic-comparisons) gives
\(D_n V\cdot(Z-U_r)=0\bmod r^{2e_r}\). Multiplication by
\(D\) retains the full modulus \(r^{2e_r+\nu_r(D)}\).
By the exact tangent equation the \(jW\) term then drops out,
so take
\[
                \gamma\equiv D_n V_0\cdot(DU_r-A)
                                    \bmod r^{2e_r+\nu_r(D)}.
\]
At primes of \(D\) outside \(S\) take
\(\gamma\equiv-D_n V_0\cdot A\) modulo the corresponding
part of \(D\). Here \(D\mid W\cdot A\) because
\(F(A)=nD^3\) and the content divides \(n\).
These prescriptions give (5) by CRT.

At the distinguished pole \(p\),
\((E_1+\beta_p E_2)\cdot(DU_p-A)\ne0\).
Using \(\nu_p(x)\le0.51e+O_C(1)\) and the first congruence
in (2) gives
\[
                              \nu_p(\gamma)\le0.51e+O_C(1).       \tag{6}
\]
Consequently for \(c\sqrt B\le N\le C'B\), any fixed positive
\(c,C'\) and fixed bounded interval \(J\subset(0,\infty)\),
the elementary inverse sum yields
\[
 \sum_{G\in\mathcal G,\ G/N\in J}
              e^{2\pi i(\gamma\bar G/(DB^2)+tG)}=o(N)             \tag{7}
\]
uniformly in real \(t\) and these pairs. Indeed after CRT the
reduced \(p\)-denominator has exponent between \(e\) and
\(2e+\nu_p(D)\), and the remaining factor has period dividing
a fixed constant times \(b^2\) on the units. Use
[the fifth-degree expansion](Dec30SCritDensity.md#an-elementary-inverse-sum)
with this extra period in the progression steps, as in
[the mixed-modulus estimate](Dec30SCritEndpoint.md#the-number-of-active-primes).
For every fixed periodic approximation to \(\mathcal G\),
the progression lengths are still \(\gg B^{0.08}\),
while the leading reduced denominator is at most \(p^{e/30}\).
Any fixed power of \(p\) in the periodic conditions is already
absorbed by the growing \(p\)-part of the progression step.
Then approximate \(\mathcal G\) in upper density.
By trigonometric approximation and subdivision of \(J\),
(7) with \(t=0\) allows any continuous weight in \(G/N\)
and finitely many \(G\theta_i\bmod1\), with arbitrary
frequencies \(\theta_i\). The same holds for a sequence of such
weight functions converging uniformly.

For a lift \(V\) with \(\|V\|\le2\ell_1(BG)\), if
\(R(BG)\le\epsilon_n\), (5) forces
\[
 \left\|\frac{\gamma\bar G}{DB^2}\right\|_{\mathbb R/\mathbb Z}
    \le \frac{D_n\sqrt3\,\|V\|(M(BG)+\|P\|_\infty)}{(BG)^2}
    \le 2\sqrt3 D_n\epsilon_n+o(1)<1/6 .                         \tag{8}
\]
Here the final little-oh follows from
\(\ell_1(BG)\ll(BG)^{2/3}\). Thus the cosine in (7)
is greater than \(1/2\) at each such success.

## Unbalanced planar minima

Suppose \(L_B/\sqrt B\to0\) along a sequence of allowed \(B\).
Use a minimizing pair and take \(N=S_B/L_B\).
For \(N/2\le G\le3N/4\), its nearest lift (4) has length
at most \(\sqrt2 G L_B\), and every nonzero vector has length
at least \(G L_B\) by (2)–(3). Furthermore
\[
       \lambda(BG)\ll B/(BN)^{2/3}
                              \ll (L_B^2/B)^{1/3}\to0 .
\]
The interval contains \(\gg N\) allowed multipliers.
By (7) and (8), a positive fraction violate
\(R(BG)\le\epsilon_n\). Thus
\[
        \frac{E_\eta(BN)}{(BN)^{1/3}}
                    \gg (B/L_B^2)^{1/3}\longrightarrow\infty.    \tag{9}
\]
In particular under an \(O(X^{1/3})\) bound, the planar minima
are uniformly \(\gg\sqrt B\) in the indicated mixed range for
each fixed set \(S\).

## Balanced minima and selection of a short lift

Assume \(L_B\gg\sqrt B\) and take \(N=\sqrt B\). We show
uniformly for all sufficiently large such \(B\) that
\[
        \#\{G\in\mathcal G:G\le N,\ \lambda(BG)<\eta,\
                         R(BG)>\epsilon_n\}\gg N.                 \tag{10}
\]
Suppose to the contrary that the fraction tends to zero on a
sequence. Use a shortest projected pair with frequency \(\theta\)
from (4). After passing to a subsequence one of the following
holds.

* For some fixed positive integer \(d\),
  \(N\|d\theta\|_{\mathbb R/\mathbb Z}\) stays bounded.
  In the interval \(G/N\in[c,2c]\subset(0,1]\), use the
  planar pair multiplied by \(d\). Formula (4) gives a lift
  of length \(O(c B)\), where the implied constant is
  independent of \(c\). For small fixed \(c\), this is at most
  \(S_B/2\) and \(\eta(BG)^{2/3}/2\).
* For every fixed integer \(d>0\) the displayed expression tends to
  infinity. Use the original pair. Choose small \(c>0\) and
  then sufficiently small \(\delta>0\). Where
  \(G/N\in[c,2c]\) and \(\|G\theta\|_{\mathbb R/\mathbb Z}<\delta\),
  the length in (4) is \(O((c+\delta)B)\), again at most both
  bounds. This event has \(\gg N\) allowed \(G\) by geometric
  summation and periodic approximation of \(\mathcal G\), as in
  [Density](Dec30SCritDensity.md#the-two-real-phases).

In either case a positive fraction in the fixed interval satisfy
\[
           \ell_1(BG)\le S_B/2,\qquad \lambda(BG)\le\eta/2.        \tag{11}
\]
The candidate used to show (11) might be much longer than a
shortest vector. We now select nearly shortest ones.

List all nonzero projected pairs with
\(\|\pi V_0\|\le S_B/(cN)\).
Their number is bounded independently of \(B\) by planar packing,
since \(L_B\gg N\). Pass to a subsequence with this number
fixed. Denote their frequencies by \(\theta_i\) and pass further
so that the coefficients \(A_i=N\|\pi V_{0,i}\|/S_B\)
have positive finite limits. For \(w=G/N\in[c,2c]\), write
\[
   l_i=(A_i^2 w^2+\|G\theta_i\|_{\mathbb R/\mathbb Z}^2)^{1/2},
     \qquad l_*=\min(1,\min_i l_i).
\]
Then \(S_B l_*=\ell_1(BG)\), since every omitted pair has
projection of length greater than \(S_B\) after multiplication
by \(G\). The \(l_*\) are bounded below uniformly in the
arguments, and
\(\lambda(BG)=(\|W\|/K) l_* w^{-2/3}\).

Choose continuous weights \(0\le w_i\le1\) in these variables.
Take a product of three linear cutoff functions, each one on
the smaller range and zero outside the larger, for the tests
\[
      l_*\le 1/2,\quad\lambda(BG)\le\eta/2,\quad l_i/l_*\le1,
      \qquad\text{with respective outer limits }3/4,\eta,2 .
\]
At (11) at least one weight is one. Each positive weight uses
a lift within twice the shortest length and with
\(\lambda(BG)<\eta\). These are continuous weights of the
type allowed in (7), converging uniformly as functions of
\(w\) and the torus entries because the \(A_i\) converge.

For each pair take real parts in (7) with its weight \(w_i\)
and its own numerator \(\gamma_i\). Their finite sum is \(o(N)\).
By (8) it is at least half the total weight minus \(o(N)\),
since by assumption only \(o(N)\) of the relevant moduli fail
the \(R\) bound. This contradicts (11), proving (10).

## Counting and the converse bound

If the limsup in (1) were zero, (9) would first force balance
for \(S=\{p\}\). Then (10) with \(B=p^e\) would contradict
that limsup. This proves (1).

If \(E_\eta(X)=O(X^{1/3})\), balance holds also for every
fixed active set \(S\) above. For \(k=\#S\), vary the exponents
away from \(p\) independently from \(\max(1,a_r)\) through
\(\lfloor\log X/(1000 k\log r)\rfloor\), and choose \(e\)
largest with \(B\le X^{2/3}\). These choices have
\(B\asymp X^{2/3}\) and are in the indicated mixed range.
The resulting sets of \(BG\) are disjoint since \(G\) is
prime to \(S\). Thus (10) gives
\(E_\eta(X)\gg X^{1/3}(\log X)^{k-1}\). This forces just one
active prime, and gives the stated lower bound for \(k=1\).

Conversely suppose only \(p\) is active and the planar minima
are \(\gg\sqrt B\) at all sufficiently large powers of \(p\).
Then \(D\) is a power of \(p\), and \(U_\ell=P\) at every
other prime. In (2)–(3) with \(S=\{p\}\), the projected
coordinates are related to \((x,y)\) by a fixed real linear
isomorphism, and \(C_B=B/K\) ranges over all sufficiently
large powers of \(p\). Hence the lattice of pairs
\(a+\beta_p b\equiv0\bmod B\) has minimum \(\gg\sqrt B\),
by using \(x=b,y=-a\). It has determinant \(B\), so two
independent vectors have lengths \(O(\sqrt B)\).

Use the dual column basis to \(E_1,E_2,W\), with first
two members \(E_1^*,E_2^*\). The directions
\(a E_1^*+b E_2^*\) from these two pairs annihilate \(W\)
and pair with \(P_p\) to zero modulo \(B\).
For any modulus \(q=BG\) with \(B=p^{\nu_p(q)}\), first
take a representative modulo \(q^2\) of the local points
on the exact plane \(W\cdot Z=W\cdot P\), by CRT followed
by a Bézout correction. Indeed \(W\cdot P\) is integral
and all the local points satisfy this plane equation.
Adjust by \(q\) times the two directions, preserving the
congruences, and round in that plane to get
\(M(q)\ll q\sqrt B\) as in
[the earlier sufficiency argument](Dec30SCritEndpoint.md#sufficiency).
The finitely many small powers, including \(B=1\), are
absorbed in the constant. Since \(\lambda(q)\ll1\),
\(R(q)>\epsilon_n\) implies \(G\ll\sqrt B\).
Summing \(O(\min(\sqrt B,X/B))\) over powers of \(p\) gives
\(O(X^{1/3})\). This proves the converse and the claim.
