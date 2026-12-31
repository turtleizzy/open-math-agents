# A deterministic comparison by the index of the charged vectors

This is an elementary alternative to the length and polar calculations
of [Profile](Dec31FRProfile.md) and [Contact](Dec31FRContact.md)
when one can choose all the agreeing prefixes. It needs only
\(O_n(\log X)\) total log size of the agreeing prime pool. In particular
the extra application of Haar to exclude the strict generic region
and the production of two independent charged directions are both
unnecessary in this version. The supply of even one charged vector at
a chosen modulus remains a hypothesis in this note.

Write \(T=\log X\) and use Euclidean norms. Suppose a rational point
\(P=a/D\) of level \(n\ne0\) has height at most \(X^C\), in reduced
coordinates with \(D>1\), and \(W\) is primitive on \(J(a)\).
Let \(U_p\in\mathbb Z_p^3\) be local points of the same level
and use the primitive gradient line lattices \(L(q)\) of
[Cross](Dec30SCritCross.md). An agreeing prime \(\ell\) is away from
\(3nD\) and satisfies \(U_\ell\equiv P\bmod\ell\).

The base \(B\) is 1 or a power \(p^e\le X\) of a pole \(p\mid D\).
On all products \(q=BG\) considered below impose
\[
 \begin{split}
  L'(q)=\{v\in L(q):\ & v\cdot P\in\mathbb Z,\qquad
              3n\,v\cdot(P-U_p)\in B^2\mathbb Z_p\}.
 \end{split}                                                       \tag{1}
\]
Omit the second condition if \(B=1\). Here \(G\) is squarefree
on agreeing primes. Put \(R=[L(B):L'(B)]\). Then
\[
 \frac{BD}{3|n|}\le R\le B^2D,\qquad
     R\mid B^2D,\qquad [L(q):L'(q)]=R .                            \tag{2}
\]
For the upper bound map \(v\) to the residue of \(v\cdot a\bmod D\)
and of \(3n\,v\cdot(a-DU_p)\bmod B^2p^{\nu_p(D)}\).
At the pole the second condition makes the first redundant there
if \(3n\) is a unit. In general the two conditions there are the
integrality of one rational linear functional and a congruence
on a related functional. To avoid dependence on this redundancy,
observe directly that when \(p\mid3n\) and \(2e<\nu_p(3n)\),
integrality of \(v\cdot P\) implies the second condition. Otherwise
the second condition implies integrality locally. Thus at the pole
the image index divides \(B^2p^{\nu_p(D)}\) and at every other prime
it divides the corresponding power of \(D\). In fact the latter
index is the full power since \(L(B)\supset B\mathbb Z^3\).
At the pole, testing \(B\) times a coordinate vector with
\(a_i\) a unit gives a factor at least
\(p^{e+\nu_p(D)-\nu_p(3n)}\). At \(B=1\), \(R=D\) by primitivity.
Finally each prime of \(G\) is away from \(BR\). Intersecting at
such a prime with the preimage of the line of \(W\) costs index
\(\ell^2\) in both lattices. This proves (2).

## The length calculation

In the next paragraphs use either the ordinary or the charged
lattice, denoting it by \(\mathcal L(q)\). Use \(R=1\) for the
ordinary calculation. Let
\[
    \mathcal K(q)=qR\,\mathcal L(q)^*,\quad
    h(q)=\log\lambda_1(\mathcal L(q)),\quad
    k(q)=\log\lambda_1(\mathcal K(q)),\quad
    r=\log q,\quad v=\log R .
\]
Here \(\lambda_1\) is the unnormalized first minimum.
The lattices have covolumes \(q^2R,qR^2\). Both are integral,
since \(R L(q)\subseteq\mathcal L(q)\) and \(qL(q)^*=K(q)\)
is integral. The charged \(\mathcal K(q)\) is a sublattice
of the ordinary \(K(q)\). By successive minima and duality,
the logarithms of the second to first minimum ratios are
\[
    g_{\mathcal L}=r+k(q)-2h(q)+O(1),\qquad
    g_{\mathcal K}=h(q)+v-2k(q)+O(1).
\]
For example \(\lambda_1(\mathcal K)\) is comparable to the product
of the first two lengths of \(\mathcal L\) divided by \(q\).
When adding an agreeing prime \(\ell\), the new \(\mathcal K\)
is obtained by requiring the dot product with \(W\) to vanish
modulo \(\ell\). This follows by dualizing the line condition
at \(\ell\), since the old lattices have unit covolume locally.
At other primes the lattice is unchanged locally.

Put \(x=h(B),\ y=k(B)\), and let \(w,l\) be the log lengths
of the shortest nonzero vectors in \(\mathcal L(B)\) parallel
to \(W\), and in \(\mathcal K(B)\) perpendicular to \(W\),
respectively. Write \(u=\log G\). The target lengths are
\[
 \begin{aligned}
  H&=\min\{x+u,\ w,\ (r+l)/2,\ (2r+v)/3\},\\
  K&=\min\{y+u,\ l,\ (x+u+v)/2,\ (w+v)/2,\ (r+2v)/3\}.            \tag{3}
 \end{aligned}
\]
The two gaps, the determinant bounds, and the inclusions on
adding each prime give \(h(q)\le H+O(1),\ k(q)\le K+O(1)\).
Also \(2H\le r+K+O(1),\ 2K\le H+v+O(1)\).
For the former inequality use \(2x\le\log B+y+O(1)\) and
\(3H\le2r+v\), together with \(H\le x+u,w\).
For the latter use \(2K\le x+u+v,w+v\) and
\(4K\le l+r+2v\) from \(K\le l,\ 3K\le r+2v\).

Take a pool of agreeing primes in \([Y/2,Y]\) of total log
size at least \(C_1 T\), with \(Y\asymp T\) and \(C_1\)
sufficiently large in terms of \(C,n\). One can choose \(G\)
of prescribed log size \(sT+O(\log Y)\), \(0<s<1\), so that
\[
                 h(BG)=H+O(\log Y),\qquad
                 k(BG)=K+O(\log Y)                               \tag{4}
\]
simultaneously for both lattices. At each prefix, for each
lattice, fix a shortest vector of each type. If the first is
not parallel to \(W\), forbid the primes dividing a fixed
nonzero coordinate of its cross product with \(W\).
If the second is not perpendicular to \(W\), forbid the primes
dividing its dot product with \(W\). These at most four nonzero
integers have product of size \(X^{O_{C,n}(1)}\) by the determinant
bounds. The implied exponent does not depend on \(C_1\) or
\(Y/T\). Hence an unused permissible prime always exists.
Stop upon reaching \(sT\).

For a proof of (4), set \(\Delta=\max(0,H-h,K-k)\) at a prefix.
If \(\Delta>6\log Y\), any deficit within \(\log Y\) of this
maximum has a gap \(>\log Y\) by the two target inequalities
and the gap formulas. The chosen shortest vector for this deficit
cannot be on the distinguished line or plane, respectively,
since \(H\le w,\ K\le l\). By the choice of the next prime
\(\ell\), that vector's length in the new lattice increases
by exactly \(\ell\), and the gap ensures it is still shortest.
Each target increases by at most \(\log\ell\), so the maximum
deficit cannot increase. Otherwise it remains at most \(7\log Y\).
This proves (4).

## One charged vector suffices

Write \(\log B/T\to t,\ \log R/T\to d'\) and pass to subsequences
for all the base inputs divided by \(T\) in both calculations.
Use \(\xi,\omega,\rho\) for the limits of the ordinary
\(x,w,l\) divided by \(T\), and primes to mark the charged
versions. By the lattice inclusions
\[
             \xi'\ge\xi,\qquad\omega'\ge\omega,\qquad\rho'\ge\rho.
\]
Suppose the chosen \(G\) admits a single nonzero vector in \(L'(BG)\)
of length at most \(X^{o(1)}\) times the ordinary shortest length.
By (4) the ordinary and charged values of \(H/T\) agree in the
limit. Whenever the four terms of the ordinary minimum in (3)
have a unique minimum, the same term in the charged minimum
must agree with it. This gives the following complete conclusions
when \(d'>0\).

* The strict generic case is impossible since its last term
  increases by \(d'/3\).
* In the direction case, \(\omega'=\omega\). Take the charged
  generator \(kW\). Since \(BW\in L(B)\), \(|k|\le BX^{o(1)}\).
  Thus (1) gives the forward contact of [Contact](Dec31FRContact.md),
  and at a pole with \(t>0\) gives \(\omega=t+m\) by the same
  content argument there, where \(m=\lim \log\|W\|/T\).
* In the inherited case, \(\xi'=\xi\). Take a shortest vector
  of \(L'(B)\). By (1) it meets the first line of (4) of Contact
  directly, so its reverse contact follows exactly as there.
* In the plane case, \(\rho'=\rho\). Let \(N'=c'N_0\) be a
  shortest charged perpendicular, with \(N_0\) primitive and
  \(c'>0\). Let \(c\) be the least positive integer putting
  \(cN_0\) in \(K(B)\). Then \(c\mid c'\), and \(c'/c\le X^{o(1)}\).
  The charged lattice in \(N_0^\perp\) has index \(I=c'/c\)
  over the ordinary one in the sense
  \[
              [L(B)\cap N_0^\perp:L'(B)\cap N_0^\perp]=I .
  \]
  Indeed the map \(z\mapsto N_0\cdot z\) has image
  \((BR/c')\mathbb Z\) on \(L'(B)\), by the definition of its
  scaled dual, compared with \((B/c)\mathbb Z\) on \(L(B)\).
  Taking the ratio of covolumes proves the index formula.

In the plane case every integral \(u\perp N_0\) therefore has
\(IBu\in L'(B)\). If \(B=1\) this gives
\(D\mid I(a\times N_0)\). At a pole, applying (1) with \(u=W\)
and the coordinate cross products gives the forward contact and
the alignment of (2) of Contact. For the reverse contact there,
choose \(V\equiv cP_p\bmod B\) with \(V\cdot N_0=0\), where
\(P_p\) is the primitive local gradient. This is possible since
\(cN_0\in K(B)\) and \(N_0\) is primitive. Now \(IV\in L'(B)\),
so the same reduction in Contact applies, with
\(\log c/T\le\rho+o(1)\).

When the ordinary plane term is strictly minimal, the ordinary
perpendicular line is unique for large \(X\). Indeed at the
chosen \(G\), the gap inequality \(2K\le H+v+O(1)\) is strict
on the scale \(T\) for the ordinary calculation, since
\(\rho<(t+s)/3\) and \(K\le l\). The vectors \(N'\) and
an ordinary shortest perpendicular at \(B\) stay in \(K(BG)\)
and realize the same exponent \(\rho\). To see \(K/T\to\rho\),
use \(2H\le r+K+O(1)\) and \(K\le l\). The positive gap
forces both vectors onto that line. Hence \(N_0\) is also
the primitive ordinary line in the statements of Contact.

## When the denominator is subpolynomial

For \(B=p^e\) with \(t>0\) at a pole, (2) ensures \(d'>0\).
At base one \(d'\) is the exponent of the whole denominator.
If it is zero, the estimate
\[
              m\le 2\beta/3\quad\hbox{or}\quad
              \ell\le\beta/3                                      \tag{5}
\]
of [Pole](Dec31FRPole.md) still follows, where \(\ell\) is
the limiting exponent of the shortest nonzero integral vector
perpendicular to \(W\). Indeed choose any prime \(p\mid D\).
Its exponent is zero. If both inequalities in (5) fail, choose
\(t>0\) sufficiently small and a power \(B=p^e\) of exponent
\(t+o(1)\). Then at \(s>\beta\) sufficiently close to \(\beta\),
the generic term is strictly minimal because
\(\xi\ge0,\ \omega\ge m,\ \rho\ge\ell\). This is impossible.
No alignment from base one is needed in this case since the
pole has exponent zero.

Thus, given the stated supply for all the indicated bases,
[the two-scale contradiction](Dec31FRPole.md#two-scales-at-the-same-pole)
applies unchanged. If a prime of \(D\) first needs to be selected
under the size bound \(p\le X^\theta,\ \theta>\beta/2\), use
base one when the denominator exponent is positive. Then (5)
and the plane alignment at base one give the bound on each prime
as in Pole. At zero denominator exponent the bound is immediate.
