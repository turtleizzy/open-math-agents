# Iterating simultaneous congruences on rays and planes

This is a paper proof, with no Lean verification. Its two auxiliary
arguments are [the solenoid lemma](Dec30BAStarScale.md) and
[the uniform lattice estimates](Dec30BAStarUniform.md). The conclusion
is a short-vector bound at **every sufficiently large multiplicative
scale** on a fixed set of primes. In particular the bound conflicts with
the recurrence in [Dec30QCSurge](Dec30QCSurge.md) when the directions
are gradients of an unrepresented critical row. We do not assume or
deduce the existence of such a row here.

## The statement

Fix \(m=50\), a set \(S\) of \(m\) primes, a prime \(\ell\notin S\)
and positive real numbers \(\delta_e\) for all integers \(e\ge1\).
Write \(P=\max S\). The varying data consist of

* a Euclidean metric \(|w|=\|g w\|_2\) on columns, with
  \(g\in\mathrm{SL}_3(\mathbb R)\), and its dual length
  \(|c|=\|c g^{-1}\|_2\) on rows,
* a primitive local column \(P_p\in\mathbb Z_p^3\) at every \(p\in S\)
  whose three coordinates are linearly independent over \(\mathbb Q\),
* a primitive row \(u\in\mathbb Z_\ell^3\).

All moduli below are positive integers supported on \(S\). Let
\[
 L(q)=\{w\in\mathbb Z^3:
           w\in\mathbb Z_pP_p+p^{\operatorname{ord}_p q}\mathbb Z_p^3
                                  \text{ for }p\mid q\}.
\]
Assume for every \(e\ge1\) and every such \(q\) that
\[
 w\in L(q),\quad |w|<\delta_e q^{2/3}
          \quad\Longrightarrow\quad u w\in\ell^e\mathbb Z_\ell .
                                                               \tag{1}
\]
Write
\[
 \varepsilon=\min\left(1,\min_{0\ne w\in\mathbb Z^3}|w|\right).
\]
For a primitive nonzero integral row \(c\), set
\[
 C=|c|,\qquad E_p=p^{\operatorname{ord}_p(cP_p)},\qquad
 E=\prod_{p\in S} E_p .
\]
These numbers are finite by independence.

**Theorem.** There exists \(L_0\ge2\) depending only on
\(S,\ell,(\delta_e)_{e\ge1}\) such that for every choice of the varying
data as above, if a primitive nonzero \(c\) satisfies
\[
             E_p\ge L_0\max(1,C^3,C/\varepsilon^2)
                                      \quad\text{for all }p\in S, \tag{2}
\]
then for every sufficiently large real \(x\) there is a modulus
\(q\in[x/P,x]\) and a nonzero \(w\in L(q)\) with
\[
                              |w|\ll_\varepsilon q^{51/100}.     \tag{3}
\]
The implied constant may also depend on \(S,\ell,(\delta_e)\);
the initial threshold for \(x\) may depend on all the data and the
starting \(c\). In particular, the metric may be very far from
the standard one when choosing \(L_0\). It is then held fixed
throughout the iteration.

We prove a stronger single step. There is a primitive integral row
\(c'\ne\pm c\) giving \(C',E'_p,E'\) by the same definitions, with
\[
 \begin{split}
   E'_p &\ge E^{1/5}\max(1,(C')^3,C'/\varepsilon^2)
                                             \quad(p\in S),\\
   C' &\ll \varepsilon^{-1}E^{1/m}.
 \end{split}                                                   \tag{4}
\]
Every implied constant through the proof of (4) depends only on
\(S,\ell,(\delta_e)\). In particular \(E'\ge E^{10}\), and (2)
holds for \(c'\) since \(E\ge L_0^m\).

## The first rank-two family

Fix \(\eta>0\) with \(\eta<1\) and \(\eta^2\sqrt P<1\). Use the
constant \(K\) of [both uniform estimates](Dec30BAStarUniform.md)
with these data. Throughout we can require \(L_0\) sufficiently
large in terms of the fixed data. There are only finitely many
such requirements, independent of the number of steps.

Call a rank-two lattice of covolume \(d\) thin when its first minimum
is \(<\eta\sqrt d\). In a thin lattice all shortest vectors lie on
one ray space, by the area bound. Moreover if two thin lattices are
nested with index \(p\le P\), their shortest directions agree. A
shortest vector from each would otherwise have area less than
\(\eta^2\sqrt p\) times the covolume of the larger lattice, an
impossibility. Throughout, directions and rays disregard sign.

For any divisor \(A\) of \(E\) having the full \(p\)-part \(E_p\)
at at least three primes, take
\[
                         H_A=L(A)\cap\ker c .
\]
It has covolume \(AC\) and is thin by the plane estimate. Indeed
\(A/C^3\ge K\) from (2), and the specified primes have exactly the
required valuations. These lattices are nested at divisibility with
indices given by the ratios of the moduli. Every such \(A\) connects
to \(E\) by multiplying one prime at a time while preserving the three
full prime parts. Hence a single primitive integral column \(W\)
spans the shortest direction for every one of these lattices.

Set \(w_0=|W|\) and write
\[
 z_p=\operatorname{ord}_p(W\wedge P_p),\qquad
 Z_p=p^{z_p},\qquad Z=\prod_{p\in S}Z_p .
\]
The valuation here is the minimum on the three minors. In a local
basis beginning with \(W\), it is the minimum valuation on the last
two components of \(P_p\). Thus \(Z_p\le E_p\) because \(cW=0\).
The intersection of \(L(q)\) with \(\mathbb QW\) is
\[
                  \mathbb Z\,(q/\gcd(q,Z))W .                  \tag{5}
\]
Indeed an integral multiple \(aW\) satisfies the local line
condition at depth \(h\) precisely when \(a(W\wedge P_p)\)
vanishes modulo \(p^h\), since \(P_p\) is primitive.

For \(T\subseteq S\) let \(E_T=\prod_{p\in T}E_p\) and use the same
notation for \(Z_T\). Taking \(A=E_T\) for every triple \(T\) yields
\[
 \frac{E_T}{Z_T} w_0<\eta\sqrt{E_T C},\qquad
 \frac{Z_T^2}{E_T}>\frac{w_0^2}{\eta^2 C}.                      \tag{6}
\]
This also gives \(w_0^2\le C E^{3/m}\) by using the three smallest
\(E_p\). Multiplying (6) over all triples yields
\[
             \frac{Z^2}{E}>
                \left(\frac{w_0^2}{\eta^2 C}\right)^{m/3}.
\]
Since \(w_0\ge\varepsilon\), (2) gives the useful bounds
\[
 \begin{gathered}
 C^3\le E^{1/m},\qquad C/\varepsilon^2\le E^{1/m},\qquad
 Z\ge E^{1/3},\\
 w_0^2\le C E^{3/m}\le\varepsilon^2 E^{4/m},\qquad
 w_0^3\le E^{5/m}.                                            \tag{7}
 \end{gathered}
\]
For the bound on \(Z\), use \(w_0^2/C\ge E^{-1/m}\).
Also all but at most two \(Z_p\) are at least \(\sqrt{L_0}\).
Indeed (2) gives \(E_T\varepsilon^2/C\ge L_0^3\) for every triple,
so \(Z_T^2>L_0^3\) by (6).

## The projected rank-two family

Let \(\pi\) be orthogonal projection away from \(W\), with the chosen
metric. Regard \(N=\pi\mathbb Z^3\) abstractly as the quotient by
\(\mathbb Z W\), of rank two and covolume \(1/w_0\). All local
calculations use that quotient in integral coordinates, so the
metric need not be rational. At \(p\in S\) let
\[
                      Q_p=p^{-z_p}\pi P_p\in N\otimes\mathbb Z_p .
\]
This is primitive by the definition of \(z_p\). For each modulus
\(B\) define \(M(B)\subset N\) by reduction along \(Q_p\) to the
depths of \(B\). It has covolume \(B/w_0\).

For \(T\) consisting of one or two primes and \(B\) supported on
\(T\), there is the exact identity
\[
              \pi L(Z_T B)=Z_T M(B).                           \tag{8}
\]
At \(p\in T\), writing \(b=\operatorname{ord}_p B\), the projected
local lattice is
\(\mathbb Z_p\pi P_p+p^{z_p+b}N_p
=p^{z_p}(\mathbb Z_p Q_p+p^b N_p)\). Elsewhere there is no
restriction. This proves (8), since projection of a lattice in the
integral quotient commutes with completion, and equality of full
lattices is tested at all primes.

Put
\[
                      U=\frac{Z^2}{K^2 w_0^3}.
\]
For every such \(T\), \(M(B)\) is thin for every \(B\) in the range
\[
              \frac{K^2 Z_T^2}{w_0^3}\le B\le U .              \tag{9}
\]
Indeed apply the ray estimate with \(A=Z_T B,\ D=Z,\ B_*=Z/Z_T\).
By (5) the axial generator in the lattice at \(A\) is \(B W\).
Thus the ratio of its length to the square root of the projected
covolume is
\[
                         R=\frac{w_0^{3/2}\sqrt B}{Z_T}.
\]
The range (9) gives \(K\le R\le B_*/K\). The two moduli \(A,B_*\)
are coprime, \(W\) satisfies the conditions at \(D,B_*\), and
\(Z/w_0^{3/2}\ge K\) by (7) for large \(L_0\). There are at least
three remaining prime parts of \(B_*\) of size \(\ge K\), since
all but at most two \(Z_p\) are at least \(\sqrt{L_0}\).
The estimate therefore applies. By (8) its conclusion is equivalent
to thinness of \(M(B)\), since a scalar multiple has the same
normalized first minimum.

For large \(L_0\), \(U\ge P^2\) by (7), and the lower endpoint of
(9) is at most \(U/P^2\) for every such \(T\), since
\[
               (Z/Z_T)^2/K^4\ge L_0^{m-4}/K^4 .
\]
For each \(p\) let \(B_p^+\) be the largest power of \(p\) at most
\(U\), and \(B_p^-\) the smallest nonnegative power at least
\(K^2 Z_p^2/w_0^3\). The whole sequence from \(B_p^-\) through
\(B_p^+\) on the \(p\)-axis has the same shortest projected
direction, by thinness and the index bound.

These directions agree across axes. For \(p,r\) distinct, start
at \(B_p^+\), divide by \(p\) once, and multiply by \(r\) as often
as possible without exceeding \(U\). Repeat until the exponent of
\(p\) is zero, reaching \(B_r^+\). Before a division the value is
at least \(U/P\), so the entire path stays in \([U/P^2,U]\).
It consists of prime steps in (9) for \(T=\{p,r\}\), which proves
the assertion.

## The new plane

Take a primitive generator in \(N\) of this common shortest
direction, and lift it to an integral column \(V\). Then \(W,V\)
extend to a unimodular integral basis. The row
\[
                 c' x=\det(W,V,x)
\]
is primitive, has dual norm \(C'=w_0|\pi V|\), and annihilates \(W\).
The norm identity follows from the area of the first two columns
after applying \(g\), since \(\det g=1\).
Let \(E'_p=p^{\operatorname{ord}_p(c'P_p)}\). In the projected
basis beginning with \(\pi V\), the last coordinate of \(Q_p\)
has valuation \(\operatorname{ord}_p(c'P_p)-z_p\). Thus along
the single-prime intervals above the first minimum of \(M(B)\)
at a \(p\)-power \(B\) is exactly
\[
                  \frac{C'}{w_0}\max(1,B Z_p/E'_p).
\]
By thinness this is \(<\eta\sqrt{B/w_0}\). At the lower endpoint
\(B_p^-\le P\max(1,K^2 Z_p^2/w_0^3)\) we obtain
\[
   C'\ll \sqrt{w_0}+\frac{\min_{p\in S} Z_p}{w_0}
        \ll \varepsilon^{-1}E^{1/m}.                           \tag{10}
\]
Here \(\min Z_p\le E^{1/m}\) and (7) bounds \(\sqrt{w_0}\).
At the upper endpoint \(B_p^+\ge U/P\) we get
\[
                   E'_p\gg \frac{C' Z_p Z}{w_0^2}
                               \qquad(p\in S).                 \tag{11}
\]

First \(c'\ne\pm c\). Otherwise (7) and (11) would give
\(E_p\gg E^{1/3-3/m}\) for every \(p\), impossible on multiplying,
as \(m=50\) and \(E\ge L_0^m\) is large. The cross product of the
two independent integral rows is a nonzero integral multiple of
\(W\), so \(w_0\le C C'\). This holds in the chosen metric since
the cross product of the two transformed rows is \(g\) times the
old cross product. By (7), \(Cw_0\le E^{2/m}\), whence
\[
 E'_p\gg Z/(Cw_0)\ge E^{1/3-2/m}.
\]
Also by (7) and (11),
\[
 \frac{E'_p}{C'/\varepsilon^2}\gg E^{1/3-4/m}.
\]
Finally (10) in its first form gives
\[
 \frac{E'_p}{(C')^3}
    \gg \frac{Z}{w_0^2 (C')^2}
    \gg \frac{Z}{w_0^3+(\min Z_p)^2}
    \gg E^{1/3-5/m}.
\]
All three exponents exceed \(1/5\), proving (4) for sufficiently
large \(L_0\).

## Iteration and recurrence

Apply (4) repeatedly to these same data. This gives \(E_j\to\infty\)
with \(E_{j+1}\ge E_j^{10}\) and
\(C_{j+1}\ll\varepsilon^{-1} E_j^{1/m}\). Given a real \(x>E_0\),
choose the first \(j\) with \(E_j\ge x\). Then
\(C_j\ll\varepsilon^{-1} x^{1/m}\). Choose a divisor \(q\) of \(E_j\)
between \(x/P\) and \(x\), by taking prime factors one at a time.
The lattice \(L(q)\cap\ker c_j\) has covolume \(qC_j\), by the
same index argument as in the plane estimate. Its first minimum
is \(O(\sqrt{qC_j})\), which gives (3).

To apply this to the
[critical-row recurrence](Dec30QCSurge.md), suppose the level is
unrepresented and \(S\) consists of active primes outside \(3n\).
It suffices to have the directions above in one fixed integral
change of lattice coordinates, in the following sense. For some
nonsingular integral matrix \(B\), assume \(B P_p\) belongs to the
local integral line of the gradient for every \(p\in S\). Then
\(B w\ne0\) is a gradient observation at \(q\) and has ordinary
maximum norm \(O_{B,g}(|w|)\). This follows by reduction at each
prime power and the Chinese remainder theorem. A fixed change of
metric and this fixed matrix only affect the implied constant.
Taking \(k=1000\) in the recurrence and \(x=2^{(3k+120)b}\), the
interval \([x/P,x]\) lies within its tested interval for large
\(b\), and \(51/100<2k/(3k+120)\). Thus (3) contradicts that
recurrence. For this use the single starting chart must be fixed
before sending \(x\) to infinity.
