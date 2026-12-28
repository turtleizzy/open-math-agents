# Three exact norm classes with integrality at 3

Let \(n=3m\) be cube-free with \(3\nmid m\), let \(\theta^3=n\), and put
\(K=\mathbb Q(\theta)\). Write \(N\) for its cubic norm.

**Theorem on paper.** There are \(A,B,C\in K,\ s\in\mathbb Q\), all with
power-basis coefficients integral at 3, such that
\[
                      ABC=s-\theta,\qquad 3NA+3NB+NC=6s.               \tag{1}
\]
Thus for every \(k\ge1\) there are \(A_0,B_0,C_0\in\mathbb Z[\theta]\)
and \(s_0,L\in\mathbb Z\), with \(L>0,\ L\equiv1\bmod 3^k\), such that
\[
        A_0B_0C_0=s_0-L^3\theta,\qquad 3NA_0+3NB_0+NC_0=6s_0 .
\]
Indeed multiply \(A,B,C\) by a common denominator \(L\) chosen by CRT, and
take \(s_0=L^3s\).

The distinction from the [elementary common twist](Dec27CRThreeNorm.md) is
that the **unscaled** rational pair sums \(d_1,d_2,3d_3\) are all norms
from \(K\). The argument uses a Hasse principle on a cubic threefold.
It does not show that the coordinates in (1) are integral everywhere.

## Chords and the class to remove

Use \(F(X)=\sum X_i^3\), \(d_i(X)=\sum_{j\ne i}X_j\), and
\(U^2V=\sum U_i^2 V_i\). Let \([u]\) denote a class modulo the norm
group, either globally or over a completion. Its cube is always trivial.
A point \(Q\) has a common class \(c_Q\) if
\[
          [d_1(Q)]=[d_2(Q)]=[3d_3(Q)]=c_Q.
\]
No pair sum vanishes at a rational point on \(F=n\). The chord identity (5)
in the [common twist argument](Dec27CRThreeNorm.md) gives
\[
             c_R=(c_P c_Q [F(P-Q)])^{-1}                             \tag{2}
\]
when \(R\) is the third affine intersection on the line \(P,Q\) and both
\(P,Q\) have common classes. For a tangent direction \(v\) at \(R\) it gives
\[
        c_{R^*}=c_R/[F(v)],\qquad R^*=R-3(Rv^2)v/F(v).                 \tag{3}
\]
In these formulas the extra factor 3 in the third pair sum occurs cubed,
which is a norm. For every eligible \(r\in\mathbb Q^\times\), the Ryley point
\[
 H=\frac{n^2+3r^3}{6nr},\quad S=\frac rH,\quad J=\frac n{3H^2},
 \qquad P=(S-H,H+J-S,S-J)
\]
has \(c_P=[H]\). Indeed \(d_1=H,\ 3d_3=n/H^2\) and
\(d_1d_2(3d_3)=N(S-\theta)\).

The common twist argument supplies a rational \(Q\) integral at 3 with a
common class. We may assume \(Q_i\) pairwise distinct. For this, choose
a generic rational tangent direction at \(Q\) sufficiently close at 3
to the direction in (6) there. Its third intersection is still integral
at 3 and has a common class by (3). To justify genericity, the rational
map \(v\mapsto Q-3(Qv^2)v/F(v)\) has infinitely many distinct values as
\(v\) runs through directions in \(Q^2v=0\). The diagonal quadratic
\(Qv^2\) has rank three because the coordinates are 3-adic units, so cannot
vanish on the entire plane. The cubic does not vanish identically on a
plane either. The different nontrivial rays through \(Q\) give different
values. In the tangent plane each equality \(X_i=X_j\) cuts out a line,
as the plane does not contain the origin. Such a line cannot lie on
\(F=n\). Indeed the rational direction of any line on \(F=n\) must be a
permutation of \((1,-1,0)\) by Fermat for exponent three, see
[the checked theorem fermatLastTheoremThree](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/FLT/Three.lean#L751).
Comparing the
quadratic coefficient would make the remaining coordinate a cube root of
\(n\). Thus only finitely many tangent directions have to be avoided.

We choose a Ryley parameter so that \(R=P*Q\) in (2) is still integral at 3
with distinct coordinates and satisfies the following condition everywhere.
For a representative \(\kappa\in\mathbb Q^\times\) of \(c_R\), there are
local nonzero \(v,U\) with
\[
                R^2 v=0,\qquad F(v)=\kappa N(U)\ne0 .                 \tag{4}
\]
Here \(U\) lies in \(K\) tensored with the local field.

## Two local observations

If \(r\) tends to infinity at any finite place, then \(H\) does too and
\(P/H\to(-1,1,0)\). In particular \(V=(P-Q)/H\to(-1,1,0)\). The residual
intersection tends to the point obtained from \(Q\) by swapping its first
two coordinates. Indeed expansion at \(Q\) gives
\[
 R=Q-\frac{Q^2 V}{QV^2+H^{-1}Q^2V}\,V,\qquad
 F(V)=-3H^{-1}(QV^2+H^{-1}Q^2V).
\]
The denominator in the first formula tends to the nonzero \(Q_1+Q_2\).
This choice makes \(R\) integral at 3 with distinct coordinates and
\(F(P-Q)\ne0\). Over \(\mathbb Q_3\) every nonzero number is a norm from
\(K\). The valuation is covered by \(N\theta=n\), and for units the norms
\(a^3+nb^3=N(a+b\theta)\), \(a=\pm1,\ b=0,\pm1\), cover the six unit
classes modulo 9. Every unit \(1\bmod9\) is a cube. For (4) at 3 take the
direction from the tangent construction (6). It gives an integral point
\(R^*\) and this property persists on a 3-adic open set.

At a prime \(p>3\) where a primitive integral multiple of \(R\) reduces
to a nonflex on \(F=0\) (all coordinates nonzero), the tangent plane
\(R^2v=0\) has a nonzero simple zero of \(F(v)\) modulo \(p\). The tangent
line of the smooth plane cubic at this point has intersection multiplicity
exactly two. For instance at \((a,b,c)\) use the independent direction
\((b^2,-a^2,0)\): the quadratic coefficient is
\(3ab(b^3+a^3)=-3abc^3\ne0\). The remaining intersection is a simple
rational point, including when it is the point at infinity on an affine
coordinate chart. Hensel lifting therefore represents every sufficiently
small local number by the binary cubic. One may take the number to be
\(\kappa\) times a sufficiently high power \(p^{3j}\), proving (4).
The same assertion applies to any simple zero of this binary cubic over
\(\mathbb Q_p\). It persists under sufficiently small changes to \(R\).

## Primes outside \(3n\)

If \(n\) is a cube in \(\mathbb Q_p\), the algebra splits off a linear
factor and its norm is surjective. Otherwise for \(p\nmid 3n\) we have
\(p\equiv1\bmod3\) and \(K_p/\mathbb Q_p\) is an unramified cubic field.
A unit is always a norm by the surjective finite field norm and Hensel
lifting in a scalar direction. If \(R\) is integral, all pair sums are units:
a vanishing pair sum modulo \(p\) would give a cube root of \(n\). Hence
\(c_R\) is trivial locally. On the reduction of the tangent plane \(R^2v=0\)
there is a direction with \(F(v)\ne0\bmod p\), since the smooth Fermat
cubic contains no line and \(p>3\). This proves (4).

For a weighted permutation \(Q'\) of \(Q\), first permute the three entries
and then multiply them independently by cube roots of unity. In the field
\(\mathbb Q(\omega)\), where \(\omega\) is a primitive cube root of unity,
consider the finitely many numbers
\[
                    d_1(Q')^2d_3(Q')-n/3.                              \tag{5}
\]
None is zero. Indeed the \(Q_i\) have the same unit residue \(\epsilon\)
modulo 3, and \(n/3\equiv\epsilon\bmod3\) by summing cubes modulo 9.
As every cube root of unity reduces to 1 modulo \(1-\omega\),
(5) reduces to \(-2\epsilon\ne0\).
Only finitely many inert primes divide a denominator of \(Q\) or the
numerator of the quadratic field norm of some (5). At these finitely many primes with \(Q\) integral, take \(r\)
sufficiently large locally, so \(R\) is integral. At those with \(Q\)
nonintegral take \(r=1\) locally (or sufficiently close). Then \(P\) is
integral as long as \(n^2+3\) is a unit, since \(6n\) is a unit. If this
fails take any other nonzero residue with \(n^2+3r^3\ne0\bmod p\), possible
since \(p\ge7\). In this case either \(R\) is integral or its primitive
reduction at infinity agrees projectively with that of \(Q\). When \(Q\)
has a flex reduction the latter nonintegral alternative is impossible.
Indeed let \(V=p^k(Q-P)\) be primitive, \(k>0\), reducing to a multiple of
\((1,-\zeta,0)\) or a permutation for some \(\zeta^3=1\bmod p\). In
\[
                 R=P-\frac{P^2V}{PV^2+p^k P^2 V}\,V
\]
the denominator reduces, up to a nonzero factor and a permutation, to
\(P_1+\zeta^2P_2\), nonzero since otherwise \(n=P_3^3\bmod p\). This gives (4) in each case.

At every remaining inert prime the point \(Q\) is integral. If \(P\)
has a pole, it reduces to a flex. For \(v_p(r)\ne0\) the term \(H\) is
the unique dominant parameter, and if \(r\) is a unit but \(H\) has positive
valuation the term \(J\) dominates. The same calculation as above, with
\(P,Q\) exchanged, makes \(R\) integral. Suppose instead \(P,Q\) are integral.
They cannot reduce to weighted permutations of one another, by the
exclusion of (5) and \(3H^2J=n\). Indeed the cube roots of unity modulo
\(p\) are all reductions of those in \(\mathbb Q(\omega)\). In particular \(P-Q\) is primitive. If \(R\) has a pole its
direction at infinity is \(P-Q\bmod p\). This cannot be a flex. Otherwise, after multiplying one coordinate of
both points by a cube root of unity and choosing labels, \(P,Q\) would
have the same third coordinate and the same nonzero sum of the other
two coordinates. Their equal cubic sums then force the same product of
those two coordinates modulo \(p\), so the original points would be
weighted permutations. This leaves only the nonflex case.

## Primes dividing \(n\), apart from 3

Here \(e=v_p(n)\) is 1 or 2. For \(p\equiv2\bmod3\) the units are cubes,
and valuations are generated by \(e,3\), so (4) is automatic. Take
\(p\equiv1\bmod3\), hence \(p\ge7\). At such a prime we will use that
a unit which is a cube modulo \(p\) is a cube in \(\mathbb Q_p\).
The local value \(n\) is also a norm, and valuations in the norm group
are unrestricted. In particular it will suffice to arrange that \(c_R\)
is trivial or that the tangent cubic has a simple zero. In the first case,
if the primitive reduction is a flex there is a tangent direction with
\(F(v)\equiv1\bmod p\), while at a nonflex the simple-zero argument applies.

Write \(k\ge0\) with \(p^k Q\) primitive. Such \(k\) is nonnegative since
\(e<3\). If \(p^k Q\) reduces to a nonflex, choose \(r\) sufficiently large
locally, using the limit at the transposition of \(Q\).
Suppose the reduction is a flex. Temporarily permute the coordinates of
\(p^k Q\) to write them as \(a,b,c\), with \(a,b\) units and \(p\mid c\).
If \(t=v_p(c)\le k\), use directions
\[
           v=(a,-(a^3+c^2\lambda)/b^2,\lambda),\qquad \lambda=p^t u .
\]
Writing \(c=p^t c_0\), we obtain
\[
 p^{-3t} F(v)\equiv u^3-3c_0^2u+2c_0^3
                    =(u-c_0)^2(u+2c_0)\pmod p.
\]
Indeed \(b^3=-a^3-c^3+p^{3k}n\), with \(3k+e>3t\). Expanding
\(a^3-(a^3+c^2\lambda)^3/b^6+\lambda^3\) gives the displayed congruence
coefficientwise. Here \(t\ge1\). Again one can take \(r\) sufficiently large
locally since the simple zero lifts and persists.

It remains to handle a flex where the small coordinate of \(Q\) itself
belongs to \(p\mathbb Z_p\). Below \(U\sim V\) means \(U/V\in1+p\mathbb Z_p\).
Write \(Q\) as \((u,\zeta(-u+h),c)\) up to a permutation, with
\(\zeta^3=1,\ v_p(u)=-k,\ v_p(h)>-k,\ p\mid c\). Such a root of unity
exists by reduction and Hensel lifting. Then
\[
              h\sim n/(3u^2)
\]
by \(h(3u^2-3uh+h^2)=n-c^3\) and \(e<3\).
We can prescribe \(P=(v,-v+l,c')\), with \(v\) any chosen unit modulo \(p\),
\(p\mid c'\), and \(l\sim n/(3v^2)\). Indeed take \(v_p(r)=e\). Then
\(H\sim n/(6r)\) has freely prescribed nonzero reduction, \(S,J\)
have valuation \(e\), and \(v\sim-H\). Thus \(c_P=[v]\).

First let \(Q=(u,-u+h,c)\), with the small coordinate having label 3.
Then \(c_Q=[u]\), by \(d_2\sim u\). For \(k>0\) choose \(v\equiv1\bmod p\).
For \(k=0\) choose \(v\not\equiv\pm u\bmod p\) so \(uv/(u+v)\) is a cube
modulo \(p\). The image of the allowed residues is the set of nonzero
residues except \(u,u/2\). For \(p>7\) the set of nonzero cubes has more
than two elements. At 7 the cubes \(1,-1\) cannot both be excluded.
In either case \(uv/(u+v)\) is a local cube. Now
\[
       F(P-Q)\sim -n\,\frac{(v-u)^3(v+u)}{u^2v^2}.                     \tag{6}
\]
Indeed \(l-h\sim(n/3)(1/v^2-1/u^2)\) by the choice of residues,
and the cubic of the small difference \(c'-c\) has higher valuation
than \(3(v-u)^2(l-h)\). Thus (2) gives \(c_R=[uv/(u+v)]=1\).

Next let \(Q=(u,\zeta(-u+h),c)\), where \(\zeta\ne1\).
Then \(c_Q=[u]\) and
\[
       F(P-Q)\sim 3uv(\zeta-1)(v+\zeta^2u),\qquad
       c_R=\left[\frac{uv}{3(\zeta-1)(v+\zeta^2u)}\right].             \tag{7}
\]
For label 1, let \(Q=(c,u,\zeta(-u+h))\), allowing \(\zeta=1\).
Then \(c_Q=[\zeta u]\) by \(d_2\sim-\zeta u\), and
\[
       F(P-Q)\sim-3uv(v+u),\qquad
       c_R=\left[\frac{uv}{3\zeta(v+u)}\right].                        \tag{8}
\]
For label 2 exchange the first two coordinates of both points and apply
(8) with the second coordinate of \(P\) as the free unit.
In (7) and (8) exclude cancellation in the final linear factor. The
expansions follow by dropping terms with \(l,h,c,c'\) since their
contribution has valuation at least \(1-2k\), strictly larger than that
of the displayed leading terms. The class formulas follow from (2).
Each desired fraction is \(uv/(a(v+bu))\) for units \(a,b\). When \(k>0\)
choose \(v\equiv ab\bmod p\). When \(k=0\), varying \(v\) realizes all
nonzero residues except \(u/a\), hence at least one cube. This gives
\(c_R=1\) in each case.

## The final tangent

All prescriptions on the Ryley parameter involve only finitely many
places, each with a nonempty open set. The Chinese remainder theorem
after clearing denominators supplies \(r\in\mathbb Q^\times\) satisfying
all of them. In particular \(R=P*Q\) is defined. At the real place the norm
is surjective. We have therefore proved local solubility of (4) everywhere.

Choose a rational basis of the plane \(R^2v=0\). The restriction of \(F\)
is an irreducible binary cubic over \(\mathbb Q\): any rational zero direction
would be a permutation of \((1,-1,0)\), by Fermat for exponent three, so
two coordinates of \(R\) would agree up to sign. Equality was excluded at 3,
and opposite coordinates would make \(n\) a cube.
Thus the projective equation in (4) in five scalar variables satisfies the
hypotheses of [Colliot-Thélène and Salberger, *Arithmetic on some singular
cubic hypersurfaces*, Theorem 6.2, p. 535](https://www.imo.universite-paris-saclay.fr/~jean-louis.colliot-thelene/CTSalberger.pdf#page=17).
This theorem gives the Hasse principle and weak approximation on a smooth
proper model for the separable irreducible binary cubic case.
The local points used here lie on the smooth open set \(N(U)\ne0\)
by differentiation in the scalar direction. One may use a resolution
preserving this open set, or move each local point slightly to a common
birational open set by smoothness. Hence there is a rational \(v\) solving
(4) sufficiently close to the chosen 3-adic direction.
Equation (3) now gives a rational \(R^*\) integral at 3 with trivial common
class. Write \(s=\sum_i R^*_i\). Choose \(A,B\) with \(NA=d_1(R^*)\),
\(NB=d_2(R^*)\), and \(C=(s-\theta)/(AB)\). Then \(NC=3d_3(R^*)\).
All three rational pair sums are 3-adic units, so the norms ensure
integrality at 3 as in the [common twist argument](Dec27CRThreeNorm.md).
This proves (1).
