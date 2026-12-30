# A bound for congruences modulo the total

Write \(t=x+y+z\). The following bound concerns all signed triples,
with no height cutoff on their coordinates.

**Theorem.** Let \(x,y,z,n,A,B,D,K\) be integers with
\[
 x^3+y^3+z^3=n,\qquad t\ne0,\qquad Ax+By+Dz=Kt.
\]
If \(n\) is not a rational cube and
\(H\in\mathbb N\) satisfies
\(H\ge\max(24,|n|,4|A|,4|B|,4|D|)\), then
\[
             |K|\le H^{20\,000\,000\,001}.                         \tag{1}
\]
The exponent is chosen for a transparent proof. This is an obstruction
to constructing points via such congruences. It leaves the unrestricted
existence problem open. It also leaves the height within a fixed plane
unbounded by (1) alone.

[Flux.quotient](Dec30QCFluxCongruence.lean) proves (1), including the
arithmetic estimates and the Padé construction. The namespace is
ThreeCubesResearch.QC.Flux. The root imports all fifty Dec30QCFlux
modules and the project dependencies
[Dec29ICNThueOrder](Dec29ICNThueOrder.lean),
[Dec29ICNThueDivided](Dec29ICNThueDivided.lean),
[Dec29ICNThueBranches](Dec29ICNThueBranches.lean) and
[Dec29AGILinear](Dec29AGILinear.lean). The last two principal results
[near_flex](Dec30QCFluxPlane.lean) and
[quotient](Dec30QCFluxCongruence.lean) were checked in Lean 4.33.1 with
only propext, Classical.choice and Quot.sound. The fixed-plane
finiteness argument at the end is separate.

## A moving plane

We first prove a stronger theorem near the rational point
\((0:1:-1)\) on the plane cubic at infinity. Use \(s=y+z\) and allow
\(t=x+\ell s\), with \(\ell,m\in\mathbb Q\). Let \(t,c,k\) be integral
and \(tc\ne0\), and impose
\[
       c(y-z)=2kt+cm s.
\]
Let \(H\ge24\) be a natural number bounding \(|c|,|n|\) and the
absolute values of three integers \(R,R\ell,Rm\), where \(R\ne0\).
If \(n\) is not a rational cube, then
\[
 |cs| H^{400}\le |kt|,\quad |k|>H^{20\,000\,000\,000}
 \quad\Longrightarrow\quad
 \ell=m=0,\qquad n=2e^3\text{ for some }e\in\mathbb Q.                 \tag{2}
\]
In fact [near_flex](Dec30QCFluxPlane.lean) only requires \(x,n\) to be
rational, while \(y,z\) must still be integral. The allowed exceptional
case occurs in the familiar family \(x=-6e k^2,\ y=e-6e k^3,\
z=e+6e k^3,\ c=1\) for nonzero integral \(e\).

To deduce (1), first observe
\[
            3(x+y)(y+z)(z+x)=t^3-n .
\]
After permuting the three coordinates and their coefficients one may
assume \(|s|\le H|t|\) by [pair_small](Dec30QCFluxTotal.lean).
If (1) fails, write \(k=K-A\), so \(|k|>H^{20\,000\,000\,000}\).
If \(B=D\), the relation \(kt=(B-A)s\) is impossible. Otherwise use
\[
   \ell=1,\qquad c=R=B-D,\qquad cm=2A-B-D.
\]
Now \(|cs|\le H^2|t|\), and (2) contradicts \(\ell=1\).
See [local_bound](Dec30QCFluxBound.lean).

## The cubic in the small parameter

Set
\[
 N=H^{200},\quad \alpha=c/k,\quad p=cs,\quad q=kt,\quad
 \eta=p/q,\quad b=|k|,\quad Q_*=|q|.
\]
Throughout the proof of (2) we have
\[
 b>N^{100\,000\,000},\qquad Q_*\ge b,\qquad
 1\le b|\alpha|\le N,\qquad |\eta|\le N^{-2}.
\]
With a new variable \(Z\), write
\[
 E(P,Q)=4(ZQ-\ell P)^3+P\big(P^2+3(mP+2Q)^2\big),\qquad
 g(Z,u)=E(u,1).
\]
Then [plane_point](Dec30QCFluxPlane.lean) gives
\[
       q^3 g(\alpha,\eta)=4nc^3,\qquad
       |g(\alpha,\eta)|\le N^5/Q_*^3.                               \tag{3}
\]
The small formal root of \(g(Z,u)=0\) has \(u(0)=0\) and
\(g_u(0,0)=12\). We use a scaled branch \(\rho(X)=u(aX)\).

## Differential rows

This extends the method in [Dec29ICNThue](Dec29ICNThue.md) from
its split family to the two rational coefficients \(\ell,m\).
The [connection polynomials](Dec30QCFluxBase.lean)
\(D,U,V,W,B\) have degrees at most \(6,5,5,2,5\), respectively.
In this section \(D,B\) denote those polynomials. They satisfy
\[
 Du'=U+Vu+Wu^2,\qquad D'=2(2B-V),\qquad D(0)=16(1-4\ell^3)\ne0.
\]
For a row \((P,Q)\) with \(P(0)=0,\ Q(0)\ne0\) define
\[
 \Delta=D(P'Q-PQ')-UQ^2-VPQ-WP^2 .
\]
If \(Z^L\mid E(P,Q)\), then \(Z^{L-1}\mid\Delta\), by
\[
 DQ E'-(3DQ'+3WP+(B+V)Q)E=E_P\Delta .
\]
Since \(E_P(0)=12Q(0)^2\), the derivative term also proves that
\(\Delta=0\) would force \(E=0\). This latter equality is impossible.
Indeed
\[
 2(ZQ-\ell P),\quad P+(mP+2Q),\quad P-(mP+2Q)
\]
would have zero sum of cubes. Fermat's Last Theorem for exponent
three, applied to rational specializations, forces the product of
these polynomials to vanish identically. The second and third are
nonzero at the origin and the first cannot vanish identically under
\(E=0\). See [err_ne and det_ne](Dec30QCFluxOrder.lean).
For degrees at most \(d\ge1\), [the degree estimate](Dec30QCFluxDegree.lean)
gives \(\deg\Delta\le2d+5\) and \(L\le2d+6\).
If \(\deg Q<d\), then \(L\le2d+5\).

Start with \(P_0=P,Q_0=Q\) and define
\[
 \begin{aligned}
 (i+1)P_{i+1}&=DP_i'-(B+iD')P_i-UQ_i,\\
 (i+1)Q_{i+1}&=DQ_i'+(V-B-iD')Q_i+WP_i .
 \end{aligned}
\]
Degrees are at most \(d+5i\). If \(\alpha D(\alpha)\ne0\) and
\(2d+5<L-1+j\), some row with \(i\le j\) has
\(P_i(\alpha)\ne\eta Q_i(\alpha)\).
Indeed if all minors vanished at \(\alpha\), differentiating minors
would give \((Z-\alpha)^j\mid P_1 Q_0-P_0 Q_1=\Delta\), impossible.
This is [Jet.rank](Dec30QCFluxRank.lean).

## Removing factorials and bounding the coefficients

Use \(a=(192 R(R^3-4(R\ell)^3))^8\). Then
\(1\le |a|\le H^{56}\). The [scale construction](Dec30QCFluxScale.lean)
and [branch construction](Dec30QCFluxBranch.lean) give integral
power series
\[
 \rho,\qquad v=12/g_u(aX,\rho),\qquad
 w=\sqrt{D(0)/D(aX)},\qquad w^{-1}.
\]
Write \(\lambda=3m^2+1-4\ell^3\) and
\[
 F=12(m+\ell^2 aX)+3\lambda\rho,\qquad
 G=24(1-\ell(aX)^2)+36(m+\ell^2 aX)\rho+3\lambda\rho^2.
\]
With all row entries evaluated at \(aX\), both
\(v(Q_i\rho-P_i)\) and \(aw(FP_i+GQ_i)\) satisfy
\[
           a^i i! f_i=D(aX)^i(d/dX)^i f_0 .
\]
The factor \(a\) in the second expression clears \(F\).
Divided derivatives preserve integral power series and \(aD(aX)\)
is integral. Thus \(a^{2i}f_i\) is integral for integral input rows.
By \(G+\rho F=2g_u(aX,\rho)\), both row entries at \(aX\) become
integral on multiplication by \(24a^{2i+1}\).
Returning to \(Z\), it suffices to multiply them by
\(24a^{2i+1+d+5i}\).
See [matrix](Dec30QCFluxMatrix.lean), [rows](Dec30QCFluxRows.lean),
[integrality](Dec30QCFluxIntegral.lean) and
[clearing coefficients](Dec30QCFluxCoeff.lean).
Vanishing of \(Q(aX)\rho-P(aX)\) through degree \(L-1\) is retained
through degree \(L-i-1\).

Write \(\|P\|_r=\sum |P_j| r^j\) for coefficient mass.
The [explicit bounds](Dec30QCFluxData.lean) give mass at \(1\) at
most \(N\) for each connection polynomial. In particular \(D(\alpha)\)
is nonzero since \(R^3D(0)\) is a nonzero integer and
\(|D(\alpha)-D(0)|\le N|\alpha|\).
At \(r=N^{-2}\) the polynomial iteration \(P\mapsto P-g(aX,P)/12\)
preserves mass at most \(r\) and increases formal agreement with
\(\rho\) at each step starting from zero. Thus \(|\rho_j|\le N^{2j}\).
For any integral row with \(X^L\mid Q(aX)\rho-P(aX)\) and both masses
at \(1\) at most \(M\), [Point.approx](Dec30QCFluxPoint.lean) gives
\[
 |P(\alpha)-\eta Q(\alpha)|
   \le M\big(6(N^3/b)^L+N^5/Q_*^3\big).                          \tag{4}
\]
The proof uses polynomial tails at \(\alpha/a\) and the local
bound for the difference quotient of \(g\) in its second argument.
The entire argument uses rational arithmetic.

## Pigeonhole rows

For \(1\le L\le d\) and \(14d^2\le h(d+1-L)\), take pairs of
polynomials with degrees \(\le d,<d\), respectively, and coefficients
in \(\{0,\ldots,N^h\}\). Each of the first \(d+L\) coefficients of
\(Q(aX)\rho-P(aX)\) is an integer of absolute value at most
\(N^{6d+h}\). The number of pairs exceeds the number of measurement
vectors. Subtract two pairs and remove any common power of \(Z\).
[The resulting row](Dec30QCFluxCount.lean) has degrees
\(\le e,<e\) for some \(e\le d\), coefficient bound \(N^h\),
\(Q(0)\ne0\), and contact at least \(e+L\).
Consequently \(P(0)=0\), \(Z^{e+L}\mid E\), and \(e\ge L-5\).
Its coefficient masses at \(1\) are at most \(N^{e+h}\).

In the differential recurrence, starting with both masses at most
\(M\), the masses in row \(i\) are bounded by
\(\binom{e+i}{i}(11N)^i M\), by [Jet.growth](Dec30QCFluxHeight.lean).
After the denominator clearance above the bound for the pigeonhole
row becomes \(N^{3e+10i+2+h}\).

## The two denominator ranges

If \(Q_*\ge b^{600}\), choose \(j\ge10\) with
\(b^{60j}\le Q_*<b^{60(j+1)}\le b^{66j}\).
Use \(d=100j,L=99j,h=140000j\) in the pigeonhole argument.
The rank bound gives a nonvanishing specialized row with \(i\le j+7\).
After clearing denominators this [integral row](Dec30QCFluxLarge.lean)
has both degrees at most \(110j\), both masses at most
\(N^{141000j}\), and contact at least \(195j\). Then (4) yields
\[
 1\le b^{110j}Q_* |P(\alpha)-\eta Q(\alpha)|
 \le 6N^{141585j}/b^{19j}+N^{141000j+5}/b^{10j}<1.
\]
The lower bound is integrality.

If \(Q_*<b^{600}\), choose \(1\le h\le600\) with
\(b^h\le Q_*N^{6000000}<b^{h+1}\). Apply the pigeonhole argument
with initial degrees \(\le h,<h\), contact \(2h\), coefficient
bound \(N^{5040000}\). The reduced row has degrees \(\le d,<d\)
for some \(d\le h\), contact at least \(d+h\), and mass bounds
\(N^{5100000}\). Now
\[
 b^dQ_* |P(\alpha)-\eta Q(\alpha)| < b
\]
by (4). This time the expression is an integer multiple of \(b\)
since \(q=kt\) and \(\deg Q<d\). Therefore
\(P(\alpha)=\eta Q(\alpha)\). See [the lattice bounds](Dec30QCFluxEval.lean),
[the scalar estimates](Dec30QCFluxRanges.lean) and
[the chosen row](Dec30QCFluxChosen.lean).

## Classifying the remaining identity

The polynomial \(R^3E\) is integral of degree at most \(3d\),
with coefficient mass at most \(N^{34000000}\). At \(\alpha\),
\(E(\alpha)=Q(\alpha)^3 g(\alpha,\eta)\). By (3),
\[
             b^{3d}|R^3E(\alpha)|\le N^{34000000}.
\]
Since \(1\le b|\alpha|\le N\), this forces the first \(3d\)
coefficients to be zero. Indeed the constant coefficient is an
integer of absolute value less than one by the mass bound on the
tail, and dividing by \(Z\) preserves the hypotheses with \(3d\)
replaced by \(3d-1\). See [Huge.kill](Dec30QCFluxKill.lean).
We conclude
\[
              E(P,Q)=4n_0 Z^{3d},\qquad n_0\ne0.
\]
Evaluating at \(\alpha\) shows \(n=n_0 w^3\) for a rational \(w\),
so \(n_0\) is not a rational cube.

The degree estimate now implies \(d\le5\). Comparison of leading
terms forces \(\deg P=d\), since otherwise \(n_0\) is a cube.
The equation first gives \(Z^3\mid P\), hence \(d\ge3\), then
\(P=Z^3 S\) with \(S(0)\ne0\).
Modulo \(S\), we have \((ZQ)^3=n_0 Z^{3d}\).
If \(S\) is nonconstant, this produces a root of \(X^3-n_0\)
in a rational algebra of dimension at most two, impossible.
Therefore \(d=3\). Write \(P=p_0 Z^3,\ Q=A_0+B_0Z+C_0Z^2\).
The coefficients in degrees three through seven successively force
\[
 A_0=-3p_0,\quad B_0=0,\quad C_0=3\ell p_0,\quad m=0,\quad \ell=0 .
\]
Finally \(4n_0=p_0^3\). This proves (2).
See [small_divisor](Dec30QCFluxDivisor.lean),
[last_row](Dec30QCFluxLow.lean), [monomial](Dec30QCFluxMonomial.lean)
and [threshold](Dec30QCFluxThreshold.lean).

## Finiteness for a fixed congruence, on paper

Fix noncube \(n\) and integers \(A,B,D\) which are not all equal.
Only finitely many triples at this level satisfy
\(t\mid Ax+By+Dz\). For \(t=0\), \(n=3xyz\ne0\) suffices.
Otherwise (1) leaves finitely many rational planes through the origin.
Each plane gives a nonzero homogeneous binary cubic on choosing an
integral basis for its lattice.

A repeated projective root would be rational by conjugacy. Every
rational point of \(x^3+y^3+z^3=0\) has a zero coordinate by Fermat's
Last Theorem for exponent three. The tangent at such a point, for
example \(y+z=0\), restricts the cubic to a cube, impossible here.
Thus the binary cubic has distinct projective roots. If it has a
rational linear factor, clear denominators and take integral factors
of degrees one and two. The linear factor divides a fixed nonzero
integer. At each fixed value, the quadratic factor restricts to a
nonconstant polynomial since the two factors have no common
projective zero. This gives finitely many points.

For completeness, the remaining binary cubic case admits a short
independent approximation proof. Suppose an irreducible integral
binary cubic took a fixed nonzero value infinitely often. After
swapping variables if needed, obtain infinitely many ratios \(u/r\)
of absolute value at most one, with \(r>0\) unbounded, along which
the corresponding univariate cubic \(f\) satisfies
\(|f(u/r)|\ll r^{-3}\). Pass to a subsequence converging to a single
simple real root. By the mean value theorem these ratios are within
\(O(r^{-3})\) of that root.

For a natural number \(j\ge10\), put \(d=100j,\ L=65j\).
There exist integral \(P,Q\) of degrees at most \(d\), not both
zero, with coefficients bounded by \(C^d\), for which
\[
 f(Z)\mid P^{[i]}(Z)-ZQ^{[i]}(Z),\qquad 0\le i<L,
\]
where brackets denote divided derivatives and \(C\) depends only
on the fixed cubic. Indeed the \(3L\) linear conditions on \(2d+2\)
coefficients have integral entries bounded by \(C_0^d\) after
clearing denominators. Divided derivatives have binomial
coefficients bounded by \(2^d\), and each step in division by the
fixed \(f\) increases coefficient bounds and common denominators by
at most a constant factor. There are at most \(d+1\) such steps.
A coefficient box of side \(C^d\) has more elements than the number
of integer measurement vectors, at most
\((1+2(2d+2)C_0^d C^d)^{3L}\) for sufficiently large fixed integer
\(C\). Subtracting a colliding pair suffices.

At each root \(\theta\) of \(f\), the polynomial \(P-\theta Q\)
vanishes to order at least \(L\). Thus
\(f^{L-1}\mid P'Q-PQ'\). The determinant cannot vanish identically,
since proportionality over \(\mathbb Q\) would force the nonzero
polynomial in the row to be divisible by \(f^L\), with \(3L>d\).

Choose one ratio \(u/r\) with \(r\) sufficiently large, then a
second \(v/s\) far enough out to give \(s\ge r^{600}\).
Choose \(j\) by \(r^{60j}\le s<r^{60(j+1)}\le r^{66j}\).
At least one \(i\le5j+2\) has
\[
     J=P^{[i]}(u/r)-(v/s)Q^{[i]}(u/r)\ne0.
\]
Otherwise the determinant would also vanish to order at least
\(5j+2\) at \(u/r\), contradicting its degree bound \(2d-2\).
Write the Taylor expansion of this expression about \(v/s\).
Terms of order less than \(L-i\) have coefficients
\(O(C_1^d s^{-3})\) by the divisibilities and the same elementary
quotient bounds. The remaining terms are bounded in sum by
\(C_2^d r^{-3(L-i)}\), since \(|u/r-v/s|\ll r^{-3}\).
All fixed constants can be absorbed into \(C_3^d\), yielding
\[
    1\le r^d s |J|
      \le C_3^d \big(r^{-20j}+r^{-14j+6}\big)<1
\]
for sufficiently large \(r\). This proves the claimed finiteness.
It supplies no uniform height bound for the first point in each
fixed plane.
