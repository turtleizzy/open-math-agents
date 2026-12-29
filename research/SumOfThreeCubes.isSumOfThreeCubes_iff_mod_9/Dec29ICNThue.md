# Uniform heights and a count for the split cubic transfer

Take
\[
 H_m(d,c)=d^3-m^2dc^2+4c^3,\qquad m=3|t|,\qquad t,d,c\in\mathbb Z.
\]
The [split cubic transfer](Dec26GCRotate.md) sets
\[
 4n=H_m(d,c),\qquad x+y=d,\quad x-y=6dt^3-3ct,\quad z=c-3dt^2.
 \tag{1}
\]
It gives integer triples when \(d\equiv ct\bmod2\). In particular there
are infinitely many positive prime parameters \(t\) for which the
binary cubic equation at a fixed \(n\equiv\pm3\bmod9\) has integral
points everywhere locally, with parity at two, by the cited note.

**Theorem.** Off the lines
\[
 c=0,\quad d=0,\quad d=\pm mc,\quad m^2d=4c,                    \tag{2}
\]
and for all sufficiently large \(m\), one has
\[
                     |H_m(d,c)|\ge m^2-5.                      \tag{3}
\]
Equality is attained at \(d=c=1\). Uniformly for all \(t\), off (2),
\[
 \max(|d|,|c|)\ll |H_m(d,c)|^{4/3},\qquad
 \max(|x|,|y|,|z|)\ll |H_m(d,c)|^{7/3}.                         \tag{4}
\]
Both powers are sharp even along \(n\equiv6\bmod9\).
On (2) the integral levels in (1) are cubes or twice cubes.

The number of distinct nonzero integer levels \(|n|\le M\) obtainable by
(1), allowing all integral parameters and no height cutoff, is
\[
                       O(M^{2/3}\log(2M)).
\]
The exponent is optimal up to \(M^\epsilon\). Among the positive levels
\(n\le M,\ n\equiv3\bmod9\), the number of **ordered output triples**,
still without a height cutoff, is \(\asymp M^{2/3}\log(2M)\).
These statements concern this transfer only. They give no bound on
heights from unrestricted representations.

The proof below is on paper. The [degree](Dec29ICNThueDegree.lean),
[rank](Dec29ICNThueRank.lean) and [specialization](Dec29ICNThueEnd.lean)
theorems in Lean hold in all degrees. They include formal integrality of
the divided derivatives after scaling. The [low-order rows and sharp
examples](Dec29ICNThueTable.lean) are also verified there. The real
estimates, construction by the pigeonhole principle, asymptotic bounds
and counting arguments are outside these files.

## Reduction to three analytic germs

First let \(m\) be large. For a parameter \(u\) let
\[
  r^3-r+u=0,\qquad D=4-27u^2,\qquad G=3r^2-1.
\]
We use each of the three simple branches at zero, with initial values
\(0,1,-1\). They are analytic on a common disk about zero, with Taylor
coefficients bounded in absolute value by \(C^{j+1}\) in degree \(j\).
All constants in the large-\(m\) proof are absolute. Write \(u_*=4/m^3\),
\(q=|c|\ge1\), \(\beta=d/(mc)\), \(H=H_m(d,c)\).
If \(|d|>2mq\), then \(|H|\gg |d|^3\), which suffices for all claims.
Otherwise choose the branch whose value at \(u_*\) is nearest to
\(\beta\). The other two roots are a distance bounded below by an
absolute constant. All distances are bounded above. Thus
\[
       |\beta-r(u_*)|\asymp |H|/(m^3q^3),\qquad
       \max(|x|,|y|,|z|)\ll m^4q.                               \tag{5}
\]

## A linear differential system

Let \(P,Q\in\mathbb Q[u]\) have degrees at most \(k\), \(Q(0)\ne0\),
and \(Qr-P\) have order at least \(L\ge1\). Its order is exactly the
order of \(P^3-PQ^2+uQ^3\) at zero by the simplicity of the branch.
This polynomial cannot vanish identically by degrees. Define
\[
 W=D(P'Q-PQ')+9uPQ-4Q^2+6P^2.
\]
It is nonzero, has degree at most \(2k+1\), and is divisible by
\(u^{L-1}\). Indeed \(Dr'=4-9ur-6r^2\). Subtract this equation from
the same expression at \(P/Q\), after clearing denominators. If
\(Qr-P\) has exact order \(L\), the derivative of that difference
has order \(L-1\), so \(W\) has exactly that order.
If \(\deg Q<k\), its degree is at most \(2k\). In particular
\[
                L\le 2k+2,\quad
       \deg Q<k\ \Longrightarrow\ L\le 2k+1.                    \tag{6}
\]
The [polynomial proof](Dec29ICNThueOrder.lean) gives nonvanishing and
divisibility directly in terms of \(P^3-PQ^2+uQ^3\).

Put \(P_0=P,\ Q_0=Q\), and define
\[
 \begin{aligned}
 (j+1)P_{j+1}&=DP'_j+(18+54j)uP_j-4Q_j,\\
 (j+1)Q_{j+1}&=DQ'_j+(9+54j)uQ_j-6P_j .
 \end{aligned}                                                 \tag{7}
\]
Direct differentiation gives
\[
    \frac{Q_jr-P_j}{G}
      =\frac{D^j}{j!}\left(\frac{Qr-P}{G}\right)^{(j)}.         \tag{8}
\]
Thus \(Q_jr-P_j\) has order at least \(L-j\). The degrees of the two
polynomials are at most \(k+j\). If their initial coefficient heights are
at most \(A^k\), all later heights are at most
\(A^k C^j\binom{k+j}{j}\), since each step costs at most
\(C(k+j+1)/(j+1)\).

At \(u_*\), there is an independent pair of rows
\((P_j,Q_j)\) with \(0\le j\le J=2k+3-L\). To see this,
\(P_1Q_0-P_0Q_1=W\). If all the rows of index at most \(J\)
were collinear, each of their \(2\)-by-\(2\) minors would vanish
there. By (7), \(D\) times the derivative of a minor is a polynomial
combination of that minor and the two minors obtained by increasing
one index by one. Induction gives order at least \(J\) at \(u_*\)
for \(W\), since \(D(u_*)\ne0\). But \(J+L-1=2k+2\), exceeding
the degree of \(W\). This is [Jet.rank](Dec29ICNThueRank.lean).

### Denominators

If \(P(4V),Q(4V)\) are integral polynomials, so are
\(P_j(4V),Q_j(4V)\) for every \(j\).
In fact \(r(4V)\) has integral coefficients on the three branches.
For the branch through zero use \(r(4V)=4Y\) where \(Y-16Y^3=V\).
For the branch through one use \(r(4V)=1-2Y\) where
\(Y-3Y^2+2Y^3=V\). Both inverse series have integral coefficients.
Reflection gives the remaining branch. On the first branch \(G\)
is an integral power-series unit. On the second \(G/2\) is such a unit.

Under \(u=4V\) the right side of (8) takes divided derivatives
with respect to \(V\), multiplied by \((1-108V^2)^j\).
Divided derivatives preserve integral series by the binomial formula.
On the first branch use (8), and on the second use twice (8).
It follows that \(Q_j(4V)r(4V)-P_j(4V)\) is integral on both.
The difference of the branches has constant coefficient one, so
we can recover integral \(Q_j(4V)\), then integral \(P_j(4V)\).
See [branches](Dec29ICNThueBranches.lean),
[divided derivatives](Dec29ICNThueDivided.lean) and
[Jet.integral](Dec29ICNThueConn.lean).

In particular,
\[
 m^{3(k+j)}P_j(u_*),\quad m^{3(k+j)}Q_j(u_*)\ \in\mathbb Z.
\]
For any prescribed rational \(\beta\), the first integer differs
from \(\beta\) times the second for at least one \(j\le J\).
[Jet.endpoint](Dec29ICNThueEnd.lean) proves this conclusion for
arbitrary sequences satisfying (7) under the polynomial order
and integrality hypotheses.

## Large denominators

Suppose \(q\ge m^{600}\). Write \(h=\log q/\log m\) and choose
\[
           K=\left\lceil\frac{h+3}{2.75}\right\rceil,\qquad
           L_0=\lfloor1.99K\rfloor.
\]
Here \(K\ge200\). There are integral polynomials \(P,Q\), of degree
at most \(K\), with coefficient heights at most \(A^K\) for an
absolute \(A\), giving a nonzero pair and order at least \(L_0\).
Indeed the \(L_0\) equations in \(2K+2\) variables can be cleared by
\(4^{L_0}\) by the branch integrality above, and each row then has
sum of absolute values at most \(C^K\). The outputs on vectors of
integers in \([0,N]\) number at most \((2C^KN+1)^{L_0}\). For
\(N=\lfloor A^K\rfloor\) and large fixed \(A\) this is smaller than
\((N+1)^{2K+2}\), since \(2K+2-L_0\ge K/100\).
Take a difference. We have \(Q\ne0\) since \(L_0>K\).
Remove the common initial power \(u^b\) where \(b\) is the order
of \(Q\). Write \(k=K-b,\ L=L_0-b\) after removal.

Apply (7) up to \(J=2k+3-L\le0.03K\).
There is a \(j\le J\) for which the integer
\[
           mc\,m^{3(k+j)}(\beta Q_j(u_*)-P_j(u_*))
\]
is nonzero. By (5), (8), the height bounds, and the Taylor bounds on
the fixed branches, it follows that
\[
 1\le A_1^K\left[
       m q\,m^{-3(L-k-2j)}+
       |H|\, m^{3(k+j)-2}q^{-2}\right].                         \tag{9}
\]
Here the tail of \(Q_jr-P_j\) starts at order \(L-j\), so its value
is at most \(A_2^K m^{-3(L-j)}\) for all large \(m\). This uses
the individual coefficient bounds and a geometric series.
Since \(L-k\ge0.98K\), increasing the absolute threshold for \(m\)
to have \(A_1\le m^{0.01}\) bounds (9) by
\[
             m q\,m^{-2.75K}+|H|\,m^{3.10K-2}q^{-2}.
\]
The first term is at most \(m^{-2}\). The exponent \(3.10K-2\)
is at most \(8h/7+5\). Consequently
\[
                      |H|\gg q^{6/7}m^{-5}\gg q^{4/5}.
\]
Together with (5) and \(q\ge m^{600}\) this is more than enough
for (3) and (4).

## Bounded powers of the parameter

Here we need only finitely many ordinary Padé rows. For \(1\le k\le200\),
pick a nonzero pair of integral polynomials of degree at most \(k\)
with order at least \(2k+1\) for \(Qr-P\). This is a homogeneous
linear system with \(2k+2\) unknowns. Again \(Q\ne0\).
Remove common factors, obtaining coprime \(P,Q\) with \(Q(0)\ne0\).
Write \(a=\max(\deg P,\deg Q)\), and \(L\) for the exact order after
removal. By (6), \(a=k\) or \(k-1\), and
\[
                L-a\ge k+1,\qquad 2a+1\le L\le 2a+2.
\]
Indeed a common factor of degree \(b\) lowers the degrees by \(b\)
and the order by at most \(b\), forcing \(b\le1\). Clear any fixed
rational denominators.

Choose a sufficiently small absolute \(\eta>0\).
For \(\eta m^2\le q<m^{600}\), choose \(1\le k\le200\) such that
\[
              \eta m^{3k-1}\le q<\eta m^{3k+2}.
\]
This covers the range for all sufficiently large \(m\).
If \(\beta\ne P(u_*)/Q(u_*)\), the same integer argument as (9)
with just this row gives
\[
          1\le C\left[q m^{-3k-2}+
                          |H|m^{3k-2}q^{-2}\right].
\]
Take \(\eta\) small enough to make the first term including \(C\)
at most \(1/2\), possible since the list is finite. Thus
\[
              |H|\gg q^2m^{2-3k}\gg mq.
\]
This implies (3) and (4) since \(q\gg m^2\).

### Exact coincidences

Suppose \(\beta=P(u_*)/Q(u_*)\). If \(a=0\) this gives one of (2).
For \(a\ge1\) put \(e=1\) if \(\deg Q<a\), and \(e=0\) otherwise.
Then
\[
                  q\gg m^{3a-e},\qquad
                  |H|\asymp m^{3-3L}q^3.                        \tag{10}
\]
Indeed for \(P_*=m^{3a}P(4/m^3)\), \(Q_*=m^{3a}Q(4/m^3)\), the two
integral polynomials in \(m\) are coprime over the rationals.
A common nonzero root would give a common root of \(P,Q\), and at
zero at least one is nonzero since \(a\) is the maximum degree.
Their integer values have bounded gcd by Bézout. Also \(Q_*\asymp m^{3a}\)
in absolute value, since \(Q(0)\ne0\), and when \(e=0\) its constant
term is nonzero, so its gcd with \(m\) stays bounded. Use
\(d/c=mP_*/Q_*\) for the first inequality and the exact order with
(5) for the second.

For \(a\ge5\) there are two possibilities. If \(L=2a+1\), then
\(|H|\gg q m^{-2e}\) by (10), with \(q\gg m^{3a-e}\).
If \(L=2a+2\), then \(e=0\) by (6) and
\(|H|\gg q m^{-3}\), with \(q\gg m^{3a}\).
In each case \(|H|\gg (mq)^{3/4}\), \(|H|\gg(m^4q)^{3/7}\),
and \(|H|/m^2\) tends to infinity.

For \(a\le4\), each reduced approximant is unique as a rational
function since cross multiplication has degree at most \(2a\)
and vanishing order at least \(2a+1\).
Here are the data for the branches through zero and one. The lists
give coefficients in ascending order. Write \(R=P^3-PQ^2+uQ^3\).
The last column is the coefficient of \(u^{2a+1}\) in \(R\), with all
lower coefficients zero. The remaining branch uses \(-r(-u)\).

| \(r(0)\) | \(a\) | \(P\) | \(Q\) | coefficient |
|---:|---:|---|---|---:|
| 0 | 1 | \(0,1\) | \(1\) | \(1\) |
| 0 | 2 | \(0,-1\) | \(-1,0,1\) | \(-2\) |
| 0 | 3 | \(0,-1,0,2\) | \(-1,0,3\) | \(-3\) |
| 0 | 4 | \(0,2,0,-7\) | \(2,0,-9,0,3\) | \(44\) |
| 1 | 1 | \(-4,5\) | \(-4,3\) | \(-28\) |
| 1 | 2 | \(112,-284,131\) | \(112,-228,59\) | \(262640\) |
| 1 | 3 | \(-21440,82096,-86232,20983\) | \(-21440,71376,-58584,7737\) | \(-782141812800\) |
| 1 | 4 | \(9292544,-47624896,79542864,-47527480,7171923\) | \(9292544,-42978624,61538256,-28229064,2267715\) | \(26965319657172796160\) |

The [row identities](Dec29ICNThueTable.lean) imply \(L=2a+1\).
For \(e=0\) we get \(|H|\gg q\) and \(q\gg m^{3a}\),
which give (3) and (4). For the branch through zero at \(a=1\)
we get \(m^2 d=4c\), already excluded. At \(a=3\) on that branch
we have \(q\gg m^8,\ |H|\gg q/m^2,\ |d|\ll q/m^2\).
Thus \(q\ll |H|^{4/3}\) and the transferred height is
\(\ll mq\ll |H|^{3/2}\).

### Small denominators and bounded parameters

Decrease \(\eta\) if necessary. If \(1\le q<\eta m^2\), then
\(m q|r(u_*)-r(0)|<1/2\). The integer \(b=d-m c r(0)\) is
nonzero off (2). Therefore (5) gives
\[
                   |H|\gg m^2 q^2 |b|.
\]
This implies (4). If \(|H|\le m^2\), then \(q,b\) are bounded.
Expanding gives
\[
 H=(3r(0)^2-1)m^2c^2b+3r(0)mc b^2+b^3+4c^3.
\]
For all sufficiently large \(m\) we must have \(r(0)=0\) and
\(|c|=|b|=1\). This gives (3).

It remains to justify (4) for a finite set of \(m\). For \(m=3|t|\)
the cubic \(H_m(T,1)\) is irreducible. A rational root would be one
of \(\pm1,\pm2,\pm4\), forcing \(m^2=T^2+4/T\), which never gives the
square of a multiple of three. At each real root use
[Roth's theorem](https://doi.org/10.1112/S0025579300000644) with
exponent \(9/4\) to bound the distance from \(d/c\) below by
\(\gg_m q^{-9/4}\). In a fixed bounded interval this gives
\(|H|\gg_m q^{3/4}\) by simplicity of the roots. For large \(|d/c|\),
\(|H|\gg_m |d|^3\) suffices. This use of Roth makes the absolute
constants in (4) ineffective. On the lines (2), \(H=d^3\) or \(4c^3\).
If \(4n=d^3\) then \(d\) is even and \(n=2(d/2)^3\).

## Attaining the height exponents

At any positive integer \(t\) take
\[
 \begin{aligned}
 d&=t(27t^3-5),& c&=9t^3-1,& n&=7t^3-1,\\
 x&=81t^7-15t^4-t,& y&=-81t^7+42t^4-4t,& z&=-81t^6+24t^3-1.
 \end{aligned}
\]
These are the first Padé row through one after scaling. They satisfy
(1), \(x^3+y^3+z^3=n\), \(d^3>n^4\), and \(4x^3>n^7\).
For \(t\equiv1\bmod3\) the level is \(6\bmod9\).
See [sharp_family, sharp_hard and sharp_lower](Dec29ICNThueTable.lean).

## Counting levels without a height cutoff

First count primitive \((d,c)\) off (2) at \(0<|H|\le Y\), for \(Y\ge1\).
Set \(R=Y^{1/3}\). By (3) we may take \(m\ll\sqrt Y\).
For \(m\ge3\) the roots of \(H_m(T,1)\), divided by \(m\), are
uniformly separated. Indeed \(4/m^3\le4/27\) is below the first
positive critical parameter. If \(1\le |c|\le R/m\) then \(|d|\ll R\),
giving \(O(R^2/m)\) choices. Otherwise the distance of \(d/c\)
to the nearest root is \(O(Y/(m^2|c|^3))\) by the other two factors.
For \(U\le |c|<2U\), primitive fractions are separated by at least
\(1/(4U^2)\) and have at most two sign choices per fraction. This
gives \(O(1+Y/(m^2 U))\) choices. By (4) we need only
\(O(\log(2Y))\) dyadic intervals starting at \(U=\max(1,R/m)\).
The case \(m=0\) has the same estimate with \(m\) replaced by one
because the fixed polynomial has simple roots.
Summing over \(m\) gives
\[
   O\big(R^2\log(2Y)+Y/R+\sqrt Y\log(2Y)\big)
       =O(Y^{2/3}\log(2Y)).
\]
For arbitrary pairs sum this estimate at \(Y=4M/g^3\) over the
positive gcd \(g\le(4M)^{1/3}\). The sum over \(g^{-2}\) converges.
The lines (2) add \(O(M^{1/3})\) distinct levels.

For the lower bound on ordered outputs, now use \(R=M^{1/3}\),
positive odd \(t\), \(m=3t\le R/100\), and
\[
    R/4\le d\le R/3,\quad d\equiv-1\bmod6,\qquad
    1\le c\le R/(10m),\quad c\equiv1\bmod6 .
\]
These give \(0<n\le M\) by (1), and \(4n\equiv3\bmod9\).
There are \(\gg R^2\log R\) choices by the harmonic sum.
A given ordered triple determines \(d\) and satisfies
\(x-y=-3t(z+dt^2)\), hence allows at most three values of \(t\)
and one \(c\) per \(t\). Conversely none of (2) gives a level
\(3\bmod9\). This proves the claimed matching order.

For the lower bound on distinct levels simply use \(t=0\),
\(d=2a,\ c=b\) so \(n=2a^3+b^3\). Take \(a,b\) positive,
\(1\bmod3\), and at most \(R/4\). In
\(2(a^3-a'^3)=b'^3-b^3\), each nonzero left side admits
\(O_\epsilon(M^\epsilon)\) pairs on the right by choosing a divisor
\(b'-b\), then solving a quadratic. The zero left side contributes
\(O(R^2)\) quadruples. Cauchy–Schwarz gives
\(\gg_\epsilon M^{2/3-\epsilon}\) distinct positive levels \(3\bmod9\).
The unrestricted three-integer-cube problem remains open.
