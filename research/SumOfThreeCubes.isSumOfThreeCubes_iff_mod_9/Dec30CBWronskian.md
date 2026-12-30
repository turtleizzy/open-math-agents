# Five powers of the cubic branch

This is a **paper argument**. The earlier
[effective height theorem](Dec30CBCatalan.md#scope-of-lean-verification)
is checked in Lean at a weaker threshold. Neither result proves
existence of an integral solution at a general admissible level.

## Statement

Consider integer solutions \(x^3+y^3+z^3=n\) with \(xyz\ne0\).
Write
\[
 \frac{x^2}{yz}=\frac km,\qquad m>0,\quad \gcd(k,m)=1,\qquad
 K=|k|,\quad H=\max(|y|,|z|).
\]
For any \(\epsilon>0\), the number of distinct signed levels
\(0<|n|\le X\) admitting such a solution with \(m\le M\) is
\[
                    \ll_\epsilon X^{1/3+\epsilon}M^{7/3}
                    \qquad (X,M\ge1).                              \tag{A}
\]
Thus for every \(\delta>0\), outside a set of density zero, every
solution has all three reduced denominators greater than
\(|n|^{2/7-\delta}\). This applies in every fixed admissible progression
modulo nine. Levels admitting zero coordinates have density zero by
[two_zero](Dec30CBReflectDirect.lean).

There is also a pointwise statement. For every \(\epsilon>0\)
there is a constant \(C_\epsilon>1\) such that, when
\(n\ne0\) and no two coordinates sum to zero,
\[
 K>C_\epsilon m^{5/2+\epsilon}
 \quad\Longrightarrow\quad
 H\le C_\epsilon(m|n|)^{C_\epsilon}.                                \tag{B}
\]
All constants can be obtained by finite calculations. Unlike (A), (B)
uses no auxiliary-polynomial tail lemma for bounded slopes.

Two sharper counts appear below. For every fixed \(\rho>5/2\),
the number of levels with \(K\ge m^\rho\) in some representation
is \(X^{1/3+2/(3\rho)+o(1)}\). For \(M\le X^{2/15}\), the
number of levels with \(m\le M\) in a primitive representation is
\(X^{1/3+o(1)} M\). Both exponents hold separately in each
admissible progression modulo nine, with the latter statement
restricted to \(M\) above a fixed constant for that refinement.

## Setup

We use [the coordinate calculation](Dec30CBCatalan.md#coordinates).
Interchange \(y,z\) so \(|y|=H\), let \(u=-x/y=p/q\) in lowest terms
with \(q>0\), and let \(T=(m/k)^3\). Then
\[
 q^2\le mH,\qquad H^3\le K^3 q^6 |n|,\qquad
 \eta=\frac n{y^3}=1-u^3+Tu^6.                                      \tag{C}
\]
For \(K\ge4m\), \(H\ge8X^{1/3}\), \(0<|n|\le X\), one has
\[
 |u|\le2,\qquad |u-F(T)|\ll X/H^3,\qquad
 F(T)=\left(\frac{2}{1+\sqrt{1-4T}}\right)^{1/3}.                   \tag{D}
\]
Throughout the numerator argument assume no cancellation pair and
\[
                               H\ge K X^{1/3}/m.                    \tag{E}
\]
Then \(p\ne q\) and \(|u-1|\ll(m/K)^3\), so \(q\gg K^3/m^3\).

## An approximation lemma

Fix \(0<\lambda<1/10\). For all sufficiently large integers \(j\),
all real \(0<|t|\le1/64\), and all \(|v|\le2\), there is a polynomial
\(P(Z,V)\in\mathbb Z[Z,V]\) with
\[
 \deg_Z P\le(1+\lambda)j,\qquad
 \deg_V P\le4,\qquad
 0<|P(t,v)|\le C_\lambda^j
        (|t|^{(5-\lambda)j}+|v-F(t)|).                              \tag{F}
\]
The nonvanishing at the particular point is essential. The reason five
powers work here is that differentiation over \(\mathbb Q(Z)\) preserves
the span of \(F^{-2},F^{-1},1,F,F^2\). Shifting the exponents by two
after differentiation costs only the fourth power of a rational
denominator.

### Construction and divided derivatives

Put \(s^2=1-4Z\), \(s(0)=1\), \(D=Z(1-4Z)\).
The coefficients of each \(F^a\), \(-2\le a\le2\), through order \(l\)
have common denominator dividing \(9^l\) and are at most \(C^{l+1}\)
in absolute value. Indeed \(F^a=(1+(s-1)/2)^{-a/3}\),
\((s-1)/2\) has integral coefficients by the Catalan recurrence,
and the generalized binomial coefficients of order \(i\) have
denominator dividing \(9^i\). In the numerator product with step three,
count multiples of each prime power prime to three to cancel the
corresponding part of \(i!\). The power of three needed is at most
\(i+v_3(i!)\le2i\). The size bound follows on a fixed disk
\(|Z|\le1/8\).

Set \(r=\lceil(5-\lambda/2)j\rceil\). Choose integer polynomials
\(A_a(Z)\) of degree at most \(j\), not all zero, of height at most
\(C_\lambda^j\), such that
\[
             R=\sum_{a=-2}^2 A_a(Z)F(Z)^a=O(Z^r).
\]
There are \(5(j+1)\) unknowns and \(r\) homogeneous conditions with
integer coefficients bounded by \(C^j\) on clearing \(9^r\).
Vectors with entries between zero and \(B^j\) outnumber their images
under these conditions for large \(B=B(\lambda)\), giving the claim by
subtraction. The function \(R\) is nonzero. The polynomial
\(ZU^6-U^3+1\) is irreducible over \(\mathbb C(Z)\), since it is
primitive and linear in \(Z\) over \(\mathbb C[U]\) with coprime
coefficients.

For \(i\ge0\) write
\[
 R_i=\frac{D^i}{i!}\frac{d^iR}{dZ^i}
     =\sum_{a=-2}^2 A_{i,a}(Z) F^a.
\]
The coefficients \(A_{i,a}\) are polynomials of degree at most \(j+i\).
Through any order \(i\le j\), clearing them costs at most \(C^j\)
and their resulting integer heights are at most \(C_\lambda^j\).
To check this, extract the coefficient of \(W^i\) in \(R(Z+DW)\).
For the powers of \(F\) the multiplier is
\[
 \frac{F(Z+DW)^a}{F(Z)^a}
  =\left(1+\frac{s(1-s)}{4Z}
                \big(\sqrt{1-4ZW}-1\big)\right)^{-a/3}.              \tag{G}
\]
The coefficient of \(W^l\) has the form \(U_l+sV_l\) with
\(\deg U_l\le l,\ \deg V_l\le l-1\). In fact the inner perturbation
starts in degree one and its coefficient at \(W^d\) is an integer
times \(s(1-s) Z^{d-1}/2\). The asserted degree bounds are preserved
under products using \(s^2=1-4Z\). The common denominator divides
\(18^l\). The sum of absolute values of the numerator coefficients
after clearing is bounded by \(C^{l+1}\), since the number of ordered
compositions is exponential and each use of \(s^2=1-4Z\) costs a
constant factor. For \(a>0\) use
\(sF^a=2F^{a-3}-F^a\), and for \(a<0\) use
\(sF^a=F^a-2ZF^{a+3}\). For \(a=0\) the multiplier is one.
Finally the coefficient at \(W^l\) of \(A_a(Z+DW)\) has degree
at most \(j+l\) and height at most \(C_\lambda^{j+l}\).
This proves the assertions, for every branch by algebraic conjugacy.

Each \(R_i\) has order at least \(r\) at zero on the original branch,
since \(Z\mid D\). On \(|Z|=1/8\) the displayed coefficient bounds
give \(|R_i|\le C_\lambda^j\) for \(i\le j\). The maximum principle
applied to \(R_i/Z^r\), with an enlarged constant, gives
\[
                 |R_i(t)|\le C_\lambda^j |t|^r
                     \qquad(0<|t|\le1/64).                         \tag{H}
\]

### Nonvanishing at the prescribed argument

Partition the exponents into the three blocks
\[
                         \{0\},\quad\{-2,1\},\quad\{-1,2\}.
\]
Call a block active if at least one of its initial polynomials \(A_a\)
is nonzero. Formula (G) shows that every inactive column stays zero
under the divided derivatives. Let \(d\) be the number of exponents in
the active blocks and form the square matrix of active columns for
\(0\le i<d\). We show that its determinant is nonzero.

Near \(Z=0\), put \(G=Z^{-1/3}/F\) on a sector. This is another
root of \(ZU^6-U^3+1=0\) because the two roots in \(U^3\)
have product \(1/Z\). For each active block \(B\), take the function
\(\sum_{a\in B} A_a F^a\). For each active two-element block,
also take \(\sum_{a\in B} A_a G^a\). These \(d\) functions are
linearly independent over \(\mathbb C\). Indeed the functions using
\(F\) have disjoint exponent supports and are independent by
irreducibility. In the Laurent series variable \(Z^{1/3}\), those
functions have only powers divisible by three. The two possible
functions using \(G\) have powers congruent to two and one modulo
three, respectively. Both are nonzero when included, again by
irreducibility.

Their Wronskian is nonzero. At an ordinary point on the sector choose
a basis with strictly increasing vanishing orders by elimination and
use the nonzero Vandermonde determinant of these orders in the leading
Wronskian coefficient. After row scaling by \(D^i/i!\), this Wronskian
matrix is the product of our active coefficient matrix and a matrix of
branch powers, by (G) applied within each block. This proves the asserted
nonvanishing.

The determinant has degree at most \(dj+d(d-1)/2\). Its order at zero
is at least \(r\). Indeed replacing any active column \(a\) with the
column of the \(R_i\) multiplies the determinant by the analytic unit
\(F^a\), and each \(R_i\) vanishes to order at least \(r\).
Hence \(d=5\) for large \(j\). Write
\(\Delta(Z)=\det(A_{i,a})_{0\le i<5,\,-2\le a\le2}\).
At any prescribed \(0<|t|\le1/64\), its order \(e\) is at most
\(5j+10-r\). The rows \((A_{i,a}(t))_a\) through \(i=e+4\)
therefore span all five dimensions. Here is a verification of this
specialization step. Choose any five distinct analytic branches
near \(t\). Their values in powers \(-2,\ldots,2\) form an invertible
Vandermonde matrix after column scaling, since \(t\ne0,1/4\).
Thus their conjugate \(R\)-functions have an ordinary Wronskian
of order exactly \(e\) at \(t\), as \(D(t)\ne0\).
Differentiating this determinant \(e\) times gives a nonzero
determinant from derivative orders at most \(e+4\).
Undo the nonzero row scalings and the invertible branch matrix.

For large \(j\) we have \(e+4\le\lambda j\).
One of these rows paired with \((1,v,v^2,v^3,v^4)\) is nonzero.
Set \(P\) equal to this row paired with \((1,V,V^2,V^3,V^4)\),
clearing denominators. At \(F(t)\) this equals the cleared value of
\(F(t)^2 R_i(t)\), so (H) gives the required upper bound there.
The coefficient heights control the change to \(v\) by the mean value
theorem. This proves (F).

## Bounding the reduced numerator

Assume (C), (D), (E). We claim that for every \(\epsilon>0\),
\[
 K\ll_\epsilon
    (mX)^\epsilon m^{5/2}
     +m^{3/2}X^{1/12}+m^{6/5}X^{1/15}+m^{-2/3}X^{1/9}.              \tag{I}
\]
We may suppose \(K>C_\epsilon m^{5/2+\epsilon}\) throughout by
increasing the constant. Take \(0<\lambda<1/10\) sufficiently small
depending on \(\epsilon\). Use (F) with \(t=T,\ v=u\).
Rational spacing and (D) give
\[
 q^{-4} K^{-3(1+\lambda)j}
 \le C_\lambda^j\left((m/K)^{3(5-\lambda)j}+X/H^3\right).
\]
Put \(B=K^{3(4-2\lambda)}/(2C_\lambda m^{3(5-\lambda)})\)
and take \(j\) least above a fixed lower cutoff \(j_0(\lambda)\)
with \(q^4\le B^j\). In particular \(q\le K^{3j}\). Below we may
increase \(C_\epsilon\) so \(B>1\). The first term on the right
is at most half the left. Using (C),
\[
           X\gg\frac{q^2}{m^3 C_\lambda^j K^{3(1+\lambda)j}}.
\]
If \(j>j_0\), minimality yields
\[
 X\gg \frac1{m^3 K^6}
       \left(\frac{K^{3-6\lambda}}{C'_\lambda m^{15/2}}\right)^j.  \tag{J}
\]
The base in parentheses exceeds \(K^{c_\epsilon}\) for some
\(c_\epsilon>0\), since \(3-15/(5+2\epsilon)>0\).
This also justifies \(B>1\).
For \(j>J_\epsilon\) sufficiently large, (J) gives
\(K\ll_\epsilon(mX)^\epsilon\), as desired.

For \(j\le J_\epsilon\), use the
[fixed-order rational approximations](Dec30CBCatalan.md#the-remaining-finitely-many-orders).
To specify the exponents, take \(l\ge0\) least such that
\[
                   q\le c K^{3(l+1)}/m^{3(2l+1)}.
\]
We only need \(0\le l\le 6J_\epsilon+1\), since \(m\le K^{2/5}\)
and \(q\le K^{3J_\epsilon}\). Choose \(c>0\) small for these finitely
many approximants and then increase \(C_\epsilon\) accordingly.
If \(u\) equals the \(l\)-th approximant, \(l\ge1\) and
\(X\gg_\epsilon K^{12l-3}m^{6l}\ge K^9m^6\).
Otherwise \(X\gg_\epsilon q^5/(m^3 K^{3l})\).
For \(l=0\) this gives \(X\gg_\epsilon K^{15}/m^{18}\).
For \(l\ge1\), minimality gives
\[
 X\gg_\epsilon K^{12l}/m^{30l-12}\ge K^{12}/m^{18}
\]
because \(K^{12}\ge m^{30}\). This proves (I).

Taking \(X=|n|\) proves (B) as well. Under (D), (E),
if \(j>j_0\) then \(K^{c_\epsilon j}\ll Xm^3K^6\)
by (J). If \(j\le j_0\) then \(q\le K^{3j_0}\).
In both cases (I), \(q\le K^{3j}\) and (C) give the asserted
polynomial height bound. If \(H<8X^{1/3}\) it is automatic.
When (E) fails, \(m^3H^3<XK^3\) and
[Chart.far](Dec30CBCatalanCutoff.lean) gives \(H^2\le87X\).

## Counting primitive triples

For each \(m\ge1\) we prove that, over all \(k\) and all
\(0<|n|\le X\), the number of primitive triples with this denominator,
no zero coordinate and no cancellation pair satisfies
\[
                  \ll_\epsilon (mX)^\epsilon
                         (X^{1/3}+m^{5/2}).                        \tag{K}
\]
For \(H<8X^{1/3}\), use \(|x|\ll X^{1/3}\), and sum the divisor
bound \(O_\epsilon((mx^2)^\epsilon)\) for the signed pairs with
\(yz\mid m x^2\).

For larger \(H\) where (E) fails, \(K>mH/X^{1/3}\ge8m\).
Thus \(|u-1|\ll X/H^3\) by (D). In the dyadic interval
\(Y\le H<2Y\) each \(q\le\sqrt{2mY}\) allows \(O(qX/Y^3)\)
choices of \(p\), as \(p=q\) is excluded.
Writing \(y=gq\), we have \(q\mid mg\) and \(0<|g|<2Y/q\).
So there are \(O(Y\gcd(q,m)/q^2)\) choices for \(g\), and only
\(O_\epsilon((mY)^\epsilon)\) for \(z\) by divisibility.
Using
\[
 \sum_{q\le Q}\frac{\gcd(q,m)}q
       \le \sum_{d\mid m}\ \sum_{l\le Q/d}\frac1l
       \ll_\epsilon m^\epsilon \log(2Q),
\]
the cost for each \(m\) is \(O_\epsilon((mY)^\epsilon X/Y^2)\)
on shrinking the initial exponent. Summing over \(Y\) gives the
desired bound, even without primitivity.

For the remaining heights with \(K\ge4m\), use (I). For \(K<4m\)
there are only \(O(m)\) slopes for this denominator. Altogether
the number of slopes is at most the right side of (K), since
\(m^{3/2}X^{1/12}\) and \(m^{6/5}X^{1/15}\) are bounded by
\(m^{5/2}+X^{1/3}\), splitting at \(X=m^{15/2}\).
The [uniform tail lemma](Dec30CBCatalan.md#a-uniform-bound-for-the-very-large-heights)
leaves \(O(\log(2mX))\) dyadic intervals and \(O(1)\) further
primitive triples per slope. Its large absolute threshold automatically
exceeds \(8m^{3/2}X^{1/3}\) after increasing its exponent.

### Spacing from the square divisors

Write \(\sigma(b)=\max\{a\ge1:a^2\mid b\}\) for a positive integer
\(b\). Fix \(k,m\) and group the solutions by
\(d=\gcd(q,m)\), \(b=\gcd(K,p^2)\). There are
\(O_\epsilon((mK)^\epsilon)\) groups.
Since \(\gcd(k,m)=\gcd(p,q)=1\),
\(\gcd(Kq,mp^2)=bd\). From \(kqz=mgp^2\) we get
\[
            Kq/(bd)\mid g,\qquad q^2\le bdH/K.
\]
Also \(b/\sigma(b)\mid p\) by prime factorization.
In each group the nonzero cross difference of two distinct fractions
is divisible by \(db/\sigma(b)\). In \(Y\le H<2Y\), the spacing is
therefore at least
\[
                \frac{K}{2Y\sigma(b)}\ge \frac{K}{2Y\sigma(K)}.
\]
Each ratio gives at most two primitive triples for a fixed slope.
For \(K\ge4m\), (D) gives a count per group of
\(O(1+\sigma(K) X/(K Y^2))\). The sum of the constant terms fits (K),
decreasing \(\epsilon\) in the preceding estimates. The other terms
also fit, since the slopes are polynomially bounded by (I) and
\[
      \sum_{K\le B}\frac{\sigma(K)}K
            \le\sum_{a^2 l\le B}\frac1{al}
            \ll \log^2(2B).
\]

### The possible double root

For \(K<4m\), write \(A=1-4T\), \(L=\max(0,A)\). The identity
\[
                  (1-2Tu^3)^2=A+4T\eta
\]
places \(u^3\) within \(O(|\eta/T|^{1/2})\) of one of
\((1\pm\sqrt L)/(2T)\). If \(A<0\) this follows by omitting
the negative term. Also \(|u|\ge\tfrac12(K/(4m))^{1/2}\) since
a smaller value gives both \(|u|^3\le1/8\) and
\(|Tu^6|\le1/64\), contradicting \(|\eta|\le1/512\).
For any real cube root \(\xi\) use
\(u^2+u\xi+\xi^2\ge3u^2/4\). Thus the corresponding distance
for \(u\) is \(O(|\eta|^{1/2})\).
For the at most two integers \(k\) within one of \(4^{1/3}m\)
this suffices. Their nonconstant terms per group cost
\(O(X^{1/2}Y^{-1/2})\), since \(\sigma(K)/K\le1\).

For every other \(k\) the distance for \(u^3\) is at most
\(2|\eta|/\sqrt{|A|}\), by subtracting square roots when \(A>0\).
When \(A<0\), use \(|A|\le4|T\eta|\) in the previous bound for
\(u^3\). For \(k<0\) or \(K<m/2\) this shows that the corresponding
distance for \(u\) is \(O(|\eta|)\), since \(|A|\gg(m/K)^3\).
The same sum of \(\sigma(K)/K\) suffices here.

It remains to count \(m/2\le k<4m\) with \(|k-4^{1/3}m|\ge1\).
In the range \(D\le |k-4^{1/3}m|<2D\) we have
\(|A|\gg D/m\). For each such dyadic range,
\[
             \sum_k\sigma(k)\ll \sqrt{mD}\log(2m).
\]
Indeed \(\sigma(k)\le\sqrt{m/D}\) contributes \(O(\sqrt{mD})\).
Otherwise \(k=a^2 l\) with \(a=\sigma(k)\) and \(l<4D\).
Each fixed \(l\) allows \(O(1+D/\sqrt{ml})\) values of \(a\),
each \(O(\sqrt{m/l})\). Summing gives the estimate.
Consequently the weight \(\sqrt{m/D}\) from \(1/\sqrt{|A|}\)
is absorbed by \(\sum_k \sigma(k)/k\) in this range, up to a
logarithm. The contribution beyond the constant terms is
\(O_\epsilon((mX)^\epsilon X/Y^2)\), after absorbing logarithms.
Sum from \(Y=8X^{1/3}\). This proves (K).

## From primitive triples to levels

The cancellation pairs give only cube levels.
Summing (K) over \(m\le M\) gives
\[
          \ll_\epsilon (MX)^\epsilon
                     (M X^{1/3}+M^{7/2}).
\]
It suffices to take \(M\le X^{2/7}\), since otherwise (A) is trivial.
Common coordinate factors \(g\le G=(X/M^{7/2})^{1/3}\) preserve the
reduced denominator. Apply the last display with \(X/g^3\) and sum.
The first term costs a logarithm. The second costs
\(GM^{7/2}=X^{1/3}M^{7/3}\), up to the small power loss.
For \(g>G\) count all multiples of \(g^3\), costing
\(O(X/G^2)=O(X^{1/3}M^{7/3})\).
Starting with a smaller \(\epsilon\) absorbs the extra powers and
logarithms. This proves (A).

## A sharp count with a lower bound on the numerator

For every real \(\rho>5/2\), let \(S_\rho(X)\) count the distinct signed
integers \(0<|n|\le X\) admitting any triple with \(xyz\ne0\) and
\(K\ge m^\rho\). Then
\[
                    S_\rho(X)=X^{1/3+2/(3\rho)+o(1)}.              \tag{L}
\]
The lower bound uses positive triples alone. The upper bound includes
arbitrary cancellations and all common factors.

To prove the upper bound let \(M=X^{2/(3\rho)}\). Cancellation pairs
give only cube levels. When \(H\le8X^{1/3}\), we have
\(|x|\ll X^{1/3}\) and \(m^\rho\le K\le x^2\), because \(k\mid x^2\).
There are \(O(M)\) choices for \(m\) and the elementary divisor bound
on \(yz\mid mx^2\) suffices.

For \(H>8X^{1/3}\) first suppose (E) holds. With \(m\) above a fixed
threshold depending only on \(\rho\), we have \(K\ge4m\). The first
term of (I) can be absorbed into the left hand side at the cost of
also admitting \(m\ll_\rho X^{1/(4\rho)}\). Indeed choose its small
exponent \(\epsilon\) so
\(\epsilon/(\rho-5/2-\epsilon)<1/(4\rho)\).
Each of the other terms likewise gives \(m\ll_\rho X^{1/(4\rho)}\),
since
\[
 12(\rho-3/2)\ge4\rho,\qquad
 15(\rho-6/5)\ge4\rho,\qquad 9(\rho+2/3)\ge4\rho.
\]
Estimate (A) now costs \(O_{\rho,\epsilon}(X^{1/3+7/(12\rho)+\epsilon})\).

It remains to count the large heights where (E) fails.
For \(m\le M\) the dyadic calculation in the proof of (K)
applies without primitivity. It costs
\(O_\epsilon((mY)^\epsilon X/Y^2)\) per \(m\) in the interval
\(Y\le H<2Y\), which sums to the required bound.

For all \(m>M\) together we have
\[
 |z|=\frac{x^2}{H}\frac mK\ll Y/M^{\rho-1}.
\]
Here \(|z|^3\ll X\), by \(|x|\le2H\) and the failure of (E).
The nonzero integer \(x+y\) has magnitude \(O(X/Y^2)\) by factoring
\(x^3+y^3\). Thus the number of choices for \(y,z,x+y\) is
\(O(X/M^{\rho-1})=O(X^{1/3}M)\) in each dyadic interval. Only
\(O(\log(2X))\) intervals can occur since \(Y^2\ll X\).
This proves the upper bound.

For the reverse bound, write \(P=X^{1/3}\). Take
\(P/2\le x\le 3P/4\), \(1\le y,z\le (P/2)^{1/\rho}\),
and \(\gcd(x,yz)=1\). Then \(m=yz,\ K=x^2\ge m^\rho\).
For each pair \(y,z\) there are \(P^{1-o(1)}\) such \(x\),
by counting complete residue blocks modulo \(yz=o(P)\).
Indeed \(\varphi(a)/a=\prod_{p\mid a}(1-1/p)\ge 1/\tau(a)\),
where \(\tau\) counts the positive divisors.
The intervals for \(x^3+y^3+z^3\) are disjoint for distinct \(x\)
once \(P\) is large, since \(3/\rho<2\). Each sum \(y^3+z^3\)
has at most \(P^{o(1)}\) representations, since \(y+z\) divides it
and then determines \(yz\). All levels lie in \([1,X]\) for large
\(X\), proving (L).

For direct use in an existence problem, fix \(\rho>5/2\).
There are effective constants \(A_\rho,B_\rho\) such that every
representation without a cancellation pair satisfying
\(K>A_\rho m^\rho\) at any nonzero level obeys
\[
               \max(|x|,|y|,|z|)\le B_\rho |n|^{B_\rho}.           \tag{M}
\]
Thus a search restricted to this region has an effective cutoff
independent of the denominator. To verify it, take \(X=|n|\)
and \(A_\rho\) large enough to apply (B). When (E) fails,
\(H^2\le87X\) as before. Otherwise either \(H\le8X^{1/3}\)
or the argument for (L) gives \(m\ll_\rho X^{1/(4\rho)}\).
In the latter case (B) bounds \(H\) by a power of \(X\).
Always \(|x|^3\le X+2H^3\). Applying (M) in each ordering,
a general proof would still need to handle the simultaneous region
\(K\le A_\rho m^\rho\) in all three reduced fractions, or produce
a solution in the finite range for each remaining admissible level.
Estimate (L) shows why a universal construction confined to the
large-numerator region cannot suffice.

## Sharpness in individual progressions

The lower bound in (L) survives restriction to any admissible residue
modulo nine. Each such residue is \(a+b+c\bmod9\), with
\(a\in\{0,1,-1\}\) and \(b,c\in\{1,-1\}\).
Take \(x,y,z\) in the respective residue classes \(a,b,c\bmod3\).
Then \(3\nmid yz\), so each complete block modulo \(3yz\)
still gives \(\varphi(yz)\) choices of \(x\).

Similarly, the number of distinct levels admitting a primitive
representation with \(m\le M\) is
\[
                            X^{1/3+o(1)} M
                   \qquad (1\le M\le X^{2/15}).
\]
The upper bound follows from (K) summed over \(m\), including the cube
levels separately. For the lower bound repeat the positive construction
with \(P/2\le x\le 3P/4\), \(1\le y,z\le\sqrt M\),
\(\gcd(x,yz)=1\). Now \(yz\le M=o(P)\) and
\(y^3+z^3\le2M^{3/2}=o(P^2)\). The same separation and divisor argument
applies. For \(M\ge4\), the residue prescription above also works
with a positive proportion of the available \(y,z\).
This sharpness statement counts levels admitting primitive triples.
The allowance for common factors in (A) can give a larger upper bound.
