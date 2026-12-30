# A growing denominator bound for almost every level

This is a **paper theorem**. The argument below gives a restriction on
actual representations. It does not decide the conjecture at any level.

For nonzero integer coordinates let
\[
 m(x,y,z)=\operatorname{den}\!\left(\frac{x^2}{yz}\right)
           =\frac{|yz|}{\gcd(x^2,|yz|)} .
\]
The denominator is positive and reduced. In terms of the toric row
\((x^3,y^3,z^3,xyz)\) this is the denominator of its first entry
divided by its fourth. It is unchanged by simultaneous scaling.

**Theorem.** For \(X,M\ge1\) and every \(\epsilon>0\), the number of
distinct signed integers \(0<|n|\le X\) admitting a representation
\[
       x^3+y^3+z^3=n,\qquad xyz\ne0,\qquad m(x,y,z)\le M
\]
is
\[
                       \ll_\epsilon X^{1/3+\epsilon}M^{10/3}.       \tag{1}
\]
For every positive \(\delta\), outside a set of density zero, every
nonzero-coordinate representation has all three reduced denominators
greater than \(|n|^{1/5-\delta}\). This holds in every fixed admissible
progression modulo nine. The exclusion of zero coordinates costs a set of
density zero by [two_zero](Dec30CBReflectDirect.lean).
The fixed-\(M\) exponent \(1/3\) in (1) is sharp up to \(\epsilon\)
by \(x=y=-z\).

We prove a more precise count of **primitive triples**.
For a fixed positive denominator \(m\), over all numerators of the
reduced fraction and all levels \(0<|n|\le X\), the number with
\(\gcd(x,y,z)=1\), \(xyz\ne0\), and no two coordinates summing to zero is
\[
              \ll_\epsilon (mX)^\epsilon
                    \bigl(m^{3/2}X^{1/3}+m^4\bigr).                \tag{2}
\]
The constants here and below are independent of \(m\). The restriction
on cancellation pairs in (2) is essential. Without it a single cube
level can have infinitely many primitive representations.

## Scope of Lean verification

The following **effective height theorem** is checked in Lean. The count
(1), the fixed-order argument (9), the separate uniform tail lemma, and
the [stronger density estimate](Dec30CBWronskian.md) are paper results.

Use the reduced coordinates in (3). Assume \(xyz\ne0\), \(n\ne0\),
\(|z|\le H=|y|\), \(x+y\ne0\). Put \(R=2^{65}\), \(N=|n|\).
If \(K^3\ge 2R^3m^{12}\), then either \(H^2\le87N\), or
\[
   K^3\le8R^8m^{27}N,\qquad
   H^3\le K^{3+9(j+1)}N
   \quad\text{for some integer }0\le j<8m^3K^3NR^2 .
\]
This is [cutoff](Dec30CBCatalanCutoff.lean). In particular, bounding
\(m\) and \(N\) gives an explicit finite search in this range.
Indeed \(x^3=n-y^3-z^3\) controls \(x\) once \(H\) is bounded.
The cancellation case gives the immediate cube solution \(n=z^3\).

There is a polynomial refinement for any fixed positive integer \(h\).
If \((K^3)^h\ge R^2m^6(R^3m^{12})^h\) in addition, one can replace
the bound involving \(j\) by
\[
 H^3(Rm^6)^3\le K^{12}N(8m^3 K^3 N R^2)^{3(h+1)} .
\]
This follows from [Chart.power_height](Dec30CBCatalanCutoff.lean)
in the near range \(NK^3\le m^3H^3\). The other range satisfies
\(H^2\le87N\) by Chart.far. These statements use no primitivity
assumption on \(x,y,z\).

The Lean construction uses a sparse version of the unbounded-order
approximation below. Put
\[
 A_{i,j}=\frac{3^j}{j!}\prod_{r=0}^{j-1}(i-2-3r),\qquad
 S_j(W)=\sum_{i=0}^{3j+1}(-1)^{i+3j+1}
             {3j+1\choose i}A_{i,j}W^i.
\]
The coefficients at \(i\equiv2\bmod3\) vanish. This leaves
\(S_j(W)=W P_j(W^3)-Q_j(W^3)\) with integral \(P_j,Q_j\)
of degrees at most \(j\). The \(j\) Euler operators
\(W\,d/dW-(2+3r)\) applied to \((W-1)^{3j+1}\) preserve at least
\(2j+1\) factors \(W-1\). The determinant of adjacent orders
has full multiplicity at one, and is nonzero at zero. Evaluate with
\(W^3=\alpha\) in the notation below. The conjugate in the quadratic
norm is \(\beta\). The files in dependency order are
[Coordinates](Dec30CBCatalanCoordinates.lean),
[Estimate](Dec30CBCatalanEstimate.lean),
[Polynomial](Dec30CBCatalanPolynomial.lean),
[Approximants](Dec30CBCatalanApproximants.lean),
[Numerator](Dec30CBCatalanNumerator.lean) and
[Cutoff](Dec30CBCatalanCutoff.lean).

## Coordinates

Interchange \(y,z\) to have \(H=|y|\ge |z|\). Put
\[
 \frac{x^2}{yz}=\frac{k}{m},\quad K=|k|,\qquad
 t=m/k,\quad T=t^3,\qquad u=-x/y=p/q,\quad q>0,
\]
using reduced fractions. Write \(y=gq,\ x=-gp\), allowing either sign of
\(g\). Then
\[
 kqz=mgp^2,\quad q\mid mg,\quad q^2\le mH,\qquad
 \eta=\frac n{y^3}=1-u^3+Tu^6.                                     \tag{3}
\]
For fixed \(k,m,u\), the three rational ratios are determined. Hence
there are at most two primitive triples, opposite in sign.

From now on suppose \(H\ge8m^{3/2}X^{1/3}\). Then \(|u|\le2\).
For \(K\ge4m\) put
\[
 \beta=\frac{1-\sqrt{1-4T}}2,\quad \alpha=1-\beta,\qquad
 F(T)=(1-\beta)^{-1/3}.
\]
Here \(|\beta|\le2|T|\), and
\(1-u^3+Tu^6=(1-\alpha u^3)(1-\beta u^3)\).
The second factor is bounded away from zero. Therefore
\[
 |u-F(T)|\ll X/H^3,\qquad |u-1|\ll |T|+X/H^3.                      \tag{4}
\]

## Bounding the numerator in the near range

We prove that whenever
\[
                       K\le mH/X^{1/3},                             \tag{5}
\]
then for any \(\epsilon>0\)
\[
          K\ll_\epsilon (mX)^\epsilon m^4 + m^{5/2}X^{1/9}.         \tag{6}
\]
We may suppose \(K>C_\epsilon m^4\) for a sufficiently large constant.
Condition (5) gives \(X/H^3\le |T|\). In particular \(p\ne q\)
and (4) imply \(q\gg K^3/m^3\).
We use two approximations. The first handles arbitrarily large
denominators \(q\). The second is needed for only finitely many
orders depending on \(\epsilon\).

### Unbounded orders through a quadratic norm

Let \(a=1/3\) and set
\[
 Q_j(Z)=9^j\sum_{i=0}^j(-Z)^i {j+a\choose i}{2j-i\choose j-i},
 \qquad P_j(Z)=Q_j(Z)\big|_{a\mapsto-a}.
\]
These polynomials have integer coefficients. In the products for
\({j\pm a\choose i}\) the \(i\) successive factors of step three
after clearing \(3^i\) supply the entire part of \(i!\) prime to
three, by counting multiples of each prime power. The remaining
denominator divides \(3^{i+v_3(i!)}\mid9^j\).
The coefficients are bounded by \(C^{j+1}\) with an absolute \(C>1\),
using \({j\pm a\choose i}\le{j+1\choose i}\).

The two needed identities are
\[
 Q_j(Z)(1-Z)^{-a}-P_j(Z)=O(Z^{2j+1}),\qquad
 Q_jP_{j+1}-Q_{j+1}P_j=c_j Z^{2j+1},\quad c_j\ne0.                \tag{7}
\]
For the first identity, the displayed coefficients of \(Q_j\) obey
the recurrence of the differential equation
\[
 Z(1-Z)Y''+[-2j-(1-2j-a)Z]Y'-j(j+a)Y=0 .
\]
Replacing \(Y\) by \((1-Z)^a W\) gives the equation with \(-a\)
in place of \(a\). Its constant term determines the solution through
degree \(2j\), since the coefficient of \(W_{i+1}\) in the recursion
is \((i+1)(i-2j)\). The constant terms of \(Q_j,P_j\) agree.
For the second identity the degree bound and first identity suffice
except for nonvanishing. At \(Z=1\), \(Q_j(1)=9^j{j-a\choose j}\).
Indeed the sum defining \(9^{-j}Q_j(Z)\) is the coefficient of \(v^j\)
in \((1+v)^{j-a}(1+(1-Z)v)^{j+a}\). Likewise
\(P_j(1)=9^j{j+a\choose j}\). Their ratio changes strictly with \(j\).
Since coefficients of \((1-Z)^{-a}\) lie between zero and one,
the first error in (7) is at most \(C^{j+1}|Z|^{2j+1}\) for
\(|Z|\le1/2\), on increasing \(C\).

The numbers \(\alpha,\beta\) are quadratic conjugates. For this fact
one may use [nonsquare_rat](Dec30NXTorSquare.lean), which follows
from Fermat's theorem at exponent three. Put
\(D_j(Z)=qP_j(Z)-pQ_j(Z)\). If \(D_j(\beta)\ne0\), then
\[
 1\le K^{3j}|D_j(\beta)D_j(\alpha)|.
\]
Indeed the product is an integer polynomial in
\(T=\alpha\beta\) of degree at most \(j\). Pair terms of exponents
\(i\ge l\) to obtain \(T^l(\alpha^{i-l}+\beta^{i-l})\).
The parenthesized quantity satisfies the recurrence with characteristic
polynomial \(Z^2-Z+T\). The conjugate factor is nonzero and has
absolute value at most \(q C^{j+1}\) since \(|\alpha|\le2\).

There is consequently an absolute \(C_1>1\) such that if
\[
              q^2(C_1 m^6/K^3)^{j+1}\le1,\qquad D_j(\beta)\ne0,
\]
then
\[
             |u-F(T)|\ \ge\ \frac{1}{q^2 C_1^{j+1}K^{3j}}.         \tag{8}
\]
To see this, first lower bound
\(|P_j(\beta)-uQ_j(\beta)|\) by \(q^{-2}C^{-j-1}K^{-3j}\).
The error in (7) is bounded by \(C^{j+1}(2m^3/K^3)^{2j+1}\).
Its ratio to that lower bound is at most
\(q^2(C_2m^6/K^3)^{j+1}\) for an absolute \(C_2\). Take
\(C_1\ge2C_2\), increasing it further to absorb the upper bound on
\(|Q_j(\beta)|\).

Take \(r\) least with \(q^2(C_1m^6/K^3)^{r+1}\le1\).
One of \(j=r,r+1\) has \(D_j(\beta)\ne0\) by (7).
Suppose \(r\ge R\ge2\), with \(R\) to be chosen. Using (3), (4), (8)
and minimality gives
\[
 X\gg\frac{q^4}{m^3 C_1^{r+2}K^{3r+3}}
 \gg\frac{1}{m^3K^3}\left(\frac{K^3}{C_1^3m^{12}}\right)^r .
\]
The base in parentheses exceeds one in our range. Replace \(r\)
by \(R\), obtaining
\[
                 K\ll_R m^{4+5/(R-1)}X^{1/(3R-3)} .
\]
Choose \(R\) so both losses in the exponents are below \(\epsilon\).

### The remaining finitely many orders

For each fixed integer \(j\ge1\) there are coprime rational polynomials
\(A_j,B_j\) of degree at most \(j\), with \(\deg B_j=j\),
\(B_j(0)=1\), and
\[
             |F(T)-A_j(T)/B_j(T)|\asymp_j |T|^{2j+1}
                        \quad (T\longrightarrow0).                \tag{9}
\]
Here is a proof to ensure the asserted exact order. The Taylor
coefficients \(c_i\) of \(F\) are
\[
 c_i=\frac{a}{2i+a}{2i+a\choose i},\quad
 \frac{c_{i+1}}{c_i}
     =4\frac{(i+1/6)(i+2/3)}{(i+1)(i+4/3)}.
\]
The formula follows by Lagrange inversion from
\(F=(1+h)^a,\ h=T(1+h)^2\). Thus \(c_i\) are the moments of \(4UV\)
for independent beta variables with parameters
\((1/6,5/6),(2/3,2/3)\) respectively, by the beta integral.
Write \(\mu\) for this positive measure with support \([0,4]\).
Take the monic degree \(j\) polynomial \(W\) orthogonal to lower
degrees for \(v\,d\mu(v)\). The moment matrix is positive definite
and rational. Also \(W(0)\ne0\), since otherwise orthogonality against
\(W(v)/v\) is impossible. Set \(B_j(T)=T^jW(1/T)\) and truncate
\(B_jF\) through degree \(j\) to obtain \(A_j\). The next \(j\)
coefficients vanish by orthogonality. The following one is
\(\int vW(v)^2\,d\mu(v)>0\). A common factor would give the same
approximation with both degrees smaller. For any degree \(d<j\)
the same moment argument forces a nonzero coefficient by degree
\(2d+1\) for any normalized denominator of degree at most \(d\).
This proves (9).

Suppose now \(r<R\). Choose constants for (9) uniformly over
\(1\le j\le R\), with \(C_\epsilon\) large enough that \(|T|\)
is in the required interval. Also take \(A_0=B_0=1\).
After clearing the fixed coefficient denominators, the reduced
denominator of \(A_j(T)/B_j(T)\) is comparable to \(K^{3j}\)
with constants depending only on \(R\). For the lower bound, homogenize
both polynomials to degree \(j\) and evaluate at \((m^3,k^3)\).
Their gcd divides a fixed nonzero integer times a power of \(k\)
by Bézout, and a fixed nonzero integer times a power of \(m\) using
the reversed polynomials. These are coprime too because \(\deg B_j=j\).
Now use \(\gcd(m,k)=1\).

Take \(j\) least in \(0,\ldots,R\) with
\[
                  q\le c_R K^{3(j+1)}/m^{3(2j+1)},               \tag{10}
\]
where \(c_R>0\) is sufficiently small. Such a \(j\) exists since
\(q\le (K^3/(C_1m^6))^{(r+1)/2}\) and \(K>C_\epsilon m^4\),
increasing \(C_\epsilon\) if needed. If \(u=A_j(T)/B_j(T)\)
then \(j\ne0\) and (9) gives
\[
 X\gg_R(q^2/m)^3 |T|^{2j+1}
       \gg_R K^{12j-3}m^{6j},
\]
which suffices. Otherwise spacing from this rational and (10)
give \(|u-F(T)|\gg_R1/(qK^{3j})\), so
\[
                          X\gg_R q^5/(m^3 K^{3j}).
\]
For \(j=0\) use \(q\gg K^3/m^3\). For \(j\ge1\) use the failure
of (10) at \(j-1\), giving \(X\gg_R K^{12j}/m^{30j-12}\).
All cases imply (6).

## A uniform bound for the very large heights

We need a bound independent of the heights of the particular solutions
for each fixed \(k,m\). We give the auxiliary-polynomial argument
explicitly. Write \(L=\max(2,m,K)\).
For \(H\ge8m^{3/2}X^{1/3}\) one has
\[
 |u-\xi|\ll m K^{3/2}X/H^3                                      \tag{11}
\]
for one of at most two real roots \(\xi\) of
\(f(U)=k^3(1-U^3)+m^3U^6\). Indeed
\[
 (1-2Tu^3)^2=1-4T+4T\eta .
\]
The number \(1-4T\) is nonzero with absolute value at least \(K^{-3}\).
The perturbation has absolute value below \(K^{-3}/2\), so the
discriminant is positive. Comparing square roots and dividing by
\(2|T|\) gives distance at most \(2K^{3/2}|\eta|\) from \(u^3\)
to one of the real quadratic roots. Also
\(|u|\ge 1/(2\sqrt m)\) directly from (3), and
\(u^2+u\xi+\xi^2\ge3u^2/4\). This gives (11).
For \(K\ge4m\) the sharper (4) applies.

**Uniform tail lemma.** There is an absolute \(A\) such that
\(H>(LX)^A\) accounts for at most an absolute constant number
of primitive triples at each \(k,m\).

First, \(q^6|f(u)|\ge1\), so \(q\ge H^{1/2}/(K^{1/2}X^{1/6})\).
Together with \(q^2\le mH\), (11) implies
\[
               q>L^B,\qquad |u-\xi|\le q^{-11/2}                 \tag{12}
\]
for any sufficiently large fixed absolute \(B\), taking \(A\)
large enough. In particular \(|\xi|\le3\).
If \(\xi\) has degree at most five, the primitive minimal polynomial
has height at most \(L^{O(1)}\). Indeed its leading coefficient
divides that of \(f\) and all roots are bounded by \(1+L^3\).
Its value at \(u\) has absolute value at least \(q^{-5}\) since
\(f(u)\ne0\), contradicting (12) by the mean value theorem.

For degree six suppose two approximations \(u=p/q,u'=p'/q'\)
satisfy (12) with \(t_0=\log q'/\log q\ge1000\).
Set \(D=\lceil3t_0\rceil,\ R_0=\lfloor33D/100\rfloor\).
Choose a nonzero integer polynomial
\[
         P(U,V)=A_0(U)+V B_0(U),\qquad \deg_U P\le D
\]
of height at most \(L^{C D}\), with \(P(U,\xi)\) vanishing at
\(U=\xi\) to order at least \(R_0\). To justify the size bound,
equate to zero the first \(R_0\) Taylor coefficients. Reducing powers of
\(\xi\) up to \(D+1\) by its sextic equation, and clearing the
\((D+1)\)-st power of the leading coefficient, gives at most
\(6R_0\le1.98D\) integer linear equations in \(2D+2\) unknowns
with entries bounded by \(L^{C_0D}\) for an absolute \(C_0\).
Each multiplication by \(\xi\) costs a matrix of fixed size and
height at most a fixed power of \(L\) after clearing one leading
coefficient. The binomial factors cost at most \(2^D\).
Two distinct vectors of integers in \([0,L^{CD}]^{2D+2}\)
have the same image for large absolute \(C\) by pigeonhole.
Their difference suffices.

The polynomial \(W=A_0'B_0-A_0B_0'\) is nonzero. Otherwise the two
polynomials are proportional or one is zero. Then a nonzero rational
polynomial of degree at most \(D\) has each conjugate of \(\xi\)
as a root of multiplicity at least \(R_0\), which is impossible.
The same conjugates are roots of \(W\) to multiplicity at least
\(R_0-1\). If \(j\) is the order at \(u\) of \(P(U,u')\),
then \(W\) vanishes there to order at least \(j-1\) when \(j>0\).
Consequently
\[
 j\le 2D-6(R_0-1)\le D/40,\qquad R_0-j\ge 3D/10 .
\]
Here \(D\ge3000\). Let \(P_j\) denote the divided \(j\)-th derivative
in \(U\). Evaluating at the rational pair and then estimating its
Taylor expansion at \(\xi\) gives
\[
 q^{-D}(q')^{-1}\le |P_j(u,u')|
   \le L^{C'D}\bigl(q^{-(11/2)(R_0-j)}+(q')^{-11/2}\bigr).
\]
The left side is at least \(q^{-4D/3}\), the right side at most
\(2L^{C'D}q^{-1.65D}\), impossible for large \(B\) in (12).
Finally distinct approximations to the same root with increasing
denominators have \(q'\ge q^{9/2}/2\ge q^4\) by ordinary spacing.
The exclusion of a log ratio at least \(1000\) thus bounds their
number absolutely. Each ratio gives at most two primitive triples.
This proves the lemma.

## Counting

We use the elementary bound that the number of signed pairs with
\(yz\mid m x^2\), \(xyz\ne0\), is \(O_\epsilon((m x^2)^\epsilon)\).
For each prime power \(p^e\) exactly dividing the absolute value,
there are at most \((e+1)^2\) choices. For sufficiently large primes
this is at most \(p^{\epsilon e}\). For the finitely many others a
constant factor suffices. In the estimates below the exponent
\(\epsilon\) may be decreased beforehand to absorb fixed powers and
logarithms.

* For \(H<8m^{3/2}X^{1/3}\), \(|x|\ll m^{3/2}X^{1/3}\). Sum the
  elementary divisor bound over \(x\ne0\).
* For the larger heights with \(K>mH/X^{1/3}\), group \(H\) into
  dyadic ranges \([Y,2Y)\). By (4) and \(p\ne q\), for each
  \(q\le\sqrt{2mY}\) there are \(O(qX/Y^3)\) choices for \(p\).
  Since \(q\mid mg\) and \(|g|<2Y/q\), there are \(O(mY/q^2)\)
  possible \(g\). With \(x,y\) fixed there are
  \(O_\epsilon((mY^2)^\epsilon)\) choices for \(z\).
  Thus a dyadic interval costs
  \(O_\epsilon((mY)^\epsilon mX/Y^2)\), after adjusting \(\epsilon\).
  The sum starting at \(8m^{3/2}X^{1/3}\) fits (2).
* For the remaining heights use (5) and (6).
  The uniform tail lemma leaves \(O(\log(2mX))\) dyadic intervals
  and \(O(1)\) additional triples per slope, since \(K\) is polynomially
  bounded in \(m,X\). For fixed \(k,m\), distinct ratios in
  \([Y,2Y)\) have spacing at least \(1/(2mY)\).
  Thus (11) gives \(O(1+m^2 K^{3/2}X/Y^2)\) primitive triples there.
  When \(K\ge4m\), (4) improves this to \(O(1+mX/Y^2)\).
  Summing the constant terms over the slopes costs at most
  \[
     O_\epsilon\bigl((mX)^\epsilon(m^4+m^{5/2}X^{1/9})\bigr).
  \]
  Here \(m^{5/2}X^{1/9}\le m^{3/2}X^{1/3}+m^4\), by splitting at
  \(m=X^{2/9}\). For \(K<4m\) the other terms sum to
  \(O(m^2m^{5/2}X/(m^3X^{2/3}))=O(m^{3/2}X^{1/3})\).
  For \(K\ge4m\), the lower bounds
  \(H\gg mX^{1/3}\) and \(H\ge K X^{1/3}/m\) give an upper bound
  \[
     \ll m X^{1/3}\sum_{K\ge1}\min(m^{-2},m^2/K^2)
     \ll m X^{1/3}
  \]
  on the sum of the other terms, by splitting at \(K=m^2\).

This proves (2).

## Common factors and the level count

The cancellation pairs give only cube levels. Summing (2) over \(m\le M\)
bounds the primitive count by
\[
        \ll_\epsilon (MX)^\epsilon
          (M^{5/2}X^{1/3}+M^5).
\]
It suffices to take \(M\le X^{1/5}\), since otherwise (1) is trivial.
For common coordinate factors \(g\le G=(X/M^5)^{1/3}\), use this bound
with \(X/g^3\). Summing incurs at most a logarithm on the first term
and gives \(GM^5=X^{1/3}M^{10/3}\) on the second. For \(g>G\) count
all multiples of \(g^3\), costing \(O(X/G^2)=O(X^{1/3}M^{10/3})\).
Absorb logarithms in \(X^\epsilon\). This proves (1).
