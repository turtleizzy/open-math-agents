# A reciprocal pair sum of degree at most three

Let $v=v_3$ and suppose $v(n)=1$. On the surface
$$
                         x^3+y^3+z^3=n
$$
consider a rational curve parametrized over $\mathbb Q_3$ with the following three functions polynomial in the parameter $t$:
$$
                  M=x+y+z,\qquad z,\qquad J=1/(y+z).
$$
If $1\le\deg J\le3$, **there is no parameter in $\mathbb Q_3$ at which all three coordinates are integral.** This includes every rational curve of this form over $\mathbb Q$ and every integer level divisible by three just once. It leaves open the existence of isolated triples, higher degrees and other pole patterns.

The polynomial hypothesis on $M,z$ permits poles of $x,y$ above the zeros of $J$. At these poles their sum is still regular. The [earlier result for at most two poles](Dec26GCPower.md) need not apply, since there may be three finite poles and one at infinity.

## A global degree bound

Set $a=Jx=JM-1,\ c=Jz,\ b=1-c,\ D=b-c,\ L=a+1$. These are polynomials and
$$
 a^3+b^3+c^3=nJ^3,\qquad 4a^3+3D^2=F=4nJ^3-1,\qquad
             J^3\mid a+b,\qquad J\mid L .
$$
For the cubic divisibility, $a^2-ab+b^2$ reduces to $3$ modulo $J$. Thus it is coprime to $J$ and we can cancel it from $a^3+b^3=J^3(n-z^3)$.

Write $l=\deg J>0$. Over any characteristic-zero field with $n\ne0$, all of $a,b,c,D$ have degree strictly below $9l$. If $\deg a\le l$, the equation gives $2\deg D\le3l$ immediately. Otherwise $2\deg D=3\deg a$ and for $W=3a'D-2aD'$,
$$
                    3WD=3Fa'-aF'.
$$
If this vanishes, $(a^3)'F=a^3 F'$ and comparison of leading coefficients gives $3\deg a=\deg F$, impossible. Consequently $\deg W+\deg D\le3l+\deg a-1$, or $\deg D+3\deg W\le9l-3$.

[Lean checks the cubic divisibility and the degree bounds](Dec27CurveDegree.lean). The local argument below is on paper.

## The first tie

Translate the integral parameter to zero. All three affine coordinates there are units with the same residue by considering cubes modulo nine. Hence $J(0)$ is a unit, $a(0),b(0),c(0)$ all reduce to $-1$, and $D(0)$ and $L(0)$ reduce to zero.

Use the Gauss valuation $v_r(f)=\min_i(v(f_i)+ri)$ on polynomials $f=\sum_i f_i t^i$. A fact from the [norm argument](Dec26GCPower.md#norms-at-arbitrary-weights) is that for $a,b,c$ and their integral linear combinations, terms of exponent prime to three have weight at least $\min(v_r(a),v_r(b),v_r(c))+1$. In brief, each pair sum is a scalar times a polynomial norm from $\mathbb Q_3(\sqrt[3]n)$. At an irreducible factor the residue field contains a cube root of $n$ or the multiplicity is divisible by three. There is no common zero of $a,b,c$ since $b+c=1$. In a norm of $f_0+\theta f_1+\theta^2 f_2$ with $\theta^3=n$, the conjugates all have the same Gauss valuation since $v(\theta)=1/3$ precludes coefficient cancellation. The norm expansion has an extra factor of three on every mixed term and all other terms have exponent divisible by three. Taking half-sums gives the fact for the individual coordinates.

Decrease $r$ from large positive values until a nonconstant term of $a,b,c$ first has weight zero. Such a term exists since $J$ varies. Both $a+b$ and $(a+b)/J^3$ have unit constants. The former has weight zero. Since neither $J$ nor the quotient can have positive weight, both have weight zero too. Put $k=n/3$. The identity
$$
             (4/3)L^3-4L^2+4L-1+D^2=4kJ^3                         \tag{1}
$$
shows $v_r(L)\ge1/3$. Thus $D$ has nonconstant initial form $D_0$. If $v_r(L)>1/3$, reduction gives
$$
                  (D_0-1)(D_0+1)=4\bar k J_0^3,\qquad J_0^3\mid D_0-1,
$$
where the divisibility follows from $2(a+b)=2L+D-1$. This would make $D_0+1$ constant. Hence $v_r(L)=1/3$.

Write $r=A/B$ in lowest terms with $B>0$. A term of $L$ of weight $1/3$ must have exponent divisible by three, by the norm bound. It follows that $9\mid B$. All exponents in $D_0$ are multiples of $B$ and $\deg D<27$, so $B=9$ or $18$. In particular $J_0$ is constant.

For precision, substitute $t=\pi^A u$, $\pi^B=3$. Subscripts denote coefficients of $\pi^i$ after reduction modulo $3$, working in $\mathbb F_3[\pi]/(\pi^B)$. At index $i$ only exponents $s$ of $u$ with $As\equiv i\bmod B$ occur before dividing out any power of $\pi$. Put $m=B/3$ and $H=L/\pi^m$. Up through index $m$, $D$ and $H$ have only indices divisible by three, using the norm bound for $D,L$. The exact equation becomes
$$
           4H^3-4\pi^{2m}H^2+4\pi^m H-1+D^2=4kJ^3.              \tag{2}
$$
At index zero $D_0^2=-4H_0^3$ by comparing constants. Each exponent of $H_0$ has the same nonzero residue modulo $B$ since $As\equiv m\bmod B$. Thus $D_0$ is a monomial. Indeed for $B=18$ the only possible exponent is 18, and for $B=9$ the simultaneous presence of 9 and 18 would give a cross term at 27, impossible in $H_0^3$. Consequently $d=\deg D_0$ is 9 or 18 and $H_0$ is a monomial of degree $2d/3$.

If $B=18$, comparing index three gives $2D_0D_3=4\bar k J_1^3$. As $\deg J\le3$, this forces both sides zero. Index six now gives $2D_0D_6+4H_0=4\bar k J_2^3$. The term of degree twelve cannot cancel.

If $B=9$, index three gives $2D_0D_3+4H_0=4\bar k J_1^3$. The exponent three cannot occur in $J_1$ by the residue condition. Hence $\deg J_1\le2$, forcing $D_3=0$, $d=9$, $J_1$ a nonzero monomial of degree two and $A\equiv5\bmod9$.

## The next weight

Take $r'=r-1/18$. Then $v_{r'}(J)=0$ and its initial polynomial has the form $1+\lambda u^2$ up to a nonzero constant, with $\lambda\ne0$. Indeed exponent one has index five, exponent three has index six, and exponent two has weight $1/9$ at $r$.

At $r'$, $D$ has weight exactly $-1/2$, attained by exponent nine and possibly 21. To see this, terms of exponent prime to three still have weight at least $1-26/18>-1/2$. For exponents divisible by three use $D_0$ supported at nine, $D_3=0$ and the fact that index six only permits exponents $3,12,21$. The nine term gives the claimed weight and only the 21 term can tie.

By (1) we must have $v_{r'}(L)=0$: at a negative weight the cubic term would strictly dominate, and at a positive weight $D^2$ would strictly dominate. Denote the initial polynomials for $L,\sqrt 3\,D,J$ now by $L_*,D_*,J_*$. Clearing (1) by three and reducing gives
$$
                  4L_*^3+D_*^2=0,\qquad J_*\mid L_* .
$$
The minimum numerator weight is $-1/2$, so the norm bound forces all exponents of $L_*$ to be divisible by three. A term at 21 in $D_*$ would force $\deg L_*=14$, impossible. Thus $D_*$ is a monomial, forcing $L_*$ a monomial as well. This contradicts divisibility by the nonconstant polynomial $J_*$ with nonzero constant term.
