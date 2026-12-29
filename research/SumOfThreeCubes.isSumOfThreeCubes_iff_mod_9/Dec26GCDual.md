# Doubling the three points on a boundary line

Write $F(X)=x^3+y^3+z^3$ and give the smooth projective cubic $F=0$ its rational flex $(1:-1:0)$ as origin. Take a rational covector $R=(r,s,t)$ and abbreviate
$$
 S=F(R),\quad M=S^3-54(rst)^3,\quad
 R'_i=r_i(3r_i^3-2S),\quad B_{ij}=\delta_{ij}(S-6r_i^3)+3r_i r_j^2.
$$
Here $r_1,r_2,r_3=r,s,t$, respectively. A matrix identity provides maps between the levels of $F$. Its second factor leads to a construction on total planes with [exact simultaneous cancellation](Dec26GCTotal.md).

## Two branches of a transfer

For $u=rx,v=sy,w=tz$, put
$$
 H_R(X)=S(u^2+v^2+w^2-2uv-2vw-2wu)+6(r^3vw+s^3wu+t^3uv).
$$
Then
$$
  F(B^\top X)-M F(X)=-9 (R'\cdot X) H_R(X).                \tag{1}
$$
This is [a polynomial identity in Lean](Dec26GCDual.lean). In particular if $R,X$ are integral and either factor vanishes, the transfer multiplies the level by $M$ with no denominator. We have $BR=-2R'$, $\det B=-2M$. When $M\ne0$ the transpose induces a linear isomorphism between the two planes $R'\cdot X=0$ and $R\cdot X=0$, carrying the cubic form on the first to $M$ times itself in the sense of (1). In the reverse direction $-\operatorname{adj}(B)^\top/2$ multiplies levels by $M^2$ on the second plane. At every prime where two is a noncube modulo the prime, $v_p(M)$ is divisible by three. This follows immediately from $M=S^3-2(3rst)^3$ by separating the initial terms. Thus composing such homogeneous transfers starting at level one, even with rational cube rescalings, cannot reach 114 by the test at 19.

## Interpretation on the dual plane

Suppose the line $R$ in the projective plane meets $F=0$ at three distinct geometric points $P_i$, and $M\ne0$. The three images $[-2]P_i$ form the intersection with $R'$. Indeed the third intersection of the boundary tangent at $(x:y:z)$ has coordinates
$$
             (x(y^3-z^3): y(z^3-x^3): z(x^3-y^3)).
$$
The three components do not vanish simultaneously on $F=0$. Substitution in $R'$ gives zero on $F=R\cdot X=0$. The [symbolic check](Dec26GCDual.py) treats the generic line by eliminating $z$ and taking a polynomial remainder. The result extends to all lines by the incidence variety, a projective line bundle over the smooth boundary. The matrix $B^\top$ takes each $[-2]P_i$ back to $P_i$ projectively. To see this directly, vary the covector by $\delta R$ preserving $P_i$. The image covector continues to contain $[-2]P_i$. Differentiating gives $B^\top[-2]P_i$ proportional to $P_i$ since the Jacobian matrix of $R'$ is $-2B$. This also proves distinctness. As a check, for $D(R)=2\sum r_i^6-S^2$ the replay gives $D(R')=M^2D(R)$.

Consequently a binary cubic embedded in $F$ by a linear triple with image plane $R$ can be embedded with exactly the same scalar on $R'$ and this prescribed boundary correspondence if and only if $M$ is a rational cube. In fact three distinct marked points determine the projective isomorphism of the two lines. Hence the linear map is determined up to scalar, and the scalar changes the multiplier by a cube.

There is a short classification. If $rst=0$ the multiplier is already a cube. Otherwise writing $M=m^3$ gives
$$
           S^3+(-m)^3=2(3rst)^3.
$$
The only rational points with $a^3+b^3=2$ have $a=b=1$. Thus $S=3rst$. Equivalently $r+s+t=0$ or $r=s=t$ by the factorization of $S-3rst$. Conversely either equality gives $M=(-S)^3$. This explains why the natural equal-scalar construction lands on the pencil containing $(1:1:1)$ or on the equal-coefficient line when all spatial coefficients are nonzero.

For completeness the two-cube fact follows by an elementary two-isogeny descent. The coordinates $U=24/(a+b)$, $V=72(a-b)/(a+b)$ give $V^2=U^3-1728$. Set $X=(U-12)/4$, $Y=V/8$, obtaining $Y^2=X^3+9X^2+27X$. The isogenous curve has coefficients $-18,-27$ in place of $9,27$. For the first equation the descent classes are $1,3$, since the quadratic factor is positive and the classes divide 27 up to squares. For the second, $1,-3$ occur and the only other coset would give the class $-1$, requiring
$$
              W^2=-a_0^4-18a_0^2b_0^2+27b_0^4
$$
for coprime integers $a_0,b_0$. Reduction modulo three forces $3\mid a_0$, and then the right side has valuation three. Hence the rank is zero by the usual [two-isogeny rank formula](https://www.imsc.res.in/~anupdixit/rankproblem.pdf). Reduction at five has six points, and there is no rational three-torsion since its division polynomial on the original short model is $3U(U^3-6912)$. The only nonzero torsion is the point $U=12,V=0$, proving the assertion.

## A second route preserving the total

When $t=-r-s$ and $rst\ne0$ put $L=B^\top/(-S)$. Then $L$ preserves the total $U=x+y+z$. In addition to the linear branch of (1), it preserves $F(X)$ on the conic
$$
    H_R(X)/S = r^2x^2+s^2y^2+(r+s)^2z^2+
                     2(r^2+rs+s^2)(xy+yz+zx)=0.
$$
At fixed $X$, the discriminant of this binary quadratic in $r,s$ is
$$
           -8U(x+y)(y+z)(z+x)=\frac83 U(F(X)-U^3).
$$
All these equalities are [verified in Lean](Dec26GCDual.lean). For a nonzero total $U$ a rational root requires the existence of $h\in\mathbb Q$ with $F(X)=U^3+6Uh^2$. Conversely that condition forces a rational projective root of the quadratic, possibly a degenerate direction $rst=0$. The same condition provides the explicit mark $(-U,U+h,U-h)$ on the total plane. The [construction using this mark](Dec26GCTotal.md) does not require either root of the quadratic to be nondegenerate. The linear and quadratic branches do not give a universal representation for prescribed $n$.
