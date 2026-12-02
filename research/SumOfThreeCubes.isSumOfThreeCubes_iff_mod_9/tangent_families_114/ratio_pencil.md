# The fixed-center pencil has no rational genus-zero member

Fix the denominator-two point $P=(55956937,-14232281,-55648340,2)$ on $C(X)=X_0^3+X_1^3+X_2^3-114X_3^3=0$. Let $B(X)=\sum_{i<3}P_i X_i^2-114P_3 X_3^2$ and $A(X)=\sum_{i<3}P_i^2X_i-114P_3^2 X_3$. A rational linear form $L$ with $L(P)=2$ gives the ratio rule $B(X)=L(X)A(X)$. Writing $X=Y+\lambda P$, where $L(Y)=0$, gives $B(Y)=0$ and $3\lambda^2A(Y)=-C(Y)$.

If the plane conic $\Gamma=\{B(Y)=L(Y)=0\}$ is smooth, the resulting double cover has positive geometric genus. If the conic is singular, its real points consist of its vertex, since $B$ has signature $(1,3)$. This excludes a rational parametrization by a freely varying conic parameter for every rational $L$ with $L(P)=2$.

## The genus-zero condition

The two lines in $\{A=B=0\}$ over the algebraic closure pass through $P$. Neither lies on the smooth cubic surface $C=0$. Indeed, each of the 27 lines on a diagonal cubic pairs two coordinates in each of two linear equations. Each pairing includes a pair from the first three coordinates, and $P_i^3+P_j^3\ne0$ for every such pair. On either line, expanding $C(P+t h)$ leaves only the cubic term in $t$. Thus each line meets $C=0$ only at $P$.

The plane $L=0$ misses $P$. It cuts the two lines at two distinct points of $\Gamma$. They are simple zeros of $A$ and $C$ is nonzero there. For the double cover $w^2=-3A C$ on $\Gamma$, these give two branch points. Riemann–Hurwitz shows that genus zero requires all six zeros of $C|_\Gamma$, counted with multiplicity, to be even.

## The quartic and its divisor class

Write a direction from $P$ as $h=(x,y,z,0)$ and put $a=A(h), b=B(h), c=C(h)$. Projecting $\{B=C=0\}$ from $P$ gives the plane quartic $D$ with equation $3b^2-4ac=0$. Its inverse map is given by the four quadratic forms $bP-2ah$. The reduction of this quartic at 23 is smooth by the three affine-chart checks in the accompanying script. Hence $D$ is also smooth over the rationals.

The line $a=0$ cuts out twice the degree-two divisor $\theta$ defined by $a=b=0$, so the canonical class is $K_D=2\theta$. At either point of $\theta$, the function $b$ has a simple zero, $a$ has a double zero, and $c$ is a unit. The inverse map has simple base divisor $\theta$. Thus the plane section $L=0$ on the normalization of $\{B=C=0\}$ has class $2K_D-\theta=3\theta$. Away from $P$, the projection and inverse are regular inverses. Intersection multiplicity with the plane there equals the multiplicity of $C|_\Gamma$.

If those multiplicities are all even, their halves form a rational divisor $E$ on $D$ with $2E\sim3\theta$. In particular $\theta\sim2(E-\theta)$. Good reduction would yield the same divisibility in the Picard group of the quartic over $\mathbf F_{23}$. One can specialize by closing the divisors on the smooth proper model over $\mathbf Z_{23}$. A vertical divisor is a multiple of the whole special fiber, which is principal.

## Evaluation at 23

The reduced forms are $a=3x+16y+z, b=7x^2+4y^2-z^2, c=x^3+y^3+z^3$. On the line $\ell_1=x-3y-3z=0$, the quartic becomes $-5(y^2+6yz+11z^2)^2$. On $\ell_2=x-y+z=0$, it becomes $4(y^2+7yz-2z^2)^2$. Hence the divisor of $u=\ell_1/\ell_2$ is even.

For a rational divisor $Z$ disjoint from the zeros and poles of $u$, let $u(Z)$ be the product of the residue-field norms, with the divisor multiplicities as exponents. Its square class depends only on the divisor class. Indeed, Weil reciprocity gives $u(\operatorname{div}f)=f(\operatorname{div}u)$, a square, when the supports are disjoint. Moving divisors away from the support gives the statement for linear equivalence. Any class twice a rational divisor class must therefore evaluate to a square.

On $\theta$, set $y=1$, $z=-3x-16$. The coordinate algebra is defined by $-2x^2-4x+1=0$. The norms of $\ell_1$ and $\ell_2$ in this degree-two algebra are 17 and 12. Hence $u(\theta)=11\pmod{23}$, a nonsquare. This contradicts the necessary divisibility of $\theta$.

Running `python3 ratio_pencil.py` with SymPy verifies the finite-field identities, geometric smoothness and norm calculations. The proof uses Weil reciprocity and the plane-quartic divisor calculation in addition to these checks. The integer target 114 and the rational points on the positive-genus members remain unresolved.
