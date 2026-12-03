# Denominator growth for fixed combinations on the rank-two planes

Let $D(P)$ be the least positive common denominator of an affine rational triple. For each admissible nonzero noncube $n$, one can choose a prime-denominator point $T$ on $x^3+y^3+z^3=n$ and the tangent pencil at its cyclic permutation as in the rank-two construction, with the following additional property. Write $B(t)$ for the tangent companion, $C(t)$ for the third point on $TB(t)$, and $E_t$ for the plane cubic through the affine origin and this line. Give $E_t$ origin $T$. Denote its hyperplane class by $\mathcal H$, and put $W=\mathcal H-3[T]$, $R=[B]-[T]$. For each fixed pair of integers $a,b$ apart from $(0,0),(0,1)$, the affine point with class $P_{a,b}=[T]+aW+bR$ satisfies

$$
 \frac{D(P_{a,b}(t))}{D(B(t))}\longrightarrow\infty
 \qquad\text{as the height of the rational parameter }t\text{ tends to infinity}.
$$

Smooth affine specializations are understood. The two exceptional pairs give exactly $T$ and $B$. The conclusion holds in every real direction, including sequences of rational parameters approaching a pole. The threshold may depend on the pair and on the chosen pencil. A finite list of combinations therefore cannot repeatedly decrease the moving prime denominator in this family. Changing the pencil or allowing unbounded coefficients changes the problem. [Original family](coprime_rank_two_planes.md) · [Simultaneous deletion of old primes](rank_two_simultaneous_denominator_deletion.md)

## Degree of a section

Use a source $T$ for which the six simple tangent values of the radial pencil pull back to 18 distinct points on the tangent parameter line. This requirement and the additional conditions below define a nonempty open set. An explicit witness is given below. The blown-up radial pencil has three exceptional sections, $O,U,V$, lying over $T,\zeta T,\zeta^2T$. All six singular geometric fibers are irreducible cuspidal cubics. After the degree-three base change the singular fibers are still irreducible of type II. The Euler characteristic of the elliptic surface is three, from the 18 minimal discriminant valuations of two. Write $f$ for the class of one fiber upstairs. The pullback of the hyperplane class from the cubic surface is $3f+O+U+V$, since the original plane pencil had exactly those three simple basepoints.

In the Shioda pairing, two sections $A,A'$ have intersection number $\|A-A'\|^2/2-3$. The three exceptional sections are disjoint. The tangent plane parametrizing $B$ misses all three basepoints. For a rational $T$ it suffices to exclude $T$ itself, because the tangent-plane equation evaluated at the other two differs by a nonreal cube root on its nonzero right side. Thus $R$ is also disjoint from these sections. With $O$ as origin one has $W=U+V$. The intersection formula gives $\|W\|^2=18, \langle W,R\rangle=6, \|R\|^2=6$. Intersecting with $3f+O+U+V$ gives the projective degree of $P_{a,b}$ as a map from the parameter line to the original cubic surface,

$$
 d(a,b)=27a^2+18ab+9b^2-18a-6b=3\bigl((3a+b-1)^2+2b^2-1\bigr).
$$

The only degrees at most nine are zero for $T$, three for $B$, six for $C$ at $(1,-1)$, and nine for the tangent residual at $T$ at $(1,0)$. [Shioda's pairing, Theorem 8.6](https://doi.org/10.14992/00009994) · [Earlier height calculation with ramified base change](three_pole_trisection_heights.md) · [Lean integer calculation](RadialRankTwoPoleBound.lean)

## A bound of three on every pole multiplicity

The binary-cubic Hessian map $\Phi$ takes each radial fiber to a Mordell curve, has degree three, and sends exactly the three boundary flexes to the identity. Use the model $Y^2=4X^3+\beta(t)$, with $X$ the normalized Hessian and $Y$ twice the completed-square ordinate. Here $\beta=n^2\delta$, where $\delta$ is the normalized discriminant. The radial plane has a basis consisting of the fixed numerator direction $T$ and a vector of homogeneous cubics in $t$. Thus $\beta$ is a section of $\mathcal O(18)$. Choose infinity off its zeros. [Binary-cubic cover and formulas](radial_plane_composition.md)

On the smooth completion of $s^6=\beta(t)$, use $x=X/s^2, y=Y/s^3$ to identify the quotient with the constant curve $y^2=4x^3+1$. For any marked point $A$, the pullback of the invariant differential $dx/y$ is

$$
 \frac{L_A(t)}{3s^5}\,dt,qquad
 L_A=\frac{3\beta X_A'-\beta'X_A}{Y_A}.
$$

This expression extends across zeros of $Y_A$ by regularity of the differential. The curve map extends across the complete smooth parameter cover. At a simple root of $\beta$, the differential $dt/s^5$ is a unit in the local parameter $s$. At infinity its order is 13, since $s$ has a pole of order three and $dt$ a pole of order two there. Consequently $L_A$ is a polynomial of degree at most 13. For $P_{a,b}$ its numerator is $(1-3a-b)L_T+bL_B$. Indeed the three images of collinear points sum to zero using a boundary flex as origin, the image difference of the tangent residual and $T$ is $-3\Phi(T)$, and invariant differentials add under the group law.

Our choice of $T$ ensures that $L_T,L_B$, viewed as binary forms of degree 13, have no common root and their ratio is simply ramified. In particular every nonzero linear combination has zeros of multiplicity at most two. The coefficient pair $(1-3a-b,b)$ is always nonzero. At a smooth fiber, a section meeting the boundary has a pole of order $e$ precisely when its quotient map to the constant curve has ramification index $e$ there. This follows from the Hessian being a unit at a simple binary root and the double pole of $x$ at the identity. Thus $e-1$ is the order of the differential and $e\le3$.

At a simple zero of $\beta$ the surface is regular and a section meets a smooth point of the cuspidal fiber. At the cusp the base uniformizer belongs to the square of the maximal ideal, excluding a section there. The only smooth boundary point is the simple binary root. If the original fourth coordinate vanishes to order $e$ at this point, $X$ has pole order $2e$ in $t$. After the sixth-root base change $x=X/s^2$ has pole order $12e+2$. The map to the constant curve has ramification index $6e+1$, and the differential order is $6e$. The displayed formula also makes this order $6\operatorname{ord}_t L_{P_{a,b}}$. Hence $e\le2$ at these fibers. The same smooth-fiber argument at infinity uses the homogeneous length-13 form associated to $L_A$.

## A finite witness for all the open conditions

Take $T=(1,2,3)$, level 36, and tangent center $S=(2,3,1)$. Set $v=(9t+1,-4t,-4)$, $f=F(v)$, and $g=\sum S_i v_i^2$. The companion has homogeneous numerators $b_i=S_i f-3gv_i$ and fourth coordinate $f$. Write $h=b_y-2b_x, k=b_z-3b_x$. The radial plane is parametrized by $(u,2u+hv,3u+kv)$, where $v$ in this plane formula is the second scalar coordinate. The two marks have plane coordinates $(1,0,1)$ and $(b_x,1,f)$. The coefficients of its binary cubic in the convention $A,3B,3C,D$ are $36,3(4h+9k),3(2h^2+3k^2),h^3+k^3$.

The Lean certificate reduces this chart at 67. It verifies Bézout identities for $\beta,\beta'$, for $L_T,L_B$, for the Wronskian and its derivative, and for each of the fourth coordinates of $C$ and of the tangent residual at $T$ with its derivative. Their respective degrees are $18,13,13,24,6,9$ for $\beta,L_T,L_B,\operatorname{Wr},D_C,D_W$. The leading entries in these degrees are $8,21,30,43,12,31\pmod{67}$. Thus no zero at infinity is missed in the homogeneous tests. The Wronskian has the full degree $2\cdot13-2$ and simple roots, so all ramification indices of $L_T/L_B$ are at most two in characteristic zero. The modulus validates nonvanishing over the rationals as well. For the differential quotients, the cleared divisors $Y_A$ are nonzero modulo 67, so the polynomial quotient is 67-integral by the Gauss valuation. The scalar parametrization and differential identities are in the same file. [Lean certificate](RadialRankTwoPoleBound.lean)

Nonvanishing of these finitely many coefficients and resultants is open in the source and its cycled tangent center. A common scaling of their affine coordinates transports the geometric properties from level 36 to every nonzero level over an algebraic closure. The generic prime-marking construction on each admissible level can avoid the proper closed complement while retaining its required local conditions. The nonzero discriminant of the pulled-back degree-18 form also ensures that the cubic map to the radial pencil has no ramification at its six singular values. [Choice of a generic prime marking](marked_positive_rank_ruling.md) · [Tangent companions](cycled_tangent_old_denominators.md)

## Rational specializations

For a fixed section, represent its map to the cubic surface by four homogeneous integral polynomials of degree $d$ without a common geometric zero. Their values at a primitive input pair have bounded common divisor by the two affine Bézout identities. Consequently the exact common denominator is comparable to the absolute value of the fourth polynomial. For height $H$ of the primitive pair and maximum geometric pole multiplicity $m$, this value at nonzero specializations is $\gg_{P,\epsilon} H^{d-2m-\epsilon}$. Away from its real roots the bound is $\gg H^d$. Near each irrational real root apply Roth's theorem to that factor and bound the other normalized factors away from zero. At a rational root the primitive determinant bound gives an exponent loss of only its multiplicity. [Roth's approximation theorem](https://doi.org/10.1112/S0025579300000644) · [Binary-form specialization argument](tangent_transverse_cubic.md)

The companion $B$ has denominator $O(H^3)$. For each of $C$ and the tangent residual the fourth polynomial is squarefree, giving a lower bound $H^{4-\epsilon}$ and $H^{7-\epsilon}$, respectively, up to a fixed positive factor. For all other fixed combinations apart from $T,B$, use $d\ge12$ and $m\le3$. This proves the claimed ratio limit. New denominator primes can therefore be removed simultaneously while the full denominator grows on these fixed pencils. A strict descent still requires another mechanism. The intersection, differential and approximation arguments are on paper.
