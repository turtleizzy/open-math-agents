# Local reachability from every pole at a prime away from the level

Fix a noncube integer $n\ne0$ and an affine rational triple $P$ on $X_n$ with nonzero coordinate sum. Let $p>3$ be prime to $n$ and $e=v_p(D(P))>0$. Under the three marked radial group laws, some finite sequence of multiplications through affine points reaches a $p$-integral point precisely in the following cases.

* If $n$ is a cube modulo $p$, three moves suffice for every $P$. They can simultaneously clear every prime in an arbitrary finite set of this kind. [Simultaneous construction](flex_switch_approximation.md)
* If $n$ is a noncube modulo $p$, two coordinates must agree in the primitive projective boundary reduction and their affine difference must belong to $\mathbb Z_p$. These conditions suffice in at most two moves.

In the second case exactly one pair repeats. There cannot be three equal coordinates on the Fermat boundary in characteristic $p>3$. A boundary with a zero coordinate is included in the classification. Besides the three permutations of $[1:-1:0]$, at a split prime it can contain nonrational geometric flexes that become rational over the residue field.

## Near a repeated pair

Order the repeated pair first and put $\rho=v_p(A-B)$ in primitive coordinates $P=(A,B,C)/D(P)$. Allow $\rho=\infty$ if $x=y$. Here all three boundary coordinates are nonzero, $A+B$ and $C$ are units, and the other two radial planes have good reduction. The affine difference is integral exactly when $\rho\ge e$.

On the other plane $E_x(P)$ consider the lift $T$ of the nonidentity boundary reduction of $P$. In the chart $X=1$, all spatial projective coordinates differ from those at $T$ by $O(W^3)$ with $W=1/x$ of depth $e$. Indeed the direction is determined by the radial linear equation and a simple root of the binary cubic equated to $nW^3$. Let $\rho_0$ be the valuation of the difference of the first two spatial coordinates at $T$, normalized by $X=1$. It is finite. Exact equality there would give $Z^3=-2$ and the rational slope $x/(y+z)=1/(1+\sqrt[3]{-2})$, contrary to the irrationality of a cube root of $-2$ over $\mathbb Q$. If $\rho\ge e$ the order-three agreement gives $\rho_0\ge e$.

Choose $b\equiv1\bmod3$ with $v_p(b)=\rho_0-e$. Then $[b]P$ stays near $T$ and has denominator exponent $e'=\rho_0$. Its direction agrees with $T$ modulo $p^{3e'}$, so its repeated-coordinate difference in primitive coordinates has exact valuation $\rho_0=e'$. On the new plane $E_z$ the good twist has $s=v_p(J^3+4I^3)=2e'$, with $J$ a unit. The normalized abscissa $X$ has valuation $e'/3$ at a nonidentity boundary point of order three. Tripling moves this point into the formal group at depth $e'/3=s/6$, exactly the integral annulus given by the inverse formulas. This proves sufficiency. A finite set of such primes with the same repeated coordinate labels is handled in the same two moves by CRT on $b$. [Good twist and local integral region](radial_smooth_descent.md)

## When the affine difference has a pole

Suppose $0<\rho<e$ and $n$ is a noncube modulo $p$. On a good one of the other two planes, a multiplier prime to 3 takes the reduction to the old boundary lift or its negative, which interchanges the two undistinguished coordinates. Its denominator exponent $e'$ is at least $e$. The projective direction stays equal, up to the interchange, modulo $p^{3e}$ by the simple-root equation above. The value $\rho$ and the inequality $\rho<e'$ persist. A multiplier divisible by three reaches one of the three rational flexes.

On the plane aligned with the repeated pair, $s=2\rho$ by the cubic identity and $2\rho<3e$. On the good twist the normalized point has $v_p(X)=e-2\rho/3=\delta>\rho/3$ and $v_p(Y)=0$. It is in the disk around a nonidentity boundary point of order three, with formal distance of valuation $\delta$. Multiplication cannot decrease that valuation, by the integral formal multiplication series. For an index prime to three the point stays near a nonidentity boundary point, with new depth $\delta'\ge\delta$. The inverse formulas give $e'=2\rho/3+\delta'\ge e$ and the primitive repeated-pair difference still has valuation $\rho$. For an index divisible by three one obtains a formal point; if it is affine the inverse formulas give
$$
 v_p(x+y)=2\delta'-2\rho/3>0,\qquad
 v_p(x-y)=\rho/3-\delta'<0 .
$$
Its pole reduces to the rational flex $O_z$. If a point on any of these operations is actually at infinity it cannot be an affine intermediate. [Inverse coordinate formulas](radial_smooth_descent.md)

A pole at one of the three rational flexes remains in their union under all subsequent moves when $n$ is a noncube modulo $p$. At a boundary point with all coordinates distinct and nonzero total, including a newly split geometric flex with one zero coordinate, every marked plane has good reduction: no pair sum vanishes, and the complementary difference is a unit. Its boundary stays in the same permutation orbit until a three-divisible multiplier takes it to a rational flex. This proves necessity in all cases. [Rational-flex trap and permutation calculation](three_flex_switch_local_descent.md)
