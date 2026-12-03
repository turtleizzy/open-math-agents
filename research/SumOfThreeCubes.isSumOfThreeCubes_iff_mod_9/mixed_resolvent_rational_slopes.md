# Integral endpoints from a rational chord slope

Allow the three roots of the mixed resolvent to be rational. A prescribed integral endpoint $(X,Y,Z)$ is reached by the residual formula in this ordering precisely when

$$
(X-Y)b^3+3Za b^2+3(X+Y)a^3=0
$$

for coprime integers $a,b$ with $b>0$. This concerns the residual formula, including its degenerate specializations. To have an ordinary chord one also checks that its two companion points exist, are distinct from the endpoint, and the line has degree three. The slope is $t=a/b$. Set $r=X+Y$, $m=Z+3rt^2$ and $u=(r-mt)/2$. The inverse equation gives

$$
X=u-mt+3rt^3,\qquad Y=u+2mt-3rt^3,\qquad Z=m-3rt^2 .
$$

In particular $X^3+Y^3+Z^3=f(m,u,t)$. Every integral endpoint has an **integer** mixed coordinate $m$, even though $u,t$ and the three roots can have denominators. [Inverse, integral lattice and cube identities](MixedResolventRationalSlopes.lean)

## The integral lattice and an exhaustive finite test

There are integers $R,H$ such that

$$
X+Y=b^2R,\qquad X-Y=-aH,\qquad 3(Z+Ra^2)=bH.
$$

These three equations are also sufficient. To see the divisibility at three, the inverse equation first gives $3(X+Y)=b^2\rho$ and $\rho a^2+3Z=bH$ by coprimality. If $3\nmid b$, its first equation forces $3\mid\rho$. If $3\mid b$, its second equation and $3\nmid a$ give the same conclusion. Take $R=\rho/3$. In particular $b^2\mid n-Z^3$, and $m=Z+3Ra^2$. If $n\equiv\pm3\bmod9$, the three integral cubes have the same nonzero residue modulo nine, so $3\nmid b$ and $H=3L$ for an integer $L$. In that case the lattice reads

$$
X=(b^2R-3aL)/2,\quad Y=(b^2R+3aL)/2,\quad Z=bL-Ra^2,\quad m=bL+2Ra^2.
$$

The parity of the first two numerators is the only remaining integrality condition in these variables. On every level, $9\mid n$ implies $27\mid n$ for a rational-slope endpoint. In the chart with $3\nmid b$ one has $X\equiv Y\bmod3$, so $9\mid n$ forces all coordinates divisible by three. In the other chart $9\mid X+Y$, and $27\mid X^3+Y^3$; then $9\mid n$ forces $3\mid Z$. [Lean proof of the exclusion](MixedResolventRationalSlopes.lean)

For any prescribed integers $(n,m)$ with $mD\ne0$, $D=n-m^3$, the lattice gives the exact identity

$$
4D=R(b^3R-3ma)(b^3R+3ma).
$$

Enumerate all signed divisors $R\mid4D$. For each ordered factorization $UV=4D/R$, test that $(U+V)/(2R)=b^3$ is a positive integer cube and $(V-U)/(6m)=a$ is an integer coprime to $b$. Recover $Z=m-3Ra^2$ and $X-Y=-3a(m-2Ra^2)/b$. Check this difference is integral and has the parity of $b^2R$. This algorithm enumerates **all rational slopes**, however large their numerator, denominator or endpoint may be. Swapping $X,Y$ changes the sign of $a$, so the program returns one ordering for each such pair. It reconstructs the two rational inputs from $r=b^2R$, $s=(-r+3ma/b)/2$, $w=(-r-3ma/b)/2$ and verifies their actual third intersection exactly. [Exact finite search](mixed_rational_slope.py) · [Companion formulas](mixed_slice_resolvent_chord.md)

## Two hard squarefree examples

At $n=1329=3\cdot443$ the slope $1/5$ sends the following marks to $(17,8,-16)$.

$$
P=(295723/20165,145027/20165,-13),\qquad
Q=(-9257/2225,1507/2225,4979/445).
$$

Here the reduced denominators have gcd five. The starting residual $3526=2\cdot41\cdot43$ has no integral pair of cubes. The inert prime $41$ would divide the pair sum, whose absolute value is at most $\sqrt[3]{4\cdot3526}<41$. No permutation of the exhibited endpoint has an integer inverse slope. For the displayed ordering its inverse equation factors as $3(5t-1)(5t^2+t-3)=0$, and the quadratic has nonsquare discriminant 61. The other two choices of third coordinate have no projective root modulo 19 and 5 respectively. The same starting coordinate also admits a different endpoint of integer slope one. [Lean point and congruence checks](MixedResolventRationalSlopes.lean)

At $n=2571=3\cdot857$ and $m=-7$, the full rational-slope search gives only $t=3/5$ up to exchanging the output pair. The chord through

$$
P=(301699/21185,62551/21185,-7),\qquad
Q=(4919/5725,64706/5725,11914/1145)
$$

ends at $(35,-10,-34)$. In this example **every integer slope on the entire prescribed slice fails**. The residual $2914=2\cdot31\cdot47$ admits no three integral factors of sum zero, by its finite signed divisor table. The kernel checks this exclusion and the incidence and level of the three displayed points. The initial Fermat pair has no integral alternative either, since $47\equiv2\bmod3$ and $47^3>4\cdot2914$. [Lean checks](MixedResolventRationalSlopes.lean) · [Exhaustive slope search](mixed_rational_slope.py)

## Prescribing a common factor of the input denominators

Let $b>1$ belong to the progression $5\bmod(18\cdot5\cdot7\cdot19)$. For each such **fixed** $b$, there are $\gg_b X^{2/3}$ distinct positive squarefree levels up to $X$ in each hard residue class, with a chord of slope $1/b$. The exhibited endpoint has no integer slope in any ordering, its two reduced input denominators grow and have gcd exactly $b$, and the original integer-coordinate slice has no integral pair. The result counts endpoints with these additional conditions. Other integer triples at the same level can have different slopes.

Set $a=1$ in the hard lattice, and take $(R,L)\equiv\pm(1,-3)$ modulo a fixed multiple of $18\cdot5\cdot7\cdot19b$. Since $b\equiv5$ modulo 18 the two signs give the two hard level classes; the formulas with division by two only require the parameters and $b$ modulo 18 to fix the coordinates modulo nine. The target is odd on this lattice. The inverse form in the displayed ordering factors as $3(bt-1)(bRt^2+Rt+L)$. Modulo 7 the last factor has no projective root on these classes. For the other orderings the two tests at 19 and 5 in the first example persist. Thus the rational inverse slope for this point is unique up to the sign from exchanging the first two coordinates.

Take $R,L$ both positive of size $H$ in a sufficiently small fixed real box about $(H,H)$. The target is positive and of size comparable to $H^3$. The residual factors as

$$
4D=R(b^3R-3m)(b^3R+3m),\qquad m=bL+2R .
$$

Require an inert prime $H^{.55}<p<H^{.60}$ to divide $R$ and another $H^{.62}<q<H^{.67}$ to divide $b^3R+3m$. Each nonzero linear form is $O_b(H)$, giving at most one hit per interval. In every fixed admissible residue class for $(R,L)$ the two conditions therefore have a jointly positive limiting proportion by Mertens in progressions and the Chinese remainder theorem. Counting $R$ then $L$ gives rounding error $O_b(H^{1.67}+H^{1.60}+H^{1.27})$ with a constant also depending on the fixed small-prime modulus. Any integral pair at the original coordinate would have nonzero pair sum divisible by $pq>H^{1.17}$, whereas the real bound on that sum is $O_b(H)$. [Detailed two-prime count](mixed_terminal_global_density.md)

For squarefreeness, first impose at a fixed finite set of primes that their squares do not divide the target. At primes dividing the initial modulus the seed is a unit away from three, where it has valuation one. For $p\mid b$ the target is $-R^3$ modulo $p$. At any other $p\ge5$ the value at $(R,L)=(0,2)$ equals $(2b)^3$ and is a unit. Include the finitely many primes dividing the discriminant in this preliminary set. The binary cubic has nonzero discriminant, proportional to $b^{12}(27-4b^6)$. At every remaining prime the projective cubic has at most three simple root slopes modulo $p^2$. The small-square densities have a uniformly positive product. Nonprimitive pairs at a prime above a cutoff $Y$ cost $O_b(H^2/Y+H\log H)$. Within each root slope, successive primitive vectors in angular order have determinant at least $p^2$ and hence give $O_b(1+H^2/p^2)$ possibilities. As $p\ll_b H^{3/2}$, the large-square tail costs $O_b(H^{3/2}+H^2/Y)$. Choosing $Y$ large and then $H$ large leaves $\gg_b H^2$ pairs. Distinct values follow from Heath-Brown's uniform off-line bound for the smooth cubic equating two copies of this binary form. The $O_\epsilon(H^{52/27+\epsilon})$ off-line points cost $o(H^2)$; among equal nonzero values the lines give at most six ordered pairs per input by the rational automorphism argument. [Heath-Brown, Theorem 10](https://ora.ox.ac.uk/objects/uuid%3A61776df1-3232-4fdc-87de-f3c01f6bce3f/files/m59be1594382f3e2554c57fc1628d3c42) · [Line and lattice arguments](mixed_terminal_global_density.md)

To check the denominators put $r=b^2R$, $h=m/b$, $d=(r^2+3h^2)/4$ and $e=rd-m^3$. For $p\nmid b$ the roots are $p$-integral, including at two by the parity of $b,R,L$. If $p$ divided both $d$ and $e$, it would divide $m$ and $h$. From $d=w^2+3wh+3h^2$ it would divide $w$, all three roots and then $p^3\mid n$, contradicting squarefreeness. At each $p\mid b$ let $j=v_p(b)>0$. Here $p>3$, and $R,m$ are units. We have $v_p(r)=2j$, $v_p(d)=-2j$ and each of the three root differences has valuation $-j$. The first mark has both pair coordinates of valuation $-j$ by its Vandermonde formula. For the second, $e$ is $p$-integral, while the numerator $r(dy+m^3)$ has valuation $-j$. Its pole is therefore at least as large. This proves that the shared denominator has exactly the prescribed exponent $j$.

Both denominators grow. In the first point the pair sum is $D/d$; the homogeneous forms $D,d$ have no common projective root. In the second, a common projective zero of $e$ and the third numerator $m(rd+n)$ would require $m=r=0$ or $r^2=h^2$ and $m^3=r^3$, which is impossible for $h=m/b$, $b>1$. Clearing fixed coefficients and using homogeneous resultants bounds all numerical cancellations on primitive $(R,L)$. The parameters are primitive by squarefreeness and their odd parity. Shrink the real box to avoid $e=0$, so $d\asymp_b H^2$ and $|e|\asymp_b H^3$. These counting and valuation arguments are written proofs. For growing $b$, the known unconditional height restrictions still leave the possibility of integral endpoints open at a prescribed hard level. [Bounds at arbitrary rational slopes](mixed_terminal_global_rational_bounds.md)
