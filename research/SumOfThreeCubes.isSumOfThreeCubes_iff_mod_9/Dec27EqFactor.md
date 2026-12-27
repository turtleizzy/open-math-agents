# A cubic factorization for all equal-test matrices

Use the [equal-test problem](Dec27Eq.md). Every such integral matrix
has the form
$$
 U=M(x,B-x,-A-B)+
 \begin{pmatrix}r&2s-r-e&-2e\\0&-s&r-2s\\0&0&s-r\end{pmatrix},
 \qquad r^2-rs+s^2=Ae .
$$
Put $D=r+s$, $H=s-r$, $T=4B+3A$, $Z_0=6B^2+8BA+3A^2$, and
$$
 \begin{aligned}
 Z&=BH+Z_0,\qquad P=7B^3+16B^2A+12BA^2+3A^3,\\
 L&=B^2e+3(TZ-P),\\
 K&=B(6Bx-3B^2+6Br-Be+3AD).
 \end{aligned}
$$
We have the [Lean identities](Dec27EqFactor.lean)
$$
             D^2+3H^2=4Ae,\qquad L^2-K^2=12(Z^3-B^3\det U).
$$
The first equality here is the elementary rewrite of the formalized
norm condition. In particular at $e=0$ one has $r=s=0$ and
$Z=B^2-2Bz+3z^2$ for $z=-A-B$ as in the
[two-divisor test](Dec27IDDivisor.md).

## Attempting to obtain a linear level

The following calculation is on paper. Keep $AB\ne0$ fixed. Put
$D=(pH+v)/q$ with coprime integers $p,q$, $q\ne0$, and $v$ constant.
Eliminate $e$ using the norm condition. Then $L$ is quadratic in $H$.
If the level $\det U$ is affine in $H$ and $K$ is polynomial, matching
the coefficients of degrees four, three and two forces one of
$$
 L\pm K = 6\big[aBH+3aZ_0-2aBu-3a^2(T-a)\big],
 \quad a=\frac{4Aq^2}{p^2+3q^2},\qquad
 u=\frac{p(qD-pH)}{p^2+3q^2}.
$$
Indeed $L$ has leading coefficients $B^2/a$ and $2B^2u/a+3BT$.
The indicated small factor is determined uniquely by the cubic
and quadratic terms of $12Z^3$ after choosing the sign of $K$.
Conversely this choice cancels all terms of degree at least two
in $12B^3\det U$.

## Restriction at three

The [Lean obstruction](Dec27EqObstruction.lean) applies to either sign
at any integral row satisfying the displayed factor condition, even
allowing $a$ to be arbitrary rational. If $9\mid e$, then $\det U$ is
a cube modulo nine.

Indeed $3\mid r,s$ and $u$ has numerator divisible by three in lowest
terms, by [the direction calculation](Dec27EqDirection.lean).
One sign forces $3\mid 2B^2(x+A)$ and the other
$3\mid 2B^2(B-x+A)$. Expanding with $c=B+A-a$ gives a cubic in $c$
with leading coefficient of valuation one and all other coefficients
divisible by three after clearing a denominator prime to three.
A pole in $c$ at three is impossible. See [valuation](Dec27EqValuation.lean)
and [the expansions](Dec27EqCut.lean). A pair of the coordinates of $M$
therefore sums to zero modulo three. Their cubes cancel modulo nine,
and the determinant is congruent to the sum of all three cubes.

This excludes the linear-level method with fixed $A,B$ for
$\pm2,\pm3\bmod9$. It leaves other families open.
