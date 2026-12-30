# A tame reduction test for a rational coordinate

Take the *level* $t$ as indeterminate over $\mathbb Q_3$, with $v(3)=1$. This note concerns identities as the level varies. It gives no obstruction to an individual admissible integer.

**Theorem.** Suppose $P\in\mathbb Q_3(t)$ and choose $b,\lambda$ in a finite tamely ramified extension, $\lambda\ne0$. Assume $\lambda^3 b$ integral. Write
$$
     \sqrt3\,\lambda P(b+\lambda^{-3}X)=A(X)/B(X)
$$
with coprime polynomials over that field, adjoining $\sqrt3$ if necessary. Assume $A,B$ integral, their reductions coprime, and the following leading coefficients units.

* If $\deg A>\deg B$, require that of $A$.
* If $\deg A\le\deg B$, require that of $B$.

Then there are no $f,g\in\mathbb Q_3(t)$ with $f^3+g^3+P^3=t$.

For polynomials $P(b+T)=\sum_{i=0}^d c_i T^i$ of degree $d\ge1$, put
$$
 h=\frac{1+2v(c_d)}{6d-2}.
$$
For $b\in\mathbb Q_3$ the test applies whenever
$$
 v(b)+3h\ge0,\qquad v(c_i)+3(d-i)h\ge v(c_d)\quad(0\le i<d).
$$
Indeed take $\lambda^{6d-2}=3c_d^2$, a tame radical. In particular **no polynomial coordinate of any positive degree with 3-integral coefficients and 3-unit leading coefficient** is possible. A constant coordinate is impossible too, by taking a sufficiently large positive valuation for $\lambda$.

## Smooth source

The curve $w^3=t-P(t)^3$ has a smooth proper model over the indicated tame extension. Put $X=\lambda^3(t-b)$, $c=\lambda^3 b$, $\delta=\sqrt3$, $Y=\lambda B(X)(w+P(t))$. Then
$$
 Y^3-\delta AY^2+A^2Y=(X+c)B^3 .
$$
The reduction is smooth over finite $X$. Its derivative in $Y$ is $\bar A^2$, and where $\bar A=0$ the derivative in $X$ is $-\bar B^3\ne0$. The equation is monic in $Y$, giving a finite flat cover.

For $d=\deg A>\deg B$, use $u=1/X$ and $V=u^dY$ at infinity. The coefficients $\widetilde A=u^dA(1/u)$ and $\widetilde B=u^{d-1}B(1/u)$ are integral polynomials, and
$$
 V^3-\delta\widetilde A V^2+\widetilde A^2 V=u^2(1+cu)\widetilde B^3 .
$$
At $u=0$ the derivative in $V$ reduces to a unit. For $\deg A\le d=\deg B$ write $a=u^dA(1/u),\ b_1=u^d B(1/u)$ and use $s=1/(u^dY)$. Where $b_1,1+cu$ are units take the chart
$$
       u(1-\delta as+a^2s^2)=(1+cu)b_1^3s^3 .
$$
It too is finite flat, with the derivative in $u$ a unit at $u=s=0$. On the punctured overlap the equation forces $s$ invertible, so the charts glue. The resulting finite cover of the projective line is proper and flat. The nonsmooth locus has closed image on the base and misses the special point, proving smoothness throughout. Geometric connectedness on the generic fiber follows since $t-P(t)^3$ cannot be a cube over $\overline{\mathbb Q}_3(t)$. Otherwise $t$ is a sum of two rational cubes, giving a nonconstant map from the rational curve $w^3=t$ to the Fermat cubic after dividing by $w$. Constancy is impossible since a nonzero summand divided by $w$ does not descend to $t$.

## Wild target

A pair $f,g$ gives a nonconstant map to $E:U^3+V^3=1$ via $(f/w,g/w)$, extending between smooth projective curves. The same descent observation proves nonconstancy. For all $j$, inertia over the tame field acts trivially on the geometric $2^j$-torsion of the source Picard group by [proper smooth base change, Theorem 20.2](https://www.jmilne.org/math/CourseNotes/LEC.pdf#page=127) and the [Kummer sequence](https://stacks.math.columbia.edu/tag/03PK). Pullback and [norm on the Picard group](https://stacks.math.columbia.edu/tag/0BCX) compose to multiplication by the map degree $e$ on $E=\mathrm{Pic}^0(E)$. Every geometric 2-torsion point of $E$ is $[e]$ of a point of 2-power order. Thus inertia would fix every 2-torsion point.

In the model $y^2=x^3-432$, obtained by $x=12/(U+V),\ y=36(U-V)/(U+V)$, this forces $\sqrt[3]2$ into an unramified extension of a tame extension. This is impossible since $(T-1)^3-2$ is Eisenstein at three. This argument uses only the field of 2-torsion on the target, avoiding any conductor calculation.

## A degeneration

Write $r=3t/a^3,\ H=r^2+r+1$ for any nonzero rational $a$. The earlier [affine coordinate formula](affine_target_sections.md) gives the rational section
$$
  \left(\frac{a r(r+1)}H,\quad
  \frac{a(-r^3+3r+1)}{3H},\quad \frac{a(r-1)}3\right).
$$
The identity follows by cubing. At $a=3$, the third coordinate $P=t/9-1$ has $h=-3/4$. The condition $v(b)\ge9/4$ precludes $v(P(b))\ge1/4$, so the test is evaded. On each level $t=9m$ this coordinate is the integer $m-1$. For rational $a$, if $t$ and the last coordinate $z$ are integers then $a^3+3za^2=3t$, forcing $a$ integral and divisible by three, hence $9\mid t$. This degeneration supplies no hard residue class.

The reduction and Picard arguments here are written proofs.
