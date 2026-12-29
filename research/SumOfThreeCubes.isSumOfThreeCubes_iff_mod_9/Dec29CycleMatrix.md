# Primitive rows with a prescribed determinant modulo nine

Let $n=3k$ with $3\nmid k$, let $3\nmid d$, and take an integral
solution of the [cyclic test](Dec29Cycle.md) with target $9d$.
Write $M$ for the three by three matrix whose rows are $X,Y,Z$ in
the basis $1,\theta,\theta^2$.

* The first column is zero modulo three.
* The second column is constant modulo three with value $-d$.
* The last column has distinct entries modulo three.
* $\det M\equiv -3d\bmod9$.

In particular $M$ is nonsingular. Just the **first two** equations
modulo 27 and the fixed congruences suffice for these conclusions.
They also hold for the points with prime denominator of
[the paired construction](Dec29Ryley.md), using the
[inverse transform](Dec29CycleCriterion.lean).

If $y$ is the reconstructed second coordinate and $\gcd(d,y)=1$,
each row has content one. This holds in particular for $d=1$.
These are restrictions on lifts, with no assertion that a given
representation has such a lift.

## Computation at three

Initially write the columns as
$$
 (p+3x,p+3y',p+3z),\quad (b+3i,b+3j,b),\quad(t,t+e,t-e+3w).
$$
The first congruence $F_0\equiv3p^3\bmod9$ forces $3\mid p$.
Absorb it into $x,y',z$, so that $p=0$, and set $r=x+y'+z$.
The next [polynomial congruences](Dec29CycleLeading.lean) are
$$
 \begin{aligned}
  F_0 &\equiv 9(kb^3-k^2e^3)\pmod {27},\\
  F_1 &\equiv 9(br^2+ke^2r)\pmod {27},\\
  \det M &\equiv 3ber\pmod9 .
 \end{aligned}
$$
Thus $b=ke$ and $d=ker(r+e)$ in $\mathbb F_3$. In particular $e,r$
are nonzero and must coincide. This gives $d=-b$ and the required
determinant congruence. See [shape_of_two](Dec29CycleShape.lean).

## No prime divides a full row

The imaginary coefficient of $NB$ in the transform is $3(G_0-F_0)$
by [imag](Dec29CycleContent.lean). Hence $G_0=9y$.
Suppose a prime divides all coefficients of $X$. In the reduced
algebra we have
$$
 F=Y^\# Z,\qquad G=Z^\#Y,\qquad F^\#=(NY)G,\qquad G^\#=(NZ)F .
$$
In particular $F_1^2=F_0 F_2+(NY)G_2=0$ and
$G_0^2=nG_1G_2+(NZ)F_0=0$. Thus that prime divides both $9d$ and
$9y$. It must be three, contrary to the second column. This works
at every prime, including those at which the reduced cubic algebra
has nilpotents. The other two rows follow by cyclic permutation.

[The Lean proof](Dec29CyclePrimitive.lean) includes both primitive_three
and exact_primitive. The latter uses no additional coprimality
assumption. These conditions leave the existence problem open.
