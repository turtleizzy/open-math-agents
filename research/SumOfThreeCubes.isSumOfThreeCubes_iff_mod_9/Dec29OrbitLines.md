# What a fixed first factor can reach

Consider the [Eisenstein construction](Dec29Orbit.md), with its
integrality hypotheses, at varying signed integer levels $n$.

**Fixed-factor theorem.** For each fixed $a$, the levels obtained
are contained in a finite set together with the values at integers
of finitely many rational polynomials of degrees three or six.
In particular there are $O_a(1+X^{1/3})$ such levels in $[-X,X]$.
The first factor must vary without bound to cover all admissible levels.

This is a limitation of the indicated construction. It places no
restriction on arbitrary three-cube representations. The exact identities,
the reduction of noncube levels and the bound below are proved in Lean.
The finite list argument is on paper.

## Two projections and a divisor

Write $u=Q(a)>0$, $r=Q(c)$ and use integers
$$
\begin{gathered}
 a^3=P+\omega Y,\quad R=P-2Y,\quad C=P-Y,\quad
 P=P(a),\qquad P(v+\omega w)=v^3+w^3-3vw^2,\\
 a^2 c=(f-d)+\omega f,\qquad
 -a\bar c=h+\omega g,\qquad H=h+g,\qquad A=u^2+rH .
\end{gathered}
$$
The three numbers $P,R,C$ are nonzero by
[descent at two](Dec29OrbitParity.lean). Each form takes odd
values on every pair with an odd entry.

For an output $(x,y,z)$ put $s=x+y$ and $D=uz-(m-r)s$.
We may assume $n$ is a noncube, so $s\ne0$.
[Reduction](Dec29OrbitReduce.lean) gives
$$
\begin{aligned}
 d &=mD,\\
 s(A-3mg)&=3(Dh-P),\\
 u^3n&=D^3+(ms)^3+3s\big(u^2+(D-ms)f-mD^2\big). \tag{1}
\end{aligned}
$$
For example, writing $S=m^2s$, the third numerator of the original
construction satisfies $um^2z=(m-r)S+md$. This proves the first
identity. The second comes from multiplying the linear equation
by $u^2$ and eliminating its parameter. See
[Scalar](Dec29OrbitScalar.lean) and [Short](Dec29OrbitShort.lean).

The [determinant identity](Dec29OrbitDivisor.lean)
$PA-3dgh=u^2(P(a)-P(c))$ gives
$$
 (A-3mg)(P-msg)=u^2(P(a)-P(c)).
$$
In particular a free linear parameter requires equality of the two
binary cubics. If they agree, either $A=3mg$ or $msg=P$.
In the first case we also have $Dh=P$.

## The bound and the remaining equation

For $D\ne0$ the [bound](Dec29OrbitBound.lean) is
$$
                      H^2\le180u^3.
$$
Here is one way to see the constant. If $r<u$ then
$H^2\le4ur$ suffices. Otherwise $r\ge u\ge1$. Since $m,D$ are nonzero
integers and $mD=d$, both have absolute value at most $|d|$. We have
$3d^2\le4u^2r$, $3h^2,3g^2\le4ur$ and $3P^2\le4u^3$.
By (1) and $|s|\ge1$,
$$
 (rH)^2\le4\big(u^4+(3mg)^2+(3Dh)^2+(3P)^2\big)
 \le4(1+16+16+12)u^3r^2.
$$
Thus for fixed $a$ the element $c$ lies on one of finitely many
lines, including the line $d=0$.

The [projection identities](Dec29OrbitLine.lean) are
$$
 Rh=ud-YH,\qquad Rf=u^2H-(P+Y)d,\qquad
 R^2r=3ud^2-3PdH+u^2H^2.
$$
Consequently the second equation of (1) becomes
$$
\begin{aligned}
 s\big[3um^2D(DH+R)-3mH(PDH+RC)+u^2(R^2+H^3)\big]\\
 =3R(umD^2-YHD-PR). \tag{2}
\end{aligned}
$$
[Eliminate](Dec29OrbitEliminate.lean) verifies both (2) and the
corresponding level formula after clearing $R$.

## Finite list argument

Keep $a$ fixed. All constants in the estimates may depend on it.
In each case insert $f=(u^2H-(P+Y)mD)/R$ into (1).

* Suppose $D=0$. Then $s\mid3P$, giving finitely many nonzero
  choices. Equation (2) reads
  $$
    3smHRC=su^2H^3+R^2(su^2+3P).
  $$
  When $H=0$ the level is cubic in $m$. For $H\ne0$, the integer
  $H$ divides $R^2(su^2+3P)$. Unless that constant vanishes, this
  gives only finitely many choices and determines $m$. If the
  constant vanishes then $m$ is a nonzero rational multiple of
  $H^2$ and the level has degree six in $H$.

* Now suppose $D\ne0$ and fix one of the finitely many $H\ne0$.
  For large $|D|$ divide (2) by $mD^2$. The result is
  $$
      ms\big[3uH+O(1/|D|)\big]=3Ru+O(1/|D|),
  $$
  uniformly since $|m|\ge1$. Thus $ms$ is bounded and both factors
  are nonzero integers. For each such pair the level is cubic in $D$.
  For bounded $D$ fix $D$ in (2). The coefficient of $s$ is a
  polynomial in $m$ of degree at most two, and the right side has
  degree one. When the coefficient has positive degree, $s$ is
  bounded for large $|m|$. When it is a nonzero constant, $s$ is
  affine in $m$. In these cases the level is respectively cubic
  or sextic in $m$ for fixed $s$ or nonconstant affine $s$.
  A zero coefficient needs the right side to vanish, fixing $m$.
  For each fixed $m,D,H$ the level is cubic in $s$.

* Finally suppose $D\ne0$ and $H=0$. The equation reduces to
  $$
                R(su^2+3P)=3umD(D-ms).
  $$
  For large $|m|$ the coefficient of $s$ on collecting terms has
  magnitude at least a positive constant times $m^2|D|$.
  Hence $s=O(|D/m|+1)$ and the displayed equality implies
  $D-ms=O(1/|m|)$. This integer must vanish. Now $s$ is fixed
  and $u^3n=-(ms)^3+3su^2$. For bounded $m$, fix $m\ne0$ and
  let $|D|$ grow. The same equality gives $s=O(|D|)$ and $D-ms$
  bounded. For each fixed difference $s$ is affine in $D$.
  The leading term of $u^3n$ is $-D^3$. Bounded $m,D$ again
  leave at most a cubic in $s$.

These cases prove the theorem, since each nonconstant polynomial of
degree $k$ contributes $O(1+X^{1/k})$ values in the interval.
Cube levels themselves are covered by a single cubic.
