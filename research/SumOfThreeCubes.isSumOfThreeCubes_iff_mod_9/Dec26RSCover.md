# A quartic in the conic parameter and the total of three cubes

Fix an integer noncube \(n\), let \(\theta^3=n\) in the real field
\(K=\mathbb Q(\theta)\), and for rational \(z\) write
\[
 D=n-z^3,\quad r_z=\theta^2+z\theta,\quad
 \delta_z=\theta^2+z\theta+z^2,\quad
 f_z(X)=X^3-27nzX-27n(n+z^3).
\]
The elliptic curve \(E_z:Y^2=f_z(X)\) has no rational two-torsion
since \(f_z\) has the three conjugates of \(3r_z\) as roots.
Its discriminant is \(-16\cdot27^3 n^2D^2\).
In particular the two-torsion algebra is the same \(K\) at every
rational \(z\).

There are two ways this curve occurs. The quartic in
[the rotating conic](Dec26RSRotation.md) is the two-cover of \(E_z\)
given by the class \(\delta_z\). In contrast an **exact triple**
of total \(S\) gives a point on a quadratic twist, with
class \(\delta_z\delta_S\). We give both formulas and their converses.
The [Lean file](Dec26RSCover.lean) checks the polynomial identities.
The curve and field arguments are on paper.

## 1. The quartic and its entire image

Write
\[
 \begin{aligned}
 P&=n-u^3,& F&=u^6-20nu^3-8n^2,\\
 L_\theta&=u^2-2u\theta-2\theta^2,&
 W&=-u^4+4zu^3-8nu-4nz,\\
 H&=4n^2-4nu^3+8nuz^2+u^4z^2 .
 \end{aligned}
\]
The quartic \(3T^2=W\) is exactly the conic equation of the
construction with \(z\) fixed and \(u\) allowed to vary.
The key identities are
\[
 \begin{aligned}
 (u^2-2uz-2z^2)^2+W&=-4D(2u+z),\\
 H-r_z W&=\delta_z L_\theta^2,\\
 H^3-3nzH W^2-n(n+z^3)W^3&=D^2F^2.
 \end{aligned}                                                      \tag{1}
\]
The last is also obtained by taking norms since
\(N\delta_z=D^2,\ NL_\theta=F\).
The quartic polynomial \(W\) has discriminant
\(-110592 n^2D^2\), so the smooth completion has genus one.
There are no rational points at infinity by the leading coefficient.
Moreover \(F\) cannot vanish over \(\mathbb Q\), since
\(X^2-20X-8\) has irrational roots.

For \(T\ne0\) put
\[
    X=H/T^2,\qquad Y=DF/T^3.                                      \tag{2}
\]
This gives a point on \(E_z\) with \(X-3r_z=\delta_z(L_\theta/T)^2\).
Conversely let \((X,Y)\) be a finite rational point with
\(X-3r_z=\delta_z A^2,\ A\in K\). Multiplication by \(\theta-z\)
shows that \(D A^2\) has zero coefficient at \(\theta^2\).
Writing \(A=a+b\theta+c\theta^2\) therefore gives \(b^2+2ac=0\).
The case \(c=0\) would give \(b=0,\ a^2=-3\) by the original
identity. Thus \(u=b/c,\ T=-2/c\) give \(A=L_\theta/T\).
By (1) and the linear independence of \(1,r_z\), we get
\(3T^2=W,\ X=H/T^2\), and the sign of \(T\) can be chosen for \(Y\).

In fact \(T=0\) is possible exactly when \(\delta_z\) is a square
in \(K\). In one direction use (1) and \(H=4P D\) at \(W=0\)
to see this as follows. The condition \(W=0\) gives
\(z=-(u^4+8nu)/(4P)\), and
\[
              L_\theta^2=4P(\theta-z),\qquad
              D=F^2/(64P^3),\qquad
              \delta_z=\big(F/(4P L_\theta)\big)^2 .
\]
Conversely if \(A^2=1/\delta_z=(\theta-z)/D\), the same
vanishing quadratic coefficient gives \(A=L_\theta/T_0\)
for a nonzero rational \(T_0\). Comparing coefficients of
\(L_\theta^2=u^4+8nu+4P\theta\) gives \(W=0\).
In this case the branch point maps to the identity at infinity.
Geometrically (2) has degree four. Its \(X\) has a double pole at
each of the four roots of \(W\), and no further poles.

For a given integral triple, the additional test for the original
rotation, allowing a rational initial pair, is that
\((x+y)P\) be a rational square at one of these quartic points.
The quartic on its own makes no such assertion.

## 2. An exact twisted test

For \(\kappa\in\mathbb Q^\times\), use the twist
\(\kappa Y^2=f_z(X)\). Its ordinary Weierstrass coordinates are
\((\kappa X,\kappa^2Y)\), so the two-descent class at a finite
point is represented by \(\kappa(X-3r_z)\).
For any \(S\ne z\), let \(m=S-z\). Then
\[
  X=3(n-Sz^2)/m=3D/m-3z^2,\qquad
  f_z(X)=27D^2(n-S^3)/m^3 .                                       \tag{3}
\]
Equivalently a rational point at this \(X\) is precisely the condition
\[
        n-S^3=3m\kappa q^2,\qquad Y=9D q/m.                       \tag{4}
\]
In that case
\[
 \kappa(X-3r_z)=
   \frac{3\kappa\delta_z(\theta-S)}m
   =\delta_z\delta_S\left(\frac{\theta-S}{m q}\right)^2 .
\]
In particular the quartic class of §1 corresponds to \(\delta_S\)
square on the untwisted curve. Its total parameter from (2) and (3) is
\[
             S=c(u)=-\frac{u^4+8nu}{4P},\quad S-z=\frac{3T^2}{4P}.
\]
This \(c(u)\) is also the duplication formula for the abscissa on
\(y^2=x^3-n\). If it is integral, \(u\) must be an integer by the
monic quartic, and \(P\mid 9nu\) implies \(P\mid9n^2\). Thus only
finitely many integral totals can lie in this class at fixed \(n\).

An integral three-cube solution with third entry \(z\) exists if and
only if some point of (3)–(4), allowing \(\kappa\) to vary, has
\[
       S,z\in\mathbb Z,\qquad
       v^2=(S+z)^2+4\kappa q^2,\quad v\in\mathbb Z,\quad
       v\equiv S-z\bmod2.                                         \tag{5}
\]
Indeed set \(x=(m+v)/2,\ y=(m-v)/2\). Equations (4)–(5) give
\(m^3+3m v^2+4z^3=4n\) directly. Conversely use the actual total,
\(v=x-y,\ -\kappa q^2=(x+z)(y+z)\), possible because no pair
sum is zero. Then \(X=3(x^2-xy+y^2-z^2)\), and we can take \(\kappa\)
signed squarefree and \(q\) integral. When \(v_3(n)=1\) this last
choice has \(\kappa\equiv-1\bmod3\), since the entries have the
same nonzero sign modulo three. In particular the untwisted curve
cannot recover a hard triple by **this** total test. Its use in §1
instead takes an auxiliary total \(c(u)\) that need not equal the
output total.

## 3. Local solubility of the quartic at cubefree odd hard levels

Suppose \(n\) cubefree, odd and \(v_3(n)=1\). For integral \(z\),
the quartic \(3T^2=W\) has points over every completion of
\(\mathbb Q\) exactly under the following conditions.

* Either \(4\mid z\), or \(nz\equiv5\bmod8\).
* No prime \(p\equiv5\bmod12\) outside \(n\) divides \(D\).
  Each prime \(p\equiv11\bmod12\) outside \(n\) occurs in \(D\)
  to even valuation.

At two, the argument in [the comparison](Dec26RSCompare.md)
forces \(u=2a,\ T=2b\) integral locally. Then
\[
             3b^2=-nz+8a^3z-4a^4-4na\equiv-nz\bmod8.
\]
This gives the necessary alternatives. For odd \(z\) use \(a=0\).
If \(z=4d\), put \(b=2b_0\). Modulo two take \(a=0,\ b_0=d\)
after dividing by four. The derivative in \(a\) is odd, so lift.
At three, when \(z\) is a unit use \(u=z+3a\). After dividing by
three, \(W/3\) is affine in \(a\) modulo three with slope \(-4z^3\),
so any \(T\) is permitted by lifting. If \(3\mid z\), set \(u=3a\)
and \(T=0\). Then \(W/9\) has unit slope \(-8(n/3)\) modulo three.

Fix \(p\ge5\). At primes of \(n\) with \(z\) a unit, take \(u=4z\)
modulo \(p\), a simple root of \(W\), and lift with \(T=0\).
If \(p\mid n,z\), set \(u=pa\) and divide \(W\) by \(pn\).
Since \(v_p(n)\le2\), reduction modulo \(p\) gives an affine
polynomial with slope \(-8\). At primes away from \(nD\) use
the Hasse bound on the smooth genus-one reduction and lift a smooth
point. At a split prime \(p\equiv1\bmod3\) there is already a
point at infinity. Affine points near it also exist.

It remains to consider \(p\mid D,\ p\nmid n,\ p\equiv2\bmod3\).
Negative valuation of \(u\) is impossible by the nonsquare leading
coefficient of \(W/3\). By (1), \(u^2-2uz-2z^2\) and \(T\)
must both vanish modulo \(p\). The first polynomial has roots only
when three is a square, hence only at \(p\equiv11\bmod12\).
At its roots \(2u+z\) is a unit. The left side of the first equation
of (1) is an unramified quadratic norm, so \(v_p(D)=2d\) is even.
Conversely choose either root and write
\(u^2-2uz-2z^2=p^d a,\ T=p^d b\). After division by \(p^{2d}\)
the norm equation modulo \(p\) is \(a^2+3b^2\) equal to a nonzero
constant. It is soluble by surjectivity of the finite-field norm.
The derivative of the first polynomial in \(u\) is a unit and one
of \(2a,6b\) is a unit, giving a simultaneous lift.

Over the reals and for \(z\ne0\), choose a root of
\(u^2-2uz-2z^2\) for which \(2u+z\) has sign opposite \(D\).
Then \(W>0\). When \(z=0\) take a small \(u\) of sign opposite \(n\).
This completes the local proof. It does not assert a local-global
principle for rational points on the quartic.

See [simultaneous Pell families](Dec26RSCoupled.md) for fixed-level
integral norm representations using two points on these curves.
