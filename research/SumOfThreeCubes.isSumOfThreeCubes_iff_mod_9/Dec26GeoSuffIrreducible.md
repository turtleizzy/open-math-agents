# Boundary differences on planes missing the three rational flexes

Let $n\in\mathbb Q^\times$ with $3\nmid v_3(n)$. Consider a smooth rational projective plane section of
$$
                  x^3+y^3+z^3=nW^3
$$
whose affine plane misses the affine origin and whose boundary polynomial is irreducible over $\mathbb Q$. Write $P_1,P_2,P_3$ for its geometric boundary points. These are distinct and conjugate.

**Theorem.** In the Jacobian, none of $[P_i]-[P_j]$ for $i\ne j$ has order three. When all three spatial coefficients of the plane are nonzero, this conclusion holds for every $n\ne0$.

If $v_3(n)=1$ and the plane contains even one triple integral at three, none of the differences has order two either.

The first claim excludes a translated copy of three points of $E[3]$ on these planes, even if the points do not form a subgroup relative to any of them as origin. By contrast, on a smooth plane through the affine origin all three boundary points are flexes as is seen from the term $nW^3$. The [flex-pencil classification](Dec26GeoSuffPencil.md) treats the complementary case of a reducible rational boundary. No assertion here excludes every higher torsion order or provides an integer point.

## A translation invariant

Normalize the plane as $L=\alpha x+\beta y+\gamma z=sW$, with coprime integral $\alpha,\beta,\gamma$ and rational $s\ne0$. Projection to the numerator plane gives the cubic
$$
       G=x^3+y^3+z^3-kL^3,\qquad k=n/s^3.
$$
Every boundary point has all coordinates nonzero, since a zero coordinate on the boundary would give a point defined over a field of degree at most two. The three coefficients $\alpha,\beta,\gamma$ are pairwise distinct since two equal coefficients would give a rational boundary point.

Set $D=\operatorname{Hess}(G)/6$ for the matrix of second partial derivatives divided by six and $H=\det D$. The degree-zero rational function
$$
              J=\frac{(\nabla H)^\top\operatorname{adj}(D)\nabla H}{H^2}
$$
is invariant under all translations by geometric three-torsion. Indeed each such translation preserves the complete hyperplane linear system, since its pullback changes the class of a divisor of degree three by three times the translating class up to sign. It therefore extends to a projective matrix $A$, which may be scaled over $\overline{\mathbb Q}$ to have $G(Ax)=G(x)$. For a nontrivial translation this matrix has three distinct eigenvalues, since its projective order is three and a repeated eigenvalue would yield a line of fixed points meeting the cubic. Its eigenvectors are off the cubic since the translation is fixed-point-free. Evaluating $G$ on them shows that all eigenvalues are cube roots of unity. Hence $\det A=1$. The chain rule gives $D(Ax)=A^{-\top}D(x)A^{-1}$ and $H(Ax)=H(x)$, proving the invariance.

On the boundary one has $D=\operatorname{diag}(x,y,z)$ and $H=xyz\ne0$. Off it, expansion of the rank-one perturbation gives
$$
 H=xyz-kL(\alpha^2 yz+\beta^2 xz+\gamma^2 xy).
$$
Consequently on the boundary
$$
 J=xyz\,(C-2kAB+k^2 A^3),\qquad
 A=\sum_i \alpha_i^2/x_i,\quad B=\sum_i \alpha_i/x_i^2,\quad C=\sum_i 1/x_i^3 .
$$
Here $\alpha_i$ and $x_i$ run over the three spatial coefficients and coordinates. If one of the differences in the theorem had order three, conjugacy would give the same order for all three unordered pairs. Thus $J$ would take one common value at all three points.

## Three nonzero coefficients

Write $a=\alpha^3$, $b=\beta^3$ and $c=\gamma^3$. Use boundary coordinates
$$
          (x,y,z)=(1/\alpha,t/\beta,-(1+t)/\gamma).
$$
The three parameters are the roots of
$$
             P(t)=bc+ac t^3-ab(1+t)^3 .
$$
Put $u=a+b+c$, $v=ab+bc+ca$, $w=abc$, $d=u^2-4v$. Then $d\ne0$ by $\mathrm{disc}(P)=-27a^2b^2c^2d$.

Equality of the three values of $J$ gives
$$
                 2kd^2=ud+27w,\qquad k^2d^2=3v.                \tag{1}
$$
Here is an elimination and a reproducible polynomial check. Clear the denominator of $-\alpha\beta\gamma J$ to get $U/V$ with
$$
\begin{aligned}
 A_0&=at(1+t)+b(1+t)-ct,\\
 B_0&=at^2(1+t)^2+b(1+t)^2+ct^2,\\
 C_0&=at^3(1+t)^3+b(1+t)^3-ct^3,\\
 U&=C_0-2kA_0B_0+k^2 A_0^3,\qquad V=t^2(1+t)^2.
\end{aligned}
$$
Reduce $U$ and $V$ modulo $P$ by pseudo-remainders, writing $U_i,V_i$ for the coefficients of the results. These reductions differ from ordinary remainders by nonzero scalar factors since $\operatorname{lc}(P)=a(c-b)$. The two vectors are proportional. Thus $F=U_1V_0-U_0V_1$ and $G_2=U_2V_0-U_0V_2$ vanish. Their coefficient vectors in ascending powers of $k$ have cross product
$$
     3a^9b^3c^2(a-b)(a-c)^2(b-c)^7(b+2c)
        (2d^2,ud+27w,6v).
$$
All scalar factors are nonzero, including $b+2c$ since $-2$ is not a rational cube. The cross product is proportional to $(1,k,k^2)$, proving (1).

Put $h=2kd/3$. The equations become
$$
     v=3h^2/4,\qquad d=u^2-3h^2,\qquad w=(3h-u)d/27 .
$$
Substituting into the discriminant of the cubic with roots $a,b,c$ gives
$$
   (a-b)^2(a-c)^2(b-c)^2=(3h+2u)^2(5h-2u)^2d/144.
$$
This is nonzero, so $d$ must be a rational square. By primitivity there is at least one unit among $a,b,c$ at three.

* If just one is a unit, then $u,d$ are units and $3\mid v$. The second equation of (1) forces $3\mid k$ locally, contradicting the first.
* With two units, or three units of both signs modulo three, $v$ is a unit, so $3v$ cannot be a rational square.
* With three units of the same sign modulo three, the cubes $a,b,c$ are all congruent to the same sign modulo nine. Thus $d\equiv-3\bmod9$, again impossible for a square.

This proves the claim independently of the level in this case.

## One zero coefficient

Assume $\gamma=0$. Take $x=1/\alpha$, $y=-1/\beta$ and $z^3=(a-b)/(ab)$. The formula for $J$ now has $A=a-b$, $B=a+b$ and $C=a-b+ab/(a-b)$. The factor $xyz$ varies by cube roots of unity, so $J$ being constant implies $C-2kAB+k^2A^3=0$. This is equivalent to
$$
              (k(a-b)^2-(a+b))^2=3ab.
$$
Since $a,b$ are coprime cubes, one must be a unit at three and the other divisible by three. Then $a-b$ and $a+b$ are units and $k$ must also be a unit. This contradicts $v_3(k)=v_3(n)-3v_3(s)\ne0$.

## Order two

Suppose now that the differences have order two. The third points of intersection with the tangents at $P_i$ coincide, since their divisor classes are $\mathcal H-2[P_i]$ for the hyperplane divisor $\mathcal H$. This common point is rational by conjugacy and hence affine. Write it as $R=(r_1,r_2,r_3)$. For each direction $V=P_i$ at infinity the quadratic $\sum r_j V_j^2$ vanishes by tangency, by expanding $\sum(r_j+\lambda V_j)^3$. This quadratic therefore vanishes identically on the line $L=0$, because it has three distinct zeros on that line. A nondegenerate ternary quadratic does not vanish on a whole line. At least one $r_j$ must vanish and two cannot vanish since $n$ is not a cube.

Take $R=(e,f,0)$. Vanishing of the binary quadratic on $L=0$ forces $\gamma=0$. Put $b_0=\beta/\alpha$. Then
$$
             f=-eb_0^2,\qquad n=e^3(1-b_0^6),\qquad
             x+b_0y=e(1-b_0^3)
$$
on the plane. From $v_3(n)=1$ it follows that $b_0$ is a unit. Also $m=v_3(1-b_0^6)\ge2$, so $m\equiv1\bmod3$ forces $m\ge4$ and $v_3(e)=(1-m)/3<0$. When $b_0\equiv-1\bmod3$ the plane equation has a nonintegral right side. When $b_0\equiv1\bmod3$ the right side has valuation $(1+2m)/3>0$. The left side at an integral triple is then a unit, since all three coordinates have the same nonzero residue modulo three. Both cases contradict the existence of a triple integral at three.

## Polynomial replay

The [Lean arithmetic obstruction](Dec26GeoSuffIrreducible.lean) proves that (1) is impossible for any rational $k$ and any three pairwise distinct integer cubes with at least one nonzero modulo nine. It proves the discriminant identities for the roots $a,b,c$, derives both square conditions over the rationals, transfers them to the integers and checks the finite residue contradiction. The projective argument and reduction to (1) are outside Lean. The following SymPy computation checks the cross product and both discriminants.

```python
import sympy as S
a,b,c,k,t,h,u0 = S.symbols("a b c k t h u0")
u,v,w = a+b+c, a*b+b*c+c*a, a*b*c
d = u**2-4*v
P = S.Poly(b*c+a*c*t**3-a*b*(1+t)**3,t)
A = a*t*(1+t)+b*(1+t)-c*t
B = a*t**2*(1+t)**2+b*(1+t)**2+c*t**2
C = a*t**3*(1+t)**3+b*(1+t)**3-c*t**3
U = S.Poly(C-2*k*A*B+k**2*A**3,t).prem(P)
V = S.Poly(t**2*(1+t)**2,t).prem(P)
def row(i):
    F = S.Poly(U.nth(i)*V.nth(0)-U.nth(0)*V.nth(i),k)
    return S.Matrix([F.nth(j) for j in range(3)])
factor = 3*a**9*b**3*c**2*(a-b)*(a-c)**2*(b-c)**7*(b+2*c)
target = factor*S.Matrix([2*d**2,u*d+27*w,6*v])
assert all(S.expand(z) == 0 for z in row(1).cross(row(2))-target)
assert S.expand(P.discriminant()+27*a**2*b**2*c**2*d) == 0
D = u0**2-3*h**2
Q = t**3-u0*t**2+3*h**2*t/4-(3*h-u0)*D/27
assert S.expand(144*S.discriminant(Q,t)-(3*h+2*u0)**2*(5*h-2*u0)**2*D) == 0
```
