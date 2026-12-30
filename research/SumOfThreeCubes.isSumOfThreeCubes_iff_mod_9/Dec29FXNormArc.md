# Balanced rows with a small defect in a chosen arc

Keep the notation and hypotheses on \(n\) from
[NormHeight](Dec29FXNormHeight.md). Write \(P(T)=Q(T)F(T)\) for the
real cubic \(P(x+\omega y)=x^3+y^3\). Fix any relatively open arc
\(\mathcal J\) of \(P(T)=1\) containing
\[
                         U_*=(1+2\omega)/\sqrt[3]9.
\]

**Theorem.** For every \(\gamma>966/17\) and every positive integer
\(m\) there are integers \(x,y,z,h\), with \(X=x+\omega y\), such that
\[
 \begin{gathered}
  n=z^3+h Q(X),\qquad h\equiv F(X)\pmod m,\qquad
  X/(1-\omega)\in N L^\times,\qquad |h-F(X)|\ll |z|/m,\\
  |x|\asymp |y|\asymp |z|\asymp |h|\asymp m^\gamma,\qquad
     \gcd(x,y)+\gcd(h,Q(X))\ll1,\\
      -X/z=U_m+O(1/m),\qquad U_m\in\mathcal J .
 \end{gathered}
\]
All the additional arithmetic conclusions of
[Switch](Dec29AGISwitch.md) can again be retained. The direction
\(U_m\) may vary. [NormHeight](Dec29FXNormHeight.md) has fixed
direction and a larger uniform exponent. The present bound is
still much too large for the congruence to force exact equality.

The main step is a different choice of the six coordinates for the
relative norm in the pencil. We exploit a direction tangent to
\(P=1\), so only the scalar value needs accuracy \(O(1/m)\). A
polynomial of degree six describes the leading variation. We
intersect its locus of triple roots with a line in a thin lattice.

## 1. Scale and directions

Use Sections 1 and 2 of [NormHeight](Dec29FXNormHeight.md), including
all the notation there for the local conditions. In this proof
\(t\) denotes a **small real scale**, distinct from the fixed
rational pencil parameter. Take \(\delta>0\) with
\[
                966/17+72\delta<\gamma,\qquad D=m^\delta ,
\]
and use the least positive \(k\) divisible by six giving
\[
             B=p_0^{k/6}\ge D m^{12/17},\qquad
             t=(D/B)^{1/6}\asymp m^{-2/17}.
\]
We first work for sufficiently large \(m\). Put
\[
       \Lambda=\frac{\Delta(1-\omega) B^3}{d^3\pi^k}.
\]
Its modulus is fixed and positive. In the three coefficients
of \(dY=A+\theta b+\theta^2 C\) over \(I=\mathbf Z[\omega]\),
use
\[
                     b=u s+u' v,\qquad s,v\in\mathbf Z ,
\]
where \(u,u'\) are an integral basis of \(I\) from a fixed finite
menu. We choose that basis so that \(V=\Lambda n u^3\) lies in a
small cone around the direction \(-4+\omega\). This is possible by
density of the arguments of primitive Eisenstein integers, followed
by compactness of the circle of rotations. The menu can be chosen
before \(S,p_0,k\), since it works for all rotations. We include
all prime factors of all \(Q(u)\) in \(S\).

There is a point \(U\) near \(U_*\) with \(P(U)=1\) and \(V\)
tangent at \(U\). Indeed if \(V=v_1+\omega v_2\) the ratio of
the two positive coordinates of \(U\), second over first, is
\(\sqrt{-v_1/v_2}\). We take the cone sufficiently small that
\(U\) stays in a compact subarc of \(\mathcal J\) with both
coordinates strictly positive. Define real constants using
the differential \(L_U=dP_U\),
\[
   \ell=L_U(iV),\qquad \alpha=L_U(V^2/U),\qquad
   \beta=[s^2]P(U+sV).
\]
Here \(i\) is the ordinary complex square root of \(-1\).
We have
\[
      \ell\ne0,\qquad \beta>0,\qquad
             \alpha+9\beta\ne0,\qquad \alpha+3\beta\ne0,              \tag{1}
\]
with uniform bounds above and away from zero. Indeed \(L_U(U)=3\)
and \(L_U(V)=0\), so
\(\alpha=-3|V/U|^2\), by the quadratic equation of \(V/U\)
over the reals. At \(U=U_*\), \(V=-4+\omega\), writing
\(a_*=1/\sqrt[3]9\), we have \(\alpha=-21/a_*^2,\ \beta=6/a_*^2\).
The general claim follows by continuity and the finite menu.

The coordinate change in \(b\) leaves the curve argument in
[NormHeight, Section 2](Dec29FXNormHeight.md#2-a-family-of-plane-curves-modulo-the-other-primes)
valid. In the two components the leading terms in \(s\) are
\(nu_j^3s^3\). The all-zero specialization used for Eisenstein
has the same form with two modified nonzero constants. When
\(v\ne0\), the two cubic polynomials in \(s\) are nonproportional
by the distinct embedded values of \(u'/u\). The argument of
[Section 4 there](Dec29FXNormHeight.md#4-selecting-points-in-the-intervals)
also still applies to the nonzero discriminant polynomial in
the first five coordinates. The six linear forms for the roots
now read
\[
      -u'_j v/u_j-A_j/(u_j\theta_i)-\theta_i C_j/u_j .
\]
The leading coefficient of the degree-six polynomial in \(s\)
is \(n^2Q(u)^3\), a unit at every prime involved in this sieve.

## 2. The scaled sextic

Put \(a=A/B\) and \(T_0=\Lambda a^3\). Select the first two
coordinates in intervals of length \(D\) so that
\[
               T_0=U+t^6 E,\qquad |E|\ll1,\qquad
                       c=L_U(E)\asymp1,\quad c>0 .                 \tag{2}
\]
For example center \(a\) at
\((U/\Lambda)^{1/3}(1+C_0 t^6)\), with \(C_0\) sufficiently
large and fixed. The permitted perturbation in \(a\) is \(O(t^6)\),
and \(L_U(U)=3\). This gives (2) for every choice. Select \(A\)
in the required classes and with all polynomial exclusions still
nonzero as polynomials in the remaining variables, by the
one-coordinate sieve of NormHeight. All constants from now on
are uniform in these choices.

Introduce four real variables \(W,K,R,Y_1\) by
\[
       w=\frac{a C}{u^2 B}=t^2 W+i t^5 K,\qquad
       \tau=\frac b{uB}=t R+i t^4 Y_1 .
\]
In the relative norm formula,
\[
 \mathcal T=\Delta\eta
           =T_0+V(\tau^3-3w\tau)+\frac{V^2}{T_0}w^3 .               \tag{3}
\]
For bounded \(W,K,R,Y_1\) we have
\[
      t^{-6}(P(\mathcal T)-1)=f(R,W,K,Y_1)+O(t^3)                   \tag{4}
\]
with the sextic
\[
 f=c+\alpha W^3+3\ell\big((R^2-W)Y_1-KR\big)
                     +\beta(R^3-3WR)^2.
\]
Indeed the displacement at order \(t^3\) is
\(V(R^3-3WR)\), annihilated by \(L_U\). At order \(t^6\)
the displacements are \(E\),
\(3iV((R^2-W)Y_1-KR)\), and \(V^2 W^3/U\).
The quadratic Taylor term on the order-three displacement
supplies the last square in \(f\). The neglected terms in
\(P(\mathcal T)\) are \(O(t^9)\).

Write \(\lambda=t^{1/4}\) and aim at
\[
                 f=O(t^{5/2})
        \quad\text{on an interval in \(R\) of length }O(t^{3/4}).
                                                                         \tag{5}
\]
Then (4) gives \(P(\mathcal T)=1+O(t^{17/2})=1+O(1/m)\),
and (3) gives \(\mathcal T=U+O(t^3)\).


## 3. A line meeting the triple-root locus

The equations \(f=f_R=f_{RR}=0\) hold on the following curve
parametrized near \(R=0\),
\[
\begin{aligned}
 0&=c+(\alpha+9\beta)W^3-36\beta W^2R^2-3\beta WR^4+10\beta R^6,\\
 K&=\frac{\beta}{\ell}(16WR^3-8R^5),\\
 Y_1&=\frac{\beta}{\ell}(-5R^4+12WR^2-3W^2).
\end{aligned}                                                       \tag{6}
\]
These formulas follow by substitution. The implicit solution
\(W(R)\) near \(W_0=\sqrt[3]{-c/(\alpha+9\beta)}\) is smooth on
a uniform neighborhood of zero by (1) and (2). Denote the
remaining functions by \(K(R),Y_1(R)\). Expanding gives
\[
\begin{aligned}
 W(R)&=W_0+12\beta R^2/(\alpha+9\beta)+O(R^4),\\
 W'(R)&=c_1 R+O(R^3),\qquad K'(R)=c_2 R^2+O(R^4),\\
 f_W&=c_3+O(R^2),\qquad f_K=-3\ell R,
\end{aligned}
\]
where \(f_W,f_K\) are evaluated on the curve and
\[
       c_1=24\beta/(\alpha+9\beta),\quad
       c_2=48\beta W_0/\ell,\quad
       c_3=3(\alpha+3\beta)W_0^2
\]
are bounded and bounded away from zero.

Changes of \(C\) by \(M_0 I\), retaining its fixed local class,
give a lattice of changes in \((W,K)\) of covolume
\[
                \asymp B^{-2}t^{-7}=D^{-2}t^5 .
\]
Thus there is a nonzero change \(d_*=(d_W,d_K)\) with
\[
                  L_*:=|d_W|+\lambda|d_K|
                         \ll t^{5/2}/D .                             \tag{7}
\]
For example apply the planar convex body theorem to this
diamond, of area \(\asymp t^5/(\lambda D^2)\). Let the
corresponding change of \(C\) be \(C_*\).

Choose a sign \(\varepsilon\in\{1,-1\}\) such that, throughout
\(|R-\varepsilon\lambda|\le c_4\lambda\) for some fixed small
\(c_4>0\), both bounds hold,
\[
\begin{aligned}
 |d_W K'(R)-d_K W'(R)|&\gg \lambda^2 |d_W|+\lambda|d_K|,\\
 |d_W f_W+d_K f_K|&\gg L_* .                                        \tag{8}
\end{aligned}
\]
To see this, first suppose \(|d_W|\ge |d_K|\). Then the second
bound holds with either sign for sufficiently small \(t\).
In the first bound choose the sign so the terms
\(c_2 d_W R^2,-c_1 d_K R\) do not cancel. In the other case
the first bound holds for both signs, and we choose the sign
so \(c_3 d_W,-3\ell d_K R\) do not cancel. All the displayed
remainder terms are smaller by a factor \(O(\lambda^2)\) than
the corresponding contributions in these estimates.

Set \(R_*=\varepsilon\lambda\). Choose a base value \(C_b\) by
centering its two coordinate intervals of length \(D\) at the
point of the real plane giving \((W(R_*),K(R_*))\). Choose
both integers by the one-coordinate sieve, so that the local
classes hold and the excluded polynomials are nonzero as
polynomials in \(v\). At \((W_b,K_b)\) corresponding to \(C_b\),
\[
                W_b-W(R_*)=O(t^4),\qquad K_b-K(R_*)=O(t).
\]
The line through \((W_b,K_b)\) in direction \(d_*\) meets the
curve \((W(R),K(R))\) in the neighborhood of (8). In fact
\[
            d_W(K(R)-K_b)-d_K(W(R)-W_b)
\]
has magnitude \(O(|d_W|t+|d_K|t^4)\) at \(R_*\), while its
derivative has constant sign and magnitude bounded below as
in (8). The change on either side is therefore
\(\gg\lambda^3 |d_W|+\lambda^2 |d_K|\), which dominates.
Let \(R_c\) be a zero. For a real \(j_0\) we thus have
\[
           (W_b,K_b)+j_0d_*=(W(R_c),K(R_c)).
\]

## 4. Rounding and the sieve

Choose \(v\) in an interval of length \(D\) centered at the
value giving \(Y_1(R_c)\), using
\(\operatorname{Im}\tau=\operatorname{Im}(u'/u)v/B\).
Keep its fixed local class and require that all exclusions
hold for \(C=C_b\). This is possible by the same one-coordinate
sieve. We have \(Y_1=Y_1(R_c)+O(t^2)\). With \(v\) now fixed,
use the real line \((W,K)=(W_b,K_b)+j d_*\) for the next step.
At \(R=R_c,\ j=j_0\), the value of \(f\) is \(O(t^2)\).
The derivative in \(j\) is bounded below in magnitude by a
fixed multiple of \(L_*\) by (8), even for
\(|j-j_0|\le C_5 t^2/L_*\) with any fixed \(C_5\) and sufficiently
small \(t\). Indeed the changes in \(W,K,Y_1\) are then
\(O(t^2), O(t^{7/4}), O(t^2)\), respectively, and
\(f_K=-3\ell R_c\) is unchanged. The derivative also has
magnitude \(O(L_*)\). For sufficiently large \(C_5\) there is
therefore a real \(j_1\) in this interval giving \(f=0\).

Choose an integer \(j\) within distance \(D\) of \(j_1\),
with all exclusions valid for \(C=C_b+j C_*\). Indeed each
required polynomial in \(j\) is nonzero at \(j=0\) by the
choice of \(v\), over \(\mathbf Q\) for the discriminant
and over \(\mathbf F_p\) for each \(p\mid M\). Their degrees are
uniformly bounded, so the one-coordinate sieve applies.
The local classes of \(C\) are unchanged. This completes the
choice of the first five coordinates. All are \(O(B)\),
since \(W,K,Y_1\) remain bounded. By (7) and the derivative
bound, at the chosen lattice point and \(R=R_c\) we have
\[
      f=O(t^{5/2}),\qquad f_R=O(t^{7/4}),\qquad
           f_{RR}=O(t^2),\qquad f_{RRR}=O(t^{1/4}).                 \tag{9}
\]
For the derivative estimates compare with the triple root in
(6). The displacements in \(W,K,Y_1\) are still
\(O(t^2), O(t^{7/4}), O(t^2)\). The second derivative does not
depend on \(K\), and \(f_{RRR}=\beta(120R^3-144WR)\).

Finally choose \(s\) in an interval of length \(D\sqrt M\) centered
at the value giving \(R_c\), by the weighted sieve of
[NormHeight, Section 4](Dec29FXNormHeight.md#4-selecting-points-in-the-intervals).
This changes \(R\) by
\[
         O(D\sqrt M/(Bt))=O(t^5\sqrt M)=O(t^{3/4})
\]
since \(M\le m\) and \(t\asymp m^{-2/17}\). Taylor's formula and
(9) give (5). In particular \(s=O(B)\). The nonvanishing
conditions from the first five coordinates allow precisely
the same discriminant sieve and modular lifting as before.

## 5. Completion of the row

The progression for the pencil parameter \(l\), including
the exact-valuation restrictions, is the one from
[NormHeight, Section 5](Dec29FXNormHeight.md#5-height-and-arithmetic-conditions).
Its step is \(O(m B^{12})\). Our choice of \(\delta\) gives
\[
              6+72(12/17+\delta)=966/17+72\delta<\gamma .
\]
We can therefore take \(l\asymp m^{\gamma/6}\) as there.
This gives integrality, all congruences, the gcd and norm
assertions, and the additional conditions of Switch.

As \(P(\mathcal T)=1+O(1/m)\), the point
\(U_m=\mathcal T/P(\mathcal T)^{1/3}\) lies on \(P=1\) and
differs from \(\mathcal T\) by \(O(1/m)\). It lies in
\(\mathcal J\) for sufficiently large \(m\) since
\(\mathcal T=U+O(t^3)\). Thus the leading terms give
\[
         -X/z=U_m+O(1/m),\qquad
            -h/z=1/Q(U_m)+O(1/m)=F(U_m)+O(1/m).
\]
The claimed size and defect bounds follow. For each of the
finitely many smaller moduli use a fixed sufficiently large
multiple as before, enlarging the implied constants. This
proves the theorem.


## Lean coverage

[NormArc](Dec29FXNormArc.lean) checks the exact sextic expansion
in \(R\), the triple-root equations (6), the exact expansion in
\(W,K,Y_1\), and the two-variable expansion of the first equation
of (6). [NormArcError](Dec29FXNormArcError.lean) proves the
Taylor estimate from bounds of the form (9), using the fourth root
of the scale in this paper as the real variable there. It also
checks the final exponent inequality. Both files replayed with
only the three standard axioms listed in their output. The real
scaling (3)–(4), choice of lattice direction, uniform implicit
estimates, sieving and global theorem are paper arguments.
