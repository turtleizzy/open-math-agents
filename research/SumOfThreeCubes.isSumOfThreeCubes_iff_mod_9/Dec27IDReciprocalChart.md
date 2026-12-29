# A 3-adic obstruction for an arbitrary polynomial total

Suppose $L\in\mathbb Q^\times$, $e>0$, $3\nmid e$, and
$S=\sum_{i=0}^m s_i t^i\in\mathbb Q[t]$ with $s_m\ne0$. Write $v=v_3$,
$d=e+3m$ and
\[
              r_*=\frac{v(L)-1/2-3v(s_m)}{d}.
\]
**Theorem.** If
\[
          v(s_i)+i r_*\ \ge\ v(s_m)+m r_*
                     \quad(0\le i\le m),                         \tag{1}
\]
there are no rational functions $x,y,z\in\mathbb Q(t)$ with
\[
            x+y+z=S,\qquad x^3+y^3+z^3=L/t^e .
\]
No degree or pole condition on the coordinates is needed. The weak
inequality includes ties in the 3-adic initial form of the total.

For example, the total $1+q t^k$ with $q\in\mathbb Q^\times$ and
$k>0$ requires
\[
                       v(q^e L^k)>k/2 .
\]
This follows by substituting $m=k$ in (1). It adds an effective
restriction to the [finiteness result](Dec26RSGapTotal.md).

For the weight $\rho$ and index $j$ of the
[leading-pair theorem](Dec27IDReciprocalFace.md), we must therefore
have $j<m$. Indeed $j=m$ would put
$\rho=(v(L)-3v(s_m))/d>r_*$, and a leading monomial active at $\rho$
is active at all smaller weights. In particular the extra root and
extra unit on the right in that theorem apply unconditionally.

This is a proof on paper extending the
[wild inertia argument for monomials](Dec26RSMonomialTotal.md).
The [Lean file](Dec27IDReciprocalChart.lean) checks only the identities
for the two-division root, the second chart and the translation action.
Neither theorem decides existence outside its stated restrictions or
settles representability at isolated integer levels.

## A smooth model at three

With $N=L/t^e$, consider the curve
\[
                   S^3-6X(X-S)^2=N .                            \tag{2}
\]
The projection to $t$ has degree three and a single geometric point
over zero, totally ramified. The order of a root at zero in the base
valuation must be $-e/3$ by (2), so the cubic is irreducible even over
the algebraic closure of the constants.

Take the roots $a_0,a_1,a_2$ of $1-6a(a-1)^2$. They have valuation
$-1/3$, so wild inertia permutes them transitively. Their differences
all have the same valuation $-1/6$, using the discriminant $-108$
and leading coefficient $-6$. Put $\Delta=a_1-a_0$,
$b=(a_2-a_0)/\Delta$ and choose $\lambda$ with
\[
                   \lambda^d=L/(-6\Delta^3 s_m^3).
\]
Thus $v(\lambda)=r_*$. Work over a finite Galois extension containing
these constants. With
\[
   h=\lambda/t,\qquad R=S(t)/(s_m t^m),\qquad
   V=(X-a_0 S(t))/(\Delta s_m t^m)
\]
equation (2) becomes
\[
                     V(V-R)(V-bR)=h^d .                         \tag{3}
\]
Here $R$ is a polynomial in $h$ of degree at most $m$ with constant
one and integral coefficients by (1). The reductions of $b$ and $b-1$
are nonzero. A wild inertia element cyclically permuting the three
roots sends $\Delta$ to $(b-1)\Delta$, and hence $b$ reduces to two.
Indeed for any nonzero scalar in our field the ratio of its conjugate
by wild inertia to itself reduces to one, since this ratio on residues
gives a homomorphism from a 3-group to a group of order prime to three.

The affine reduction of (3) is
\[
                         V^3-\bar R^2 V=h^d .
\]
It is smooth. The derivative in $V$ can vanish only at $\bar R=0$,
where $h\ne0$ and the derivative in $h$ does not vanish since $3\nmid d$.
The following charts at infinity give a direct check of good reduction,
also when $\bar R$ is nonconstant.

Put $u=1/h$, $a=\lfloor d/3\rfloor$, $Y=u^{a+1}V$,
$H=u^a R(1/u)$. This last polynomial is integral since $a\ge m$.
Then
\[
           Y(Y-uH)(Y-buH)=u^{3-(d-3a)}.
\]
If $d-3a=2$ this equation is smooth at $u=0$ by the derivative in $u$.
If $d-3a=1$ use $z=u/Y$ instead. The equation is
\[
                z^3=u(1-zH)(1-bzH).
\]
This too is smooth at $u=0$. The coordinate transformations are
isomorphisms over $u\ne0$, since $Y$ and $z$ there are units by the
equations. In each case the affine charts give a finite flat cover of
the projective line of degree three by monicity. The model is proper,
and smooth everywhere since the nonsmooth locus is closed and misses
the special fiber. The special fiber is geometrically irreducible:
every component must meet the fiber over $u=0$ by finiteness and
properness, and there is just one smooth point there.

## Inertia and two-descent

A wild inertia element sending $a_0$ to $a_1$ acts on the special
fiber by $h\mapsto h,\ V\mapsto V-\bar R$, up to inversion. Indeed
the ratios for $\Delta,\lambda$ reduce to one, and the change of
origin in $X$ contributes the displayed translation. These coordinate
changes extend across infinity by normalization of the finite cover
of the projective line. This nontrivial order-three action has quotient
the $h$-line since the projection has degree three. The sum of its
three powers vanishes on the Jacobian by norm and pullback. Consequently
there are no nonzero fixed classes of order two. Good reduction
injects prime-to-three torsion compatibly with inertia, so the smooth
projective curve $C$ of (2) satisfies
\[
                              J(C)(\mathbb Q)[2]=0 .
\]

For completeness, the two-descent argument works here without any
further exclusions on $L$. Put $K=(S^3-N)/3$. The
[total plane](ramified_total_sum.md) has completed-square model
\[
                  y_0^2=x_0^3+(Sx_0+K/2)^2 .
\]
The cubic on the right has root $\theta=-(S-X)^2$ with $X$ as in
(2), and $K=-2X\theta$ recovers $X$. The two-division field of this
root is thus $\mathbb Q(C)$. For a finite rational point over
$\mathbb Q(t)$ the divisor of $x_0-\theta$ on $C$ is even. Indeed
its norm is a square. At zero the single place of residue degree one
suffices. At infinity divide $x_0,\theta$ by $t^{2m}$, obtaining the
good total-$s_m$, level-zero model. Elsewhere at poles of $x_0$ use
the monic cubic, with $\theta$ integral. At each remaining place
the three roots reduce distinctly except where $N=S^3$ or $S^3/9$.
There $S$ is nonzero and the cubic in $X/S$ has one simple and one
double root with distinct values of $\theta$. They give exactly two
places of residue degree one because the affine curve (2) is smooth
for $t\ne0,\infty$ by (3). Thus at most one place can give a positive
order of $x_0-\theta$ and its residue degree is one. The norm again
gives evenness.

The half-divisor is principal by vanishing of the rational two-torsion.
A defining function may be taken over $\mathbb Q$ by Hilbert 90.
The remaining constant is a square by the norm of odd degree. The
[odd-degree two-descent map](https://doi.org/10.1006/jnth.1995.1044)
therefore gives $E(\mathbb Q(t))=2E(\mathbb Q(t))$. By finite generation
this is a finite group. Torsion injects into the good fiber at infinity
in residue characteristic zero. The only rational points of the
level-zero plane with nonzero total are its three boundary points by
Fermat's theorem for exponent three. All three already occur as
rational sections. This excludes any affine triple.
