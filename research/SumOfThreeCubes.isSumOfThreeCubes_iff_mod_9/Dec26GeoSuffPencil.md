# An exact integrality test on the whole pencil through a flex

Let $v=v_3$, let $v(n)=1$, and consider any $P=(x,y,z)\in\mathbb Z_3^3$ with $x^3+y^3+z^3=n$ and $x\ne y$. Write
$$
 L=x+y,\quad \delta=x-y,\quad d=v(\delta),\qquad
 t_*=-\frac{x^2-xy+y^2}{z^2}.
$$
All three coordinates are the same unit modulo three by the cubes modulo nine. In particular $L$ is a unit, $d\ge1$ and $t_*\equiv-1\bmod3$. For any $t\in\mathbb Q_3$ set $s=z-tL$. Intersect the original cubic with the plane
$$
                     z'=t(x'+y')+s .
$$
Whenever the section is smooth use the boundary flex $O=[1:-1:0:0]$ as its elliptic origin.

**Theorem.** For every integer $m$, the point $[m]P$ is affine and integral at three precisely when $h\nmid m$, with $h$ in the following table.

| Condition | $h$ |
| --- | --- |
| $v(t-t_*)\le d$ | 2 |
| $v(t-t_*)>d$ and $d=1$ | 3 |
| $v(t-t_*)>d$ and $d\ge2$ | 4 |

In particular, at every slope outside $t\equiv -1\bmod3$ the point has infinite order, and the integral indices are exactly the odd ones. For the double to be integral the slope must belong to one ball modulo $3^{d+1}$. The center depends only on $P$. The same description applies to all three choices of the distinguished coordinate. The result is local at three and does not control the other primes of a denominator.

The [Lean file](Dec26GeoSuffPencil.lean) checks the exact test for the double in integral numerator coordinates, the polar and cube-sum identities, the short Weierstrass equation and a tangent factorization. The following proof for arbitrary indices uses the reduction subgroup of an elliptic curve over $\mathbb Q_3$ outside the formalization.

## Direct test for the double

Write $P=(a,b,c)/D$ in integers with $3\nmid D$ and $t=p/q$ with $p,q$ not both divisible by three. Put
$$
 E=q(a^2-ab+b^2)+pc^2,\qquad g=3^{\min(v(E),v(a-b))},\quad
 h_0=(a-b)/g,\qquad r=E/g.
$$
A tangent direction is
$$
 (i,j,l)=(qa h_0-r,qb h_0+r,p(a+b)h_0).
$$
Its first two coordinates sum to $q(a+b)h_0\ne0$, and $a^2 i+b^2 j+c^2 l=0$. Put $f=(i^3+j^3+l^3)/3$ and $B=ai^2+bj^2+cl^2$. The third intersection has projective coordinates
$$
                   (fa-Bi,fb-Bj,fc-Bl,Df).
$$
It is the negative of the double. Negation interchanges the first two coordinates, since those two points and $O$ lie on a line. The residue checks in **slope_criterion** prove that $f$ is integral and that the displayed point has an affine denominator prime to three precisely when $3\mid r$. In that case $f$ itself is a unit. Otherwise $f$ is divisible by three and the difference of the first two numerators is a unit, also covering a point at infinity. In the Lean statement the final denominator is $f$ since the common factor $D$ has no effect on this test. Now $3\mid r$ means $v(E)>v(a-b)$. This forces $q$ a unit and gives exactly $v(t-t_*)>d$.

## Two integral Weierstrass equations

Temporarily write $u=3^{\max(0,-v(t))}$, $T=ut$, $R=us$, $M=u^3n-R^3$. Take $u=1$ at $t=0$. The equation
$$
 Y^2=X^3+A X+B
$$
with
$$
 X=12(u^2n-R^2 z)/L,\quad Y=36M\delta/L,\qquad
 A=-432 n R T^2u,\quad B=-432(M^2+4n(nu^3+R^3)T^3)
$$
follows by expansion. These formulas are a projective linear change of the plane coordinates. Indeed $uX+12R^2T=12M/L$ and $M\ne0$ since $n$ is not a cube. The origin maps to the Weierstrass infinity. The inverse is given by the last identity together with $\delta=LY/(36M)$ and the plane equation. In these formulas the same letters $L,\delta,z$ can refer to any variable point of the fixed plane.

If $t\not\equiv-1\bmod3$, then $R,M$ are units, since $R=uz-TL$ at the original point and $u+T$ is a unit. Use this model without further changes. Its coefficients have $v(A)\ge4$, $v(B)=3$ and the singular residue is $(0,0)$. All integral triples on the plane give that reduction. Conversely at a point reducing to $(0,0)$ one has $v(X)=1$ and $v(Y)\ge2$, since $v(X)\ge2$ would force $v(Y^2)=3$. Dividing by 27 gives $(X/3)^3\equiv M^2\equiv1\bmod3$ and thus $X/3\equiv1$. The inverse formula for $L$ gives a unit because $u+T\not\equiv0$. Both $\delta$ and $z=(u^2 n-X L/12)/R^2$ are integral.

If $t\equiv-1\bmod3$, then $u=1$, $R=s\equiv0\bmod3$ and $v(M)=1$. Divide $X,Y,A,B$ by $9,27,81,729$ respectively and reuse their letters. Thus
$$
 X=4(n-s^2z)/(3L),\quad Y=4M\delta/(3L),\qquad
 A=-16ns t^2/3,\quad B=-16(M^2+4n(n+s^3)t^3)/27.
$$
Here $v(A)\ge1$ and $B\equiv1\bmod3$. For the latter use $1+4t^3\equiv-3\bmod9$ and expand the numerator, whose other terms with $s^3$ are divisible by $3^4$. The singular reduction is $(-1,0)$. An integral triple has $X\equiv -1$ because $L$ reduces to the negative of the common unit $n/3\bmod3$. Conversely this singular reduction makes $L=4M/(3X+4s^2 t)$ a unit and $\delta=3LY/(4M)$ integral, whence all three coordinates are integral.

In both cases integrality is therefore exactly **singular reduction**. This argument also excludes any new boundary points from the singular-reduction set, since the inverse denominators are nonzero in each direction.

## The order modulo nonsingular reduction

Let $E_0$ be the subgroup of points with nonsingular reduction for the model in use. Reduction maps it homomorphically to the nonsingular group of the reduced cubic, with torsion-free kernel over $\mathbb Q_3$. These facts for an integral Weierstrass equation follow from the reduction and formal-group statements in [Tate, The arithmetic of elliptic curves, pp. 188–189](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356556735_0023/PPN356556735_0023.pdf#page=196). The group modulo three here has three nonsingular points, including infinity. The desired $h$ is the order of $P$ in $E(\mathbb Q_3)/E_0$.

Let $\lambda=(3X^2+A)/(2Y)$ be the tangent slope at $P$. In the first case $v(\lambda)=3-v(Y)=1-d\le0$. Therefore $2P$ has nonsingular reduction. For negative valuation it reduces to infinity, and for valuation zero its abscissa $\lambda^2-2X$ is a unit. This proves $h=2$. Also $2P\ne O$ since $x\ne y$. A nonzero torsion point of $E_0$ would have order three and unit abscissa $X_2$, as the kernel is torsion-free. But
$$
             3X_2^4+6A X_2^2+12B X_2-A^2=0
$$
for order three by the duplication formula, and the leading term has strictly smaller valuation than any other. Hence $P$ has infinite order.

In the second case the factorization
$$
 (n-s^2z)^2-ns(z-s)^2=(n-s^3)(n-s z^2)
$$
gives $\lambda=2(n-s z^2)/(L\delta)=2z^2(t-t_*)/\delta$. Thus $v(\lambda)\le0$ again gives nonsingular reduction of $2P$, and $h=2$. Otherwise $2P=(X_2,Y_2)$ reduces to the same singular point since
$$
 X_2-X=\lambda^2-3X,\qquad Y_2=-Y-\lambda(X_2-X).
$$
Here $v(X_2-X)=1$ and $v(Y)=d$. The slope for adding $P$ to $2P$ is
$$
                -2Y/(X_2-X)-\lambda.
$$
If $d=1$ it is a unit and the abscissa of $3P$ differs from $-1$ modulo three. Thus $h=3$. If $d\ge2$ that slope is divisible by three, and $3P$ is still singular in reduction. We have $v(Y_2)\ge2$ and
$$
 3X_2^2+A=2Y\lambda+3(X_2-X)(X_2+X)
$$
has valuation two by the second term. If $Y_2=0$, then $4P=O$. Otherwise the slope at $2P$ has nonpositive valuation, and $4P$ has nonsingular reduction again. This proves $h=4$.

## Examples

On $P=(1,4,7)$ at $n=408$ choose $t=-1$. The first two multiples after $P$ are $(-20,35/2,29/2)$ and $(3/7,59/9,316/63)$. Here $d=1$ and $h=3$.

On $P=(1,10,4)$ at $n=1065$ choose $t=-4$. Here $t_*=-91/16$, $d=2$ and $h=4$. The model has $A=-4362240$, $B=10930963408$ and $P$ maps to $(-988,119484)$. Its double gives $(4420/367,5569/2569,-22724/2569)$. The third multiple still has denominators prime to three. The fourth has first coordinate $614981233062871/83121726089871$, whose denominator is divisible by three.

## Varying the plane at a fixed rational point

Suppose $n=3k$ with $3\nmid k$ and $P$ is rational and integral at three with pairwise distinct coordinates. Let us allow all three distinguished coordinates and arbitrary smooth rational slopes. The complete list of nonzero indices attainable with integral reduction at three is given below. Each permissible index is attained on infinitely many smooth rational planes on which $P$ has infinite order.

| Residues of the three affine coordinates modulo nine | Permissible $m$ |
| --- | --- |
| All distinct | $6\nmid m$ |
| Exactly two equal | $12\nmid m$ |
| All equal | $4\nmid m$ |

Indeed the open ball of slopes giving each indicated $h$ contains infinitely many rationals. There are finitely many singular fibers since the slope zero fiber $x'^3+y'^3=n-z^3$ is smooth. A torsion $P$ would satisfy $[36]P=O$ because $h$ divides 12 and $[h]P$ would have order dividing three. The equality $[36]P=O$ is closed on the smooth locus by the group law, and fails at slope zero. Removing all its solutions still leaves infinitely many rational slopes. The table follows by taking the union of the permissible sets for $h=2$ and each of the available $h=3,4$.

Write $x_i=\epsilon+3u_i$ with $\epsilon\in\{1,-1\}$ the common residue representative. Expanding cubes gives $k\equiv\epsilon+3\sum_i u_i\bmod9$. Thus the middle row applies to every point when $k\not\equiv\pm1\bmod9$. In the remaining cases the last row always occurs for some point. The [bounded return charts](BoundedThreeReturnCharts.lean) numbered 10 and 19 both reduce in their four coordinates $(a,b,c,D)$ to $(5,5,5,8)$ modulo nine for every input, as can be checked directly on the coefficients. The [rescalings and sign change](bounded_three_return.md) preserve equality of the three residues.

To get pairwise distinct coordinates starting from any rational triple $P$ integral at three, take tangent directions $V$ with $\sum P_i^2 V_i=0$ and $V_i\equiv1\bmod3$. There are infinitely many rational directions since any two entries determine the third with the stated residue. The third intersection
$$
 P-\frac{\sum P_iV_i^2}{(\sum V_i^3)/3} V
$$
is integral at three with all pair differences unchanged modulo nine. The numerator in the fraction is divisible by three and its denominator is a unit. The tangent section is geometrically irreducible. In fact no line through $P$ lies on the surface. In affine coordinates a line would have direction $V$ with both $\sum P_i^2V_i=0$ and $\sum P_iV_i^2=0$, as well as $\sum V_i^3=0$. To see directly that this is impossible, the four column vectors of coefficients of the four cubed linear forms on a projective line must fall into proportional pairs. Indeed any four distinct projective linear forms have independent cubes by the Vandermonde determinant, and the same holds for fewer distinct forms. All four forms are nonzero since $P$ has four nonzero coordinates. Consequently the form of the homogenizing coordinate pairs with a spatial one, forcing that spatial coordinate of $P$ to have cube $n$. A reducible plane cubic singular at $P$ must contain a line through $P$, since an irreducible conic is smooth. This proves the assertion. Only finitely many directions can now land on any coordinate equality plane, by Bézout and the nonvanishing of the quadratic form $\sum P_iV_i^2$ on the tangent vector space. For the last nonvanishing the ambient quadratic form is nondegenerate in three variables, so has no totally isotropic subspace of dimension two.

In particular every level $v_3(n)=1$ admits infinitely many smooth rational planes with a rational nontorsion mark whose multiples of **every index outside $4\mathbb Z$**, are affine and integral at three on the selected plane. In the middle row two planes suffice to attain all indices outside $12\mathbb Z$. The charts give the mark and the slope ball for $h=4$ gives the first claim. This remains a one-prime conclusion.

## Exactly which planes have torsion boundary

This classification also applies to $v_3(n)\equiv2\bmod3$, and requires no initial affine point. Let $n\in\mathbb Q^\times$ with $3\nmid v_3(n)$ and suppose
$$
 z=t(x+y)+s
$$
is a smooth plane section for rational $s,t$. The boundary consists of $O$ and two distinct geometric points $T,-T$. Then
$$
              T\text{ is torsion}\quad\Longleftrightarrow\quad
              st(t+1)=0 .
$$
In these three cases $T$ has exact order three. In every other case the sequence $[3^j]T$ has pairwise distinct abscissas. Thus on this range of levels the [cyclic sieve](cyclic_flex_integral_sieve.md) using a boundary subgroup can only use the radial planes, the fixed-coordinate planes and the fixed-total planes within this pencil. The omitted vertical plane $x+y=\mathrm{constant}$ has just one geometric point at infinity, of multiplicity three.

To prove this, put $\Delta=1+4t^3$ and $r^2=-\Delta/3$. Since $t$ is rational, $\Delta\ne0$. At infinity the two points other than $O$ have $(x-y)/(x+y)=\pm r$. The unscaled short model above with $u=1$ gives
$$
 X_T=-12s^2 t,\qquad Y_T=36(n-s^3)r,\qquad
 \lambda_T=-6st^2/r,\qquad
 X_{2T}-X_T=36s^2t(1+t^3)/\Delta .
$$
Here $Y_T\ne0$. Hence $X_{2T}=X_T$ is equivalent to $[3]T=O$, giving exactly the three indicated factors.

In the other cases divide the original affine coordinates by $s$, so that we may take $s=1$ with new level $\rho=n/s^3$. Write
$$
 w=v(\rho),\quad a=\min(0,w),\quad b=v(t),\quad
 j=\lfloor\max(0,-b)/2\rfloor+\lceil -a/3\rceil.
$$
Our assumption implies $w\ne0$, so $v(\rho-1)=a$. Extend the valuation to the field of $r$, still normalized by $v(3)=1$. Scale the short coordinates by $X\mapsto 3^{2j}X$, $Y\mapsto 3^{3j}Y$. In this model
$$
 v(A)=3+w+2b+4j\ge1,\qquad
 v(B)\ge 3+2a+\min(0,3b)+6j\ge0 .
$$
Now $v(X_T)=1+b+2j\ge0$ and $v(\lambda_T)=1+2b-v(r)+j\ge1$. For the chord joining $T$ and $2T$, the slope is $-2Y_T/(X_{2T}-X_T)-\lambda_T$. The first term has the following valuation in the scaled model.

| Slope class | $v(2Y_T/(X_{2T}-X_T))$ |
| --- | --- |
| $b<0$ | $-1/2+b/2+a+j$ |
| $b\ge0$, $t\not\equiv-1\bmod3$ | $-1/2-b+a+j$ |
| $t\equiv-1\bmod3$ | $1-v(1+t^3)+a+j$ |

Every entry is strictly negative. In the last row $v(\Delta)=1$ and $v(1+t^3)\ge2$. The abscissa of $3T$ therefore has negative valuation, since $X_T$ and $X_{2T}$ are both integral.

Finally on any such short model, if $v(X_Q)=c<0$, then $v(Y_Q)=3c/2$ and $v(\lambda_Q)=1+c/2$. Consequently $v(X_{2Q}-X_Q)=1+c$, and the slope for adding $Q$ to $2Q$ has valuation $c/2-1$. This proves
$$
                         v(X_{3Q})=c-2
$$
and finishes the proof. The argument uses only $v(\rho-1)=\min(0,v(\rho))$, so the nontorsion statement for $st(t+1)\ne0$ also holds whenever this last equality holds and the section is smooth.

## A finite criterion on every plane with a rational unit

Let $n$ be a noncube integer. On a smooth rational plane section let $U$ be the affine part of the cubic. There is a nonconstant rational regular function with regular inverse on $U$ exactly when, up to a permutation, the plane is
$$
                qz=p(x+y)+r,\qquad p,q,r\in\mathbb Z,\quad q\ne0 .
$$
This description includes all the nonvertical planes treated above, regardless of torsion. In fact the divisor of a unit is supported on the boundary and rational. If the boundary consists of one Galois orbit, degree zero forces this divisor to vanish. The boundary has degree three with multiplicities. If there are at least two orbits, one consists of one rational point. The only rational boundary points are the three permutations of $O$ up to projective equivalence, by Fermat's theorem for exponent three. A plane containing $O$ has the displayed shape or is vertical. Each vertical section has just one boundary point. Conversely on a plane of the displayed shape $L=x+y$ has regular inverse since
$$
 M=q^3 n-r^3=L\big(q^3(x^2-xy+y^2)+C(L)\big),\qquad
 C(d)=p(p^2d^2+3prd+3r^2).
$$
Here $M\ne0$ and $L$ is nonconstant as the smooth cubic is not a line. The divisor of $L$ is $2[O]-[T]-[-T]$, since the line $L=0$ in this plane meets the cubic triply at $O$.

For each nonzero signed divisor $d$ of $M$ put
$$
 N(d)=4M/d-4C(d)-q^3 d^2,\qquad B(d)=N(d)/(3q^3).
$$
An integer triple on the plane exists exactly when some $d$ satisfies
$$
 q\mid pd+r,\qquad 6q^3\mid N(d)-3q^3 d^2,\qquad
 B(d)\text{ is a square in }\mathbb Q .
$$
Indeed $B(d)$ is then integral, so its square root $w$ is integral and congruent to $d$ modulo two. Take $x=(d+w)/2$, $y=(d-w)/2$ and $z=(pd+r)/q$. Conversely take $d=L$ and $w=x-y$. The [Lean file](Dec26GeoSuffPencil.lean) checks the two directions in the equivalent form with the auxiliary integers $e=M/d,w,z$, as well as the polynomial identity for $M$ and the identities at $T$.

Consequently there is a finite cyclotomic character test for integral solubility on **all** such $U$. More explicitly, one can use a modulus $H$ equal to $6|q|^3$ times at most $\lceil\log_2(2\tau(|M|)+1)\rceil$ distinct auxiliary primes. The section has an integer triple if and only if there is an adelic point integral at every finite prime and orthogonal to all the classes $(\chi,L)$ for characters of $\mathrm{Gal}(\mathbb Q(\zeta_H)/\mathbb Q)$. This extends the [radial character test](flex_character_integrality.md), with the same reciprocity and prime-selection argument.

For detail, collect the nonsquare classes of $B(d)$ for divisors passing the first two tests. If their number is $k>0$, choose $\lceil\log_2(k+1)\rceil$ elements in the Galois group of the field generated by their square roots so that every class has its square root negated by at least one element. Such a choice exists since independent uniform choices leave an expected number of uncovered classes less than one. Use Dirichlet's theorem in the cyclotomic field containing this multiquadratic field to realize the elements by distinct primes avoiding $6qM$ and the nonzero values of $B(d)$ in the list. If $k=0$, no extra prime is needed.

For the asserted adelic point take $d$ with the sign of $L$ at the real place and valuations $v_\ell(L_\ell)$ at finite primes. The factorization of $M$ proves $d\mid M$. The idèle $L/d$ is positive at the real place and a unit at every finite place. Orthogonality and reciprocity give $L_\ell/d\equiv1\bmod\ell^{v_\ell(H)}$ at every prime dividing $H$, since characters separate elements of $(\mathbb Z/H\mathbb Z)^\times$. Thus both $L_\ell$ and $M/L_\ell$ agree with $d$ and $M/d$ respectively modulo these prime powers. Applying the plane equation and $N(L_\ell)=3q^3(x_\ell-y_\ell)^2$ at primes dividing $6q$ gives the first two tests. At each auxiliary prime $B(d)$ is a square modulo that prime, proving that the divisor cannot occur in the nonsquare list. Conversely the diagonal adelic point of an integer triple is orthogonal by reciprocity.

This finite criterion still depends on the plane. No argument here finds, for an arbitrary admissible level, a plane passing the criterion.
