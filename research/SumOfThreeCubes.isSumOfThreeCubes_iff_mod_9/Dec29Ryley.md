# Two cubic norm systems at the same prime denominator

Fix a signed cube-free integer $n$ with $v_3(n)=1$. Put $\theta^3=n$,
$\omega^2+\omega+1=0$, $I=\mathbb Z[\omega]$, $K=\mathbb Q(\theta)$
and $L=K(\omega)$. Use the cubic norm $N$ to $\mathbb Q$ or
$\mathbb Q(\omega)$, respectively. A bar fixes $\theta$ and takes
$\omega$ to $\omega^2$. Write $U^\#$ for the cubic adjugate.

**Theorem on paper.** For arbitrarily large positive primes $d$ there
are $x,y,z\in\mathbb Z$, all coprime to $d$, and
$A,V,W\in\mathbb Z[\theta]$, $B\in\frac13 I[\theta]$ such that
$$
\begin{aligned}
 AVW&=x+y+z-d\theta,& NA&=x+y,& NV&=y+z,& NW&=3(x+z),\\
 AB\bar B&=d\theta-z,& NB&=x+\omega y.
\end{aligned} \tag{1}
$$
The factor $A$ is identical in both lines. In particular
$$
 x^3+y^3+z^3=nd^3,\qquad VW+B\bar B=A^\#. \tag{2}
$$
For the first equality take the cubic norm in the second line of
(1). Add the two products in (1) to obtain the second equality, using
$x+y\ne0$ since $n$ is a noncube.

One can take the coefficient of $1$ and that of $\theta$ in $B$ in
$I$, and that of $\theta^2$ in $(1+2\omega)^{-1}I$. At 3 the latter
denominator is essential. Indeed $3\nmid y$ by reduction of (2) modulo
nine, whereas the imaginary coefficient of $NB$ in the basis $1,\omega$
would be divisible by three for $B\in I[\theta]$ by
[imag_multiple](Dec28EBTanThree.lean).

[The starting identities](Dec29RyleyStart.lean), [the implication to (2)](Dec29RyleyLink.lean),
[the split calculation at two](Dec29RyleyTwo.lean) and
[the seed evaluations](Dec29RyleySamples.lean) are proved in Lean. In
the definition of Paired, the integral input is $3B$ and the second
line is represented by the projective lift at $27(x,y,z,d)$ with
factors $3A,3B$. The existence theorem above uses arguments outside
Lean, including a theorem on primes represented by a binary cubic.
Even the simultaneous lifting in (1) leaves the requirement $d=1$
open.

## A shared transfer

We use the [primitive construction](Dec27CRNormPrimitive.md)
and its [prime refinement](Dec27CRNormPrime.md). Their spatial
coordinates, in order, are $(z,x,y)$ here. Write $P=(x,y,z,d)$,
$F(P)=x^3+y^3+z^3-nd^3$ and write $P^2Q$ for its polar form with
the same diagonal coefficients. Use one row at a time in this table.

| Row | $H(P)$ | $m_1(P),m_2(P),m_3(P)$ | $D_1,D_2,D_3$ | $\eta$ |
|---|---|---|---|---|
| Pure | $x+y+z-d\theta$ | $x+y,y+z,3(x+z)$ | $A,V,W$ | $1$ |
| Relative | $d\theta-z$ | $x+y,x+\omega y,x+\omega^2y$ | $A,B,\bar B$ | $-1$ |

In each row $\prod D_i=H(P)$ and $ND_i=m_i(P)$. Use the secant
$P*Q=(PQ^2)P-(P^2Q)Q$ and define
$$
 K_i(P,Q)=\eta\{m_i(Q)H(P)-m_i(P)H(Q)\}.
$$
The two values $K_1$ agree identically since the two $H$'s add to
$m_1$. For two points on the cone,
$$
 \prod K_i=3H(P)H(Q)H(P*Q),\qquad
 NK_i=3m_i(P)m_i(Q)m_i(P*Q).
$$
These are the [pure secant identities](Dec27TriSecant.lean) and
[relative secant identities](Dec28EBSecForms.lean), respectively.
For $X^2U=0$ and $F(X)=0$, put
$Q=F(U)X-3(XU^2)U$ and $L_i(U)=K_i(U,X)$. Then
$$
 \prod L_i=H(X)^2 H(Q),\qquad NL_i=m_i(X)^2m_i(Q).
$$
For example, expand $F$ on the vector $H(X)U-H(U)X$, where
$F=-\eta\prod m_i$, for the product. Expand it on
$m_i(X)U-m_i(U)X$, where $F=\eta NH$, for the norm.
These expansions work in the corresponding coefficient fields.

Let $P$ be the [Ryley point](Dec29RyleyStart.lean) with parameter
$r$. It satisfies both rows, with
$$
\begin{aligned}
 A&=n^2+3r^3,& V&=6r^2\theta^2-A,& W&=6nr\theta,\\
 B&=3r^3+n^2\omega+3nr\omega\theta-3(1+2\omega)r^2\theta^2.
\end{aligned}
$$
At a fixed rational $X$ take the tangent points $Q,Q'$ in two
directions $U,U'$. Write $R=P*Q$ and $T=R*Q'$. Each row lifts at $T$
by the formula
$$
 D_i(T)=D_i(P)\frac{L_i(U)}{L_i(U')}
                 \frac{K_i(R,Q')}{K_i(P,Q)} . \tag{3}
$$
Products and norms cancel by the preceding identities. The two lifts
of $A$ still agree, and conjugation carries the second relative
factor to the third.

These are polynomials in the direction parameters and $r$, with fixed
rational or number field coefficients. To see this choose constants
$b_i$ of product $H(X)^{-2}$. The factors $b_i L_i(U)$ multiply to
$H(Q)$ with constant norm multipliers $\lambda_i=Nb_i\,m_i(X)^2$ of
product one. Use the two polynomial formulas (3) in the primitive
construction, multiplying each right hand side there by $\eta$.
Indeed division of $K_i(P,Q)$ by $D_i(P)b_i L_i(U)$ gives the first
polynomial there with this sign. Its product and norm identities give
the second division with the same sign. The $b_i$ cancel in (3)
above. All identities established generically persist as polynomial
identities. At $U'=U$, $T=(PQ^2)^3 P$ and $D_i(T)=(PQ^2)D_i(P)$.

Now form $Z=(T_1*T_2)*T_3$ from three independent copies. The
same formulas apply with the lifts at $T_2,T_3$ and all $\lambda_i=1$.
Here also the two first factors agree. All lifts in the pure row
remain rational over $K$, and the relative row has the indicated
conjugation symmetry. The primitivity and simultaneous avoidance of
zeros of $d_Z$ and any one spatial coordinate depend only on the
points, as in the prime refinement. Enlarge the finite set of places
in that argument to include denominators of all the new polynomials.
We must check that the lifts too allow the prescribed local choices.

## The seed and the local choices

If necessary replace $n$ by $-n$ so that $n\equiv3\bmod9$.
To reverse this at the end use $\theta\mapsto-\theta$, negate all
four factors after substitution, and negate $x,y,z$ with $d$ fixed.

Use parameters $c,e,w\in\mathbb Q$ in the
[sextic formula](Dec27IDScale.lean), with $N_0=c^3 n$,
$k=(N_0+2-(ew+1)^3)/(3e)$. In its notation, take the point
$(B,C,P,cF)$ and normalize to an affine point $X$ with denominator one.
At 3 take $c,e$ sufficiently close to 1. For the three residues
$3,12,21$ of $n$ modulo 27, respectively, take $w$ close to $7,1,4$.
The [finite check](Dec29RyleySamples.lean) at $c=e=1$ shows the
required congruence of the first two coordinates in the old order.
Indeed the 81 tests exhaust $n\bmod729$ in this class and determine
$k\bmod243$, with the denominator of valuation three. At 2 for even
$n$ use $c=e=1$ and $w$ odd, as in the prime refinement. For odd
$n$ take $c$ close to the 2-adic unit with $c^3 n=-1$, which exists by
Hensel's lemma, and $e,w$ close to $2,1$.

These are simultaneous open conditions. The sign and equality
exclusions on $X$ in the primitive construction are possible by
density and the polynomial nonidentity there at $c=e=1$.
For the directions use $U=(b,-(b x_X^2+z_X^2)/y_X^2,1,0)$
in the new order, with $b=1+3u$, and a second instance with $b'$.
This is precisely the original direction chart after permutation.

At each of the prescribed places let $h$ be the minimum valuation of
the four coordinates of $Z$. We want $3\mid h$, the denominator of
valuation $h$, and the indicated local coefficient lattices after
dividing the factors by $p^{h/3}$. At $p>3$ use the diagonal choices
for $T_1$ and $T_2=T_3$ as in the prime refinement. If $p\mid n$ and
$v_p(n)=f$, use $v_p(r)=f$. The displayed Ryley $B$ has all coefficients
of valuation at least $2f$, as required. If $p\nmid n$ use $r,A$
units. The diagonal identities preserve all these assertions.

At 3 use exactly the point choices of the primitive construction and
prime refinement. All the normalized norms are integral. This gives
the required integrality also for the relative factor. Indeed in the
extension at 3 normalize valuation by $v(3)=6$. Then
$v(\theta)=2,\ v(1+2\omega)=3$. The cubic over the quadratic field
is totally ramified by these valuations, and the three summands in
$B=b_0+b_1\theta+b_2\theta^2$ have distinct valuations modulo three
when nonzero. Thus $v(B)\ge0$ forces $v(b_0),v(b_1)\ge0$ and
$v(b_2)\ge-3$. For the pure factors use $v(\theta)=1$ over
$\mathbb Q_3$ with $v(3)=3$.

### Odd levels at two

First compute at $n=-1,c=1,e=2,w=1$, an auxiliary local model
without the condition at 3. Multiply the sextic point by 729 to get
$$
 X_0=(-5362337,147825,5349215,1040337).
$$
Take $r=2$, $b=0$, $b'=16$. Use $X_0$ in homogeneous coordinates
and multiply both directions by $y_{X_0}^2$. These changes have odd
scale and leave all valuations unchanged. Use the three evaluations
$\theta=-1,-\omega,-\omega^2$ over the unramified quadratic field at
two. The minimum valuation of the two Eisenstein coefficients is the
valuation in that field. In (3) group the factors above and below the
fraction bar as $D_i(P)L_i(U)K_i(R,Q')$ and $L_i(U')K_i(P,Q)$.
Here are the exact valuations, in evaluation order.

| Factor | Numerator | Denominator | Difference |
|---|---|---|---|
| $A$ | $26,13,13$ | $18,5,5$ | $8,8,8$ |
| $B$ | $12,12,16$ | $4,4,8$ | $8,8,8$ |
| $V$ | $26,17,17$ | $18,9,9$ | $8,8,8$ |
| $W$ | $22,14,14$ | $12,6,6$ | $10,8,8$ |

The [kernel calculation](Dec29RyleyTwo.lean) also gives the four
valuations of $T$ as $(25,24,25,24)$. The matrix of the three
evaluations is invertible integrally since its determinant is a
2-adic unit. Hence division by $2^{24}$ on the point and $2^8$ on the
factors works in both rows.

For an arbitrary odd $n$ first take $c^3 n=-1$ exactly in
$\mathbb Q_2$. Replace $\theta$ by $\theta_0/c$ in terms of the model
root and use $r=2/c^2$. The map on points multiplies the last
coordinate by $c$ and leaves the spatial coordinates unchanged.
It preserves the polar forms between the two models. In addition
$P$ has an overall factor $c^{-18}$, and its lifts have overall
factor $c^{-6}$. All changes are by units. By continuity the result
persists for nearby rational choices, including variation of the
seed parameters. This gives $T_1$. Choose $T_2=T_3$ with nonzero
$T_1 T_2^2$ in polar notation, then allow a small perturbation.
This preserves the conditions and leaves two even spatial entries.

### Even levels at two

Use the two branches (8) and (9) in the prime refinement. If
$v_2(n)=1$ the Eisenstein argument works over the unramified quadratic
field as well, so the new factor is integral after rescaling.
Suppose $v_2(n)=2$. We give the extra calculation for $B$.

Let $\pi=\theta^2/2$. We have $\pi^2=(n/4)\theta$ and
$\pi^3=2(n/4)^2$. For a nonzero element of the local field, remove
its power of $\pi$, divide the resulting unit by its constant
coefficient, and let $\psi$ be the linear coefficient in $\pi$
modulo 2. This is a homomorphism to the additive group of
$\mathbb F_4$, by multiplication modulo $\pi^2$. It vanishes on
nonzero elements of the quadratic base field and on $\theta$.
For $a+b\theta$ over that field it vanishes unless
$v_2(a)=v_2(b)+1$, by comparing $3v_2(a)$ and $3v_2(b)+2$.
In the exceptional case the valuation of the cubic norm is
$2\bmod3$. For a unit, $\psi=0$ gives integrality in the original
power basis, since the coefficient of $\pi$ is divisible by 2.

The Ryley $B$ has $\psi=0$ since $v_2(r)\ge2$ and $B/16$ is a
unit in the original power basis. To handle $K_2$ divide by the
product of the two $m_2$ values. The result up to sign is a
difference of ratios
$$
                     \frac{\theta-z}{x+\omega y}.
$$
For an affine input of type $Y$, $x,z$ are odd, $x+z,y$ divisible
by four. The constant term is $1+O(4)$ and the linear coefficient
is a unit. For type $L_k$ the corresponding valuations of the
error and the linear coefficient are at least $k+3$ and exactly
$k$, respectively. Here $O(2^j)$ means divisibility by $2^j$.
This gives $\psi=0$ for the $Y,L_k$ secants and for those between
poles of different depths.

In the two final secants both inputs have odd $x,z$ and even $y$,
as do their affine outputs. For the last output this follows from
the even polar correction in the prime refinement. Thus $m_2$
is an affine unit. The norm formula for $K_2$ gives valuation
divisible by three, since the output scale is twice the sum of
the input scales plus a multiple of three. This again gives
$\psi=0$.

For the tangent factors write the old coordinates of $X$ as
$(a,b,c_0)=(z,x,y)$ and the old directions as $(v_1,v_2,v_3)$.
The constant term of $L_2$ up to a unit scalar and sign is
$$
                 -v_1-(v_2+\omega v_3)(1+O(4)).
$$
The linear coefficient is up to sign $(v_2+\omega v_3)/(b+\omega c_0)$.
For $v_\infty$ this coefficient is a unit and the constant term is
divisible by four since $v_1+v_2=1-a^2/b^2$.
For the integral directions $j v_{A=j}$, $j=1,2$, with the notation
$v_A$ of the prime refinement, $v_1,v_2$ agree modulo two and
$v_3=1$. Thus the constant term is a unit. In each case
$\psi(L_2)=0$. The tests persist on small open neighborhoods.

Equation (3) now gives zero character on both branches. The
analogous formula for the two final secants gives zero character
on the factor at $Z$. Its norm is a unit after rescaling, which
proves the required integrality.

## Simultaneous choice and prime denominators

Apply the line and Bézout argument of the prime refinement to
these open sets. It produces a primitive integral point $Z$ with
denominator prime to $6n$, coprime to each entry, a spatial parity
pattern with an even entry, and pairwise distinct spatial entries.
We have (1) at that denominator. The two rows are preserved when
dividing $Z$ by the common cube of local scales, since both lifts
are divided by the same cube root. The choices at two and three
keep at least one spatial coordinate nonzero.

Use the three tangent moves of the prime refinement, taking the
quotients by 3 on the points for choosing successive directions,
and retaining unscaled points for the lifts. In either row the
new factors for a move from $Y$ in direction $U$ are
$$
                        K_i(U,Y)/D_i(Y)^2 .
$$
These agree on the first factor. For the pure row the
[linear tangent argument](Dec27CRNormLinear.md) supplies integrality
away from three. For the relative row use the
[divisibility proof](Dec28EBSecant.md) with a factor $3g^2$
in the direction, where $g$ is spatial content. Apply it to the
center multiplied by 27 with both lifts multiplied by 3. All
extra factors are powers of three, since the primitive points
have primitive spatial coordinates by cube-freeness and the
unscaled centers differ by powers of three only. Thus the
indicated quotient is integral away from three. At three the
norm argument above applies each time.

By [Heath-Brown and Moroz, Theorem 1.1](https://ora.ox.ac.uk/objects/uuid%3Ae1fc87e1-42f5-4827-9b1e-acbc13c8bc99/files/m55653d0698350e03b318cdbb5ef1eccc#page=1)
applied to the final primitive irreducible binary cubic $G/3$
of the prime refinement, which has no fixed prime divisor, we
can take its value an arbitrarily large positive prime. The
unscaled point is 27 times the desired point. Divide the four
factors by 3. Their norms remain integral, so the same argument
at three gives precisely the coefficient bounds asserted in (1).
