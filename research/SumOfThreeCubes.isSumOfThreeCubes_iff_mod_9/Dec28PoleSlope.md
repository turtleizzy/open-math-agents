# The minimum degree of a moving family with two conjugate poles

Let $N$ be an indeterminate over $\mathbb Q$. On the parameter line over $\mathbb Q(N)$, suppose that three rational functions satisfy
\[
                         x^3+y^3+z^3=N .                              \tag{1}
\]
Suppose that the union of their poles consists of two distinct points conjugate over a quadratic extension. Let $m$ be the maximum of the three pole orders at either point.

**Claim.** One must have $m\ge15$. In particular, after clearing denominators, the degree of the parametrization is at least 30. The degree here includes any covering degree onto the image. This restricts one possible approach using [Pell equations](two_pole_pell_shells.md) with a varying target. It leaves open special curves on individual levels, higher degrees and the integer problem.

The geometric and series arguments below are on paper. Lean verifies the [tangent determinant](Dec28PoleCross.lean), [integer order comparisons](Dec28PoleOrders.lean), [exclusion of the two possible types of pole in the leading ratio](Dec28PoleRoot.lean), and [the final contradiction from the slope conditions](Dec28PoleSlopes.lean). The key is to use the variation of the target as well as the variation of the point on the curve.

## Laurent coordinates

No coordinate pair sum is identically zero. At either pole some pair sum has full pole order, and the same sum has full order at the conjugate. At each of its zeros the third coordinate cubes to $N$, so the degree of that closed point is divisible by three by irreducibility. Counting the zeros gives $3\mid 2m$, hence $3\mid m$. This argument already occurs in [the two-pole calculation](two_pole_pell_shells.md).

Work near $N=0$. If $a,b$ are the two conjugate parameter values, put $u=(t-a)/(t-b)$ in any rational affine parameter $t$ with neither at infinity. The coefficients of the resulting Laurent polynomials lie in the quadratic extension splitting the poles. Locally write $N=T^e$ with $e=1$ or $2$ so that all coefficients are Laurent series with integral exponents in $T$. More explicitly, in a quadratic radical near zero extract a power of $N$, the square root of a nonzero rational constant, and the square root of a unit series with constant term 1. One can use $e=1$ in the unramified case and $e=2$ in the ramified case. In the ramified case the coefficients may contain a constant quadratic radical, but at each fixed series order all rational expressions in the extension have coefficients in a common one-dimensional rational vector space at that order. Equivalently, one can choose a rational constant $\kappa\ne0$ with $N=\kappa T^2$ so that the radical expands over the rationals. We take this latter convention, with $\kappa=1$ for $e=1$.

Let $v_i$ be the least series order among the three coefficients of $u^i$, taking $\infty$ if all are zero. Then
\[
 g(\lambda)=\min_{-m\le i\le m}(v_i+i\lambda)
\]
has initial slope $m$ and final slope $-m$. At a break $\lambda=r/s$ in lowest terms, $s>0$, substitute $u=T^\lambda v$. A leading polynomial means the coefficient of the lowest power of $T$ after substitution, allowing fractional powers. If $M>j$ are the extreme indices at the break, they lie in a single residue class modulo $s$.

For all $\lambda$ we have $g(\lambda)\le e/3$, first by taking orders in (1) for rational slopes, then by continuity. Wherever $g(\lambda)<e/3$, the leading vector is a scalar Laurent polynomial times a constant point of the Fermat cubic. Indeed it gives a rational map from the projective line to a smooth genus-one curve, necessarily constant in characteristic zero by Riemann–Hurwitz. On adjoining pieces of strict inequality the point is the same since the common leading coefficient is nonzero.

This point is a rational flex. For split or ramified local coefficients this follows from the rationality of the three leading coefficients at a common order and Fermat's theorem for exponent three. In the remaining case the extension is unramified nonsplit with $e=1$. The local conjugation swaps $u$ and $1/u$, so $g$ is even, concave and has integral value at zero. Thus $g\le0$ everywhere. Conjugation fixes the one common projective point, which is therefore rational in this case too. In particular a break at equality $g=e/3$ can only occur with rational series coefficients.

## A differential constraint at a break

Assume $g(\lambda)=a<e/3$, and permute coordinates to put the leading vector at $(1:-1:0)$. Let $A,-A$ be the leading polynomials of $x,y$, and let $B$ be the leading polynomial of $z$ at order $b>a$. No coordinate can be identically zero, by the same genus-one argument applied to the remaining pair in (1). The polynomial $A$ has extreme exponents $j,M$, so it has at least one nonzero root. From
\[
              (x+y)(x^2-xy+y^2)=\kappa T^e-z^3
\]
we get $b\le e/3$, since otherwise $3A^2$ would divide a nonzero constant in the Laurent ring. If $b<e/3$, then $A^2\mid B^3$. If $b=e/3$, $B$ cannot be constant because $e/3$ is not an integral order.

Set $D=v\partial_v$ and $\partial=T\partial_T$ at fixed $v$. On dividing by $(\kappa T^e)^{1/3}$, the coordinate vector $P$ has sum of cubes one. The derivatives $DP,\partial P$ are tangent, and the [determinant identity](Dec28PoleCross.lean) gives
\[
                    DP\times\partial P=h(P_1^2,P_2^2,P_3^2).
\]
Here $h$ is Laurent polynomial in $v$ over the series field. At each end some squared coordinate has pole order $2m$, and the corresponding left side has order at most $2m$. Hence $h$ is constant in $v$, possibly zero. The component with square $P_2^2$ at leading order now gives
\[
             q A\,DB-(q-d)B\,DA=cA^2,\qquad
             q=e/3-a>0,\qquad d=b-a>0 .                           \tag{2}
\]
A change in the orientation of the cross product changes only $c$. To see the order comparison, the left side before taking coefficients has order at least $a+b-2e/3$, while $P_2^2$ has order $2a-2e/3$. Thus $h$ has order at least $d$ unless zero, and $c$ uses its coefficient at that order.

## Excluding the strict inequality $b<e/3$

We treat a break with
\[
     0<M\le12,\qquad 3\mid M,\qquad -12\le j<M,\qquad M-j\le24 .
\]
Assume $b<e/3$ and set $\alpha=d/q\in(0,1)$, $f=B/A$. Then (2) says
\[
                     Df+\alpha f\,DA/A=c/q.                         \tag{3}
\]
At a nonzero root of $A$ of multiplicity $l$, any pole of $f$ has order $p=\alpha l$ by comparison of the principal parts. Since $Af^3=B^3/A^2$ is Laurent polynomial, $3p\le l$.

If $c=0$, the logarithmic derivatives in (3) show that every such root gives a pole. In particular $\alpha\le1/3$. At infinity the largest exponent of $B$ is $M-p'$ with $p'=\alpha M$ a positive integer. Write $V,W$ for the original integral series orders of the coefficients of $u^M$ in $x$ and of $u^{M-p'}$ in $z$. Thus $a=V+M\lambda$ and $b=W+(M-p')\lambda$. Substitution gives
\[
                      (e-3V)p'=3M(W-V).
\]
So $9\mid p'$, impossible for $0<p'\le M/3\le4$.

Suppose $c\ne0$. Since $A$ has a pole of order $M>0$ at infinity, $f$ can have no pole there by (3), the top coefficient having nonzero factor $\deg_\infty f+\alpha M$ if it grows. Also $f$ cannot vanish there since the right hand side is nonzero. Hence $B$ too has largest exponent $M$, so $d$ is an integer. Every exponent of each of $A,B$ is congruent to $M$ modulo $s$. In particular $f$ is rational in $v^s$. Write
\[
              H=s(e-3V)-3Mr>0,\qquad \alpha=\frac{3sd}{H} .         \tag{4}
\]
When $9\nmid s$, the reduced numerator of $\alpha$ is divisible by three. Indeed $3\nmid H$ if $3\nmid s$, while for $3\parallel s$ one has $3\parallel H$ since $3\mid M$.

We need a multiplicity observation. When $3\nmid s$, **all nonzero roots of $A$ have multiplicity divisible by three.** Put $T=R^s$, $u=R^r v$. The leading polynomial of $x+z$ is $A$. A nonzero root $\gamma$ of multiplicity $l$ lifts to a monic factor of degree $l$ in $\mathbb C[[R]][v]$ of the scaled polynomial after clearing negative powers of $v$. For clarity, the starting factors modulo $R$ are $(v-\gamma)^l$ and a coprime complement. At each higher order solve the linear correction modulo the first factor by inverting the complement, taking a remainder of degree less than $l$. The remaining error is divisible by the first factor and corrects the complement. Degrees of the complement are bounded by the degree of the polynomial minus $l$, so coefficientwise passage to the limit suffices even if the original leading coefficient vanished modulo $R$.

In the resulting degree-$l$ quotient over $\mathbb C((R))$, $v$ is invertible and $y^3=\kappa R^{es}$. Taking the determinant of multiplication gives
$3\,\mathrm{ord}_R(\det y)=esl$, as required. Also $3\mid j$, by counting all nonzero roots with multiplicity and using $3\mid M$.

Now if $f$ has a nonzero finite pole, $3\le l\le(M-j)/s$ because the roots of $A$ come in orbits of size $s$ with the same multiplicity. Thus $s\le8$. If $3\mid s$, then $3\mid p$ by (4), which forces $9\le l\le8$. Otherwise $3\mid l$, so $9\mid p$, forcing $27\le l\le24$.

The only remaining possible pole is at zero. If it has order $p>0$, comparison in (3) gives $p=\alpha j$, whence $0<p<j$, and $s\mid p$. Since $s\le M-j$, this forces $2s<M\le12$. We have $3\mid j$ either by the multiplicity observation or because $s\mid M-j$. Consequently $9\mid p$, impossible since $j$ is a positive multiple of three below $M\le12$. Thus $f$ is constant, which makes $DA/A$ constant, contradicting the two extreme indices of $A$.

## Following the slopes

Suppose $m\le12$. At any break whose largest index $M$ is positive and divisible by three, the surviving alternatives are now very restrictive.

* If $a=e/3$, the exponent $M$ itself attains the order $e/3$.
* If $a<e/3$, we have $b=e/3$. Equation (2) gives $q\,DB=cA$. Here $DB\ne0$ since $B$ is nonconstant, so the exponent $M$ of $z$ attains order $e/3$.

In both cases an integer $W$ satisfies $W+Mr/s=e/3$. Therefore
\[
          v_3(s)=1+v_3(M),\qquad s\mid M-j .                        \tag{5}
\]
In particular $M\equiv j\bmod9$. The conclusion also holds if $j<0$ and $3\mid j$, by replacing $u$ by its reciprocal and using $-j$ as the largest index.

List the successive slopes of $g$ from $m$ down to $-m$. From the positive end all the positive slopes and the first nonpositive slope are congruent to $m$ modulo nine. From the negative end all the negative slopes and the first nonnegative slope are congruent to $-m$ modulo nine. These lists overlap, so $9\mid 2m$. This leaves only $m=9$. At the very first break (5) now requires $27\mid s$, whereas $s\le 2m=18$. This proves the claim.
