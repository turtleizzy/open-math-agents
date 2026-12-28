# A hard specialization requires degree at least 54

**Theorem on paper.** Suppose $x,y,z\in\mathbb Q[T]$ satisfy
$x^3+y^3+z^3=T$ and are integral at three at some rational point
$T_0=3u$ with $v_3(u)=0$. Then

* $\max(\deg x,\deg y,\deg z)\ge54$,
* some ordinary coefficient of at least one coordinate has
  $3$-adic valuation at most $-82$.

No scaling of the values at $T=0$ is imposed. The result applies
only to a proposed polynomial formula that works at a hard level.
It does not give an obstruction to an isolated integral triple.

The proof uses [the integral radius](Dec28GRArtin.md),
[the compulsory proportional correction](Dec28GRScalar.md) and
the idea of shrinking a disc about a root from
[the centered analysis](Dec27IDWeights.md).
[Dec28GROuter.lean](Dec28GROuter.lean) verifies several algebraic
steps and the final residual contradiction, using
[Dec27IDFace.lean](Dec27IDFace.lean). The valuation and degree
arguments below are on paper. Printed axioms for the cited new
Lean lemmas are subsets of propext, Classical.choice and Quot.sound.

## A larger disc

Write $v(3)=1$. Assume for contradiction that either the degree
is below 54 or every coefficient has valuation at least $-81$.
In the latter case the same bound holds for all Taylor coefficients
about $T_0$, as well as for sums, differences and halves.

At the first integral depth $h=p/q$ of the substitution
$T=T_0(1+3^h U)$, the integral-radius argument gives $h>1/2$
and $27\mid q$. Every nonzero term of weight zero has index below 54.
Indeed an index $j\ge54$ requires a Taylor coefficient of valuation
$-j(1+h)<-81$. There is a nonconstant reduction with exponents
multiples of $q$, so $q=27$. The reductions of $x,y,z$ have
coefficients in $\mathbb F_3$ and degrees at most 27. Their
coefficients at $U^{27}$ sum to zero and are not all equal,
since the reduced half-difference is nonconstant. Thus they are
$0,1,-1$ in some order. Label the entries so that
$$
       s=x+y,\qquad a=(x-y)/2,\qquad S=x+y+z
$$
have reductions $P=c\ne0$, $A=m U^{27}$ with $m\ne0$, and zero,
respectively. By the scalar argument $p\equiv5\bmod9$ and the
term of $a$ at index 33 has weight $1/9$.

Decrease the depth by $1/54$, writing
$$
    r=h-1/54=1/2+j/3,\qquad j\ge0\text{ an integer}.
$$
Use $U$ from now on in $T=T_0(1+3^r U)$. The weights of terms
of indices below 54 have decreased by less than one. Terms of index
at least 54, if present, still have nonnegative weight by
$-81+54(1+r)\ge0$. Indices not divisible by three had weight
strictly greater than $1/2$ at depth $h$, so now have weight
strictly above $-1/2$. At indices divisible by three the weights
are half-integers. Consequently all coordinates have weight at least
$-1/2$, and $a$ has weight exactly $-1/2$ by indices 27 and 33.

The weight $-1/2$ part of $S$ is zero by the original sum of cubes.
Call the parts of $a,s$ at that weight $A_*,P_-$, where parts
are reduced after multiplying by $3^{1/2}$. In fact $s$ has
weight zero. To see this first recall the pair norm support property
from [the integral radius](Dec28GRArtin.md). In any pair sum of
weight $b$ at depth $r$, indices not divisible by three have
weight at least $b+\min(1,r)$. Thus all such indices now have
weight at least zero in every coordinate. It follows that $S$
has nonnegative weight. In
$$
             3sa^2-3s^3/4+3s^2 S-3s S^2+S^3=T
$$
the terms at weight $-1/2$ force $A_*^2 P_- - P_-^3=0$.
The coefficient of $U^{27}$ in $P_-$ is zero and in $A_*$ is nonzero.
Hence $P_-=0$ by factorization, as in `outer_sum`.
The constant coefficients show that $s,z$ both have weight zero.

Let $P_*,Z_*$ be their reductions. Now
$$
        A_*^2 P_*+(P_*+Z_*)^3=0.                                   \tag{1}
$$
An active index of $a$ at weight $-1/2$ must be below 54,
at least 27, divisible by three and odd. The oddness follows from
$r=1/2+j/3$. Thus $A_*=U^{27} B(U^6)$ with $\deg B\le4$,
$B(0)\ne0$, and the coefficient of degree one nonzero by
index 33. In an algebraic closure there is a nonzero root $\alpha$
of $A_*$. Its multiplicity $k$ is at most 12 since $-\alpha$ is
a distinct root of the same multiplicity and $\deg B(U^6)\le24$.

## Common roots are impossible

Suppose $P_*(\alpha)=0$, hence $Z_*(\alpha)=0$ by (1).
Lift $\alpha$ to a unit $\alpha_0$ in a finite unramified extension
of $\mathbb Q_3$, using separate compatible powers of three
for the scalings. At $U=\alpha_0$ we have
$$
          v(a)\ge0,\qquad v(s)\ge1/2,\qquad v(z)>1/3.               \tag{2}
$$
For $a$ and $s$ this follows from the half-integer steps at multiples
of three and the support property at all other indices. Cancellation
at a fixed weight increases the valuation by at least one since the
coefficients at that weight after scaling, and $\alpha_0$, lie in
an unramified extension. For $z$ use the two other pair sums
$f_1=x+z$, $f_2=y+z$, each of weight $-1/2$. Their sum is $s+2z$.
If $r=1/2$ all steps are half-integers. If $r\ge7/6$ the support
property gives weight at least $1/2$ at indices not divisible
by three. Only $r=5/6$ requires another check.

At $r=5/6$ the only possible part of $z$ of weight strictly between
zero and $1/2$ has weight $1/3$. This part vanishes at $\alpha$
as follows. Write $f_i=c_i N(g_i)$ for the pair norms in
$t^3=T$, with $c_i\in\mathbb Q^\times$. Decompose $g_i$ as
$\sum_{l=0}^2 t^l g_{il}(T)$. A contribution to the leading part
of $f_i$ at $U^{3b}$ comes from a unique $l$ and a Taylor term
of $g_{il}$ of index $b$. In particular
$$
                l\equiv -1/2-v(c_i)-5b/2\pmod3 ,
$$
where the right side is an integer by the equality of weights.
This follows by taking the valuation of
$c_i T_0^l$ times the cube of that Taylor term. At relative weight
$5/6$ the only contributions to indices not divisible by three
are from the linear term $l3^{5/6}U$ in $(1+3^{5/6}U)^l$
multiplying such leading terms. All mixed terms have relative
weight at least one. The leading parts of $f_1,f_2$ are
$A_*,-A_*$, respectively. For corresponding terms the two $l$'s
differ modulo three by the constant $v(c_2)-v(c_1)$ independent
of $b$. Thus the part at weight $1/3$ of $f_1+f_2$ is a constant
times $U A_*$, which vanishes at $\alpha$. This is the cancellation
in `angular`. The sum $s$ itself has no part at that weight.
This proves (2).

Now $3sa^2+s^3/4+z^3=T$ has every term on the left of valuation
strictly above one at this point, whereas $v(T)=1$. This excludes
the common root.

## A root away from the pair sum

Thus $P_*(\alpha)\ne0$. Choose a root $\gamma$ of $a$ above
$\alpha$. Such a root exists by factoring the normalized polynomial
over an algebraic closure and reducing the linear factors after
normalizing their Gauss weights. On $U=\gamma+V$ with $V$ of
positive weight $w$ the denominator $s$ remains a unit.
Put
$$
 F=a/s,\quad R=z/s,\quad R_0=R(\gamma),\quad W=R-R_0,\quad
 Q=T/s^3.
$$
Here $R_0$ is a unit since $R_0^3=Q(\gamma)-1/4$.
The weight of $F$ increases continuously from $-1/2$ to infinity
as $w$ increases from zero, by the zero at $\gamma$.
Choose $w$ where $F$ has weight $1/4$. Its numerator has a term
at $V^k$ of original weight $-1/2$ by the multiplicity $k$.
Consequently $kw\ge3/4$, so $w\ge1/16$.

Write $s(\gamma+V)/s(\gamma)=1+E$. The coefficients at indices
not divisible by three still have weight at least $1/2$ after
translation. Indeed terms coming from an index divisible by three
gain a binomial factor divisible by three. Hence
$$
            v_w(E)\ge\min(3w,1/2+w)>1/6 .
$$
The change in $s^3$ has weight strictly above $1/2$, and the
change in $T$ has weight $1+r+w>3/2$. Thus
$v_w(Q-Q(\gamma))>3/2$.

Subtracting the center equation after division by $s^3$ gives
$$
       3F^2+W^3+3R_0 W^2+3R_0^2 W=Q-Q(\gamma).
$$
Here $W$ has positive weight, and comparison of the lowest terms
forces its weight to be exactly $1/2$. At weight $3/2$ the
reductions satisfy $F_1^2+W_1^3+d W_1=0$ with $d\ne0$.
They are polynomials since the denominator has constant reduction,
and $F_1$ is nonconstant since its constant term vanishes.
This is impossible by `no_root_disc`. Indeed differentiation gives
$F_1\mid W_1'$ while $\deg W_1<\deg F_1$, so both derivatives
vanish. Replacing the variable cubed by a new variable gives the
same equation with smaller positive first degree.

This contradiction proves both assertions. The argument uses the
short multiplicity bound at a nonzero root of $A_*$. It gives no
contradiction when additional active exponents enlarge that bound.
