# A restriction on every irreducible two-cube residual

Let $K=\mathbb Q(\omega)$, $\omega^2+\omega+1=0$, and $f\in\mathbb Q[t]$ with leading coefficient a rational cube. Suppose $f$ is irreducible in $K[t]$. Then
$$
  f=x^3+y^3 \quad (x,y\in\mathbb Q(t))
  \quad\Longleftrightarrow\quad
  f=U^3-9UV^2-9V^3\quad (U,V\in\mathbb Q(t)).
$$
Whenever these conditions hold, $U,V$ may be chosen with no poles at **any** rational number, including a pole of the original pair. [Cleared identity in Lean](Dec26CyclicDescent.lean) · [Identity in the field of rational functions](Dec26AnalyticCyclicAudit.lean) · [Specialization in Lean](Dec26CyclicSpecialization.lean)

Consequently, consider rational functions satisfying
$$
 x^3+y^3+H^3=T,\qquad H,T\in\mathbb Q[t],\qquad \deg T<\deg(H^3).
$$
If a rational parameter gives $T=n$ an integer with $3\mid n$ and $9\nmid n$, and $H$ an integer, **$T-H^3$ must be reducible over $K$**. This includes both constant targets with any nonconstant polynomial coordinate and variable targets $T=t$. The necessity also holds for $H$ with denominator prime to three at that parameter, by clearing its denominator and scaling the two other values. The statement concerns identities in a parameter. It leaves the existence of an integral triple on any particular admissible level open.

## Polynomial descent

Write $A^3+B^3=fD^3$ with $D\ne0$. One may take $A,B$ coprime, since $g^3\mid fD^3$ implies $g\mid D$ by primality of $f$. First $g\mid fD$ by comparing cubes. Write $fD=gk$ and $g^3P=fD^3$. Then $k^3=f^2P$, whence $f\mid k$ and cancellation gives the claim.

The lines $A+B,A+\omega B,A+\omega^2B$ are pairwise coprime. If $f$ divides either nonreal line, comparison of its two rational components shows $f\mid A,B$. Hence $f\mid A+B$ and
$$
 A+\omega B = c(u+\omega v)^3,
 \quad u,v\in\mathbb Q[t],
$$
where the cubed polynomial is monic and $c$ is the leading coefficient of the left side. [Field operations](Dec26CyclicField.lean) · [Factorization](Dec26CyclicFactor.lean)

At maximum degree, the coefficients of $A,B$ are either $(r,0),(0,r)$ or $(r,-r)$ for a nonzero $r\in\mathbb Q$. Indeed, if both occur without cancellation then the leading cube sum is a nonzero rational cube, impossible by Fermat's theorem for exponent three. Write $N=u^2-uv+v^2$, $G(U,V)=U^3-9UV^2-9V^3$. For $c=r$ and $c=\omega r$ the sum $A^3+B^3$ equals respectively
$$
 G(rN(u+v),-rNv),\qquad G(rN(u+v),-rNu).
$$
Divide the arguments of $G$ by $D$ to finish these cases. Conversely $G(a,b)$ equals the sum of cubes of
$$
 -3b+3b^3/L,\qquad a-3b^2(a+b)/L,\qquad L=a^2+3ab+3b^2.
$$
The quadratic $L$ vanishes in $\mathbb Q(t)$ only when both inputs vanish.

The third case $c=r(1-\omega)$ gives $A+B=9ruv(u-v)$ and
$$
 X+Y+Z=0,\qquad XYZ(3rN)^3=fD^3,\qquad (X,Y,Z)=(u,-v,v-u).
$$
The three are pairwise coprime and $f\mid XYZ$. Permute so $Z=fR$. Then $3rN\mid D$ and $XYR$ is a cube. Consequently
$$
 X=aP^3,\quad Y=bQ^3,\quad R=c_0S^3
$$
with monic $P,Q,S$, nonzero rational constants $a,b,c_0$ and $abc_0=k^3$. Put $\operatorname{lc}(f)=q^3$. Two of $a,b,q^3c_0$ must be opposite. If all three polynomials had the same degree, these nonzero numbers would sum to zero with cube product. Writing their values as $a,b,c$ and their product as $j^3$, one would have
$$
 (2b/a+1)^2=4(-j/a)^3+1.
$$
The [checked rational point calculation](AffineTargetSections.lean) forces $j=0$. If only two reach maximum degree, their leading coefficients cancel. In all three possible cancellations $a/c_0$ and $b/c_0$ are cubes, say $\alpha^3,\beta^3$. This follows directly from $abc_0=k^3$.

It follows that $(-\alpha P)^3+(-\beta Q)^3=fS^3$. The new numerators are still coprime, of degrees at most $\max(\deg u,\deg v)$, which is one third of the old maximum, strictly smaller. Thus the procedure terminates in one of the first two cases. [Leading terms](Dec26CyclicLeading.lean) · [Split product](Dec26CyclicSplit.lean) · [Strict decrease](Dec26CyclicRotation.lean)

## Specialization at an arbitrary rational parameter

Clear $fD^3=G(U,V)$ and cancel the gcd of $U,V$ as in the original pair. The form $G$ has no nontrivial rational zero. Otherwise $s=U/V$ is a rational root of $s^3-9s-9$, necessarily an integer. Reduction first gives $3\mid s$, and then division by nine gives a contradiction modulo three. At a rational zero of $D$, both polynomial numerators would therefore vanish, contradicting coprimality.

Finally if $nd^3=G(a,b)+(zd)^3$ in integers, with $d\ne0$ divisible by three, then $3\mid a$ and subsequently $3\mid b$. Remove all such common factors of three. When $3\nmid d$ and $3\mid n$ we have $3\mid a+zd$, so $9\mid a^3+(zd)^3$ and hence $9\mid n$. [Integral and rational obstruction](Dec26CyclicNorm.lean)

All algebraic steps above are part of the pinned Lean checks. The main declarations are **pair_iff_section**, **all_specializations**, **scaled_hard_obstruction** and **polynomial_coordinate** in namespace **ThreeCubesResearch.CyclicField**. The hypotheses on polynomial leading coefficient, field of irreducibility and degree are explicit.
