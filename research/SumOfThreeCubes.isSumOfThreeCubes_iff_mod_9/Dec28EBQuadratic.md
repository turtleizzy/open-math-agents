# A pure cubic correction cannot reach levels of order one at 3

Let $x^3+y^3+z^3=n$ be an integral representation with $3\mid n$ and $9\nmid n$. Suppose $X,Z\in\mathbb Q[t]$, $d,\alpha,\beta,\kappa\in\mathbb Q$, $d\ne1$, and
$$
 X(t)^3+Z(t)^3=n(1-d)(1+t+t^2)+\kappa t^3(\alpha t+\beta)^3. \tag{1}
$$
**It is impossible to have both $X(d)=x$ and $Z(d)=z$.** There is no degree or denominator bound. The hypothesis $d\ne1$ matters since $X(t)=xt,\ Z(t)=zt$ gives a trivial interpolation at $d=1$.

Equation (1) is motivated by replacing the constant cubic correction in the [two-coordinate lift](Dec28EBContact.md) by an affine function. It gives $y^3=d^3(n-\kappa(\alpha d+\beta)^3)$ automatically. The obstruction below concerns this construction only. It imposes no obstruction to the original three-cubes conjecture.

The Lean entry point is [polynomial_excluded](Dec28EBPolynomial.lean) in the namespace `ThreeCubesResearch.QuadraticContact`. Its reported axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Degree bounds

Put $L=n(1-d)\ne0$. Writing $S=X+Z$ and $T=X-Z$ gives
$$
 4(X^3+Z^3)=S(S^2+3T^2).
$$
Here $S\ne0$ and the degree on the right is $\deg S+2\max(\deg S,\deg T)$ since the leading squares cannot cancel. If $\alpha=0$ both polynomials are affine, and the [linear contact theorem](Dec28EBThree.lean) applies. Otherwise absorb $\alpha^3$ into $\kappa$ and write $\alpha t+\beta$ in normalized form $t+\sigma$.

The only possibility beyond degree two is $S=k$ a nonzero constant and $T=A t^3+B t^2+C t+D$ with $A\ne0$. The top four coefficients of (1) then force
$$
 4\kappa=3kA^2,\qquad B=\tfrac32 A\sigma,\qquad
 C=\tfrac38 A\sigma^2,\qquad D=-\tfrac1{16} A\sigma^3.
$$
Equality of the constant and quadratic coefficients gives
$$
 k^2+3D^2+\tfrac9{64}(A\sigma^2)^2=0,
$$
a contradiction. [Degree](Dec28EBDegree.lean) · [Cubic](Dec28EBCubic.lean) · [Reduction](Dec28EBBounds.lean)

## Normalization

All three outputs are units of the same sign modulo 3 by reduction modulo 9. Write $v=v_3$. Now $\kappa\ne0$, since $y^3=d^3 n$ would imply $3v(y)=3v(d)+1$. The leading coefficients of $X,Z$ have cubes summing to $\kappa$. Neither coefficient can vanish by the [coefficient equations](Dec28EBCoefficients.lean) and $L\ne0$.

Swap $X,Z$ if necessary so their leading coefficients are $a,ap$ with $v(p)\ge0$. Set $R=p^3,\ D=R-1,\ S=R+1\ne0$. The coefficients of degrees five and four [give parameters](Dec28EBData.lean) $b,u$ such that
$$
\begin{aligned}
 X(t)/a&=t^2+(\sigma+b p^2)t-p b^2+p^2u,\\
 Z(t)/a&=p t^2+(p\sigma-b)t-p^2 b^2-u .
\end{aligned}
$$

### The tangent case

If $b=0$, the low coefficients give $\sigma=1$ and $uD=3p$. Write $p=P/Q$ in lowest terms. Set $B=Px-Qz,\ A=Q^2x+P^2z,\ D_0=P^3-Q^3,\ K=P^3+Q^3$. The [projected equations](Dec28EBTangent.lean) read
$$
 n(1-d)K^2=B^3D_0,\qquad B D_0(d+d^2)=3PQA.
$$
Eliminating $d$ yields
$$
 B D_0(nK^2-B^3D_0)(2nK^2-B^3D_0)=3PQA n^2 K^4.
$$
Reduction modulo 3 first gives $3\mid BD_0$. As $x\equiv z\ne0$, it follows that $P\equiv Q\ne0$, so both $B,D_0$ vanish modulo 3 and $P,Q,A,K$ are units. The [two sides](Dec28EBTangentMod.lean) have orders at least four and exactly three.

## The remaining coefficient equations

Assume $b\ne0$. Define
$$
 T=pu/b^2,\qquad
 U=DR+4DT^2+6T^3,\qquad
 V=-R^2-3RT^2+DT^3,\qquad
 W=9T^2+3DT-D^2 .
$$
The middle coefficient gives $3p\sigma=b(6T+D)$. For $M=L/a^3$, the [three low coefficients](Dec28EBMoments.lean) become
$$
 p^3 M=b^6 S V,\qquad p^2 M=b^5 S U,\qquad 3p M=b^4 S W .
$$
Hence $bV=pU$, $UV\ne0$ and
$$
\begin{aligned}
 0=F=3U^2-WV={}&D^3T^3+2D^2R^2+21D^2RT^2+45D^2T^4+3DR^2T\\
                 &+45DRT^3+135DT^5+9R^2T^2+27RT^4+108T^6.
\end{aligned}
$$
[This identity](Dec28EBRaw.lean) excludes $D=0$ since then $F=9T^2(1+3T^2+12T^4)$ and $U\ne0$. It also excludes $T=0$.

## 3-adic restrictions

Write $i=v(T)$, $k=v(p)\ge0$.

1. If $i\le -2$, the last term of $F$ is the unique term of least order. For $i=-1$, set $w=3T$. Reducing $27F/w^3$ modulo nine gives
   $$
   0\equiv (D+w)^3+12Dw(D+w)+3w^3 .
   $$
   This forces $3\mid D+w$ in the 3-adic integers, impossible modulo nine as $w$ is a unit. Thus $i\ge0$. [Pole analysis](Dec28EBPole.lean)
2. If $k>0$, $D$ is a unit. All terms after the first two of $F$ have order at least $\min(3i,6k)+2$. Hence $i=2k$, and division by $D^2R^2$ gives $(T/p^2)^3\equiv2\pmod9$, impossible. Thus $k=0$. [Scale](Dec28EBScale.lean)
3. If $m=v(D)>0$, the sum $R^2(2D^2+3DT+9T^2)$ has order $2\min(m,i+1)$. In the tie the polynomial $2+u+u^2$ has no root modulo three. All remaining terms have higher order. Thus $D$ is a unit, $p\equiv-1\pmod3$, and $s=v(S)\ge2$. Modulo three $F=0$ gives $T\equiv1$. [Unit cases](Dec28EBAxis.lean)
4. Put $w=T-1$. In $F(S-1,S-2,w+1)$ the terms
   $$
      2S^2+154w^3+9w^2
   $$
   contain every minimum attained among orders $2s,3v(w),2v(w)+2$. All other terms have strictly higher order than this minimum. Hence $w\ne0$, and $h=v(w)$ satisfies $2\le h<s$ with either $h=2$ or $s=h+1$. [Shifted expansion](Dec28EBShift.lean)

Now $U=S^2+S+(8S+2)w+(4S+10)w^2+6w^3$ has order $h$. Since $W$ is a unit, $V$ has order $2h+1$. With $c=v(a)$ the [coefficient orders](Dec28EBPattern.lean) are
$$
 v(b)=-h-1,\qquad v(\sigma)=-h-2,\qquad v(L)=3c+s-4h-5.
$$

## Evaluating at the output

Write $q=v(d)$. From
$$
 y^3=d^3(n-a^3S(d+\sigma)^3)
$$
and $v(y)=0$ we have $d\ne0$. If $q\ge0$, then $v(L)=v(n(1-d))\ge1$ implies $3c+s\ge4h+6$ and the right hand side is divisible by 3. Therefore $q<0$. The same equations give
$$
 3c+s=q+4h+6,\qquad 3c+s+3v(d+\sigma)=1.
$$
Comparison with $v(\sigma)$ leaves two cases.

* If $q=1-h$, the three terms of $x/a=d(d+\sigma)+dbp^2+b^2p(T-1)$ have respective orders $-2h-1,-2h,-h-2$. Thus $c=2h+1$, incompatible with $s>h$.
* If $q=-h-2$, then $px-z= a S b(d+bT/p)$ is a unit because $p\equiv-1$ and $x+z$ is a unit. This gives $c+s-2h-3=0$ and hence $2s=3h+5$, incompatible with $h=2$ or $s=h+1$.

The final contradictions are verified in [Singular](Dec28EBSingular.lean) and [Variable](Dec28EBVariable.lean), with [normalization](Dec28EBNormalize.lean) and [quadratic theorem](Dec28EBQuadratic.lean) connecting the original variables.
