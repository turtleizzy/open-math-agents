# A global obstruction despite simultaneous local matches

Use the [divisor test](Dec27Reciprocal.md) with
$$
 d=187=11\cdot17,\qquad n=z^3+187.
$$

**Separation theorem.** For every integer $z$ the following assertions hold.

1. Each of $x^3+y^3=187$ and $x^3+y^3=187^2$ has infinitely many rational points.
2. There are infinitely many primitive slopes $a:c$ and integral order elements $r+s\theta+t\theta^2$ of norm $n$ with $t:s=a:c$, where $\theta^3=d$. They give primitive global binary solutions and pass the [simultaneous matching test](Dec27TurnLocal.md) at every place, with the same choice $p=d$.
3. For each of the elements obtained here there is **no integral match for any divisor**. Equivalently there is no rational simultaneous pair of this exact slope giving integral outputs in the construction.

[Lean theorem with all three assertions](Dec27TurnSeparation.lean). The obstruction concerns the chosen order elements. For instance $z=-1$ gives $n=186=(-4)^3+5^3+5^3$. Every $z^3+187$ is admissible because $187\equiv-2\bmod9$.

## Rational points and denominators

Take $X^3+Y^3=d_0 Z^3$ with $X,Y$ odd and $Z$ even and nonzero. Then
$$
 (X,Y,Z)\longmapsto
 \big(X(X^3+2Y^3),-Y(2X^3+Y^3),Z(X^3-Y^3)\big)
$$
preserves this equation and increases the exponent of two in the denominator. The first two coordinates stay odd. Equality $X^3=Y^3$ is impossible since $8\nmid 2X^3$. Thus powers of two of arbitrary size divide the reduced denominator of $X/Z$ by [iteration](Dec27TurnDyadic.lean).

The seeds for $d_0=187,187^2$ are respectively $(336491,-149491,57070)$ and the following three integers, one per line.

```
10037455809870475657909421775804641025615347032509818089017333119670862676343521185006314020306704981351866130252452839516003
-9948000952873652822105966788476403065821682513917720461945416034009691683212416977495866844343546476723330839583692614702987
91510517444193616374612482024877451433475695739653722884538206160050081187452504180156181804933120060367221405124244766866
```

The seeds were found with PARI/GP on $y^2=x^3-432d_0^2$, using the map $(36d_0\pm y)/(6x)$. Lean checks the integer equalities and the parity conditions directly.

## The forced divisor

Choose any $m\ne0$ and use the [fixed-shift construction](Dec27TurnAll.lean) with $d=187$. It satisfies the hypotheses since $187$ is a noncube, $187\equiv-2\bmod9$ and $187\equiv-2\bmod7$. In particular $t\ne0$, $n\mid s-1,t$ and $s\equiv1,\ t\equiv0$ modulo $2,9,11,17$. These congruences give
$$
 h=dt^3-s^3\equiv-1\bmod18,\quad
 \Theta=J(tU,-sV)\equiv1\bmod187 .
$$

Suppose there is a match. By [removing content](Dec27ReciprocalEnumeration.lean) and the [divisor lemma](Dec27ReciprocalDivisors.lean) take $p\mid d$, $q\mid\Theta$ and $(p,q)=1$. Write $G=f+ph$. At either $\ell=11$ or $17$, if $\ell\nmid p$ then $pJ(f,G)=d q^3$ forces $J(f,G)$ to be divisible exactly once by $\ell$. But $\ell\equiv2\bmod3$, so $f^3\equiv G^3$ implies $f\equiv G$ and then $J(f,G)\equiv3G^2$ gives $\ell\mid f,G$. This [forces a square divisor](Dec27TurnInert.lean). Thus $p=\pm187$. Negating $p,q,f,w$ simultaneously if necessary, take $p=d$.

## The factorization

The following [necessary condition](Dec27TurnForce.lean) works for general $d\ne0$, $N=n$, $t\ne0$, $n\mid s-1,t$ and a match with $p=d$, $(q,d)=1$. Put $T=dh$. If $T^2\equiv4\bmod9$, then for some $i,j\in\mathbb Z$
$$
 q=i^2-ij+j^2,\qquad 2f+T=3ij(i-j),\qquad
 T=(i+j)(i-2j)(2i-j). \tag{2}
$$
The last expression is even. At $d=187$ our $T$ is odd and $T^2\equiv4\bmod9$. This proves [the contradiction](Dec27Turn187.lean).

For the primitive case put $A=-f,\ B=f+T$. Then
$$
 A^2-AB+B^2=q^3,\qquad (A+B)^2+3(B-A)^2=4q^3.
$$
A check modulo nine gives $A\equiv B\not\equiv0\bmod3$. When $(A,B)=1$, the [Eisenstein cube theorem](EisensteinCube.lean) gives [all three identities](Dec27TurnParity.lean). For coprime $s,t$ the [matching congruence](Dec27TurnPrimitive.lean) forces this primitivity whenever $U,V$ are coprime.

Here is why the result also holds without assuming $s,t$ coprime. Write $t=ga,\ s=gc$ with $(a,c)=1$. Then
$$
 u=dg a^2-cr,\quad v=ar-gc^2,\quad au+cv=g(da^3-c^3).
$$
We have $(u,v)=1$ by the [adjugate calculation](Dec27ReciprocalUnit.lean), since $n\mid s-1,t$. Put $D=d(da^3-c^3)$ and $E=dau$. No prime dividing $q$ divides both $D,E$. Indeed a common prime would be prime to $d,a,c$ by $(q,d)=(a,c)=1$ and the formula for $D$. It would divide $u$, then $v$ by the last displayed identity.

Apply [descent](Dec27TurnDescent.lean) to the system
$$
 T=g^3D,\quad J(f,f+T)=q^3,\quad q\mid Lf+g^2E
$$
starting with $L=1$. A prime $\ell$ dividing $f,f+T$ divides $q$. It must divide $g$ by the condition on $D,E$, and $\ell\ne3$ by the residue of $T$. We have
$$
 3f^2+3fT+T^2=q^3,\qquad \ell^3\mid T.
$$
This first gives $\ell^2\mid f$, then $\ell^2\mid q$, then $\ell^3\mid f$ by [exact divisions](Dec27TurnExtract.lean). Replace $g,f,q,L$ by $g/\ell,f/\ell^3,q/\ell^2,\ell L$. All conditions are preserved, including the square residue since $\ell^6\equiv1\bmod9$. This strictly lowers $|q|$. At the end use the primitive result, then multiply $i,j$ by $\ell$ for each reversed step. This establishes (2) in full.
