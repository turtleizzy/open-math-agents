# Enlarging the split part of a fixed frame

The [fixed-frame obstruction](Dec27MxFixed.md) applies to $k=b p$ once the inert factor $|p|$ is too large compared to $|b|$ and $|n|$. We can change the relative sizes while keeping the same simultaneous local and matrix conditions.

For every nonzero signed $n\not\equiv\pm4\bmod 9$, there exists a fixed nonzero $b$ with the following property. For arbitrarily large signed primes $p$ with $|p|\equiv 2\bmod 3$ there are arbitrarily large positive integers $R$ such that

* $R=A^2-AC+C^2$ with $\gcd(A,C)=1$, and all prime divisors of $R$ are $1\bmod 3$.
* $n$ has a cube root modulo $R$, with $\gcd(R,bn)=\gcd(p,bR)=1$.
* $3p^2<16|bR|$.
* The single frame $k=bRp$ satisfies the simultaneous local and integral matrix conclusions of the [equivalence theorem](Dec27MxReachable.lean).

[Lean theorem](Dec27MxBalanced.lean)

## Construction

For a positive multiple $D$ of $6$ with $D\ge |n|$, write
$$
 (T+D\omega)^3-n=A+C\omega,\qquad
 A=T^3+D^3-3TD^2-n,\qquad C=3TD(T-D),
$$
where $\omega^2+\omega+1=0$. Choose $t$ with $\gcd(t^3-n,D)=1$. For the prime powers of $D$ supported on $n$, take $t\equiv 1$. At the remaining prime powers take $t\equiv 0$.

Let $g$ be the part of $(D^3-n)(D^3+n)$ prime to $D$. Take $T\equiv t\bmod D$ and $T\equiv 2D\bmod g$. Then $A$ is a unit modulo $D$. A common prime of $A,C$ would have to divide $T$ or $T-D$, and correspondingly $D^3-n$ or $D^3+n$. But $T,T-D$ are units modulo $g$. Thus $A,C$ are coprime. [Primitive progression](Dec27MxPrimitive.lean)

Set $R=A^2-AC+C^2$. This is a unit modulo $D$ with fixed residue $(t^3-n)^2$ and is unbounded as $T$ increases. Since $C$ is invertible modulo $R$, take $r=-A/C\bmod R$. Then $r^2+r+1=0$, so $(T+Dr)^3\equiv n\bmod R$, and every prime dividing $R$ must be $1\bmod 3$. [Roots and splitting](Dec27MxSplitFactor.lean) · [Size and congruence](Dec27MxNorms.lean)

Finally use $D=|L|$ from the [supply theorem](Dec27MxSupply.lean). The fixed residue of $R$ is a unit $v$, and we choose $p$ with $vp\equiv u\bmod L$ and $|p|>|n|$. We are free to increase $R$ after fixing $p$, so we can meet the size condition.

## Remaining step

There is no proof here that any of these frames contains an exact integral triple. For example, if one tries the particular allocation $x^2-xz+z^2=R$, then $x+y=-bp$ and one still needs
$$
 (x+z)R-(x+bp)^3=n .
$$
Knowing that $n$ is a cube modulo $R$ only addresses the congruence part of this equation. Other divisors of $bR$ can also serve as the norm. A solution of the full problem may occur outside this family.
