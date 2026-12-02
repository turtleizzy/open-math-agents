# Several representations of 114 with the same third coordinate

For arbitrarily large positive integers $D$, there are three inequivalent rational triples of exact denominator $D$ whose cubes sum to 114 and whose third coordinates agree. For two triples one can also require $D$ coprime to 6 and divisible by any specified power of 7. Both existence statements have been verified in Lean without auxiliary hypotheses. [Three triples](ThreeSharedDenominators114.lean) · [Two triples with denominator coprime to six](SharedDenominatorsUnit114.lean)

## Three pairs of numerators

Set $q=67372156732406211$. Each row in the table satisfies $A^3+B^3=q$.

| $A$ | $B$ | $\gcd(A,B)$ |
|---:|---:|---:|
| 3693428 | −3691781 | 61 |
| 402998 | 124339 | 1 |
| 167750 | 397171 | 61 |

Every primitive point $(T,Z,D)$ of $qT^3+Z^3=114D^3$ with $T\ne0$ and $61\nmid D$ gives the triples $(AT,BT,Z)/D$. A prime dividing the denominator and every numerator would have to divide both $T$ and $Z$, by the gcd column and the restriction at 61. The three coordinate sums differ, which distinguishes the triples even under permutations that move the third coordinate.

There is a short seed on the smaller cubic with $m=32050371$. The integers $(u,v,w)=(19450559,-5030122101,983874838)$ satisfy $mu^3+v^3=114w^3$. On this cubic apply the tangent operation
$$
 (u,v,w)\longmapsto
 \bigl(u(v^3+114w^3),\ v(-114w^3-mu^3),\ w(mu^3-v^3)\bigr)
$$
twice. The resulting $u$ is divisible by 61 and $v,w$ are units at 61. Set $T=u/61, Z=21v, D=21w$. The identity $q=32050371(21\cdot61)^3$ gives the new cubic. Continuing with the tangent operation at $q$ preserves odd $T,Z$, keeps $Z,D$ units at 61, and raises the power of 2 dividing $D$ at least once per step. Removing the common gcd preserves these properties. The source computes the seed, proves the recurrence and checks the reduced denominators. The three equal binary cube sums were found by specializing Reznick's quadratic forms and rescaling. [Reznick, §1](https://arxiv.org/abs/2002.00888)

## Two pairs with denominator coprime to six

Here $m=99676209359=439139\cdot61^3=4144^3+3055^3=5551^3+(-4148)^3$. The primitive integral seed on $mu^3+v^3=114d^3$ in the Lean file has $d$ coprime to 6, divisible by 7, and coprime to 61. Both numerator pairs are primitive away from 61. [Seed and its residue checks](SharedDenominatorUnitSeed.lean)

The operation used on this curve comes from multiplication by seven with respect to a geometric flex. It is defined over the integers. Put $a=mu^3, b=v^3, c=-114d^3$, so $a+b+c=0$. The new coordinates are
$$
 (u F(a^2,bc),\;vF(b^2,ca),\;dF(c^2,ab)).
$$
The homogeneous octic $F$ is specified in the certificate. The two evaluations $F(x,0)=x^8$ and $F(0,y)=7y^8$ explain the choice of seven. At each of $2,3,7$, the two elements $a,b$ are units and $c$ vanishes modulo the prime. The first two multipliers stay units. The denominator multiplier stays a unit at 2 and 3 and acquires a factor of 7. At 61 the vanishing entry is $a$, which keeps $v,d$ units at 61. Passing to primitive coordinates preserves the growing power of 7. The verification uses a polynomial identity over the integers and the two evaluations, independently of the group-law interpretation. [Polynomial map](DiagonalSeptupling.lean)

For this two-pair ratio, an integer endpoint would give $V^3+439139U^3=114$ in integers, with $U$ a multiple of 61. PARI's unconditional Thue solver returns the empty list even when $U$ is unrestricted. The replay script also recovers the large rational seed from two explicit points on the elliptic curve $y^2+114\\cdot439139 y=x^3$. This Thue computation is separate from the Lean existence theorem. [Exact PARI replay](shared_third_114.gp)

## Restriction at three for a shared third coordinate

Suppose that $3\nmid D$, and fix $Z$ for which $X^3+Y^3+Z^3=114D^3$ has solutions. Every possible $X,Y,Z$ lies in the same nonzero residue class modulo 3. This follows by listing the cubes modulo 9. No rational line through the ordered numerator pairs can contain three distinct pairs. To see this, write the first pair as $(a,b)$ and the other two as $(a+ur,b+vr)$ and $(a+us,b+vs)$ with $(u,v)$ a primitive direction. Then $3\mid r,s$. Set
$$
 A=u^3+v^3,\quad B=au^2+bv^2,\quad C=a^2u+b^2v.
$$
Expansion and subtraction give $3C=Ars$ and $3B=-A(r+s)$. The first implies $C\equiv0\pmod3$, hence $u+v\equiv0\pmod3$ and $A\equiv0\pmod3$. The second now gives $B\equiv0\pmod3$. Since $a\equiv b\not\equiv0\pmod3$, this forces $u^2+v^2\equiv0\pmod3$, and hence $3\mid u,v$, contrary to primitivity. The three ordered rows of the first table lie on one line, so that particular construction always has denominator divisible by 3. The two-row family above attains denominators coprime to 3. The general integral representation of 114 remains open. [Line restriction](CommonThirdNoncollinear.lean)
