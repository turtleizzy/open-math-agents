# A split product on the pair-sum pencil

For a signed integer level $n$ fix the notation $s=-(x+y)$, $r=x-y$. The target equation becomes
$$
 4n=4z^3-s^3-3sr^2.
$$
There is a sufficient construction involving a split product in place of a sum of two cubes. The three input values $B,u,v$ are permitted to be rational. Impose
$$
 n=B^3+uv(u-v),\qquad u-v=s,\qquad u+v=3Bt.
$$
The output formulas are
$$
 z=B+3st^2,\qquad r=-t(B+2z),\qquad
 x=(-s+r)/2,\qquad y=(-s-r)/2.                           \tag{1}
$$
In fact both expressions for $4n$ become $4B^3+9s B^2 t^2-s^3$.
With $u,v,B$ integral, $3B\mid u+v$ suffices for an integral output. There is a larger integral locus when $u,v$ are rational.

## Recovering all integral outputs

The condition on an output $(x,y,z)\in\mathbb Z^3$ of level $n$, when $x+y\ne0$, is the existence of a rational root of
$$
 B^3+3z B^2=4n-(x+y)^3.                                    \tag{2}
$$
This immediately forces $B$ integral. For sufficiency use
$$
 (z-B)(B+2z)^2=3sr^2.
$$
Take $t=-r/(B+2z)$ unless the denominator vanishes. In that case $r=0$ and one can take $B=z,\ t=0$. At the level of existence the criterion includes $x+y=0$ as well, since then $n=z^3$ is represented by $(0,0,z)$.

Write $t=c/d$ in lowest terms with $d>0$. There are integers $h,a$ with
$$
 s=d^2h,\qquad r=-ca,\qquad z=B+3hc^2,\qquad
 da=3(B+2hc^2).                                           \tag{3}
$$
Indeed $d^2\mid 3s$ from $z$, and $d\mid B+2z$ from $r$. If $3\mid d$, then $3\mid z-B$ and the first divisibility strengthens to $d^2\mid s$ in this case as well. Conversely (3) gives an integral output precisely when $2\mid d^2h+ca$.

The [integrality and lattice proof](Dec26GUSplit.lean) and [monic criterion](Dec26GUSplitTarget.lean) check the construction in Lean. The predicate `Source n` in the latter file means the existence of integers $B,c,d,h,a$ with $d>0,\ (c,d)=1$, the last equation of (3), the parity condition and
$$
                     4n=4B^3+9h B^2c^2-d^6h^3.              \tag{4}
$$

## A finite test at each proposed value of $B$

Put $U=du,\ V=dv$. These values are integral. In fact
$$
 U+V=3Bc,\qquad U-V=d^3 h,\qquad n=B^3+hUV.                 \tag{5}
$$
The parity follows by multiplying $2\mid d^2h+ca$ by $d$ and using (3). Conversely (5) implies (4). Moreover
$$
 B^3+8n+2d^6 h^3=3B^2\cdot 3(B+2hc^2),
$$
so **$d\mid B^3+8n$**. When $(d,3B)=1$ this divisibility suffices for the last equation of (3). In that case $d$ must be odd, since even $d$ would force even $B$. Multiplication by $d$ now also proves the parity condition from (5).

Thus for each nonzero $B$ with $n-B^3\ne0$ and $B^3+8n\ne0$, test signed divisors $h,U,V$ with $hUV=n-B^3$ and positive divisors $d$ of $B^3+8n$. Check $d^3h=U-V$ and $3B\mid U+V$, recover $c$, and test the reduced fraction and remaining conditions at primes dividing $6B$. An example with a genuine denominator is
$$
 n=-1329,\quad B=13,\quad (c,d,h)=(1,5,1),\quad (U,V)=(82,-43).
$$
It yields $u=82/5,\ v=-43/5$ and $(x,y,z)=(-17,-8,16)$. The denominator five divides neither $B$ nor $n$.

[Lean equivalence with the product conditions, denominator cancellation and example](Dec26GUSplitProduct.lean)

## Primitive discriminants

Take $p$ prime to three and prime in $\mathbb Z$, with $m=n-p^3$ a unit modulo three. It is enough to find integers $C,L$ satisfying
$$
                 m^2+27p^2L^2=4 C^3,\qquad (C,m)=1.           \tag{6}
$$
The [primitive splitting theorem](Dec26GUEisenstein.lean) applies to $3C,m,27pL$. It produces $u,v\in\mathbb Z$ with $m=uv(u-v)$ and $3C=u^2-uv+v^2$. Consequently $p$ divides $(u+v)(u-2v)(2u-v)$. Cycling from $(u,v)$ to $(-v,u-v)$ or $(v-u,-u)$ preserves the product and lets us assume $p\mid u+v$. Since $m$ is a unit modulo three, $u+v$ is divisible by three as well. This gives the integral construction. [Lean proof](Dec26GUSplitPrime.lean)

The test (6) constrains the auxiliary point on a Mordell curve. The mere availability of a rational point there does not impose the needed divisibilities. The test does not settle all levels.

## A restriction and a reflected family

No output of (1) can have $9\mid n$ and $27\nmid n$. In fact (4) would give $4B^3\equiv s^3\bmod9$. The only way this can hold is $3\mid B,s$, so (4) gives $27\mid n$.

The same rational map followed by changing one coordinate's sign can reach additional levels. For example
$$
 (2u-v)^3+(u+4v)^3+(6v)^3=9(u^3+6uv^2+31v^3).
$$
Before the sign change the three coordinates are $2u-v,-(u+4v),6v$, from the row $B=3u-9v,\ t=-1,\ s=5v-u$. This family includes $9$ and $279$ by setting one parameter equal to one and the other to zero. This is a family of represented values and does not show that all multiples of nine occur.

[Lean proofs of the restriction and reflected family](Dec26GUSplitNine.lean)
