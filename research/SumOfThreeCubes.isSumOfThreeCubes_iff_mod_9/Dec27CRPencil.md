# A finite test for every slope through $(0,1,1)$

Let $n$ be a nonzero signed integer. The integral planes through $(0,1,1)$ are indexed by coprime $u,v$, with $(u,v)$ and $(-u,-v)$ equivalent. The section is
\[
 vX=u(Y-Z),\qquad (X,Y,Z)=(uk,vk+l,l),\qquad
 F_{u,v}(k,l)=(uk)^3+(vk+l)^3+l^3.
\]
This is the whole lattice. Indeed if $au+bv=1$, the inverse is $k=aX+b(Y-Z)$, $l=Z$. Thus primitivity of the triple is equivalent to $\gcd(k,l)=1$. Every integral triple belongs to such a plane, by reducing $[X:Y-Z]$, with the common axis allowed in any plane. See [plane and primitive](Dec27CRPencil.lean).

For **any** fixed coprime $u,v$, the following are equivalent.

* For every positive integer $M$ and every integer $H$ there are coprime integers $k,l>H$ with $F_{u,v}(k,l)\equiv n\bmod M$.
* For every $p\mid42n$ the congruence has a solution at modulus $p^{2v_p(3n)+1}$ with at least one input prime to $p$.

These are [criterion](Dec27CRPencilLift.lean) and [primitive_moduli](Dec27CRPencilAll.lean), using [the two-variable CRT](Dec27CRMixedCRT.lean). All the checks on the second line are finite, since only the residue classes of the two inputs matter. At any other prime a primitive solution exists at every power. For $p=5$ take $k=0$ and use bijectivity of $2l^3$ modulo 5. For $p\ge11$ write
\[
 (a,b,c,d)=(u^3+v^3,3v^2,3v,2).
\]
If $p\nmid v$, then $c^2-3bd=-9v^2\ne0$. Otherwise $bc-9ad=-18u^3\ne0$ modulo $p$. Apply [the finite-field binary cubic theorem](BinaryCubicSurjectivity.lean) for nonzero targets. A common unit scaling of $k,l$ then lifts the value to any power since $p\nmid3n$. This is [outside](Dec27CRPencil.lean).

For the finite lifting bound, set $L=v_p(3n)$. Euler's identity $kF_k+lF_l=3F$ forces some partial derivative to have valuation $t\le L$ at a seed modulo $p^{2L+1}$. Write that derivative as $Pc$ with $P=p^t$ and $p\nmid c$. Moving the corresponding variable by $pPx$ changes $F$ by
\[
 pP^2\big(cx+pbx^2+p^2Pax^3\big)
\]
for some integers $a,b$. The expression in parentheses is surjective modulo every power of $p$ by [simple lifting](Dec27CRMixedLift.lean). The change of inputs preserves primitivity at $p$. This proves sufficiency for every valuation including those at $2,3,7$.

## A projective residue class passing every test

Assume $n\not\equiv4,5\bmod9$. Choose a single residue $b$ by CRT with the following marks at primes $p\mid42n$.

| Condition | $b\bmod p$ |
|---|---|
| $p=3$, $9\nmid n$ | $0$ |
| $p=3$, $9\mid n$ | $2$ |
| $p\ne3$, $p\mid n$ | $1$ |
| $p=2,7$, $p\nmid n$ | $0$ |

Then every coprime pair $u,v$ with $v\equiv bu\bmod 42n$ passes all the tests. This includes $u=1$ and every $v$ in the progression, and permits unbounded coprime numerators and denominators. In fact only the prime divisors of $42n$ are used in the mark conditions. At each marked prime there exists $z$ with $uz\equiv1$, $vz\equiv b\bmod p$, since $\gcd(u,v)=1$.

* At $p\ne3$ dividing $n$, take $k=z,l=-1$, giving the triple $(1,0,-1)$ modulo $p$. The $l$ derivative is $3$ modulo $p$, so every higher power works, including all powers of 2 or 7 dividing $n$.
* At $p=2,7$ not dividing $n$, use $k=zx,l=y$ with $x^3+2y^3=n\bmod p$. These represent every residue modulo either prime. Common unit scaling lifts.
* For $p=3$ and $9\nmid n$, choose $m,s$ with $3\nmid s$ and $m^3-2s^3\equiv n\bmod9$, possible for all six admissible nonzero residues, including $\pm3$. Set $k=zm,l=-s$. Cubes modulo 9 depend only on residues modulo 3, so this works modulo 9. For $9\mid n$ take $k=z,l=0$ instead. Then the three entries are $1,2,0$ modulo 3, and the value is 0 modulo 9. In either case $C=(vk+l)^2+l^2$ is nonzero modulo 3. Moving $l$ by $3x$ changes $F$ by $9(Cx+3(vk+2l)x^2+6x^3)$, giving all higher powers while preserving the inputs modulo 3.

See [the small-prime proofs](Dec27CRPencilSmall.lean) and [class_iff](Dec27CRPencilAll.lean). The reverse implication uses only reduction modulo 9. The zero level admits the exact triple $(0,0,0)$ separately.

## Remaining integral step

Every primitive exact solution is on a slope passing the finite test. Conversely any integer solution on any slope is itself a representation. For an imprimitive nonzero solution, divide the triple by its common positive gcd $d$, apply this observation to $n/d^3$, then scale back. The specific marked class above is sufficient for modular solvability and need not contain the slope of a given exact triple. The congruence solutions are allowed to change with the modulus. Existence of one integral representation at the exact level is still open.
