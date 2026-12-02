# The cofactor 646 at target 114

There are no integers satisfying $z³+646u³=114$. This excludes cofactor 646 from an integral solution to $x³+y³+z³=114$.

Put $t=∛646>8$ and use the order $A=ℤ[t]$. The norm of $v=a+bt+ct²$ is $N(v)=a³+646b³+646²c³-3·646abc$. Its adjoint has coefficients $a²-646bc,646c²-ab,b²-ac$, so norm-one elements form a group. Write $r=a+bt+ct²$ for the real value. The identity

$$2N(v)=r((a-bt)²+(bt-ct²)²+(ct²-a)²)$$

gives $r>0$ for $N(v)=1$. When $1≤r≤B$, each of $3a-r,3bt-r,3ct²-r$ has absolute value at most 2, because $(2a-bt-ct²)²+3(bt-ct²)²=4N(v)/r$ and likewise for the other coordinates. Only finitely many triples have $1≤r≤B$. If $r=1$, these bounds and $t>8$ force $b=c=0$ and $a=1$.

The concrete norm-one element

$$e=-85889884787+8233593084t+196896969t²$$

has residue 5 at $t=1$ modulo 43. In particular it differs from 1. Either $e$ or its inverse has real value greater than 1. Finiteness on bounded intervals gives a least norm-one value $g>1$. Every norm-one element is a power of the corresponding unit. For a unit of value $r$, choose an integer $k$ with $g^k≤r<g^{k+1}$. Dividing by the generator to that power gives a unit of value in $[1,g)$, which must have value 1 and hence equal 1.

The reductions $t↦1$ modulo 43 and $t↦8$ modulo 67 are ring homomorphisms since both residues cube to 646. Write $e=g^j$. At 43 one has $5^{14}=36$, so $e$ is a noncube and $3∤j$. At 67 one has $e=1$. The reduction of the generator to its 22nd power has order dividing 3 by Fermat's theorem, and its $j$th power is 1. Consequently it equals 1. Every norm-one element has 22nd power 1 modulo 67.

Given a solution, both 2 and 19 divide $z$. Write $z=38k$. Then

$$h=(z+ut)³/114=1+38k²u·t+ku²·t²$$

belongs to the order and has norm 1. Modulo 67, $(z+8u)³=114h≠0$. Fermat gives $1=114^{22}h^{22}=29$, a contradiction.

## A cofactor that passes all local tests

Let $a=19189$ and $m=a³+1=7065729848270$. Its prime factorization is $2·5·19·101·368198533$. For any $p$-adic solution to $z³+mu³=114$, the choice $x=au$ and $y=u$ also satisfies $x³+y³=mu³$. Local solubility of both equations over the $p$-adic integers follows at every prime.

| Prime | Local construction |
| --- | --- |
| 2 | Set $z=0$. The unit $114/m$ has a cube root in the 2-adic integers by Hensel's lemma. |
| 3 | Set $u=-1$. The unit $114+m$ is $-1$ modulo 9, hence is a 3-adic cube. |
| 19 | Set $z=0$. The unit $114/m=6/(m/19)$ has the cube root 4 modulo 19, which lifts. |
| 5, 101, 368198533 | Set $u=0$. Cube roots of 114 modulo the respective primes are 4, 77, and 42228628. Their derivatives are units. |
| 7 | Here $m≡2$, so take $z=0$, $u≡1$ and lift. |
| Every remaining prime $p≥11$ | The smooth plane cubic $Z³+mU³=114W³$ has at least $p+1-2√p>3$ points over the residue field by the Hasse bound. At most three have $W=0$. An affine point has a nonzero partial derivative and lifts by Hensel's lemma. |

For the prime 31 we have $a≡0$ and $m≡1$. In the cubic order of radicand $m$, the element $e=t-a$ has norm 1. Under $t↦5$ it becomes 5, of exact order 3 and hence a noncube since 9 does not divide 30. Under $t↦1$ it becomes 1. As in the 646 argument, every norm-one unit has trivial cubic character under the second map. Since $114^{10}$ is a nontrivial third root of unity modulo 31, the equation has no integral solution. Both 2 and 19 divide $m$, so the same normalization of the alleged solution gives an integral element of norm 1.

This example also gives unbounded cube-free cofactors with the same obstruction that pass any prescribed finite set of modulus tests. Fix any positive modulus $D$ and take $a≡19189$ modulo a multiple $C$ of $D$, $2³$, $3³$, $19³$ and $31³$, enlarging $C$ so that $p³$ divides $C$ for every prime factor of $C$. The coefficients $m=a³+1$ then agree with the example modulo $D$. Divisibility by 38, nondivisibility by 3, and the two residue characters at 31 persist. No prime dividing $C$ has its cube divide $m$, since the example is square-free.

To count cube-free values write $a=19189+Ck$, with $1≤k≤N$. The factors $a+1$ and $a²-a+1$ are coprime since their greatest common divisor divides 3 and $a≡1$ modulo 3. Thus any prime whose cube divides $m$ divides one factor to at least the third power, and is at most a constant times $N^{2/3}$. For each prime outside $C$, the polynomial $X³+1$ has at most three roots modulo $p$, all with nonzero derivative, and each lifts uniquely modulo $p³$. At most $3(N/p³+1)$ indices are excluded. The sum of $j^{-3}$ over integers $j≥2$ is at most $1/8$ plus the integral from 2 to infinity, in total $1/4$. Hence at least $N/4-O_C(N^{2/3})$ indices are cube-free. The $p$-adic argument in the table applies to the displayed numerical example. The count for a progression preserves the prescribed finite set of tests.

The finite-field lower bound in the table is stated for smooth plane cubics in [Debarre’s notes, section 2.6](https://www.math.ens.psl.eu/~debarre/CIMPA2015i.pdf#page=31).

The every-prime local result and the simultaneous local/global distinction for the displayed numerical example are formalized by `Residual646LocalFamily.joined_local_global`. Its proof uses the project’s finite-field surjectivity theorem and Hensel lifting.

The general unit criterion and normalization are formalized in `Residual646Criterion.lean`. The unbounded translated-unit exclusion is `Residual646Family.translated_binomial`, with the displayed numerical instance `Residual646Family.example_binomial`. The 646 exclusion is formalized by `ThreeCubesResearch.Residual646.binomial`. Lean 4.33.1 reports precisely `propext`, `Classical.choice`, and `Quot.sound` for that theorem.
