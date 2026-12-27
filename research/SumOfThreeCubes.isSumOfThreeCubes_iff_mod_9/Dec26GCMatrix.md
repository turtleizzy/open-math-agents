# Three linear tests on matrix orbits

Use
$$
 F(x,y,z)=x^3+y^3+z^3,\qquad
 M(x,y,z)=\begin{pmatrix}
 0& y& x-y+z\\
 -x-y+z&-y+z&-y-z\\
 -z&-x&y-z
 \end{pmatrix}.
$$
For any integral matrix $U$ of size three let $T(U)$ be the triple with entries $\operatorname{tr}(U M(e_i))$, using the standard vectors $e_i$. Put
$$
 \mathcal C_n = \{ U\in M_3(\mathbb Z):\operatorname{charpol}_U(X)=X^3-n\}.
$$

**Exact test.** For any integer $n$, a triple of cubes represents $n$ if and only if $T(U)=0$ for some $U\in\mathcal C_n$. In fact these matrices with $T=0$ are exactly the $M(x,y,z)$ at that level. Thus only three *linear* equations are needed once on the orbit.

**Congruences within one orbit.** For any $n$ the following are equivalent.

1. $n\not\equiv\pm4\pmod9$.
2. For every matrix $U\in\mathcal C_n$ cyclic modulo every prime, and every $m\ge1$, there exists a $P\in\mathrm{SL}_3(\mathbb Z)$ such that
   $$
       P U P^{-1}\equiv M(x,y,z)\pmod m
   $$
   entrywise for some integers $x,y,z$. In particular all the trace tests vanish modulo $m$.

Here cyclic modulo $p$ means that $v,Uv,U^2v$ form a basis for some $v\in\mathbb F_p^3$. The companion matrix is always eligible. In case $n$ is a noncube every invertible ideal of $\mathbb Z[\theta]$, $\theta^3=n$, with multiplication by $\theta$ in any integral basis gives such a matrix. When $n$ is squarefree and $n\not\equiv\pm1\bmod 9$, every matrix in $\mathcal C_n$ is eligible.

The [Lean verification](Dec26GCMatrix.lean) covers the exact test, matrix cube, determinant of a cyclic basis, permutation rules, and the four families of seeds at three. The global conjugation and ideal statements below are on paper. The [quadratic lift using a grid](Dec26RSQuadratics.md) and [its cyclic algebras](Dec26RSTwists.md) use other matrices.

## Why the test is exact

The characteristic polynomial of $M$ is $X^3-F$, and $M^3=F I$. Also $\operatorname{tr}(M(x,y,z)M(r,s,t))=0$. Write a traceless $U$ with $T(U)=0$ as
$$
 U=\begin{pmatrix}
 a&b&a+b+2e+g-h\\
 a+b+2e+g+h&e&-b+g\\
 g&h&-a-e
 \end{pmatrix}.
$$
This follows by solving the three linear equations for the top right, middle left and middle right entries. With $u=b+e+g$ one obtains
$$
 2\operatorname{tr}(U^2)=(2a+u)^2+3u^2.
$$
Hence $\operatorname{tr}(U^2)=0$ forces $a=u=0$, giving $U=M(-h,b,-g)$. The remaining condition $\det U=n$ is precisely the desired equation.

## Controlling the determinant of a cyclic basis

For $V=M(x,y,z)$ the designated vector $e_2=(0,1,0)^t$ gives
$$
 D(x,y,z)=\det[e_2,V e_2,V^2 e_2]=(x+z)(x^2-xy+y^2).
$$
At any prime $p$ take a cyclic vector for $U$ modulo $p$ and lift it arbitrarily, giving a determinant $d\in\mathbb Z_p^\times$. It suffices to find a local integral triple of level $n$ and a cyclic vector for its $V$ with determinant $d$. Indeed both matrices then have the same companion matrix in the two bases and the change of basis has determinant one. Replacing a vector by a unit multiple changes $D$ by a unit cube. Thus when using $e_2$ we need only hit the unit cube class of $d$.

### At three

Write $n=i+9h$ for $i=0,1,2,3$, negating $n$ first if needed. Use the following choices with $r$ arbitrary.

| $i$ | $x$ | $y$ | $z$ | $D\bmod 9$ |
|---|---|---|---|---|
|0|$6(r-h)$|$1$|$3h-1$|$-1+3r$|
|1|$3h+1$|$0$|$3r$|$1+3r$|
|2|$0$|$1+3(r-h)$|$1+3(2h-r)$|$1+3r$|
|3|$1$|$1+3(r-h)$|$1+3(2h-r)$|$2+3r$|

Each choice has $F\equiv n\bmod 27$. Vary one unit coordinate by $9s$ and apply Hensel to $(F-n)/27$, whose reduction is linear of unit slope. This preserves $D$ modulo nine. The unit cubes in $\mathbb Z_3$ are precisely the units congruent to $\pm1$ modulo nine, by expansion of $(1+3s)^3$ and Hensel. Thus all classes are available, also after negation.

### At primes other than three dividing the level

This includes every such prime for $n=0$. The principal companion orbit has an elementary choice $(0,1,-1)$ modulo $p$, with $D=-1$. It also suffices for all $d$ if $p\equiv2\bmod 3$. A nonzero solution modulo $p$ lifts to the required level by smoothness, keeping the unit cube class.

For all classes at $p\equiv1\bmod3$, consider the Fermat boundary over $\mathbb F_p$. On it
$$
 D=-z^3\frac{x+z}{x+y}.
$$
The rational function $f=(x+z)/(x+y)$ has divisor $3A-3B$ at the distinct flexes $A=(1:0:-1)$ and $B=(1:-1:0)$. Thus $f$ is not a cube even over the algebraic closure, since a divisor $A-B$ cannot be principal on a smooth genus-one curve. The normalization in $w^3=-f/d$ is a geometrically connected unramified cover of degree three and genus one. By Hasse it has at least $p+1-2\sqrt p$ points. We must avoid $z=0$ and $A$. There are four excluded geometric base points including $B$, so at most twelve points upstairs. This proves the claim for $p\ge31$. For $p=7,13$ use $(0,1,z)$ with $z$ running through all cube roots of $-1$. For $p=19$ take $(0,1,8),(4,1,5),(4,1,16)$, giving determinants $8,3,13$ modulo 19, whose sixth powers are $1,7,11$. This covers all cases.

### Remaining primes

At $p\nmid 3n$ local triples exist. Modulo $p\equiv2\bmod3$ use a cube root, and at seven sum three members of $\{0,1,-1\}$. For $p\ge13$ the smooth curve $x^3+y^3=nw^3$ has an affine point by Hasse's bound. Hensel applies throughout. Both matrices are then cyclic modulo $p$ by separability of $X^3-n$. Lift a cyclic vector of $V$ and adjust it by a unit of $\mathbb Z_p[V]$. This algebra is a product of unramified integer rings, and the determinant of multiplication by a unit is its norm. The unit norms fill $\mathbb Z_p^\times$ by surjectivity of the finite field norm and lifting via the surjective residue trace. Equivalently, after the norm is adjusted modulo $p$, scalar multiplication on the vector effects any further change by $1+p\mathbb Z_p$, since cubing is invertible there.

### Putting the bases together

The local changes of basis give the required matrix modulo $m$ by CRT. It lifts to $\mathrm{SL}_3(\mathbb Z)$, since elementary matrices generate over each local residue ring by elimination with unit pivots, and one can lift elementary operations independently by CRT. Conversely taking the companion matrix and $m=9$, the determinant would represent $n$ modulo nine, impossible for residues $\pm4$.

## Consequences for integral conjugacy classes

For a noncube $n$ any matrix in $\mathcal C_n$ gives a lattice $I$ in $K=\mathbb Q(\theta)$ stable under $\theta$. Indeed identify the rational vector space with a one-dimensional $K$-space via $\theta\mapsto U$. The result is well-defined up to multiplication by $K^\times$. Two matrices are integrally conjugate if and only if their lattices so agree, by taking changes of integral basis. A determinant-minus-one conjugator may be negated. A lattice giving an invertible ideal is locally free of rank one and admits cyclic bases locally. Conversely the local cyclic conditions give precisely that local freeness, by lifting and using the determinant. If $n$ is squarefree and $n\not\equiv\pm1\bmod 9$, the order is maximal. Away from $3n$ this follows from the discriminant, at primes of $n$ by Eisenstein, and at three for a unit $n$ by shifting $X$ by the root $\pm1$ modulo three to get another Eisenstein polynomial.

In that squarefree case the coordinate symmetries have a simple action on ideal classes. Let $R=M(1,1,1)$, and let $S$ send $(a,b,c)$ to $(-a,c,b)$. Then
$$
 M(x,y,z)R=R M(z,x,y),\qquad
 M(x,y,z)S=S M(x,z,y)^t.
$$
Here $\det R=3$, $R^3=3I$, and $S$ is unimodular. If $M(x,y,z)$ gives ideal class $[I]$, rotation therefore gives $[\mathfrak p I]$, with $\mathfrak p$ the unique prime over three. Indeed the image lattice has index three and the only ideal of norm three is $\mathfrak p$. The transposition gives $[I]^{-1}$ since it takes the trace-dual lattice and the codifferent is principal, generated by $1/(3\theta^2)$ in the power basis. Thus a single global solution gives an orbit under inversion and translation by $[\mathfrak p]$, of order dividing three for the translation. For instance if the class group is generated by $[\mathfrak p]$, the original integral problem is equivalent to the three trace equations on the principal companion orbit alone.

The congruence result imposes no bound forcing those three integers to vanish. It realizes the required reductions even in a preassigned invertible ideal class, but does not establish a global conjugation into the matrix space.
