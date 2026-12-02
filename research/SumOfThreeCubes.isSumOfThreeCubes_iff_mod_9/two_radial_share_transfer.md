# Switching once between radial planes

Use the cubic pencil and noncube target $n$ of the squarefree grid. Write $T=G_1+G_2+G_3$. Except at the finitely many projective parameters with $T=0$, the three shares of an input are $G_i/T$. The radial plane through the flex opposite coordinate $i$ fixes that share. Each function $g=G_i/T$ has degree three: a common zero of the two forms would have $G_j=-G_k$, hence $nF^3=0$ and $G_i=F=0$, ruled out by the numerator resultant. [Grid hypotheses](radial_squarefree_grid.md)

Fix a potential endpoint $P=(x,y,z)$ with cube sum $n$. If its coordinate sum is nonzero, let $a$ denote one of its three rational shares. Suppose a first radial move preserves a *different* coordinate share $v=g(t)$ from the input, and a second move preserves the designated endpoint share $a$. The existence of a rational intermediate point is equivalent to
\[
  s^3\Phi_a(g(t))=n,\qquad
  \Phi_a(v)=a^3+v^3+(1-a-v)^3 .
\]
Indeed the coordinates of the intermediate point are a permutation of $s(a,v,1-a-v)$. Its coordinate sum is $s\ne0$. A zero-sum endpoint has each coordinate nonzero since $n\ne0$. All three of its flex planes are then the zero-sum plane. Intersecting that plane with a fixed finite input share forces one coordinate to be zero and the other two opposite, hence cannot give an intermediate point at target $n$. Using the same share twice instead requires $g(t)=a$, which gives at most three projective inputs for the fixed endpoint. [Scalar identity](TwoRadialShares.lean)

## Genus for a fixed endpoint

For rational $a$ arising from a noncube target, $a\ne1$ since the other two coordinates would cancel. The polynomial $\Phi_a(v)$ is quadratic with discriminant
\[
 -3(1-a)\big((1-a)^3+4a^3\big)\ne0 .
\]
Its roots are nonrational: if $b$ were a rational root, the rational numbers $a,b,1-a-b$ would have zero cube sum and ordinary sum one. Fermat's theorem for exponent three instead forces one coordinate to vanish and the others to cancel. Thus the branch values of the elliptic curve $s^3\Phi_a(v)=n$ over the $v$-line are the two conjugate roots and infinity.

The pullback by $v=g(t)$ is geometrically connected. Otherwise $\Phi_a(g(t))/n$ would be a cube over $\overline{\mathbb Q}(t)$ (up to inversion), giving a nonconstant rational map from the projective line to the smooth elliptic curve. Among the three branch values, let $c_2,c_3$ respectively count those with ramification profile $(2,1)$ or $(3)$ in the degree-three map $g$. The pulled-back cyclic cover is branched at $9-c_2-3c_3$ points because orders divisible by three drop out. Riemann–Hurwitz gives genus $7-c_2-3c_3$. Since $g$ has total ramification four, genus one requires precisely two totally ramified values of $g$, both among the three branch values. In that case $g$ is cyclic over the algebraic closure.

In particular, when $g$ is not cyclic, **only finitely many rational inputs of this pencil can reach each given rational endpoint by two such steps**, even with no height or denominator bound on the intermediate. This finiteness uses Faltings's theorem. Even when $g$ is cyclic, at most one rational endpoint share $a$ is exceptional. The two total branch values must form a Galois-stable pair. A pair containing infinity has two rational members and cannot fit among one rational and two nonrational branch values. Otherwise the pair must be the two roots of $\Phi_a$. Their sum is $1-a$, determining $a$. Their product provides a further check. Thus the possible exceptional fiber is explicit from the branch polynomial of the pencil. Its genus is one and its rational points require a separate calculation. Different endpoint shares, in particular an unbounded set of integral endpoints, need not have uniform Faltings bounds.

## A tangent plane has no cyclic exception

For a genuine tangent pencil at a rational center $(A,B,C)/d$ with the pairwise coordinate resultants above, its share map $g$ cannot be cyclic. In fact every two-step pullback to a fixed rational endpoint has genus at least four.

Write $N=A^3+B^3+C^3=nd^3\ne0$. The tangent plane in projective coordinates is $A^2x+B^2y+C^2z=nd^2w$, so its cubic equation after eliminating $w$ is $(A^2x+B^2y+C^2z)^3=N^2(x^3+y^3+z^3)$. Use the linear coordinates
\[
 T=x+y+z,\qquad V=z,\qquad W=x-y,\qquad
 M=A^2-B^2,\qquad L=(A^2+B^2)(T-V)+2C^2V .
\]
Here $M\ne0$: otherwise the boundary flex $[1:-1:0:0]$ belongs to the projective tangent plane and hence its irreducible cubic section, giving a common zero of $G_3,F$ on its normalization. Equivalently, the share map has degree three, so its projection center cannot lie on the plane cubic. Applying the same argument to the other two coordinate choices shows that all three squared center coordinates are distinct. The equation becomes
\[
 (L+MW)^3=2N^2\big((T-V)^3+4V^3+3(T-V)W^2\big).
\]
The cubic in $W$ has nonzero leading coefficient $M^3$, so a totally ramified value $[V:T]$ requires a triple root. If a cubic $aW^3+bW^2+cW+d$ has a triple root, then $b^2-3ac=0$. In this case
\[
 b^2-3ac=36N^2(T-V)\big(N^2(T-V)-LM^2\big).
\]
The value $T=V$ actually gives $(L+MW)^3=8N^2V^3\ne0$, with three distinct roots. The remaining homogeneous linear form is nonzero. When $C\ne0$ this follows by evaluating at $T=V=1$. When $C=0$ its coefficient is
\[
 (A^3+B^3)^2-(A^2+B^2)(A^2-B^2)^2=A^2B^2(A+B)^2\ne0
\]
at a nonzero noncube target. Thus at most one value is totally ramified, and that value is rational. This already proves genus at least two in every pullback.

The rational value infinity also cannot be totally ramified. The projective plane $T=0$ cuts out the smooth genus-one curve $-3xy(x+y)=nw^3$. A triple intersection of its rational line with the original tangent plane would give a rational flex of this curve. The plane-cubic Hessian determinant is a nonzero constant times $w(x^2+xy+y^2)$. Hence each rational flex has $w=0$ and two coordinates opposite, since the quadratic factor has no nonzero rational zero. Pairwise distinct squared center coordinates exclude all three of these flexes from the tangent plane. No total branch value therefore belongs to the three branch values of the endpoint slice: its two finite values are nonrational, and the third is infinity. We have $c_3=0$ and $c_2\le3$ in the genus formula, giving genus at least four. Faltings's theorem applies to every fixed rational endpoint. Consequently a proof that infinitely many distinct grid parameters admit an integral endpoint after two radial steps would produce infinitely many distinct integral representations of this fixed target. [Faltings's finiteness theorem](https://doi.org/10.1007/BF01388432) The finite exceptional share discussed above pertains only to a general degree-three input map, before using its tangent-plane equation. [Kernel-checked tangent equation and factorization](TwoRadialShares.lean)

## Quantitative version with a varying integral endpoint

For any $\eta>0$, all but a power-saving proportion of the squarefree grid inputs of parameter height $X$ admit **no two-step path ending at any integral triple of height $\le X^{1/2-\eta}$**, even allowing arbitrary rational intermediate denominators and heights. A fixed noncube target $n$ is essential to the count. The result concerns these moving radial planes, and allows all six ordered choices of different preserved coordinates.

For one integral endpoint of height at most $H$ the number of eligible inputs is $O_n(X^{3/2}\log^3 X)$ uniformly for $H\le X$. To see this, take primes $\ell\equiv1\bmod3$ of size comparable to $\sqrt X$ in the rectangle square sieve. Omit the fixed bad primes of $g,n$ and the primes dividing the denominator of $a$, $1-a$, or the discriminant of $\Phi_a$. The numerators and denominators in the last exclusions have size $O(H^C)$ for an absolute $C$, so $O(\log(2H))$ exceptional primes suffice. At every remaining prime the cubic cover is geometrically connected by the same elliptic argument in characteristic $\ell>3$. Any hypothetical nonconstant map from the line is separable here because the coordinate $g$ has degree three. Its smooth projective model has genus at most seven by the same branching computation. Hasse–Weil gives at most $\ell+1+14\sqrt\ell$ rational points. Away from $O(1)$ parameter directions at zeros or poles, a cube value supplies three distinct rational points because $\ell\equiv1\bmod3$. Thus at most $\ell/3+O(\sqrt\ell)$ projective input directions survive. A rational intermediate always satisfies this mod-$\ell$ test away from the omitted directions because the scalar cube is a unit. The excluded directions and the origin add $O(\ell)$ affine residue classes. Parseval, the separated-frequency Dirichlet-kernel bound, and the prime number theorem in the fixed progression now give the bound stated for one endpoint. [Details of the rectangle sieve](radial_squarefree_grid.md)

Finally the number of integral endpoints of height $H$ at this noncube $n$ is $O_{n,\epsilon}(H^{1+\epsilon})$. For each integer $z$ in the box the nonzero integer $n-z^3$ has $O_{n,\epsilon}(H^\epsilon)$ divisors, and a fixed sum $x+y\mid n-z^3$ allows at most two pairs $(x,y)$. Summing the uniform input estimate over $H=X^{1/2-\eta}$ and taking $\epsilon$ sufficiently small saves a power compared with the grid size $\gg X^2/\log^3 X$. Same-share paths are also covered by the one-plane result for $e=1$. This argument leaves open paths to sufficiently large integral endpoints and paths with further independent plane changes.

The share identities are verified in Lean. The Riemann–Hurwitz, Faltings and Hasse–Weil applications and the sieve estimate are mathematical arguments outside Lean.
