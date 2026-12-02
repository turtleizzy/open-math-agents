# Elliptic cancellation on a plane through the origin

Two linearly independent rational triples representing the same $n\ne0$ determine a unique linear plane through the origin in affine three-space. Choose an integral basis of the saturated plane lattice. The denominators of plane coordinates $(u,v)$ and of the original triple coincide, since a saturated rank-two sublattice of $\mathbb Z^3$ is a direct summand. The sum of cubes restricts to
\[
 F=A u^3+3B u^2v+3C uv^2+Dv^3.
\]
The middle binomial coefficients are divisible by three for every choice of integral plane basis. Put
\[
 \delta=A^2D^2-6ABCD-3B^2C^2+4AC^3+4B^3D.
\]
The ordinary discriminant is $-27\delta$. If $i,j,k$ are entries of the cross product of the basis vectors, then
\[
 \delta=(i^3+j^3+k^3)^2-4(i^3j^3+j^3k^3+k^3i^3).
\]

## Testing an integer lift

Suppose $\delta\ne0$. The plane curve $C$ is $F(u,v)=n$, whose projective completion is $F(U,V)=nW^3$. The three points at $W=0$ are distinct flexes. The normalized Hessian
\[
 H=(B^2-AC)u^2+(BC-AD)uv+(C^2-BD)v^2
\]
gives the first coordinate $X=H(u,v)$ of a degree-three covering $\phi:C\to E$. Write $\sigma=AD-BC$. The second coordinate is the integral cubic
\[
 Y=(-A^2D+2ABC-B^3)u^3+3A(C^2-BD)u^2v+
   3B(C^2-BD)uv^2+C(C^2-BD)v^3.
\]
The equation of $E$ is
\[
 Y^2+\sigma nY=X^3-(B^2-AC)(C^2-BD)n^2.
\]
Completing the square gives $(Y+\sigma n/2)^2=X^3+\delta n^2/4$. The three flexes are precisely the inverse image of the identity. Indeed the homogenized $H/W^2$ has a double pole at each simple root of $F$ and no other poles. This gives degree six for $X$ on $C$ and degree three for $\phi$. These are the classical binary cubic covariants. [Bhargava, Elkies and Shnidman, Remark 31](https://math.huji.ac.il/~shnidman/j%3D0fixedtypos.pdf)

Suppose $u=U/d,v=V/d$ are in lowest common terms. If $p\mid d$ and $p\mid H(U,V)$, then $p^2\mid\delta$, including at $p=2,3$. To see this, take the new first column $(U,V)$ and a second column so that the determinant is a $p$-unit. In the transformed cubic, $A'=F(U,V)$ is divisible by $p^3$. Its Hessian gives $B'^2-A'C'=\det^2 H(U,V)$, so $p\mid B'$. Substitution into the discriminant formula proves $p^2\mid\delta'=\det^6\delta$. In particular, squarefree $\delta$ gives the exact reduced denominator $d^2$ of $X$. Squarefreeness only at the primes of a particular $d$ suffices for that point. More generally, if $X$ is integral then $d^2\mid\delta$. Indeed, at $p^k\parallel d$ the adapted coefficients satisfy $p^{3k}\mid A'$ and $p^{2k}\mid B'^2-A'C'$, giving $p^k\mid B'$ and hence $p^{2k}\mid\delta$. Lean verifies the covariant equation, the discriminant in the plane normal, and the all-prime denominator statement. [RadialPlaneComposition.lean](RadialPlaneComposition.lean)

Assume that $\delta$ is squarefree. Let rational points $P,Q$ of coprime denominators have images generating an infinite cyclic subgroup of $E(\mathbb Q)$. Write $\phi(P)=mG,\ \phi(Q)=kG$ with $\gcd(m,k)=1$. The square roots of the reduced denominators of $X(jG)$ form a strong divisibility sequence, so $X(G)$ is integral. A rational lift exists over either $G$ or $-G$. In fact, take $P$ as origin on $C$. The map $\phi$ differs by translation from a degree-three isogeny $\psi$ on its Jacobian, and $\phi(C(\mathbb Q))$ is one coset of $\psi(J(\mathbb Q))$. The quotient $E(\mathbb Q)/\psi(J(\mathbb Q))$ has exponent dividing three by the dual isogeny. If the class of $G$ is nonzero there, then $m\equiv k\not\equiv0\pmod3$, so the common coset contains $G$ or $-G$. If the class is zero both belong to the coset. The exact denominator formula now proves that the lift is an integer three-cube triple. Without the squarefree hypothesis the same reasoning gives a lift with $d^2\mid\delta$. The degree-three lift can be found by finite polynomial factorization after the division points have been obtained. The group and divisibility arguments here are outside the Lean kernel. [Streng, §1–2](https://msp.org/ant/2008/2-2/ant-v2-n2-p04-p.pdf)

## A working cancellation and a global obstruction on the same plane

Take $z=x+y$, with $(u,v)=(x,z)$. The form is $F=3u^2v-3uv^2+2v^3$ and $\delta=5$. At $n=20$, consider $(3,2,5)/2$ and $(173,-137,36)/51$. Their coordinate sums differ and they share no coordinate. The inverse on the plane cubic with its rational flex origin exchanges $x,y$. The line $3u+4v=13$ joins the inverse of the first point to the second. Its third intersection is the integral triple $(3,-2,1)$, as
\[
 32\bigl(F(u,(13-3u)/4)-20\bigr)=-3(u-3)(u-1)(51u-173).
\]

At $n=244$ the same plane has primitive rational points $(26,-25,1)/2$ and $(19,-10,9)/3$. It has no integer point. For an integer point, $z=x+y$ would be a positive divisor of $244$ with $5z^3\le976$. The only candidates are $1,2,4$. The identity $3z(x-y)^2+5z^3=976$ leaves $z=2$, which would require the nonsquare $156$. This proves that coprime denominators and a squarefree plane discriminant alone leave a genuine global obstruction. The examples concern their specified planes. [Lean verification](RadialPlaneComposition.lean)

## The stored rational points at 114

For each unordered pair in a list of 208 primitive representatives, take all six relative coordinate permutations and retain coprime denominators. None of the resulting $46{,}176$ pairs has cyclic image. This is an exhaustive computation for these representatives.

For each pair take the two numerator triples as a rational plane basis. At any prime $r\equiv2\bmod3$, $r>3$, of good reduction away from the denominators, the short equation has $r+1$ points because cubing permutes $\mathbb F_r$. It has a unique nonzero rational two-torsion point. Reduction followed by multiplication by $(r+1)/2$ thus gives a character to $\mathbb Z/2$. For every pair, two primes at most $167$ give independent rows of character values. A cyclic group cannot have this image. The verifier checks the curve equation for every finite-field point used in a certificate and checks each character by elliptic addition. Its use of a possibly nonsaturated basis is harmless for this calculation. A rational change of basis rescales the short Weierstrass coordinates by the square and cube of its determinant in short Weierstrass coordinates. Reversing orientation can change the sign of the short ordinate. In particular common cyclicity is invariant. [Verifier](radial_planes_114/verify.py) · [Input representatives](radial_planes_114/points.json)

## Changing the plane or choosing another lift

The two planes may be chosen independently if their normalized discriminants are equal. Their short equations then coincide, and translating the ordinates by $(\sigma_1-\sigma_2)n/2$ identifies the integral equations since $\delta\equiv\sigma_i^2\pmod4$. These plane curves cover the same three-isogeny, as follows from the binary cubic covering description. If their quotient images $mG,kG$ generate an infinite cyclic group, at least one of $m,k$ is prime to three. The coset of that point contains $G$ or $-G$. Thus the conclusions above hold for a lift on at least one plane. [Bhargava, Elkies and Shnidman, Remark 31](https://math.huji.ac.il/~shnidman/j%3D0fixedtypos.pdf)

For a single exact denominator-$p$ point, one can choose a radial plane making the quotient $X$ integral. The primitive normal can be chosen proportional to the componentwise squares of the numerator triple modulo $p$. This class lies in the dual plane of the numerator triple, since its cube sum vanishes modulo $p$. The lattice of normals perpendicular to the numerator direction surjects onto that plane modulo $p$. In an adapted basis $A'\equiv0\pmod{p^3}$ and $B'\equiv0\pmod p$, so $H\equiv0\pmod{p^2}$. A smooth plane can be chosen, since excluding finitely many tangent directions leaves infinitely many rational choices.

One might then try the other two points of this same three-cover fiber. A rational nonidentity deck transformation on a smooth binary-cubic cover is represented by an order-three matrix $T$ preserving the binary form, so $I+T+T^2=0$. For example, writing $H=h_0u^2+h_1uv+h_2v^2$, the traceless matrix with rows $(-h_1,-2h_2)$ and $(2h_0,h_1)$ has square $\delta I$. The order-three matrices are rational when $-3\delta$ is a rational square. In all cases a rational integral co-lift would give three triples $P,R,-P-R$ with the same cube sum. For $P=(a,b,c)/d$ this forces
\[
 a^2x+b^2y+c^2z+d(ax^2+by^2+cz^2)+nd^2=0,\qquad R=(x,y,z).
\]

For $d=2$ and $n\equiv2\pmod4$, exactly two input numerators are odd. Taking them to be $b,c$, the input equation gives $b+c\equiv0\pmod4$. The necessary quadratic identity forces $y+z$ even. Then $x$ is even, since $n$ is even, and $y,z$ must both be odd, since the output cube sum is not divisible by eight. Reduction of the quadratic identity modulo four now yields $y+z\equiv0$, whereas the cube equation requires $y+z\equiv2$.

For $d=3$ and $n\equiv3,6\pmod9$, exactly two input numerators are nonzero modulo three, since the input cube sum is zero modulo nine and the triple is primitive. The quadratic identity forces the corresponding two output coordinates to sum to zero modulo three. The required output cube sum instead forces all three coordinates into the same nonzero class. Both exclusions apply at $n=114$ and concern only co-lifts in the same three-cover fiber. [RadialDeckObstruction.lean](RadialDeckObstruction.lean)
