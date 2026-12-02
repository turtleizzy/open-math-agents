# Arbitrarily many integer representations of the same squarefree multiple

Given $h\ge1$, $M\ge1$ and $\gcd(r,M)=1$, there are arbitrarily large primes $p\equiv r\bmod M$ for which $114p$ is squarefree and has at least $h$ primitive representations by three integer cubes, counted up to permutation. All $h$ can have exactly the same third coordinate. They can also be chosen to lie, after normalization by $(114p)^{1/3}$, in any prescribed nonempty real open subset of $x^3+y^3+z^3=1$. This produces integer triples for the scaled targets. The case with the prime factor removed remains open.

More generally, replace 114 by any $N\ge1$ and suppose there is an integer $s$ prime to $NM$ with $s\equiv r\bmod M$ and $Ns\not\equiv\pm4\bmod9$. The argument gives arbitrary multiplicity for $Np$. Squarefreeness and hence primitivity follow when $N$ is squarefree and $p>N$. For 114 the condition on $s$ can always be met, since $114s$ is divisible by three.

## Several pairs with the same sum of two cubes

Take $K=N^2M$. The finite solvability criterion gives residues $A,B,C$ with $A^3+B^3+C^3\equiv Ns\bmod K$. Choose positive integer lifts with $A\ne B$. One can also prescribe $A\equiv B\equiv1\bmod q$ for any fixed prime $q\ge5$ coprime to $K$, by the Chinese remainder theorem. Put $D=A^3+B^3$. Consider $(A,B)$ on the smooth cubic $E_D:x^3+y^3=D$ with origin at its rational point at infinity. Under its short Weierstrass model the point has coordinates

$$
X=12(A^2-AB+B^2),\qquad Y=36(A-B)(A^2-AB+B^2),
\qquad Y^2=X^3-432D^2 .
$$

Here $X$ is a unit at $q$ and $Y$ is a nonzero multiple of $q$. The tangent slope $3X^2/(2Y)$ thus has negative valuation, so doubling the point gives a nonintegral abscissa. The Nagell–Lutz theorem gives infinite order. [Weierstrass model of the two-cube curve](https://arxiv.org/abs/math/0403116)

For every prime dividing $K$, take an open neighborhood of $(A,B)$ in $E_D(\mathbb Q_p)$ where both coordinates are integral and agree with the original ones modulo $p^{v_p(K)}$. Include an arbitrarily small real neighborhood as well. Infinitely many multiples of $(A,B)$ lie simultaneously in these neighborhoods. In the compact product of the local groups, there are arbitrarily large positive multiples approaching the origin, as follows by taking differences in a convergent subsequence. Adding $(A,B)$ gives the desired multiples. Distinct multiples give distinct rational points by infinite order.

Choose $h$ pairs $(a_i,b_i)$ among them, distinct even under exchange. Their common sum of cubes is $D$. Their ordinary sums $a_i+b_i$ are pairwise distinct. Indeed, for nonzero sum $S$ the sum of cubes determines the product $a_i b_i=(S^3-D)/(3S)$, and $S=0$ would force $D=0$. The least common multiple of all coordinate denominators is coprime to $K$. Take a positive multiple $e$ of it satisfying $e\equiv1\bmod K$. Then all the pairs $(A_i,B_i)=(ea_i,eb_i)$ are integral. They have common sum of cubes $e^3D$ and retain the congruences at $K$.

## One binary cubic produces all the triples

Put $C'=eC$ and $g=e^3(D+C^3)/N$. Then $g$ is an integer congruent to $s$ modulo $NM$, and

$$
F(u,v)=g u^3+3(C')^2u^2v+3C'Nuv^2+N^2v^3,\qquad
(A_i u)^3+(B_i u)^3+(C'u+Nv)^3=N F(u,v).
$$

This one polynomial works for every index $i$. It is irreducible because $D=A^3+B^3$ is not a rational cube, by Fermat's last theorem for exponent three and $A,B>0$. Also $\gcd(g,N)=1$. The translated binary cubic prime-values theorem applied in the class $(u,v)\equiv(1,0)\bmod M$ yields arbitrarily large prime values $p$, all congruent to $g$ modulo $M$. At such a value $u\ne0$ because $F(0,v)=N^2v^3$. The ordinary sums of the three coordinates differ by $u((A_i+B_i)-(A_j+B_j))$, so no permutation identifies two triples. [Binary cubic prime values, Heath-Brown and Moroz](https://ora.ox.ac.uk/objects/uuid%3Af9bbed32-c170-427e-b683-8fd72a426827/files/m98f5c889f0f41496bdbd5f3cfca2b711#page=2) · [Lean transfer from the integral pairs](MultiplePrimeCofactors.lean)

To impose a real open set, use the cone construction for one triple. After arranging $A/B$ near the prescribed ratio for two coordinates of the same sign, an open cone of inputs $(u,v)$ gives normalized triples inside that open set. The congruences modulo $Kq$ still let us choose $A,B$ with any prescribed positive real ratio to arbitrary accuracy. Choose the finitely many rational pairs close enough to $(A,B)$ that a smaller cone works for all of them. Scaling by $e$ only rescales the $v/u$ interval. The quantitative prime-values theorem on that cone gives the same lower bound as for one representation, with a constant depending on the chosen data. [Real approximation and the prime count](prime_cofactor_targets.md)

For example $114\cdot149=(-53)^3+(-8)^3+55^3=(-50)^3+(-29)^3+55^3=(-158)^3+97^3+145^3$. A single shared third coordinate for three representations is furnished by

$$
\begin{aligned}
114\cdot22956041
 &=(-305)^3+(-284)^3+1387^3\\
 &=(-368)^3+(-113)^3+1387^3\\
 &=(-758)^3+727^3+1387^3 .
\end{aligned}
$$

Both cofactor primality and the displayed integer identities can be checked directly. The transfer from the finite list is a Lean theorem with the prime-values input explicit. The production of arbitrarily long lists uses the elliptic-curve and compactness arguments above.
