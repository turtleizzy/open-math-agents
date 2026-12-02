# Integral representations with one prime cofactor

For every modulus \(M\ge1\) and every invertible class \(r\bmod M\), there are infinitely many primes \(p\equiv r\bmod M\) such that the **squarefree integer \(114p\)** is a sum of three integral cubes. Each representation of such a target is primitive. Neither two cubes nor a rational representation with a repeated coordinate can represent these numbers for \(p>114\). Indeed \(114p\equiv\pm3\bmod9\), and \(v_{19}(114p)=1\) with 2 a noncube modulo 19. In particular, one can require that \(114p\) agree with 114 modulo any prescribed integer, by prescribing \(p\equiv1\) there.

More generally, let \(N\ge1\), and choose an integer \(s\) coprime to \(NM\) for which \(Ns\not\equiv\pm4\bmod9\). Then infinitely many primes \(p\equiv s\bmod M\) have \(Np\) represented by three integral cubes. This permits a prescribed reduced class \(r\) precisely when it has an invertible lift \(s\) modulo \(9NM\) such that \(Ns\) is admissible. Necessity follows by taking any sufficiently large represented prime \(p\) in that class and using \(s=p\). Negative targets follow by negating the three coordinates. [Lean prime-cofactor construction](PrimeCofactorTargets.lean)

For the construction, take \(K=N^2M\). Local solvability gives positive integers \(A,B,C\) such that \(A^3+B^3+C^3\equiv Ns\bmod K\). Define the integer \(g=(A^3+B^3+C^3)/N\), so \(g\equiv s\bmod NM\). The binary cubic
\[
 F(u,v)=g u^3+3C^2u^2v+3CNuv^2+N^2v^3
\]
satisfies
\[
 (Au)^3+(Bu)^3+(Cu+Nv)^3=NF(u,v)
\]
identically. It is irreducible over \(\mathbb Q\). A rational root would, after clearing denominators, give a Fermat triple with nonzero first two coordinates; the third cube cannot vanish because \(A,B>0\). The leading and last coefficients are coprime. On the class \((u,v)\equiv(1,0)\bmod M\) there is no fixed prime divisor, and the form takes the invertible residue \(s\) modulo \(M\). The translated binary-cubic prime-values theorem supplies infinitely many prime values. Lean checks the deduction using only the declared theorem as an analytic premise, and the three standard mathematical axioms. [Heath-Brown and Moroz, Theorem 1](https://ora.ox.ac.uk/objects/uuid%3Af9bbed32-c170-427e-b683-8fd72a426827/files/m98f5c889f0f41496bdbd5f3cfca2b711) [Lean local-solvability theorem](LocalSolutions.lean)

A primitive version for \(N\) with cube factors follows by choosing the local triple at \(q\mid N\) with at least one unit. At \(q\ne3\), start with \((1,-1,0)\bmod q\) and lift the second coordinate by Hensel's lemma. At 3 every admissible residue modulo 9 is a sum of three cubes with at least one unit, and the cube of that unit coordinate attains every lift of its residue modulo 9. Use the Chinese remainder theorem to combine these choices with the remaining local triples. For a prime value \(p>\max\{N,3\}\) one has \(\gcd(u,v)=1\) by homogeneity and \(\gcd(u,N)=1\) because any common prime divides \(F(u,v)=p\). If a prime divides all three output coordinates, its cube divides \(Np\), so it must divide \(N\). The unit coordinate chosen at that prime remains a unit in the output, a contradiction. The Lean specialization to \(114p\) establishes squarefreeness directly.

One fixed example uses \(A=-19,B=-7,C=20\), for which \(g=7\). The form is
\[
 7u^3+1200u^2v+6840uv^2+12996v^3 .
\]
Taking \((u,v)=(51997,-314)\) gives
\[
 (-987943)^3+(-363979)^3+1004144^3
 =31\,132\,404\,438=114\cdot273091267 .
\]
The cofactor is prime. The largest cube exceeds the sum by a factor greater than 32 million. This gives actual integral points for an infinite family of varying targets. It does not remove the cofactor from a representation of 114.

## Prescribing the real shape of the integral triples

For every admissible choice of \(N,M,s\) above and every nonempty open subset \(U\) of the real surface \(x^3+y^3+z^3=1\), infinitely many of these primes have a representation \((X,Y,Z)\) with \((X,Y,Z)/(Np)^{1/3}\in U\). In particular all three cubes can have absolute value greater than any prescribed multiple of their sum. For every fixed \(U,N,M,s\) there are \(\gg T^{2/3}/(\log T)^{1+2c}\) distinct such primes up to \(T\), for some \(c>0\). The written proof uses the shrinking-square estimate in Theorem 2. The preceding Lean existence theorem uses only the infinitude statement in Theorem 1. [Heath-Brown and Moroz, Theorem 2, p. 2](https://ora.ox.ac.uk/objects/uuid%3Af9bbed32-c170-427e-b683-8fd72a426827/files/m98f5c889f0f41496bdbd5f3cfca2b711#page=2)

Choose a point in \(U\) with no coordinate zero, and permute coordinates so its first two have the same sign. In the congruence construction the positive lifts \(A,B\) can be increased independently by multiples of \(K\), so \(A/B\) can approximate their ratio arbitrarily closely. Hence the plane \((Au,Bu,Cu+Nv)\) contains a point whose normalization by the real cube root of the sum of its cubes belongs to \(U\), with positive sum. More explicitly, retain the desired second and third coordinates and perturb only the first one to achieve the chosen ratio, then normalize. By continuity and homogeneity these properties hold on an open cone of \((u,v)\). Choose a primitive integer vector \(d\) in the cone. There exists \(G\in\mathrm{GL}_2(\mathbb Z)\) with \(G(1,1)=d\), since integral unimodular matrices act transitively on primitive vectors.

Apply Theorem 2 to \(P(i,j)=F((1,0)+MG(i,j))\), which is of the required translated form with underlying cubic \(F\circ G\) and translate \(G^{-1}(1,0)\). Unimodularity preserves primitivity and irreducibility of the underlying form. The translated polynomial takes exactly the former progression of values and still has no fixed prime divisor, hence is primitive. Its leading homogeneous part at \((1,1)\) is \(h=M^3F(d)>0\). On the square \(R<i,j\le R(1+(\log R)^{-c})\), all the resulting pairs \((u,v)\), for sufficiently large \(R\), lie in the chosen open cone, since \((u,v)/(MR)\to d\) uniformly there. Theorem 2 counts distinct primes in this square with the stated lower bound on taking \(R=(T/(2h))^{1/3}\). For arbitrarily large cancellation, one can for instance choose \(U\) near \((v,v,(1-2v^3)^{1/3})\) with \(v>0\) sufficiently large.
