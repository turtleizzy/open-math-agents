# Removing denominator primes on the vertical plane of a nonzero source

Let integers \(A,B,C,c,N\) satisfy \(A^3+B^3=NC^3\), \(C>1\), and let \(n=N+c^3\). Assume \(\gcd(C,6ABc)=1\) and every prime dividing \(C\) divides \(N\). There is a rational point of \(x^3+y^3+z^3=n\) on the plane \(A^2x+B^2y=NC^2\) at which all three coordinates are integral at every prime dividing \(C\). In fact such points are infinite. The original point \((A/C,B/C,c)\) lies on that same plane. Primes outside \(C\) can occur in the new denominators.

## Explicit group on the plane

Set \(h=A^3-B^3\) and \(k=3AB\). The coordinates
\[
x=(A+B^2m)/C,\qquad y=(B-A^2m)/C
\]
transform the plane section into
\[
z^3=c^3+Nm^2(hm-k).
\]
Assume \(N\ne0\) and \(4(-Nk)^3+27(Nh)^2c^3\ne0\), so the cubic is smooth. In fact the second condition follows at any prime \(p\mid C\) under these hypotheses: after division by \(N^2\) the expression is the unit \(27h^2c^3-4Nk^3\) there. For \(N=0\) we have \(A=-B\); the integral points \((t,-t,c)\) give the conclusion directly. For the smooth case take \(O=(m,z)=(0,c)\) as origin. The third intersection on its tangent is \(G=(k/h,c)\). Write \(U*V\) for the third intersection, so \(U+V=O*(U*V)\).

Fix a prime \(p\mid C\). The numbers \(3,c,h,k\) are units in \(\mathbf Z_p\), since \(A^3+B^3\equiv0\pmod p\) and \(p\ge5\). Put \(Y=(z-c)/N\). The affine model is
\[
3c^2Y+3cNY^2+N^2Y^3=m^2(hm-k).
\]
For every \(m\in\mathbf Z_p\) it has a unique \(Y\in\mathbf Z_p\), by its linear reduction and the unit derivative. The same uniqueness holds modulo each \(p^e\). Consider two points with parameters \(u,v\) and ordinates \(Y_u,Y_v\). Their secant has slope
\[
s=\frac{h(u^2+uv+v^2)-k(u+v)}
          {3c^2+3cN(Y_u+Y_v)+N^2(Y_u^2+Y_uY_v+Y_v^2)}.
\]
This follows by factoring the difference of the two equations and gives the tangent when \(u=v\). The denominator remains a unit even when \(u\equiv v\pmod p\). Put \(t=Y_u-su\). The third intersection has parameter
\[
m(U*V)=\frac{k+3Ns^2(c+Nt)}{h-N^2s^3}-u-v
\]
by the cubic coefficient and Vieta's formula. Its ordinate is \(s m(U*V)+t\). Thus the chord law preserves the integral graph and commutes with reduction modulo every \(p^e\). In the application to rational multiples this also guarantees that each multiple has a finite rational parameter. The inverse for the group law is \((O*O)*U\).

Modulo \(N\mathbf Z_p\) the graph has additive group coordinate \(m\). In particular \(m(jG)\equiv jk/h\). If \(C\mid N\), take any \(j\) with \(3j\equiv2\pmod C\). Then \(A+B^2m(jG)\equiv B-A^2m(jG)\equiv0\pmod C\), as follows on multiplying by \(h\) and using \(A^3+B^3\equiv0\pmod C\).

## Higher prime powers when only the radical divides N

Let \(g=k/h\), and let \(F(u,v)\) be the parameter of the group sum. With
\[
s_0(u,v)=\frac{h(u^2+uv+v^2)-k(u+v)}{3c^2},
\]
the two consecutive chord formulas give
\[
F(u,v)\equiv u+v+N H(u,v)\pmod{N^2\mathbf Z_p},\qquad
H(u,v)=\frac{uv}{c}\big(s_0(0,g-u-v)+s_0(u,v)\big).
\]
Indeed \(s_0(0,g-u-v)-s_0(u,v)=huv/(3c^2)\). For fixed \(v\), the degree of \(H\) in \(u\) is at most three. Since \(p\ge5\), its sum over \(u\in\mathbf F_p\) is zero, by the geometric sum for each power from zero through three. Apply the displayed expansion to \(iG+G\) for \(0\le i<p\). The residues of the first arguments \(ig\) run through the field. Since \(p\mid N\), summation gives
\[
m(pG)\equiv pg\pmod{p^2}.
\]

Near \(m=0\), the equation for \(Y\) defines its formal power series over \(\mathbf Z_p\) by its unit linear derivative. The explicit secant formulas therefore define \(F\) over \(\mathbf Z_p[[u,v]]\). Their reduction modulo \(N\) gives \(F=u+v\) coefficientwise, and the identities \(F(u,0)=u\) and \(F(0,v)=v\) show
\[
F(u,v)-u-v\in Nuv\mathbf Z_p[[u,v]].
\]
For a point \(T\) with \(v_p(m(T))=s\ge1\), each addition in forming \(pT\) has error divisible by \(p^{2s+1}\). Thus \(v_p(m(pT))=s+1\). By induction \(v_p(m(p^jG))=j\) for all \(j\ge1\). Modulo \(p^e\), the integral graph has exactly \(p^e\) points and \(G\) has order \(p^e\). In particular the rational point \(G\) has infinite order.

For \(p^e\Vert C\), select the class of \(j\bmod p^e\) for which \(m(jG)\equiv-A/B^2\pmod{p^e}\). The other numerator also vanishes because \(A^3+B^3=NC^3\). The Chinese remainder theorem gives one integer \(j\) attaining every class; all integers in the resulting progression give rational triples integral at the primes of \(C\). Their \(z=c+NY\) coordinates are integral there as well.

## The fourth multiple at 114

Take \((A,B,C,c)=(5626,-6251,5,809)\). Exact chord arithmetic gives a rational point on the curve at \(4G\) whose reduced common denominator has 2,055 bits. Its least prime factor is 17,539. In particular it loses the initial denominator 5 and remains integral at 2, 3 and 19. Separately the reductions of \(G\) at the good primes 11 and 17 have respective orders 2 and 18. The prime-to-residue-characteristic torsion injects under good reduction, so their conflicting 3-parts also certify infinite order. Continuity in the finitely many local groups then gives infinitely many points on this fixed plane avoiding every prime below 17,539.

The [exact chord computation](nonzero_pair_source.py) uses Python's integer and rational arithmetic. The [Lean certificate](NonzeroPairSource.lean) checks the full integer cube identity, the equation of the plane, the denominator calculation by prime divisibility, and the algebraic identities for the reduction. The general group and lifting argument above is mathematical prose.
