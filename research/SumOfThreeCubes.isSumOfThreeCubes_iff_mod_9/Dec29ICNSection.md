# Density zero for integral triples on arbitrary rational sections

Put \(F(x,y,z)=x^3+y^3+z^3\). Call an integral triple \((a,b,c)\) a
section value if, at \(n=F(a,b,c)\), it is the value
\[
       (x(n),y(n),z(n))/d(n)
\]
of polynomials \(x,y,z,d\in\mathbb Q[t]\) with
\(F(x,y,z)=td^3\) identically and \(d(n)\ne0\). This allows arbitrary
rational functions regular at the point of evaluation by choosing a common
denominator. Even the functions themselves may vary with the triple.

**Theorem.** For each \(\epsilon>0\) there is \(L_0>0\) such that, for
every integer \(L\ge L_0\), every translate of
\(\{0,\ldots,L-1\}^3\) in \(\mathbb Z^3\) contains at most
\(\epsilon L^3\) section values.

This is the theorem ThreeCubesResearch.ICN.Section.density_zero in
Dec29ICNSectionDensity.lean. All proof steps below have Lean counterparts.
The result constrains integral triples. It leaves open whether every admissible
level contains at least one section value, and also whether every admissible
level contains any integral point.

## The norm invariant

Use the polynomial
\[
 N_t(u,v,w)=u^3+tv^3+t^2w^3-3tuvw.
\]
First, if \(A\in\mathbb Q[t]\setminus\{0\}\) and the image of \(t\)
in \(\mathbb Q[t]/(A)\) is a cube, then \(A\) is a rational constant
times \(N_t(u,v,w)\) for some polynomials \(u,v,w\). To see this, take
a cube root \(\beta\) and its minimal polynomial \(g\) over \(\mathbb Q\).
The quotient algebra has dimension \(\deg A\), so \(\deg g\le\deg A\).
Write
\[
 g(s)=u(s^3)+s v(s^3)+s^2 w(s^3).
\]
The product of \(g(s),g(\omega s),g(\omega^2s)\), with \(\omega\)
a primitive cube root of unity, equals \(N_t(u,v,w)\) at \(t=s^3\).
Hence \(N_t(u,v,w)\) is nonzero of degree \(\deg g\). It vanishes in
the quotient algebra since it has the factor \(g(\beta)\) there.
Thus \(A\) divides it and the degrees force equality up to a constant.
The argument also works for a quotient with nilpotents.

More generally suppose \(AB=S^3-tD^3\), with \(A\ne0\) and no common
irreducible divisor of \(A,B,D\). If \(A,D\) are coprime, apply the
preceding argument with \(\beta=S/D\bmod A\). Otherwise a common
irreducible \(q\) of \(A,D\) divides \(S\) and is coprime to \(B\),
so \(q^3\mid A\). Replace \(A,S,D\) by \(A/q^3,S/q,D/q\) and proceed
by induction. Multiplication by \(q^3\) preserves the asserted norm form.

Start now from a section value and cancel common factors to make
\((x,y,z,d)\) primitive. Put \(A=x+y,B=y+z,C=z+x,S=x+y+z\).
The identity
\[
                       3ABC=S^3-td^3
\]
shows that each nonzero pair sum is a rational constant times a polynomial
norm. Indeed a common irreducible of \(A\) and \(d\) divides \(z\),
so cannot divide \(3BC\) by primitivity. The same reasoning applies
cyclically.

At \(t=0\) one of \(x,y,z\) vanishes by Fermat's last theorem for exponent
three. All three cannot vanish since that would imply \(t\mid d\).
After rotating the coordinates, assume \(y(0)=0\). Then
\(A(0)=-B(0)\ne0\). For a polynomial norm with nonzero constant term,
division by the constant term normalizes it to another polynomial norm,
since \(N_0(u,v,w)=u^3\). Negatives of norms are norms.
Consequently, with the same cyclic choice, there exist \(q\in\mathbb Q\)
and \(U,V\in\mathbb Q^3\) such that
\[
                     a+b=qN_n(U),\qquad b+c=qN_n(V).
\]
Here \(q=A(0)/d(n)\). The three possible choices of this pair give a
union of three arithmetically constrained sets.

## A simultaneous exclusion at each prime

Let \(p\) be a prime with \(p\mid n,\ p^2\nmid n\). If \(a+b,b+c\)
are both units modulo \(p\), the norm condition implies
\[
                     a+b=(b+c)r^3\bmod p
\]
for some \(r\). In fact clear the rational denominators to write
\((a+b)N_n(V)=(b+c)N_n(U)\) with integral vectors and nonzero norms.
Suppose there is no such \(r\). Modulo \(p\), both first coordinates
must vanish. Divide the identity by \(p\) and reduce modulo \(p\),
using \(n/p\) a unit, to see that the second coordinates vanish too.
Dividing once more by \(p\) forces both third coordinates to vanish.
Dividing both vectors by \(p\) gives infinite descent.

Take now \(p\equiv4\bmod9\), \(p\ge100\). Call a triple \((x,y,z)\)
over \(\mathbb F_p\) ordinary if \(F(x,y,z)=0\) and all three
coordinates are nonzero. All its pair sums are nonzero.
There exists a noncube \(\rho\) with \(\rho^3=1\). The permutation
\[
                     (x,y,z)\longmapsto(\rho x,y,\rho^2 z)
\]
of the ordinary triples sends every triple satisfying
\(x+y=(y+z)b^3\) to one violating this cube test. Otherwise write
\(\rho x+y=(y+\rho^2 z)c^3\). Expanding the two cubes below and using
\(F=0\) gives
\[
             \left(\frac{(\rho x+y+z)b}{(x+y+\rho^2z)c}\right)^3=\rho .
\]
The denominator is nonzero because its linear factor has cube
\(3(x+y)(y+\rho^2z)(x+\rho^2z)\) with each factor nonzero.
This contradiction shows that at least half of the ordinary triples
fail the test.

For the count, let \(T\) be the number of elements \(v\) with both
\(v,1-v\) nonzero cubes in \(\mathbb F_p\). Choose a cubic character
\(\chi\) with values in the Eisenstein integers, extending characters
by zero at zero. The function \(1+\chi+\chi^{-1}\) is three times the
indicator of nonzero cubes. Expanding its convolution at one gives
\[
                  9T=p-8+J(\chi,\chi)+\overline{J(\chi,\chi)} .
\]
The Jacobi sum has norm \(p\), so \(p\le18T\) for \(p\ge100\).
For each such \(v\), choose fixed cube roots of \(v\) and \(1-v\).
Multiply the triple of those roots and \(-1\) by each nonzero scalar.
This produces \(T(p-1)\) distinct ordinary triples. Hence at least
\(p^2/72\) ordinary triples fail the cube test.

Each failing ordinary triple has \(p^3\) lifts modulo \(p^2\).
At least half of these lifts have \(F\ne0\bmod p^2\), because adding
\(p\) to the first coordinate sends the lifts with \(F=0\bmod p^2\)
injectively to lifts with \(F\ne0\bmod p^2\). The change in \(F\)
is \(3px^2\bmod p^2\), nonzero by ordinariness. Therefore for the fixed
pair at least \(p^5/144\) residue triples modulo \(p^2\) are excluded.

## The sieve

For any finite set \(P\) of these primes the Chinese remainder theorem
gives a surviving proportion at most
\[
                 \prod_{p\in P}\left(1-\frac{1}{144p}\right)
\]
modulo \(M=\prod_{p\in P}p^2\) for the first pair. Taking all three
cyclic rotations increases the bound by at most a factor of three.

For completeness, the divergence of the sum of \(1/p\) in this
progression was also proved in Lean, as harmonic_diverges for every
invertible residue class \(a\) modulo \(q\). Use the Mathlib estimate
\[
 \sum_{k\equiv a\bmod q}\frac{\Lambda(k)}{k^s}
 \ \ge\ \frac{1}{\varphi(q)(s-1)}-C,\qquad 1<s\le2.
\]
Multiply by \(s-1\). The prime terms are bounded by \(1/p\) since
\((s-1)\log p\le p^{s-1}\). The remaining terms are bounded by
\(\Lambda(k)/k\) on higher prime powers, a summable sequence. If the prime
reciprocal sum converged, dominated convergence would give limit zero,
contradicting the displayed estimate.

It follows that the product above can be made arbitrarily small, for
example by bounding it by
\(1/(1+\sum_{p\in P}1/(144p))\).
Choose \(P\) to make the bound including the factor of three at most
\(\epsilon/8\). Any residue triple modulo \(M\) occurs at most
\((\lfloor L/M\rfloor+1)^3\) times in any translated box of side \(L\).
For \(L\ge M\) this proves the theorem.

## Lean modules

All file names below have the prefix Dec29ICNSection and suffix .lean.

| Files | Content |
| --- | --- |
| Norm, Divisor | Polynomial norm extraction |
| Pair, Hit | Primitive cancellation and the common norm scalar |
| Clear, Local | Clearing denominators and the residue test |
| Rotate, Jacobi, Count | Permutation, Jacobi sums and the ordinary triple count |
| Lift, Sieve, CRT | Exclusion modulo prime squares and product sieves |
| Mass, Thin | Reciprocal divergence and small products |
| Box, Density | Uniform density zero |

The Jacobi calculation uses the Eisenstein character results in
Dec26Image63Kernel and Dec26CubicJacobi. Each module was compiled with
Lean. The final density theorem and the intermediate results printed by
the last module depend only on propext, Classical.choice and Quot.sound.
