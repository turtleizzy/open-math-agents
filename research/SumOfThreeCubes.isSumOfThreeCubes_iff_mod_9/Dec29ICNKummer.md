# An elliptic product through a prescribed finite set of primes

Write \(F(x,y,z)=x^3+y^3+z^3\). The geometric and arithmetic arguments
are on paper. The algebraic checks are specified below.

**Theorem.** Let \(n\) be a noncube signed integer with \(9\nmid n\)
and \(n\not\equiv4,5\bmod9\). Given any finite set \(S\) of primes, one
can choose \(r\in\mathbb Q^\times\), \(D=n-r^3\), and non-torsion rational
points \(P,Q\) on the respective curves
\[
 E_D,\quad E_{nD},\qquad E_c:\quad s^2=1+\frac c2 X^3
\]
so that one explicit rational map
\[
                 E_D\times E_{nD}\dashrightarrow \{F=n\}
\]
sends the points
\[
       \big([1+i m]P,\ [1+j m]Q\big),\qquad i,j\ge 0
\]
to rational triples integral at all primes of \(S\), for a common
\(m>0\). The image of just the diagonal \(i=j\) is Zariski dense. There
are infinitely many choices of \(r\).

The construction interpolates the [split cubic](Dec26GCRotate.md) at one
end of the second elliptic factor with a map preserving the last coordinate
and another preserving a ratio. The two curves have the same geometric
\(j\)-invariant. Their non-isogeny over \(\mathbb Q\) suffices for the
diagonal assertion. Related work treats a
[conjugate pair of elliptic curves](elliptic_orbit_denominator_deletion.md)
and [unitary approximation](Dec29FXUnitaryApprox.md). The choice of
product and starting points can depend on the finite set. No conclusion
about a single globally integral image follows.

## The plane and its two elliptic quotients

Fix the plane \(z=u+t(x+y)\). Put
\[
   a=x+y,\quad d=x-y,\quad A=n-u^3,\quad B=u^2t,\quad L=nut^2,
   \qquad C=A^2+4n(n+u^3)t^3.
\]
On the open set \(aA\ne0\) a model of its section on \(F=n\) is
\[
  v=A/a-B,\qquad Y=Ad/a,\qquad 3Y^2=4v^3-12Lv-C.                  \tag{1}
\]
Indeed multiplying the cubic equation in (1), with all terms on the
right, by \(a^3\) gives \(A^2(4n-a^3-4z^3-3ad^2)\).

Set \(J=w^2-4L,\ G=C-4w^3+12Lw\). Use the curve
\[
                     y_0^2=J G.                                  \tag{2}
\]
It has genus two for \(L(C^2-64L^3)\ne0\), by the five simple finite
roots and the root at infinity. The substitutions
\[
    v=\frac{C-w^3}{3J},\qquad Y=\frac{(w+2v)y_0}{3J}
\]
give (1) by
\[
      3J(v-w)=G,\qquad 4v^3-12Lv-C=(v-w)(w+2v)^2.
\]
The map has degree three in the stated smooth case. The rational function
giving \(v\) has degree three in \(w\), and the two projections to \(w,v\)
both have degree two. A second quotient has equation
\[
        V^2=(U^2-4L^3)(C-4U),\qquad
        U=w^3-3Lw,\quad V=y_0(w^2-L).
\]
This follows from \(U^2-4L^3=J(w^2-L)^2\).
[Lean identities](Dec29ICNKummerPlane.lean)

## Separation into two independent parameters

Fix \(r\ne0\) with \(D=n-r^3\ne0\). Define
\[
 Z=(n-r u^2)^2-4nu(r-u)^2,\qquad R=k^3-4D,\qquad M=3Z+A R.
\]
For \(kZA M\ne0\), assume
\[
                       k^3 Z \sigma^2=R.                           \tag{3}
\]
The outputs
\[
 \begin{aligned}
 a&=3kZ/M,\qquad z=u+(r-u)a/k,\\
 d&=\sigma\big(A(a+2k)-3a u^2(r-u)\big)/3,\\
 (x,y)&=((a+d)/2,(a-d)/2)
 \end{aligned}                                                    \tag{4}
\]
satisfy \(F=n\). To check this set \(t=(r-u)/k,\ w=A/k-B\) and
\(y_0=AZ\sigma/k\). Then \(J=Z/k^2,\ G=A^2R/k^3\) and (2) holds.
Furthermore \(3J(A/a-B-w)=G\) and \(3JAd/a=(w+2v)y_0\).
[The complete rational implication](Dec29ICNKummerProduce.lean) is
the theorem \(\texttt{ThreeCubesResearch.ICN.Kummer.produce}\).

In (3) we may take
\[
       s^2=1-4D/k^3,\qquad W^2=Z,\qquad \sigma=s/W .
\]
The first equation describes \(E_D\) with \(X=-2/k\). For the second,
write
\[
 T=\frac{W+n-2r^2u}{u^2},\quad
 X'=\frac{T+r}D,\quad
 s'=\frac{(T^2-r^2)u+2r^2T+2n}{2D}.
\]
This gives \(E_{nD}\). The rational inverse follows by solving in the
order \(T,u,W\), with \(W=Tu^2-n+2r^2u\). Indeed
\[
 u^2\!\left(((T^2-r^2)u+2r^2T+2n)^2-4D^2-2n(T+r)^3\right)
                 =(T^2-r^2)(W^2-Z).
\]
The discriminant in \(u\) of the quartic \(Z\) is
\(-6912 n^4D^4\).
The marked point \(u=r,\ W=D\) corresponds to
\(Q=(2/r^2,(2n-r^3)/r^3)\), and the direct formula for the inverse
is regular there if \(n\ne2r^3\).
[Quartic and inverse calculations](Dec29ICNKummerQuartic.lean)

The rational image of the product is dense. Indeed, fixing \(a,z\) at
a point of the image with \(z\ne r,\ z^3\ne n\) gives \(k=a(r-u)/(z-u)\)
and
\[
       3Z(z-r)(z-u)^2+A(a^3(r-u)^3-4D(z-u)^3)=0.                  \tag{5}
\]
This polynomial in \(u\) is nonzero by setting \(u=z\). There are at
most six possibilities for \(u\), and the remaining signs give finite
fibers. These open conditions hold generically since for fixed generic
\(u\), \(z=u+3(r-u)Z/M\) varies with \(k\). This proves dominance.
The elimination (5) is the Lean theorem \(\texttt{finite_inverse}\).

## Three specializations

At \(u=r,W=D\), equations (4) become
\[
                 a=\frac{3D k}{k^3-D},\quad z=r,\quad
                 d=s(a+2k)/3.                                    \tag{6}
\]
At \(u=0,W=n\), they give
\[
         a=\frac{3nk}{3n+R},\qquad z=\frac{3nr}{3n+R},\qquad
         d=s(a+2k)/3.
\]
At the point above infinity with \(W/u^2\to-r\), put
\(j=ks/(3r)\). Then
\[
            a=k,\quad z=r-3kj^2,\quad d=3rj-6kj^3,\qquad
                      k^3-9kr^2 j^2+4r^3=4n .
\]
For this last calculation write \(z=r+(u-r)A R/M\) and
\(3d W M=sk(9Z(n-r u^2)+2A^2 R)\), then take the leading coefficients
in \(u\). Thus the last specialization gives precisely the split cubic
transfer up to exchange of \(x,y\). The known
[height bound](Dec29ICNThue.md) for integral \(j,k,r\) there does not
apply to the whole product.
[Marked chart](Dec29ICNKummerSeed.lean) · [Two other specializations](Dec29ICNKummerOther.lean)

## An initial point integral at the prescribed primes

Enlarge \(S\) by 2 and 3. We first need infinitely many rational triples
\(b,c,r\) on \(F=n\) with \(b,c\) units at \(S\), with \(b\equiv c\bmod3\),
and with \(H=b^6+b^3c^3+c^6\) a unit at each \(p\ge5\) of \(S\).

Use [the sextic identity](Dec27IDSextic.lean) with variables \(v,h\),
letters \(X,Y,Z_0,\mathrm{den}\) for its polynomial outputs
\(\texttt{X},\texttt{Y},\texttt{Z},\texttt{den}\), and put
\[
    N=n g^3,\qquad h=\frac{N+2-(v+1)^3}{3v},\qquad
    (b,c,r)=\frac{(X,Y,Z_0)}{3g\,\mathrm{den}}.
\]
For each prime in \(S\) the required conditions hold on a nonempty
open set of \(v,g\) in \(\mathbb Q_p\).

* At two, use \(g\) odd. For even \(n\), take \(v=1\) so \(h\) is even.
  For odd \(n\), make \(N\equiv3\bmod4\) and take \(v=2\) so \(h\) is
  odd. In both cases \(X,Y,\mathrm{den}\) are odd.
* At three use the following seeds before division by \(g\).
  \[
  \begin{array}{r|r|r|l}
  N&v&h &(X,Y,Z_0)/(3\,\mathrm{den})\\\hline
   1&-1&-1&(-1/2,1,1/2)\\
   -2&-1&0&(-1,-1,0)\\
   3&-2&-1&(1,1,1)\\
   -6&-5&-4&(121/43,-131/43,-8/43)\\
   12&1&2&(-7/5,11/5,8/5)
  \end{array}
  \]
  These are the checked \(\texttt{seedPoints}\) in the sextic identity. The
  quotient of one listed \(N\) by \(n\) is a 3-adic unit congruent to
  \(1\) or \(-1\bmod9\). Indeed the three entries of valuation one
  represent all nonzero multiples of three modulo 27 of valuation one
  up to sign. Such a unit is a cube, by lifting the polynomial
  \(((1+3t)^3-1)/9\), whose derivative is a unit. Choose \(g\) accordingly.
* At \(p\ge5\) we require \(g,v,\mathrm{den},X,Y\) and
  \(X^6+X^3Y^3+Y^6\) nonzero modulo \(p\).
  If \(p\mid n\), take \(g=v=1\). Then \(h=-2,\ \mathrm{den}=9\)
  and the two numerators are opposite units. Otherwise at \(v=1\)
  the product \(\mathrm{den}\,XY(X^6+X^3Y^3+Y^6)\) is a polynomial
  in \(h\) of degree 52 and leading coefficient \(-1\).
  There are at least \((p-1)/3\) different \(h\)'s as \(g\) runs over
  the units. This suffices for \(p>157\). For every prime from 5
  through 157, [the finite calculation](Dec29ICNKummerSmall.py) checks
  the four choices \((v,g)=(-3,-4),(4,2),(-4,1),(-4,2)\) in order,
  getting respective first-success counts \(2474,98,6,1\) over the
  \(2579\) prime and residue pairs. This small check uses Python.

Choose an integer \(v\ne0\) by CRT and let \(g\) vary along the resulting
integer progression. As \(|g|\to\infty\) the ratio \(b/c\) tends to \(-1\)
but is not identically \(-1\) since \(X+Y=9vN\). Also \(r\sim3/g\)
since \(Z_0\) and \(3\,\mathrm{den}\) have leading terms \(9v h^4\)
and \(3v h^4\) in \(h\). Thus both \(b/c\) and \(r\) are nonconstant.
We may discard the finitely many poles and the specializations with
\(bcr(n-2r^3)=0\).

Now \(D=b^3+c^3\ne0\), and take
\[
       P=(-2bc/D,(b^3-c^3)/D)\in E_D,\qquad k=D/(bc).
\]
Here \(k^3-D=DH/(bc)^3\ne0\). In (6), \(x,y\) are
\[
     \frac{9b^3c^3D\ \pm\ (b^3-c^3)(2b^3+c^3)(b^3+2c^3)}
                 {6bcH}.
\]
At two the denominator has valuation one and both numerators are even.
At three, \(H\equiv3\bmod9\) and both numerators are divisible by nine.
These facts and the formulas at \(P,Q\) are checked in
[Seed](Dec29ICNKummerSeed.lean) and [Residue](Dec29ICNKummerResidue.lean).
At every remaining prime of \(S\) the denominator is a unit.

## Non-torsion and simultaneous multiples

For a point \((X,s)\) on \(E_c\), use the invariant \(T=cX^3/2=s^2-1\)
and take \(T=\infty\) at the origin. Duplication induces
\[
                   T\longmapsto \frac{T(T-8)^3}{64(T+1)^3}.
\]
This follows from the tangent formula, with the value at infinity or
\(s=0\) given by the projective extension.
[Duplication identity](Dec29ICNKummerOther.lean)
Only finitely many rational \(T\)'s are preperiodic. Indeed its numerator
and denominator homogenized to degree four have no common projective zero.
At coprime integer inputs their gcd is bounded by a constant, by the
univariate Bézout identities in the two charts. On the real unit square
boundary in max norm the larger absolute value has positive minimum.
The projective height after applying the function is therefore at least
a constant times the fourth power of the initial height, which gives
unbounded forward height outside a fixed finite set. The two invariants
\(-4 b^3 c^3/D^2,\ 4nD/r^6\) are nonconstant rational functions of \(g\).
Hence \(P,Q\) are both non-torsion after at most finitely many exclusions.

At \(P,Q\) all the denominators used in (3), (4) and the quartic inverse
are nonzero. At each prime of \(S\) there are open neighborhoods of the
two points where the output stays integral. The groups of local points
are compact and have arbitrarily small open subgroups of finite index,
as is also used for the [elliptic orbit](elliptic_orbit_denominator_deletion.md).
Choosing \(m>0\) divisible by the indices for these neighborhoods gives
the asserted grid. Working at the nonempty finite set suffices to keep
the rational map defined in characteristic zero.

Finally \(E_D,E_{nD}\) cannot be isogenous over \(\mathbb Q\).
For a rational isogeny, pullback acts on the rational differentials
\(dX/s\) by a nonzero rational scalar. After identifying each curve
with \(E_2\) via \(X\mapsto\sqrt[3]{c/2}\,X\), the induced complex
endomorphism acts by a nonzero rational multiple of \(\sqrt[3]n\).
This has degree three, whereas an endomorphism acts on periods through
the integral homology of a complex elliptic curve, of rank two. More
explicitly, the two periods of a basis are not both zero, since a
holomorphic form with all periods zero would be exact on the compact
curve. The period vector is an eigenvector for a two-by-two integer
matrix, which is impossible here.

The identity component of the Zariski closure of the subgroup generated
by \(([m]P,[m]Q)\) is defined over \(\mathbb Q\) and projects onto both
elliptic curves because each point is non-torsion. In dimension one this
would give two rational isogenies from the same elliptic curve, contrary
to non-isogeny. Hence it is the full product. The nonnegative multiples
are already dense, since the closed sets obtained by deleting each
successive initial segment stabilize and translation then preserves the
stable closure. Translation by \((P,Q)\) and dominance prove the diagonal
claim.
