# Recovery using at most three distinct prime factors

Write \(F(X)=X_0^3+X_1^3+X_2^3\), \(J(X)=(X_i^2)_i\) and use the max
norm. A family on any set of moduli is compatible when
\[
     \gcd(q,r)\mid T(q)-T(r),\qquad q^2\mid F(T(q))-n ,
              \qquad T(q)\in\mathbb Z^3 .
\]
Let \(n\ne0\), let \(S\) be a set of 700 distinct primes not dividing
\(3n\), and let \(M=\max S\), \(c=1/(8|n|M^{12})\).

**Theorem.** Existence of an integral solution of \(F(X)=n\) is equivalent
to existence of a compatible family with
\[
             \|T(q)\|\le c q^{4/3}
\]
at every sufficiently large modulus \(q\) with at most **three** distinct
prime factors.

Here the support bound improves the four-prime result in
[the mesh converse](Dec29FXMeshConverse.md). We use all sufficiently
large scales on a fixed collection of prime octants. The earlier result
allows sparser scales in its four-prime hypothesis. The present argument
uses the same local determinant bound and the same final removal of
denominators. The new step is a comparison of chains along prime axes,
quadrants and octants. At infinity it produces a locally finite sum of
edges with one odd vertex, all but finitely many edges being tangent
flags. Each line can belong to at most one such flag, a contradiction.

A more precise result suffices. Suppose \(n\) is a noncube and there is
no integral solution. A compatible family with the stated bound just on
all sufficiently large \(S\)-smooth \(q\) with at most three distinct
prime factors forces **at least seven primes of \(S\)** to have the
same rational local limit. A limit \(U_p\in\mathbb Z_p^3\) is defined by
the powers of \(p\), satisfies \(F(U_p)=n\), and is congruent to every
\(T(q)\) modulo the \(p\)-part of \(q\). The no-solution assumption is
used to exclude occurrence of a fixed point at arbitrarily large moduli.

Once these seven primes have been obtained, the denominator argument
in [the mesh converse](Dec29FXMeshConverse.md) applies verbatim. It
needs only six distinct primes of that set and moduli supported on at
most one further prime and two of those six, at the same constant \(c\).
In particular, outside the fixed \(S\)-smooth octants one may use just
the second bullet of its sparse version. This gives an integral solution,
contradicting the assumption. Conversely a constant family at a solution
has the height bound eventually. Cubes have an immediate solution.

## The label complex

Use the complex whose vertices are rational affine points, lines and
planes in three-space, with simplices the strictly increasing flags.
Coefficients of chains are taken modulo two. For any set of at most
three primes of \(S\), take the grid of their nonnegative exponents.
A unit cube, including a face of lower dimension, has vertex moduli
\(qa\), where \(a\) runs over divisors of a product of at most three
distinct primes. Use only cubes with \(q\) sufficiently large.
Label each face by the rational affine span of its values \(T(qa)\).

All labels have dimension at most two. Indeed
\[
 v_a=(T(qa)-T(q))/q,\qquad
 \|v_a\|\le 2c M^4 q^{1/3},\qquad q\mid 3J(T(q))\cdot v_a .
\]
The last congruence follows by cubic expansion. By the adjugate,
for any three directions the determinant \(D\) satisfies \(q\mid 3nD\).
But \(18|n|(2c M^4)^3<1\), so \(D=0\). The size bound also holds
for a difference of two vertex values divided by \(q\), and
the same tangency congruence holds by subtraction.

On barycentric subdivision the face labels give a simplicial map into
the label complex, compatible over common faces. The image chains of
cubical regions respect boundaries. A collapsed simplex counts as zero,
since its possible noncollapsed faces occur in identical pairs. In
particular the image 3-chain of any box region is zero. We say a vertex,
edge or triangle is realized in a cube if it occurs as a flag of labels
there, allowing even those occurrences which cancel in the image chain.

## Contacts and fixed labels

A line or plane \(V\) has contact at \(P\) if \(P\in V\), \(F(P)=n\),
and \(J(P)\) annihilates all directions of \(V\). For each label vertex
\(V\) let \(D_V\) be the primes \(p\in S\) at which \(V\) has contact at
\(U_p\). For a point vertex set \(D_V=\varnothing\). For a label edge
\(e\) put \(D_e=D_V\cap D_W\) for its endpoints \(V,W\).

We recall the elementary contact facts used below.

* No rational affine line is contained in \(F=n\). Indeed, on a rational
  line the homogeneous identity in two variables would give a dependence
  among cubes of at most four linear forms, including the term with
  coefficient \(-n\). Cubes of at most four pairwise nonproportional
  forms are independent by Vandermonde after a change of coordinates.
  Grouping proportional forms, the nonconstant group needs at least two
  terms, leaving exactly one constant entry whose cube is \(n\).
* Contact at a rational line implies a repeated root of a nonzero
  rational polynomial of degree at most three. This root is unique and
  rational, also when contact was witnessed over \(\mathbb Q_p\).
* For a rational plane \(N\cdot X=b\), contact gives
  \(J(P)=\lambda N,\ n=\lambda b\). Hence all three squares are rational.
  At least one cube is rational because the sum \(n\ne0\) has nonzero
  trace in the multiquadratic field generated by the entries, while each
  nonrational cube has trace zero. An entry whose cube and square are
  rational is itself rational. The remaining two cubes sum to a nonzero
  rational number since \(n\) is a noncube, and the difference of their
  squares is rational. Thus both are rational too. Two distinct rational
  contacts on the same plane would give two double roots on their joining
  line, which is impossible.

It follows that if no seven primes have one common rational limit, then
\(|D_V|\le6\) for every vertex. Call a line-plane edge **tangent** if
both labels have contact at the same rational point. All other edges,
including those containing a point vertex, will be called ordinary.
Each line belongs to at most one tangent edge, since the point of
contact is unique and its gradient is nonzero.

**Finiteness.** For a fixed vertex \(V\), in grids whose prime sets
avoid \(D_V\), only finitely many cubes realize \(V\). The corresponding
statement holds for a fixed edge \(e\) and \(D_e\). Moreover a fixed
triangle is realized in only finitely many cubes in all the grids.

For a point \(P\) this follows from \(q^2\mid F(P)-n\ne0\), and every
triangle contains a point. For a line or plane choose fixed integral
affine equations cutting it out. If \(U_p\) lies off it and the label
is realized, the \(p\)-part of \(q\) is bounded by evaluating an equation
at \(U_p\). All vertex values in the cube are congruent modulo that
prime power to \(U_p\). For a line, take a fixed primitive direction
\(u\). A nonzero difference of two vertex values realizing the line,
divided by \(q\), is \(l u\) with \(0<|l|\ll q^{1/3}\).
If \(J(U_p)\cdot u\ne0\), the \(p\)-part of \(q\) divides a fixed
power of \(p\) times \(l\), by tangency modulo \(q\). Multiplying
over the finite prime set, avoidance of \(D_V\) gives \(q\ll|l|\),
so \(q\) is bounded. For a plane use two independent differences
divided by \(q\) and a nonzero two-by-two minor \(m\) of them.
For any fixed integral direction \(w\) of the plane, \(mw\) is an
integral combination of these differences by Cramer's rule. Thus
the same argument gives \(q\ll|m|\ll q^{2/3}\).

For a line-plane edge, keep \(u,l\) from the line. Choose a fixed
independent integral plane direction \(w\). A direction off the line
from the realizing face, again a vertex difference divided by \(q\),
has the form \((a u+b w)/d\) for some fixed nonzero minor \(d\)
of \(u,w\), with \(a,b\) integral and \(0<|b|\ll q^{1/3}\).
For primes without line contact the previous line argument applies.
For a prime with line contact but no plane contact,
\(J(U_p)\cdot u=0\) and \(J(U_p)\cdot w\ne0\), so the \(p\)-part
of \(q\) divides a fixed power of \(p\) times \(b\).
Avoidance of \(D_e\) therefore gives \(q\ll |lb|\ll q^{2/3}\).
This proves finiteness.

## Ordinary edges on disjoint supports

For all sufficiently large \(q\), uniformly over the labels, the
following is impossible. An ordinary edge occurs in 100 cubes whose
prime sets are pairwise disjoint and each have size at most two.
Here we require the base modulus of every cube to be sufficiently
large. Write \(q_i\) for these moduli and \(q_*=\min_i q_i\).
They are pairwise coprime.

For an edge containing a point \(P\), we have
\(\prod_i q_i^2\mid F(P)-n\ne0\), whereas
\(\|P\|\ll q_*^{4/3}\). For a line-plane edge \(L\subset W\),
take an integral point \(A\) on \(L\) from the realization at \(q_*\).
Take a primitive integral direction \(u\) of \(L\), and an independent
direction \(w\) in \(W\) from a vertex difference divided by \(q_*\).
Thus \(\|u\|,\|w\|\ll q_*^{1/3}\) and \(\|A\|\ll q_*^{4/3}\).
Consider the integral polynomials
\[
       f(t)=F(A+t u)-n,\quad g(t)=f'(t),\quad
       h(t)=3J(A+t u)\cdot w .
\]
They have degrees at most \(3,2,2\), with heights \(O(q_*^6)\) even
using only \(\|A\|,\|u\|,\|w\|\ll q_*^2\). The polynomial \(f\)
is nonzero. A common complex root would be a repeated root of \(f\),
hence rational, making this a tangent edge. Thus these three polynomials
generate an ideal in \(\mathbb Z[t]\) containing some nonzero integer
\(R\) with \(|R|\ll q_*^{30}\). Indeed use \(f\) itself when constant.
Otherwise choose \(a\in\{0,1,2,3\}\) so \(g+ah\) does not vanish at
any root of \(f\), and take their resultant, a determinant of order at
most five.

For the realization at \(q_i\) take \(A+t_i u\) among its vertex
values on \(L\), with \(t_i\in\mathbb Z\) by primitivity.
As above take a nonzero minor \(m_i\) of two independent realizing
plane directions, \(|m_i|\ll q_i^{2/3}\). The congruences at \(q_i\)
give
\[
         q_i\mid f(t_i),\qquad q_i\mid m_i g(t_i),m_i h(t_i).
\]
Thus \(q_i\mid m_i R\) and
\[
               q_*^{100/3}\le\prod_i q_i^{1/3}\ll |R|
                             \ll q_*^{30},
\]
impossible for large \(q_*\).

Fix a common cutoff for this argument. For each ordinary edge \(e\)
choose a maximal disjoint collection of sets of one or two primes in
whose grids it is realized above the cutoff. Their union \(S_e\)
has size at most \(198\), and every such realizing prime set meets
\(S_e\). No restriction is imposed on tangent edges.

## Axes, quadrants and octants

Assume no seven primes have the same rational limit. Choose a fixed
positive exponent \(m\) with \(2^m\) above all uniform cutoffs.
For an integer \(N>m\), take the image chains of these grid regions.

* \(A_p^N\) is the segment on the \(p\)-axis from \(m\) to \(N\).
  Its initial point label is \(x_p\).
* \(B_{pr}^N\) is the part of the \(p,r\) quadrant where the maximum
  exponent is between \(m\) and \(N\), inclusive.
* \(D_{pr}(j)\) is the path in that quadrant with maximum exponent
  \(j\). It joins the two axes.
* \(E_{prs}(j)\) is the union of three square faces in the \(p,r,s\)
  octant where the maximum exponent is \(j\).

Use zero for chains with repeated prime indices, and abbreviate
\(D_{pr}=D_{pr}(m), E_{prs}=E_{prs}(m)\). Boundaries give
\[
 \begin{aligned}
 \partial D_{pr}&=x_p+x_r,\\
 \partial E_{prs}&=D_{pr}+D_{rs}+D_{sp},\\
 \partial B_{pr}^N&=A_p^N+A_r^N+D_{pr}+D_{pr}(N),\\
 B_{pr}^N+B_{rs}^N+B_{sp}^N&=E_{prs}+E_{prs}(N).
 \end{aligned}                                                    \tag{1}
\]
The last equation is the image boundary of the annular cubical region
in the octant, whose image 3-chain is zero. These formulas remain true
with repeated indices.

All coefficients of \(B_{pr}^N\) stabilize as \(N\to\infty\), because a
fixed triangle contains a point. Let \(B_{pr}\) be their coefficientwise
limit. Similarly \(A_p(e)=\lim_N A_p^N(e)\) exists if \(p\notin D_e\).
A fixed triangle has coefficient zero in \(E_{prs}(N)\) eventually,
so \(B_{pr}+B_{rs}+B_{sp}=E_{prs}\).

Fix one reference prime \(t\in S\) and put
\[
          b_{pr}=B_{pr}+E_{tpr},\qquad a_p=A_p+D_{tp}.
\]
For \(a_p(e)\) use only \(p\notin D_e\). The identities needed are
\[
 \begin{array}{ll}
 b_{pr}+b_{rs}+b_{sp}=0 &\text{at every triangle},\\
 (\partial b_{pr})(e)=a_p(e)+a_r(e)
                       &\text{if }p,r\notin D_e,\\
 (\partial a_p)(V)=\mathbf 1_{V=x_t}
                       &\text{if }p\notin D_V .
 \end{array}                                                       \tag{2}
\]
For the first identity substitute \(E_{tpr}=B_{tp}+B_{pr}+B_{rt}\).
For the second, only finitely many cubes on the pair grid realize the
fixed edge under the stated avoidance, so only finitely many triangles
over this edge occur, and \(D_{pr}(N)\) has no such edge eventually.
Pass to the limit in (1) and use \(\partial E_{tpr}\).
For the third, only finitely many axis intervals realize \(V\), and the
terminal point at \(N\) is eventually different from \(V\). This leaves
\(x_p\), corrected by \(\partial D_{tp}\). In particular all the indicated
boundary sums are finite. We take no unrestricted boundary of a
coefficientwise limit.

## A locally finite chain

For each label triangle \(\tau\), choose \(s_\tau\in S\) outside the
sets \(D_V\) of its three vertices and the sets \(S_e\) of its ordinary
edges. At most \(3\cdot6+3\cdot198<700\) primes are excluded.
Define \(h_p(\tau)=b_{p,s_\tau}(\tau)\). By (2),
\(h_p+h_r=b_{pr}\) at every triangle.

At any fixed edge \(e\) and \(p\notin D_e\) there are only finitely
many nonzero \(h_p(\tau)\) for triangles containing \(e\). Indeed
\(s_\tau\notin D_e\), the set of possible primes is finite, and the
same finiteness holds for every eligible \(b_{p,s_\tau}\), including
the finite correction. Similarly, if \(p\notin D_V\), only finitely
many nonzero \(h_p(\tau)\) have \(\tau\) containing \(V\).
Thus at each edge put
\[
             C(e)=a_p(e)+(\partial h_p)(e),\qquad p\notin D_e.
\]
Such \(p\) exists and (2) proves independence of the choice.

For each vertex \(V\), fix \(p\notin D_V\). The same \(p\) can be used
for every edge at \(V\) since \(D_e\subseteq D_V\). The chain \(C\)
is locally finite there by the finiteness statements for \(a_p,h_p\).
We can use \(\partial^2=0\) at this vertex, so (2) gives
\[
                         \partial C=x_t .                         \tag{3}
\]
Now exclude the finitely many edges on all the initial paths \(D_{tp}\)
and all triangles of the initial caps \(E_{tpr}\), including their faces.
For any remaining ordinary edge \(e\) take \(p\) outside \(D_e\cup S_e\).
Then \(a_p(e)=0\), since the axis does not meet the hitting set.
Also \(h_p(\tau)=0\) whenever \(\tau\) contains \(e\), because neither
\(p\) nor \(s_\tau\) meets that hitting set. Thus \(C(e)=0\).

Consequently all but finitely many edges of \(C\) are tangent.
A line not incident to any exceptional edge can then have degree at
most one in \(C\), hence zero by (3). The finitely many exceptional
lines have finite degree. Therefore \(C\) has finite support.
Its boundary must have even total parity, contradicting (3).
This proves the asserted common rational limit and the theorem.

The proof only compares finitely many axes. The reference prime \(t\)
is used for fixed initial corrections on at most three prime coordinates,
and the primes \(s_\tau\) are used in pair grids. No auxiliary fourth
coordinate or independent filling of a large triangular cap is needed.

## Verification scope

The [local chain data](Dec29ICNOctantData.lean),
[boundary calculation](Dec29ICNOctantBoundary.lean) and
[finite support contradiction](Dec29ICNOctantContradiction.lean) verify
the abstract argument from (2) to (3) and the resulting contradiction.
They allow infinite label types. For each vertex take finite lists of
all incident edges that can contribute for the chosen prime at that
vertex, and for each edge take finite lists of triangles arising from
all eligible pairs of axes. Include all incidences of any contributing
triangle at the vertex. The finiteness statements above justify these
choices. The construction of those lists and the cubical chains from
a compatible family is on paper.

As an alternative to the resultant, the
[contact identities](Dec29ICNOctantContact.lean) and
[finite forcing lemma](Dec29ICNOctantForce.lean) use integral arithmetic.
Write \(f(t)=at^3+bt^2+ct+d\), \(D=b^2-3ac\), \(N=9ad-bc\), and
write \(H(r,s)\) for the homogeneous quadratic associated to \(h\).
Five integer tests are the negative discriminant of \(f\),
\(H(N,2D)\), \(H(-b,3a)^2\), \(c\) and \(d\). The Lean lemma
produces a common rational contact when each test \(Z\) satisfies
\(|Z|^3<\prod_i q_i\) and the local minor bounds
\(|m_i|^3\le q_i^2\) hold. Indeed the height bound in this application is
\(O(q_*^4)\) for each coefficient, by the displayed bounds on \(A,u,w\).
Each test has degree at most six, giving \(|Z|^3=O(q_*^{72})\).
The minor bounds follow from \(8c^2 M^8<1\) with \(c\) here denoting
the height constant. The full three-prime theorem is a paper result.
