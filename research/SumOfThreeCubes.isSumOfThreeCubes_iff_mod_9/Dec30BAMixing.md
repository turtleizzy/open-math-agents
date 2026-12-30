# One fixed distribution of rows with almost linear height in probability

This paper argument continues [Dec30BAAnchor](Dec30BAAnchor.md).
The inputs are the existing Lean construction of a rational center
and Fermat's theorem for cubes. The new argument is outside Lean.

For a signed integer \(n\), a row is a choice of integral triples
\(T(q)\), \(q\ge1\), satisfying
\[
        F(T(q))\equiv n\pmod{q^2},\qquad
        T(b)\equiv T(q)\pmod b\quad(b\mid q),
        \qquad F(X)=\sum_{i=0}^2 X_i^3 .
\]
Use maximum norm and put \(J(X)=(X_0^2,X_1^2,X_2^2)\).

**Theorem.** For every \(n\not\equiv4,5\bmod9\), there exists
a single probability distribution on rows such that, for every
\(\epsilon>0\),
\[
          \lim_{Q\to\infty}\sup_{q\ge Q}
           \Pr\{\|T(q)\|>q^{1+\epsilon}\}=0.                     \tag{1}
\]
In particular for every fixed \(B>0\),
\[
          \lim_{Q\to\infty}\sup_{q\ge Q}
               \mathbb E\min\big(B^3,\|T(q)\|^3/q^4\big)=0.      \tag{2}
\]
The same law works for all thresholds. It can be sampled
independently of any testing distribution on the moduli.
For \(n\ne0\) our construction also satisfies
\[
   q^{-2/3}\min\{\|v\|:0\ne v\in\mathbb Z^3,\
                         v\equiv h J(T(q))\bmod q
                         \text{ for some }h\in\mathbb Z\}
                           \longrightarrow0                       \tag{3}
\]
in probability. Thus on good moduli the corresponding linear
lattices escape. This matters for the
[invariant measure argument](Dec30BATruncated.md).

For clarity, the supremum in (1) is taken **after** computing
the probability at a fixed modulus. The theorem provides no
fixed row that works for all large moduli. It gives no bound on
the third moments without truncation. The implication (1) to (2)
follows by taking, for example, \(\epsilon=1/6\) and paying at
most \(B^3\) on the exceptional event. The zero row settles \(n=0\).

## A fixed rational curve

Suppose \(n\ne0\). Use
[centers_of_base](UniformAllTargets.lean) with the same verified
base as [finite_avoidance](UniformPrimeDenominatorTheorem.lean),
with \(M=|n|\) and \(e=1\). The
[center properties](UniformLocalCenterCriterion.lean) supply a
rational triple \(C=B/H\) with
\[
 F(C)=n,\qquad H>1,\qquad (H,6n)=1,\qquad
 (H,B_i)=1\quad\text{for all }i,\qquad B_i^2\ne B_j^2\ (i\ne j).
\]
Negate numerator and denominator together if necessary. All
coordinates of \(C\) are nonzero. Keep fixed the plane cubic
\[
                Y:\quad F(X)=n,\qquad J(C)\cdot X=n .
\]
Directions \(v\) on the rational plane \(J(C)\cdot v=0\),
up to nonzero scaling, form a projective line. Parametrize \(Y\) by
\[
     P(v)=C-\frac{3Q(v)}{G(v)}v,\qquad
     Q(v)=\sum C_i v_i^2,\qquad G(v)=F(v).                        \tag{4}
\]
This follows by expanding \(F(C+tv)-n=t^2(3Q(v)+tG(v))\).

In any rational basis of directions \(G\) is an irreducible
binary cubic over \(\mathbb Q\). A rational zero would force
one entry of \(v\) to vanish by Fermat's theorem for cubes,
and the other two to be opposite. This is impossible by the
distinct squares. The restriction \(Q\) is nondegenerate since
the direction plane is the orthogonal complement of \(C\) in
the nondegenerate form \(\sum C_i v_i^2\) and \(Q(C)=n\ne0\).
Thus \(Q,G\) have no common projective zero, even over an
algebraic closure, by degree and irreducibility. Each coordinate
\(v_i\) is a nonzero linear form in the direction parameters,
so likewise has no common zero with \(G\). In particular the
projective tuple
\[
                   (C G(v)-3Q(v)v,\ G(v))
\]
has no common zero and its denominator has no root in common
with any individual numerator.

Fix a finite set \(S\) of primes containing the divisors of
\(6nH B_0 B_1 B_2\) and all primes needed for the following
reductions. Outside \(S\) the direction basis reduces to a
basis of the plane, \(G\) has distinct roots, and the preceding
nonvanishings at those roots remain true. This is possible by
discriminants and resultants after clearing fixed denominators.
Consequently if \(R=P(v)=A/D\) is in primitive projective
coordinates and \(p\mid D\) lies outside \(S\), then
\[
 \begin{split}
  &A_0 A_1 A_2\ne0\bmod p,\qquad J(C)\cdot A=0\bmod p,\\
  &J(A)\cdot C\ne0\bmod p .
 \end{split}                                                       \tag{5}
\]
Indeed take a primitive local parameter pair. A denominator
prime forces \(G(v)=0\bmod p\), so \(A\bmod p\) is proportional
to \(v\bmod p\) and \(Q(v)\ne0\bmod p\).

### Local integral parameters

We need some \(P(v)\) integral at every prime in \(S\),
with the parameter allowed to differ at each prime. Here are
the details.

If \(p\nmid H\), normalize the row \(C\) locally by its common
coordinate valuation, writing \(C=p^a C'\) with \(a\ge0\)
and \(C'\) primitive. Use \(J(C')\cdot v=0\) for the direction
plane. When \(p\ge5\), \(G\) has a unit value on that plane.
Indeed the smooth plane Fermat cubic over \(\mathbb F_p\)
contains no line, so at most three projective directions are
zeros. Lift an allowed direction by solving the plane equation
in a unit entry. For \(p=2,3\), if some \(C'_i\) vanishes modulo
\(p\), take the corresponding coordinate direction modulo \(p\)
and lift it in the same way. Otherwise set \(v_0=v_1=1\) and
solve for \(v_2\). At three this gives \(v_2\equiv1\bmod3\),
so \(G(v)\equiv3\bmod9\), and the numerator in (4) has the
factor three. At two \(v_2\) is even and \(G(v)\equiv2\bmod4\),
while \(Q(v)\) is even. All these choices give integral images.

If \(p\mid H\), then \(p>3\) and the entries of \(B\) are units.
The affine plane \(J(B)\cdot X=nH^2\) reduces to a plane with
basis \(B,V\), where \(V=(B_1^2,-B_0^2,0)\). Its cubic reduces to
\[
        F(sB+tV)=\alpha st^2+\beta t^3,\qquad
        \alpha=-3 B_0 B_1 B_2^3\ne0,\qquad \beta=F(V).
\]
At \(t=1\) solve \(F=n\) for \(s\) and lift in the plane by
the unit derivative \(\alpha\). This gives an integral point
\(X\in Y(\mathbb Z_p)\), distinct from \(C\) since \(C\) is
nonintegral there. The direction \(v=X-C\) has \(G(v)\ne0\),
since otherwise \(Q(v)=0\) too by expansion, impossible in
characteristic zero. Thus \(X=P(v)\).

In each case integrality persists in a neighborhood of the
chosen parameter. By CRT, choose a rational parameter meeting
all these neighborhoods. We can exclude any finite list of
parameters and arrange a denominator greater than one by imposing
one more local pole outside \(S\). To justify this last assertion
choose an integral dehomogenization of the irreducible cubic
\(G\). A nonconstant integer polynomial has prime divisors of its
values outside any prescribed finite set. Indeed for \(f(a)=c\ne0\)
the polynomial \(f(a+ct)/c\) is integral with constant term one,
so take \(t\) a large multiple of all the prescribed primes.
Outside \(S\), a root modulo a new prime makes the image reduce
to a point at infinity with unit numerators. All simultaneous
local approximations on the parameter line here and below amount
to selecting pairs of integers in finitely many residue classes
that are locally primitive. The direction and the projective
value are unaffected by any subsequent cancellation.

## Replacing an anchor while preserving earlier residues

Call a rational point \(R=A/D=P(v)\) as above an anchor when
\(D>1\) and \(D\) is supported outside \(S\). Use primitive
projective coordinates. By (5) each numerator is prime to \(D\).
At \(p\nmid D\) assign the local point \(U_p(R)=R\). At
\(p\mid D\) we choose an integral local point satisfying
\[
               U_p(R)\in Y,\qquad J(A)\cdot U_p(R)=nD^2.         \tag{6}
\]
Thus both the fixed tangent plane at \(C\) and the moving one
at \(R\) will be respected by the local systems.

Here is a direct construction of (6). Modulo \(p\) the normals
\(J(C),J(A)\) are independent. If they were proportional,
the tangent line to the projective Fermat
curve \(F=0\) at \(A\bmod p\) is \(J(C)\cdot v=0\), making
\(A\bmod p\) a multiple root of the restricted binary cubic
\(G\), contrary to the choice of \(S\).
Choose \(W\) modulo \(p\) with
\[
                   J(C)\cdot W=n,\qquad J(A)\cdot W=0 .
\]
Then \(W,A\) are independent since \(n\) is a unit. In the
basis \(A,V=(A_1^2,-A_0^2,0)\) of the second kernel modulo
\(p\), write \(W=hA+lV\), \(l\ne0\). As above
\[
         F(W+sA)=-3A_0 A_1 A_2^3\,l^2 (h+s)+F(V)l^3 .
\]
There is a unique \(s\bmod p\) giving \(F=n\). The simultaneous
two planes over \(\mathbb Z_p\) have an integral affine line
of intersection reducing onto \(W+sA\), by the unit minor of
their normals. Lift the root on that line by the unit derivative.
This proves (6), and the same derivative shows that the
differential of \(F\) on the moving plane there is nonzero
modulo \(p\). Also \(U_p(R)\ne C\) by (5), so the direction
\(U_p(R)-C\) gives a parameter in (4) as before.

For this anchor we get a row \(T_R\) with
\[
          \|T_R(q)\|\le c_R q k_D(q),\qquad
          k_D(q)=\prod_{p\mid D}p^{v_p(q)},\qquad
          T_R(q)\equiv U_p(R)\pmod{p^{v_p(q)}} .                  \tag{7}
\]
Use the simpler correction of [Dec30BAAnchor](Dec30BAAnchor.md#scope).
For completeness divide the normal \(J(A)\) by its content,
which divides \(n\) since it is prime to \(D\). Choose an
integral origin and integral lattice basis in the moving plane.
First lift all the local residues in those two affine coordinates,
obtaining a point of size \(O_R(q)\). Adding \(q\) times a vector
in the difference plane preserves the full cubic congruence at
primes outside \(D\) by tangency at \(R\). At \(p^e\Vert q,\ p\mid D\),
the missing condition modulo \(p^{2e}\) is one linear congruence
modulo \(p^e\) on the two coefficients of the correction after
dividing by \(q\). There is a unit coefficient by the differential
just checked. Solve locally and combine both coefficients by
CRT with absolute values at most \(k_D(q)\). This gives (7).

**Replacement property.** Given this anchor \(R\), an integer
\(L\ge1\) and any finite set of forbidden denominator primes,
there exists another anchor \(R'\) whose denominator avoids the
forbidden set and \(L\), and
\[
              U_p(R')\equiv U_p(R)\pmod{p^{v_p(L)}}.              \tag{8}
\]
Indeed include also \(S\) and every divisor prime of \(D\) in
the forbidden set. At all primes in this enlarged set or dividing
\(L\), the point \(U_p(R)\) is integral and has a parameter in
(4). Approximate these parameters simultaneously to the required
precision, choosing an extra pole outside this set as before.
The new rational point is integral at all the specified primes,
so equals its own assigned local point there. This proves (8).

## A fixed probability distribution

Start with one anchor at time zero. At each integer time \(j\ge1\)
there are only finitely many histories from earlier times.
First choose an integer \(Q_j\) strictly greater than the preceding
one and at least \(2^j\), so large that
\[
          c_R+\|J(A)\|+1\le Q_j^{1/j}
\]
for every current anchor \(R=A/D\) at time \(j-1\).
At each history make two children.

* With probability \(j/(j+1)\), retain the current anchor.
* With probability \(1/(j+1)\), take a fresh replacement by
  (8) with \(L=\operatorname{lcm}(1,\ldots,Q_j)\).
  Require its denominator to be coprime to all previously used
  denominators, including other new choices made at this time.

Make the finite choices before proceeding to the next level.
The decision bits can be independent over time. At each fixed
time there is one distinct anchor per history, with denominators
pairwise coprime, by induction. The greatest probability of
any history at time \(j\) is at most \(1/(j+1)\), since at step
\(l\) the more likely branch has probability \(l/(l+1)\).

Write \(R_j\) for the anchor at time \(j\) along a branch.
By (8), its local systems stabilize modulo every fixed positive
integer as \(j\to\infty\). For \(Q_j\le q<Q_{j+1}\) define
\(T(q)=T_{R_j}(q)\), with \(Q_0=1\). This is a row because
the residues of this choice modulo \(q\) are exactly those of
the limiting local system. Each output is a function of only
finitely many bits, so this specifies a probability law on rows.

Fix \(q\) in that interval with \(j\ge1\). Discard the event of
a replacement at time \(j\), of probability \(1/(j+1)\). Also
discard the histories at time \(j\) with
\(k_D(q)>q^{1/\sqrt j}\). There are at most \(\sqrt j\) such
histories, since the product of all the \(k_D(q)\) divides \(q\).
Thus with probability at least \(1-(1+\sqrt j)/(j+1)\),
\[
                  \|T(q)\|\le q^{1+1/j+1/\sqrt j} .
\]
This proves (1) uniformly throughout the interval. On the same
event \(k_D(q)J(A)\) is a nonzero integer vector of norm at most
\(q^{1/j+1/\sqrt j}\). At the denominator primes dividing \(q\)
it vanishes modulo the required powers. At all other primes of
\(q\) it is along \(J(T(q))\), since \(T(q)\) reduces to \(A/D\).
CRT combines the local coefficients, proving (3).

No uniform control over the heights on transition branches or
on the few branches with a large denominator part enters this
argument. The escape in (3) explains why this minimax conclusion
alone cannot establish an integral point by the affine measure
argument.

## Irrationality at all primes can coexist with escape

The choices above can ensure, almost surely and simultaneously
for every prime \(p\), that the limiting local point
\(U_p=\lim_j R_j\) in \(\mathbb Q_p^3\) has transcendental
coordinates and the three entries of \(J(U_p)\) are linearly
independent over \(\mathbb Q\). For each fixed \(p\), the
rational points \(R_j\) are eventually \(p\)-integral and have
the assigned residues there. Indeed the finitely many earlier
denominators containing \(p\) are left behind almost surely,
and every replacement once \(Q_j\ge p\) has denominator prime
to \(p\).

To see the allowable exclusions, in projective plane coordinates
\((v,w)\) with spatial triple \(wC+v\), last coordinate \(w\)
and \(J(C)\cdot v=0\), the equation of the fixed cubic is
\[
                        3wQ(v)+G(v)=0 .
\]
It is geometrically irreducible since this polynomial is linear
in \(w\) and the binary forms \(Q,G\) are coprime over the
algebraic closure. The parametrization (4) covers every affine
point other than possibly \(C\), by the direction back to \(C\).
Each coordinate is nonconstant, as the curve is contained in no
other plane. For every nonzero rational vector \(b\), the
restriction of \(b\cdot J(X)\) to \(Y\) is nonzero. Otherwise
its restriction to the plane would be a quadratic vanishing
on an irreducible cubic, hence identically zero. Homogeneity
and \(n\ne0\) would then make the quadratic vanish identically
in space. Thus both the coordinate algebraicity tests and
rational gradient relations are covered by the following procedure.

Enumerate the integral polynomials in the three coordinates
whose restriction to \(Y\) is nonzero. At each replacement at
time \(j\), require nonvanishing of the first \(j\) polynomials
at the new anchor, excluding only finitely many parameter
values. When choosing \(Q_{j+1}\), enlarge it so that for
every new anchor from time \(j\), every \(p\le j\) and each
of those polynomials, some \(p^e\le Q_{j+1}\) witnesses
nonvanishing modulo \(p^e\). Future replacements preserve
these facts by (8). For \(1\le l\le j\), the probability of
no replacement from steps \(l\) through \(j\) is
\(\prod_{t=l}^j t/(t+1)=l/(j+1)\).
In particular there are infinitely many replacements almost
surely. This proves the claims.

One can additionally take \(Q_{j+1}\) so large that it exceeds
\((D+\|A\|+1)^{j+1}\) for every anchor \(A/D\) present at time
\(j\). At a fixed \(p\), once \(p\nmid D\), the limiting point
then agrees with \(A/D\) modulo the largest power of \(p\) at
most \(Q_{j+1}\). The rational approximations at every prime
can therefore be extremely accurate relative to their heights.
The height and probability estimates (1)–(3) are unchanged.
