# Prescribed discriminants and local power bases for the three cubes problem

There are many totally real cubic fields in which one can impose the relevant
power basis conditions at all finite primes simultaneously, for the levels
specified below. The unresolved step is to find a **single global power
basis**. The orders here need not be maximal.

## Statement

Take a nonzero admissible integer \(n\), meaning \(n\not\equiv\pm4\bmod9\).
One may first remove any factor \(8^a27^b\) whose removal leaves an
admissible integer. A representation of the quotient rescales by \(2^a3^b\).
Use \(n\) for the reduced level, so that
\[
 v_2(n)\le 2,\qquad v_3(n)\le2\quad\text{or}\quad
 n=27m,\quad m\equiv\pm4\bmod9.
\]
Indeed remove all powers of eight, then as many powers of 27 as possible
while keeping admissibility.

Let \(h=1\) for odd \(n\), \(h=2\) for even \(n\), and \(N=4n/h^3\).
For \(u\in\mathbb Z\setminus\{0\}\) write
\[
 Q=u^3-N,\quad D=uQ,\quad
 \Delta=729u^3 Q=729\big((u^3-N/2)^2-N^2/4\big).
\]
A local power basis of **exact discriminant** \(\Delta\) means
\(1,\beta,\beta^2\) is a basis over \(\mathbb Z_\ell\) and its trace
pairing has determinant \(\Delta\) as a number in \(\mathbb Z_\ell\).
The latter condition is stricter than prescribing the discriminant ideal.

**Theorem (paper).** If \(v_3(n)\ne2\), for every positive integer \(L\)
there is a fixed \(C\in\{\pm1,\pm2,\pm9,\pm18\}\) such that for
\(\gg_{n,L} X/\log X\) primes \(P\le X\), \(u=CP\) has the following
properties.

* There are at least \(L\) cubic orders of discriminant \(\Delta\) in
  pairwise nonisomorphic totally real cubic fields with common quadratic
  resolvent \(\mathbb Q(\sqrt D)\).
* Each order has a power basis of exact discriminant \(\Delta\) at every
  prime. More precisely the local generator can be chosen with polynomial
  \[
     B_{W,V}(T)=T^3-9uWT+9u^2V,\qquad W,V\in\mathbb Z_\ell.       \tag{1}
  \]
  The same assertion holds over \(\mathbb R\).
* **Any** of the orders being monogenic over \(\mathbb Z\) suffices for
  three integral cubes of sum \(n\) with pair sum \(hu\).

If \(v_3(n)=2\), the same construction gives as many orders, monogenic
locally at every prime, satisfying the exact version away from 3. In this
last case the orders constructed have **no power basis of exact
discriminant at 3**, so none can be monogenic globally. This last phenomenon
is an obstruction for these chosen orders only. It does not exclude
solutions to the cube equation.

The list of \(L\) orders is a supply, not a classification. In particular
there is no claim that a solution must come from an order on the list.

## Why this particular discriminant

With \(d=x+y,\ v=x-y,\ w=-z\) the equation becomes
\(4n=d^3+3dv^2-4w^3\). The binary cubic
\(3dU^3-3wUT^2+vT^3\) has discriminant \(81d(d^3-4n)\).
The corresponding monic model with \(d=hu,\ w=hW,\ v=hV\) is (1).
Directly,
\[
 \operatorname{disc}B_{W,V}=729u^3(4W^3-3uV^2).
\]
Thus its discriminant is \(\Delta\) exactly when
\[
                 4W^3-3uV^2=Q.                                  \tag{2}
\]
For even \(n\), integral \(W,V\) give \(x=u+V,\ y=u-V,\ z=-2W\).
For odd \(n\) we use odd \(u\). Then \(V\) is odd by (2) modulo two,
and \(x=(u+V)/2,\ y=(u-V)/2,\ z=-W\).

Here is why monogenicity of an order with the displayed local models suffices.
Write \(p=9uW,\ q=9u^2V\). In a local model with \(\beta^3=p\beta-q\),
any element \(a+b\beta+c\beta^2\) has trace \(3a+2cp\).
If a global generator exists, its trace is therefore divisible by three,
and subtracting one third of its trace yields a trace-zero global generator.
In local coordinates we then have \(a=-6cuW\). Its characteristic
polynomial \(T^3+A T+B\) satisfies
\[
\begin{split}
 A&=3a^2+4acp-b^2p+3bcq+c^2p^2,\\
 B&=-a^3-2a^2cp+ab^2p-3abcq-ac^2p^2+b^3q-bc^2pq-c^3q^2 .
\end{split}
\]
In particular \(9u\mid A,\ 9u^2\mid B\) at every prime, hence also
over \(\mathbb Z\). The global polynomial is of shape (1), with
discriminant \(\Delta\) because the powers are a global basis.

[Binary identities and rational-root obstruction](Dec29FXBinary.lean) and
[characteristic polynomial, divisibilities and reconstruction](Dec29FXMonic.lean)
verify the indicated algebraic steps in Lean. The supply of fields,
orders, local bases and primes below is an argument on paper.

## The primes and the ray class group

Write \(u=CP\) with \(P\equiv2\bmod3\) a large prime. Choose
\(|C|=2^i3^j\) where \(i=1\) when \(v_2(n)=2\), otherwise \(i=0\),
and \(j=2\) when \(v_3(n)=3\), otherwise \(j=0\). Choose the sign of \(C\)
to meet the unit residue of \(u/3^j\) modulo 3 in the local construction
below. Thus the required classes of \(u\) at two and three are achieved by
ordinary reduced progression conditions on \(P\).

Choose \(k\) distinct auxiliary primes \(s>7\) congruent to \(2\bmod3\),
none dividing \(N\), with
\((3^{k-2}-1)/2\ge L\). At each prescribe
\[
        v_s(Q)=2,\qquad D/s^2\text{ nonsquare modulo }s .          \tag{3}
\]
Since cubing is bijective on the residue field, \(u^3=N\) has a simple
unit root there. Lift it modulo \(s^2\), then varying the next digit
prescribes any nonzero \(Q/s^2\bmod s\). These are reduced progression
conditions modulo \(s^3\).

At 7 take \(u\equiv3\) if \(N\equiv4,6\), otherwise \(u\equiv1\).
For \(N\equiv1,6\) lift the choice to force \(v_7(Q)=1\). For the
remaining cases \(7\nmid Q\). Outside these fixed primes and 2,3
ask that \(Q\) be squarefree. These requirements leave
\(\gg_{n,L} X/\log X\) choices of \(P\le X\).
Here are details to account for the **forced** square factors. Apply
the large-square estimate in [Helfgott's proof of the main theorem,
pp. 22–23](https://arxiv.org/pdf/1112.3820#page=22) to
\(f(T)=C^3T^3-N\), a cubic without repeated roots. The estimate
excludes \(o(X/\log X)\) primes \(P\) for which some
\(s\ge X(\log X)^{-\epsilon}\) has \(s^2\mid f(P)\), for a fixed
\(\epsilon>0\). A sign change of the polynomial is harmless.
For unprescribed primes \(s\) above a large fixed \(Y\) and below
\(X^{1/3}\), the Brun–Titchmarsh bound on the at most three root
classes modulo \(s^2\) gives \(O(X/(Y\log X))\).
From \(X^{1/3}\) to \(X(\log X)^{-\epsilon}\) the trivial count is
\(O(X^{2/3}+\pi(X(\log X)^{-\epsilon}))=o(X/\log X)\).
For the finitely many smaller primes use the prime number theorem in
progressions. The factors outside the fixed set are
\(1-\rho(s^2)/\varphi(s^2)\), with \(\rho\) counting unit roots.
They are positive and their product is positive since \(s\ge5\) and
\(\rho(s^2)\le3\). This proves the claim on taking \(Y\) large.
In particular the argument uses the tail estimate, not an assertion
that the full polynomial value is squarefree in the prescribed progression.

For sufficiently large \(P\) we have \(D>0,\ v_P(D)=1\). Put
\(K=\mathbb Q(\sqrt D)\). Each auxiliary prime is inert in \(K\).
Consider its ray class group for the finite modulus
\(\mathfrak m=\prod_s s\mathcal O_K\) over the \(k\) auxiliaries.
The space of order-dividing-three characters into \(\mathbb F_3\)
on which conjugation acts by negation has dimension at least \(k-1\).
Indeed the 3-primary part of each
\((\mathcal O_K/s)^\times=\mathbb F_{s^2}^\times\) is cyclic,
nontrivial, with conjugation acting by inversion. Each 3-power in
\(s^2-1\) divides \(s+1\). In the
[ray class exact sequence, Theorem 21.6](https://math.mit.edu/classes/18.785/2016fa/LectureNotes21.pdf#page=4),
quotienting by the image of global units costs at most one generator
by Dirichlet's unit theorem for real quadratic fields. The resulting
minus group injects into the 3-primary minus part of the ray class
group. This implies the dimension bound by passing to **3-torsion in
the subgroup first**, since a finite abelian 3-group has the same
3-torsion rank and character rank. There is no need to extend any
specific character of the subgroup.

When 3 splits in \(K\), impose the single extra condition that the
character vanish on a prime over 3, hence also on its conjugate.
There remain at least \(L\) lines of nonzero characters. By
[global class field theory, in particular Takagi's theorem](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=14)
each gives a cyclic cubic extension of \(K\), unramified outside the
auxiliaries. The kernel is conjugation invariant, and conjugation acts
by inversion on the quotient, so the extension is Galois with group
\(S_3\) over \(\mathbb Q\). It is totally real because the base is
real and the extension has odd degree. Let \(E\) be a cubic subfield.
Distinct lines give distinct normal closures, hence nonisomorphic
cubic fields.


## Local polynomials away from 3

At a prime \(\ell\) outside the auxiliaries, \(E\otimes\mathbb Q_\ell\)
is \(\mathbb Q_\ell\times K_\ell\) whenever \(K_\ell\) is a field.
For an inert prime the Frobenius is a transposition. For a ramified
prime the inertia subgroup is generated by a transposition and the
decomposition group normalizes inertia, hence equals it.
At a split prime the cubic algebra is split or the unramified cubic
field according to Frobenius. At an auxiliary the same transposition
description holds if unramified, and otherwise the cubic algebra is
a totally ramified cubic field. The latter is unique up to isomorphism
for \(s\equiv2\bmod3,\ s>3\). Indeed the cube of a uniformizer divided
by \(s\) is a unit, itself a cube by reduction and Hensel lifting.

For \(\ell\ne3\) put \(V=3Z\) and use
\[
  4W^3-27uZ^2=Q,\qquad
  G(T)=T^3-uWT+u^2Z,\qquad B_{W,V}(T)=27G(T/3).                    \tag{4}
\]
It suffices to realize the local cubic algebra by \(G\).
The quadratic resolvent has squareclass \(D\) since
\(\operatorname{disc}(G)=u^2D\).
We use that a separable cubic with a root and nonsquare discriminant
gives the product of the ground field and the indicated quadratic
extension. At a prime where the discriminant is a unit, the
factorization modulo that prime determines the unramified algebra.

**At two.** The following conditions can always be put on the unit
part of \(u\).

* If \(n\) is odd, \(u\) is odd and \(N\equiv4\bmod8\).
  Take \(W=0\) and \(Z^2=-Q/(27u)\), a unit congruent to 1 modulo 8.
  Then \(D\equiv5\bmod8\), and \(G\) has a simple root modulo 2.
* If \(N\) is odd, impose \(u^3\equiv13N\bmod16\) using bijectivity
  of cubing on odd units. Take \(Z=0,\ W^3=Q/4\), a unit.
  Now \(D/4\equiv3\bmod4\), since \(u\equiv N\bmod4\).
* If \(v_2(n)=2\), write \(u=2a,\ N=2b\) and impose \(a\equiv b\bmod4\).
  Take \(Z=1,\ W^3=(4a^3+27a-b)/2\), an odd unit.
  Again \(D/4\equiv3\bmod4\). The polynomial
  \(uT^3-WT+Z\) has a simple root modulo two. Scaling a lifted
  root by \(u\) gives a root of \(G\).

**At \(P\).** Take \(Z=0\) and use \(W^3=Q/4\), solvable by
\(P\equiv2\bmod3,\ P\nmid N\). At any other prime \(\ell\ge5\)
with \(v_\ell(Q)=1\), take \(W=3u,\ Z=2u\) modulo \(\ell\)
and lift (4) in \(Z\). Then \(uT^3-WT+Z\) has the simple root
\(-2\) modulo \(\ell\). In each case this realizes the required
ramified quadratic factor.

**At an auxiliary \(s\).** In the unramified case use the same
simple-root construction \(W=3u,\ Z=2u\bmod s\). In the ramified
case take \(W=0,\ Z^2=-Q/(27u)\). This is solvable with \(v_s(Z)=1\)
because \(-3\) and \(D/s^2\) are both nonsquares modulo \(s\).
Now \(G\) is Eisenstein and gives the required totally ramified field.

**At a remaining prime \(\ell\ge5\).** Then \(\ell\nmid D\).
Let \(R\) count affine solutions of (4) over the residue field.
By the [Hasse bound](https://math.mit.edu/classes/18.783/2022/LectureNotes7.pdf#page=1),
\(R\ge\ell-2\sqrt\ell>0\), since the smooth projective curve has one
point at infinity. When \(D\) is a nonsquare the cubic always gives
the required transposition. For square \(D\) we need to be able to
choose split or inert.

Count also roots \(r\) of \(uT^3-WT+Z\) over all these pairs.
Put \(U=W-3ur^2,\ Y=3rU\). Then
\[
 Z=r(W-ur^2),\qquad 4U^3+uY^2=Q,\qquad U\ne0.
\]
These identities give a bijection, with inverse starting at \(r=Y/(3U)\).
Including \(U=0\) the new curve also has \(R\) affine points.
Indeed when \(-3\) is a square the quadratic coefficients differ by a
square, and otherwise cubing permutes the field so both counts are
\(\ell\). Removing \(U=0\) subtracts two since \(D\) is square.
Consequently the split and inert counts are \((R-2)/3\) and
\(2(R+1)/3\). Both are positive for \(\ell\ge11\) and for \(\ell=5\).
At seven the prescribed residues either give valuation one, a
nonsquare \(D\), or \(N=0,\ u=1\bmod7\). In the last case the pairs
\((W,Z)=(0,1),(1,5)\) give split and inert respectively.
Every point used is smooth on (4), so it lifts.

## Local polynomials at 3

A 3-adic unit is a cube exactly when it is \(\pm1\bmod9\).
For sufficiency expand \((\pm1+3t)^3\), subtract \(\pm1\), and
divide by nine. The resulting polynomial reduces to \(t\bmod3\)
and has unit derivative.

* If \(N\equiv \pm4\bmod9\), choose \(u\equiv -N/4\bmod3\).
  Then \(Q\equiv 4\epsilon\bmod9\) with \(\epsilon=N/4\bmod9\)
  taken as \(1\) or \(-1\), because
  \(u^3-N\equiv-\epsilon-4\epsilon\equiv4\epsilon\bmod9\).
  Take \(V=0,\ W^3=Q/4\).
  Here \(uW\) is nonsquare modulo 3 and the cubic algebra has the
  required unramified quadratic factor.
* If \(N\equiv\pm1\bmod9\), choose \(u^3\equiv N+108\bmod243\).
  This gives \(Q=27B,\ B\equiv4\bmod9\).
  Take \(V=0,\ W=3b,\ b^3=B/4\). The polynomial
  \(T(T^2-9uW)\) has a ramified quadratic factor, as required.
* If \(N\equiv\pm3\bmod9\), choose \(u\equiv-N/3\bmod3\).
  Then \(Q\equiv4u^3\bmod9\). Use \(V=0,\ W^3=Q/4\).
  Now \(uW\equiv1\bmod3\). The cubic splits, as imposed on the
  ray class character.
* If \(N=27J\) with \(J\equiv\pm2\bmod9\), put \(u=9a,\ W=3b\).
  We need
  \[
           J=27a^3+aV^2-4b^3 .
  \]
  Take \(a_0=\pm1\) with \(2a_0\equiv J\bmod9\), and \(b=-a_0\).
  Let \(F(a)=27a^3+a(3b-a)^2-4b^3\).
  Since \(F(a_0)=47a_0,\ F'(a_0)=105\), one can solve
  \(F(a_*)=J,\ a_*\equiv a_0\bmod3\).
  Indeed \((F(a_0+3t)-F(a_0))/9\) is linear with unit slope
  modulo 3, since the quadratic Taylor coefficient \(84a_0-6b\)
  is divisible by three.
  Require \(a\equiv a_*\bmod27\) and choose the unit square root
  \(V^2=(J-27a^3+4b^3)/a\) congruent to \(3b-a_*\bmod27\).
  The polynomial \(aT^3-3bT+V\) has value \(0\bmod27\) at 1
  and derivative of valuation one there. It has a 3-adic root,
  giving one for (1) after scaling by \(u\).
  Since \(v_3(D)=5\), this gives the ramified quadratic factor.

For the remaining case \(v_3(N)=2\) take \(u\equiv-1\bmod3\).
Here \(K\) and the chosen \(E\) are split at 3. We use the generator
\((0,3,-3)\) in \(\mathbb Q_3^3\) and the order it generates. Its
polynomial \(T^3-9T\) has discriminant of valuation six, as does
\(\Delta\). This gives only the discriminant **ideal** at 3.

## Patching and the exception

In each cubic field take at each prime the order generated by the
chosen root in the local algebra. Outside finitely many primes the
order is maximal, since the local discriminant is a unit. Their
intersection with \(E\) is a global order realizing exactly these
localizations. Indeed one may impose the finitely many sublattice
conditions separately by the Chinese remainder theorem on the
maximal order. Its discriminant is \(\Delta\), by valuation at every
prime and total reality. Real power bases as in (1) follow by using
\(V=0,\ W^3=Q/4\) since \(D>0\).

Finally, in the exceptional 3-adic model any generator can be
centered as before, now with \(p=9,\ q=0,\ a=-6c\).
The centered coefficients satisfy \(9\mid A,\ 27\mid B\).
If the power basis had exact discriminant \(\Delta\), this would
give (2) with \(3\mid V\), since \(u\) is a unit. But
\(u^3-4W^3\not\equiv0\bmod9\) for any such \(u\), contradicting
\(9\mid N\). The ordinary equation (2) itself has local solutions
there, for instance \(V=1\) and \(W^3=(Q+3u)/4\).

## Which orders can contain a genuine answer?

For noncube \(n\) and sufficiently large selected \(P\), any genuine
representation with pair sum \(d=hu\) defines an **irreducible** monic
polynomial (1) of discriminant \(\Delta\). Indeed \(h\mid v,w\) is
automatic, by parity when \(h=2\), and
\[
       B_{w/h,v/h}(3uT)=\frac{9u^2}{h}(3dT^3-3wT+v).
\]
If the polynomial on the right has rational root \(r\), then
\(s=3dr^2\) satisfies the monic equation
\(s(3w-s)^2=3dv^2\), so is integral. Put \(R=w-s\). One gets
\[
 d^3-4n=R^2(4R+3s),\qquad
 d\mid 4(n+R^3)(8n-R^3)^2 .
\]
For the divisibility, the two factors \(4(n+R^3),8n-R^3\)
are respectively \(-3R^2s,-3R^2(3R+2s)\) modulo \(d\), and
\(s(3R+2s)^2=3dv^2\). These are the rational-root calculations
verified in [the binary module](Dec29FXBinary.lean).

Now \(R^2\mid h^3Q\) leaves a finite set of possible \(R\) independent
of \(P\), by the prescribed valuations and the squarefree sieve.
The integer \(4(n+R^3)(8n-R^3)^2\) is nonzero since \(n\) is a noncube.
This bounds \(d\), proving the claim.

Thus at these pair sums the **full** set of orders in cubic fields
with local models (1) would suffice in both directions, for large \(P\)
and noncube \(n\). The construction in the theorem produces an
arbitrarily large number of those local candidates when \(v_3(n)\ne2\).
It does not prove global monogenicity or that any of the selected
pair sums works.
