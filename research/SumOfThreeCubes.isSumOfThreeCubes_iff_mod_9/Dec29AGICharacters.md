# Rank-one pairs integral at prescribed primes on two twists

Fix a noncube integer \(n\). For \(d\ne0\) let \(C_d\) be the elliptic curve
\(X^3+Y^3=d\) with origin \(O=[1:-1:0]\). For \(\ell\ne3\) put
\[
       \eta_\ell=(\ell^2-1)/3\bmod3\in\mathbf F_3.
\]
Thus \(\eta_\ell=0\) exactly at \(\ell\equiv\pm1\bmod9\).

## Result

Let \(S\) be a finite set of primes other than three. Prescribe a positive
exponent \(h_\ell\) at each prime of \(S\cup\{3\}\).
Choose \(c_\ell\in\mathbf F_3^\times\) for \(\ell\in S\). The compatibility
condition is the existence of \(b_\ell\in\mathbf F_3\) at the primes
of \(S\cup\{\ell:\ell\mid n\}\) with
\[
  b_\ell=c_\ell-2\eta_\ell\quad(\ell\in S),\qquad
  \sum_{\ell\mid n} v_\ell(n)b_\ell=0.                         \tag{1}
\]
If \(v_3(n)=1\) or \(2\), every choice is compatible. More generally
the same holds whenever any prime outside \(S\) occurs in \(n\) to an
exponent prime to three. If two or more primes in \(S\) have such
exponents, some choice always works since the sums of two nonzero
elements cover \(\mathbf F_3\). For just one prime in the support of
the cube class of \(n\), lying in \(S\), a choice exists exactly if
its \(\eta_\ell\) is nonzero.

Under (1) there is a fixed prime \(q\equiv4\bmod9\) and there are
infinitely many distinct primes \(p\equiv2\bmod9\), both outside
\(S\) and prime to \(n\), with coprime integers \(v,u\) satisfying
\[
        D=v^3-nu^3=qp,\qquad v_\ell(u)=h_\ell
                                \quad(\ell\in S\cup\{3\}).
\]
The following properties hold simultaneously for \(d=D,D^2\).

* The rational rank of \(C_d\) is exactly one. Every rational point
  outside \(3C_d(\mathbf Q)\) is affine and integral at every prime
  in \(S\cup\{3\}\). At each \(\ell\in S\) with \(\eta_\ell=0\)
  both coordinates are units.
* The two nonzero cosets modulo \(3C_d(\mathbf Q)\) are distinguished
  by which coordinate vanishes modulo three. In the coset with
  \(X\equiv0\bmod3\), one can achieve, to any prescribed positive
  depths \(m_\ell\), the simultaneous conditions
  \[
   X\equiv0\bmod\ell^{m_\ell}\quad(c_\ell=2\eta_\ell),\qquad
   Y\equiv0\bmod\ell^{m_\ell}\quad(c_\ell=\eta_\ell)
                         \qquad(\ell\in S,\ \eta_\ell\ne0).
  \]
  There are infinitely many such points. In each of these conditions
  the other coordinate is an \(\ell\)-adic unit.

For \(d=D\), write \(P=(v,-X,-Y)\), so \(P/u\) is a rational
three-cube point of level \(n\). Its exact denominator has the
prescribed depths at \(S\cup\{3\}\). An explicit single tangent
at \(P/u\) gives a new point integral at all \(\ell\in S\) for which
\[
                  \eta_\ell=0\quad\text{or}\quad n\in\mathbf Q_\ell^{\times3}.
                                                                    \tag{2}
\]
In particular this works at any prescribed inert primes away from
\(3n\), including two if \(n\) is odd. The initial character argument
also applies at primes where (2) fails. The tangent does not control
integrality there, at three, or at the other primes outside \(S\).
The construction gives rational points with local integrality, leaving
the global integer problem open.

The arithmetic proof below uses the external weak BSD theorem over
\(\mathbf Q\). The [Lean file](Dec29AGICharacters.lean) verifies the
algebraic identities and the finite-field boundary implication specified
below. It does not formalize the global rank, prime or approximation
theorems.

## Prime construction

Use \(E=\mathbf Q(\omega)\), \(\omega^2+\omega+1=0\), and
\(I=\mathbf Z[\omega]\). The classes of \(\omega\) and all the
rational primes involved in (1) are linearly independent modulo cubes
in \(E^\times\). Indeed their valuations at primes above each rational
prime isolate its exponent, since the ramification index is one or two.
The remaining unit \(\omega\) has no cube root in \(E\), whose units
are the sixth roots of unity. By
[Kummer theory, Milne, Theorem 5.30](https://www.jmilne.org/math/CourseNotes/FT.pdf#page=75)
and [Chebotarev, Milne, Theorem V.3.23](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=173)
choose a degree-one prime of \(E\) with Frobenius on the cube roots
of these elements given respectively by multiplication by \(\omega\)
and by \(\omega^{b_\ell}\). Here the field contains \(\mu_3\), the
extension obtained by adjoining those finitely many cube roots is
abelian of exponent three, and degree-two primes have density zero
in the prime ideals of \(E\). Avoid primes above \(3n\) and \(S\).

Write the chosen prime as \((\pi)\) with \(\pi\equiv1\bmod3I\).
This is possible since \(I\) is Euclidean and its six units give
all six invertible residues modulo \(3I\). Write \(q=\pi\bar\pi\).
For any integer \(a\) prime to \(q\) define \(b(a)\in\mathbf F_3\) by
\((a/\pi)_3=\omega^{b(a)}\), using the cubic power residue symbol.
Frobenius gives \(b(\ell)=b_\ell\) for the chosen primes, and
\((q-1)/3\equiv1\bmod3\) from the cube root of \(\omega\). Thus
\(q\equiv4\bmod9\) and \(n\) is a nonzero cube modulo \(q\) by (1).
The sign of \(n\) does not matter.

Choose \(a^3\equiv n\bmod q\). Set \(v=qt+au\). The integral form
\[
 F(t,u)=q^2t^3+3qat^2u+3a^2tu^2+\frac{a^3-n}{q}u^3
\]
satisfies \(q F=v^3-nu^3\), as in the Lean identity **substitution**.
It is primitive since \(q\nmid 3a\), and irreducible by the invertible
rational change of variables from \(v^3-nu^3\).
At each \(\ell\in S\cup\{3\}\) prescribe \(u\equiv\ell^{h_\ell}\)
modulo \(\ell^{h_\ell+1}\) and \(v\equiv-1\bmod\ell\). Then \(F\) is
a unit there and \(qF\equiv-1\bmod9\), giving \(F\equiv2\bmod9\).
At \(q\), take \(u\equiv1\) and select \(t\) to make \(F\) a
nonzero class with \(b(F)=1\). Its coefficient in \(t\) modulo \(q\)
is \(3a^2\ne0\). Combine the choices into one translated lattice by
the Chinese remainder theorem. There is no fixed prime divisor, since
a prime outside its modulus sees the full lattice and \(F(1,0)=q^2\).
In particular the substituted polynomial has content one.
[Heath-Brown and Moroz, Theorem 1](https://ora.ox.ac.uk/objects/uuid%3Af9bbed32-c170-427e-b683-8fd72a426827/files/m98f5c889f0f41496bdbd5f3cfca2b711#page=1)
now gives infinitely many positive prime values \(p=F(t,u)\).
Discard primes dividing \(n\). The integer \(D=qp\) is squarefree,
so \((v,u)=1\).

## An elementary descent on both twists

For \(d=D\) or \(D^2\), write \(e=v_q(d)=v_p(d)\in\{1,2\}\).
The descent identifies the actual rational cosets. Define
\[
 \delta(X,Y)=-\omega^2\frac{X+\omega Y}{X+\omega^2Y}
                 \quad\bmod E^{\times3},\qquad \delta(O)=1.
\]
This is a homomorphism on \(C_d(\mathbf Q)\). For a line
\(X=aY+b\), \(a^3+1\ne0\), write
\(H(t)=(at+b)^3+t^3-d\). Over its roots, with multiplicity, the product
of \(X+\omega Y\) is
\(-(a+\omega)^3 H(-b/(a+\omega))/(a^3+1)
 =d(a+\omega)^3/(a^3+1)\).
The conjugate calculation shows that the product of the three
characters is trivial. For \(Y\) constant the product of
\(X+\omega Y\) and the conjugate product both equal \(d\).
The other lines in a chord calculation go through \(O\), with affine
points exchanged by swapping \(X,Y\), which inverts \(\delta\).

We show its kernel equals \(3C_d(\mathbf Q)\). Consider
\[
 E'_d:\ S(S+d)=R^3,\qquad
 \phi(X,Y)=(-XY,-X^3).
\]
The identity is checked by **quotient**. This degree-three map sends
the three boundary points to the origin at infinity. For a point with
\(R\ne0\), put
\[
 w=-S/d,\quad t=-d/R,\quad Q=1-w+w^2,\quad
 A=1+3w-6w^2+w^3,\quad B=-1+6w-3w^2-w^3 .
\]
Then \(d=t^3w(1-w)\) and
\[
  \psi(R,S)=\frac{t}{3Q}(A,B)\in C_d,\qquad
  A+\omega B=(1-\omega)(1+\omega w)^3.
\]
These identities follow from **parameter**, **coordinates** and
**expression**. The maps extend on the smooth projective curves.
At \(R=0\), \(w=0\) or \(1\), and \(\psi\) tends to \(O\). At infinity
on \(E'_d\) the pole orders of \(R,S\) are two and three, so \(tw\)
has a pole and again \(\psi\) tends to \(O\). Thus both maps preserve
origins and are homomorphisms. The degree of \(\psi\) is at most three,
since
\[
  \delta(\psi(R,S))=\left(\frac{1+\omega w}{1+\omega^2 w}\right)^3
\]
as rational functions before quotienting by cubes. For a generic image
this gives at most three values of \(w\), then \(t,R,S\) are determined.
The composite \(\psi\phi\) kills the nine flexes, which are the three
geometric points on each coordinate axis in projective coordinates.
They are the three-torsion since \(O\) is a flex. Hence the composite
has degree nine with kernel \(C_d[3]\), so differs from multiplication
by three by an origin-preserving automorphism over \(\mathbf Q\).
In particular its rational image is \(3C_d(\mathbf Q)\).

Every rational point of \(E'_d\) is a translate of a point of
\(\phi C_d(\mathbf Q)\) by a point of \(\ker\psi\). To see this, take
\(R\ne0\). The class of \(S\) modulo rational cubes is supported at
\(p,q\), by taking valuations of \(S(S+d)=R^3\). Indeed away from
\(d\) a positive valuation of \(S\) leaves \(S+d\) a unit, and for a
negative valuation both factors have that valuation. Translation by
\((0,0)\) sends \(S\) to \(-d^2/(S+d)\) by the chord law, multiplying
its cube class by \(d^2\). Those translates still have \(R\ne0\)
since the three points over \(R=0\) or infinity form \(\ker\psi\).
Choose the translate for which \(v_q(S)\) is divisible by three.
It must be less than \(e\). Equality is impossible, and if it were
larger then \(v_q(S(S+d))\) would be \(v_q(S)+e\).
Removing that multiple of three from \(S\), its unit part squared
is a cube modulo \(q\). Hence the unit part is itself a cube modulo
\(q\). The only remaining global class is a power of \(p\), and
\(b(p)=1\) forces it to be trivial. Now both \(-S\) and \(S+d\)
are rational cubes, whose cube roots have product \(-R\).
This gives the claimed lift under \(\phi\).

Finally if \(\delta(X,Y)\) is a cube then
\((X+\omega Y)/(1-\omega)=\lambda(r+\omega s)^3\) with
\(\lambda\in\mathbf Q^\times\) and \(r,s\in\mathbf Q\).
Indeed the ratio of the left side to its conjugate is \(\delta\),
whose cube root has norm one and is the quotient of an element by
its conjugate. For a norm-one element \(z\ne-1\) use \(1+z\), and for
\(-1\) use \(\omega-\omega^2\).
Here \(r=0\) would imply \(X+Y=0\). Set
\(w=s/r,\ t=3\lambda r^3 Q\).
The formulas above give \(d=t^3 w(1-w)\), so
\((R,S)=(-d/t,-dw)\) is a rational lift under \(\psi\).
This proves the kernel assertion.

## Identification by one fixed character

For a rational affine point write \(X=a/c,\ Y=b/c\) with
\(c>0\) and primitive integer coordinates. Then \((a,b)=1\) since
\(d\) is cubefree. A prime of \(I\) away from \(3pq\) dividing
\(a+\omega b\) divides neither \(a+b\) nor \(a+\omega^2 b\).
Thus its valuation in the numerator is divisible by three, by
\((a+b)(a+\omega b)(a+\omega^2 b)=d c^3\).
At the unique primes above three and the inert prime \(p\), the
valuation of \(\delta\) is zero by conjugation. At \(\pi,\bar\pi\)
the valuations are opposite. Unique factorization gives
\[
       \delta(P)=\omega^i(\pi/\bar\pi)^j
                   \quad\bmod E^{\times3},\qquad i,j\in\mathbf F_3.
                                                               \tag{3}
\]
The two classes on the right are independent by valuation at \(\pi\)
and the unit calculation.

Let \(\ell\ne3,q\) and choose a primary prime \(\lambda\mid\ell\).
For the inert case use \(\lambda=\pm\ell\). For the split case take
\(\lambda\bar\lambda=\ell\), \(\lambda\equiv1\bmod3I\).
[Cubic reciprocity for primary primes](https://wstein.org/projects/kirkman-eisenstein.pdf#page=15)
gives the following additive exponents modulo three, with symbol
values written as powers of \(\omega\).
\[
\begin{array}{c|cc}
 &(\omega/\lambda)_3&((\pi/\bar\pi)/\lambda)_3\\ \hline
 \ell\equiv2\bmod3&\eta_\ell&2 b(\ell)\\
 \ell\equiv1\bmod3&2\eta_\ell& b(\ell)
\end{array}
\]
Indeed the unit column follows by raising to \((N\lambda-1)/3\).
In the split case the second symbol equals
\((\lambda/\pi)_3(\bar\lambda/\pi)_3\), by reciprocity and conjugation.
In the inert case it equals \((\ell/\pi)_3^2\). All the primes used in
reciprocity have distinct norms and are prime to three. For a class
of valuation divisible by three the symbol means the symbol of its
unit part, well-defined since changing the removed factor changes it
by a cube.

At \(p\), the residues satisfy \(a=-b\ne0\), since cubing is bijective.
Thus \(\delta\equiv1\) at that prime. As \(\eta_p=b(p)=1\),
(3) forces \(i+2j=0\), that is \(i=j\). In particular
\(C_d(\mathbf Q)/3C_d(\mathbf Q)\) has at most three elements.
There is no nonidentity rational three-torsion, by the flex description
and the noncube \(d\).

Both positive cubefree values \(d\) have one inert prime factor and
are \(\pm1\bmod9\). [Kezuka, Proposition 4.1](https://arxiv.org/pdf/2110.05521#page=13)
gives root number \((-1)^{1-1-1}=-1\) in both cases.
The functional equation and the
[external weak BSD theorem for all elliptic curves over \(\mathbf Q\)](https://math.mit.edu/~drew/openai-bsd/index.html)
therefore give positive rank. This invocation is of the equality
of rank and order of vanishing reported for the December 2026
proof exports, outside the Lean file here. Mordell–Weil and the
upper bound just proved give rank exactly one. Consequently
\(i=j=1\) singles out one of the two nonzero cosets and
\(i=j=-1\) the other.

## Local integrality and prescribed depths

First, if \(3\mid c\), then \(3\nmid ab\) and \(9\mid a+b\).
Indeed \(3\mid a+b\), and \(a^3+b^3=(a+b)^3-3ab(a+b)\) is
divisible by \(27\). Then \(a+\omega^2 b\) has valuation one at
\(1-\omega\). The identity **deltaOne**
\[
   -\omega^2(a+\omega b)-(a+\omega^2 b)=\omega(a+b)
\]
implies \(\delta\equiv1\bmod3I\) locally. The right side of (3)
up to a cube of a unit is \(\omega^i\bmod3I\), because
\(\pi\equiv1\bmod3I\). Cubes of units modulo three are \(1\) or
\(-1\), so \(i\ne0\) is impossible. For integral coordinates exactly
one coordinate is divisible by three, since \(d\equiv\pm1\bmod9\).
In these two cases the character is respectively
\(-\omega,-\omega^2\bmod3I\) according as \(X,Y\) vanishes
modulo three, proving the orientation assertion.

At \(\ell\in S\), \(d\) reduces to a nonzero cube since \(u\equiv0\).
The character of an oriented point \(i=j=1\) at \(\lambda\mid\ell\)
has exponent \(2c_\ell\) for inert \(\ell\), \(c_\ell\) for split
\(\ell\), by the table and (1). In either case this is nonzero.
The other coset gives the inverse.

If \(\ell\mid c\), then \(a^3+b^3=0\) in the residue field and
\(b\ne0\). At \(a=-b\) the character is one modulo \(\lambda\).
At \(a=-\omega b\), use the rational identity
\[
 \frac{\delta}{c^3}
    =\frac{-\omega^2 d}{(a+b)(a+\omega^2 b)^2}.
\]
The denominator reduces to \(\omega^2((1-\omega)b)^3\), giving a
cube unit. At the conjugate point the inverse character has the
conjugate formula. This contradicts the nonzero exponent at \(\ell\).
The Lean lemmas **factor**, **charts**, **boundary** verify the
factorization, changed formulas and cube implication, including
residue characteristic two. If \(\eta_\ell=0\) and either coordinate
vanishes modulo \(\ell\), then the character \(-\omega\) or
\(-\omega^2\) is a cube in the residue field, again impossible.

Suppose now \(\eta_\ell\ne0\). The three-primary subgroup of
\(C_d(\mathbf F_\ell)\) consists of flexes. For inert \(\ell\)
the group order is \(\ell+1\) by the cube bijection, divisible
by three only once. For split \(\ell\) all nine flexes are rational
over the residue field. To see that there is no point of order nine,
let Frobenius on geometric nine-torsion be \(I+3M\), with
\(M\) a matrix modulo three. The origin-preserving automorphism
\((X,Y)\mapsto(\omega X,\omega Y)\) is defined over the field and
acts nontrivially with order three on three-torsion. In a Jordan
basis its reduction is \(\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)\).
Commutation modulo nine implies \(M\) commutes with this reduction,
so \(M\) is upper triangular with equal diagonal entries.
A fixed point of exact order nine would imply that \(M\) is singular,
hence of trace zero. By the [Weil pairing, Theorem 23.23](https://ocw.mit.edu/courses/18-783-elliptic-curves-fall-2025/mit18_783_f25_lec23.pdf#page=17),
Frobenius has determinant \(\ell\bmod9\) on this torsion. This would
give \(\ell\equiv1+3\operatorname{tr}(M)=1\bmod9\), contrary to
\(\eta_\ell\ne0\). The linear step is **jordanTrace** in Lean.

For either splitting behavior, reduction modulo \(\ell^{m_\ell}\)
is a smooth elliptic group, and its kernel over reduction modulo
\(\ell\) is an \(\ell\)-group, by successive lifting in one smooth
parameter. The same flexes lift by Hensel, so they still constitute
the entire three-primary subgroup. Multiply any oriented point by
an integer \(M\equiv1\bmod3\) divisible by the prime-to-three parts
of all these finite group orders for the chosen depths. This can be
done for both twists at once, with infinitely many choices.
The reductions are flexes, and the oriented coset is unchanged.
The boundary is already excluded. Among affine flexes,
\(X=0\) gives character \(-\omega\) and \(Y=0\) gives
\(-\omega^2\). The table identifies the first case exactly when
\(c_\ell=2\eta_\ell\), and the second when \(c_\ell=\eta_\ell\).
This proves the asserted simultaneous approximation. To get
infinitely many distinct outputs start with an infinite-order
oriented point, which exists by the rank and absence of rational
three-torsion.

## A single tangent at the chosen primes

It suffices to treat a nonempty subset of \(S\) satisfying (2).
On \(C_D\) choose an oriented point as above. Write
\(P=(v,-X,-Y)\), \(K=(a,b,c)\) where
\[
 a=(-X^2 b-Y^2 c-nu^2)/v^2
\]
and \(b,c\) are integers to be chosen by CRT. Here \(v\ne0\) since
\(u\) is divisible by three and \(v\) is a unit there. Use
\(F(K)=a^3+b^3+c^3\) and \(P K^2=\sum P_i K_i^2\). Set
\[
       T=F(K)+n,\qquad H=3(P K^2-nu),\qquad J=H+uT .
\]
Then
\[
                  P'=(T P-H K)/J                                  \tag{3a}
\]
has sum of cubes \(n\) if \(J\ne0\), since \(F(P)=nu^3\) and
\(\sum P_i^2K_i=-nu^2\). The Lean lemma **tangent** checks the
cleared identity. This is the residual point on the tangent in
direction \(P+uK\), as follows by expanding along that line.

At \(\eta_\ell=0\) take \(b=1,c=0\bmod\ell\). Then \(a v^2=-X^2\)
and \(v^3=X^3+Y^3\) modulo \(\ell\). Hence
\(v^3(P K^2)=-X Y^3\) there, as in **nonflex**. It is a unit, so
\(J\) is a unit and (3a) is integral.

At the remaining chosen primes put \(g=v_\ell(n)\), \(h=h_\ell\),
and choose the depth \(m_\ell>g+h\). Suppose \(X\) is the vanishing
coordinate. Take \(b\) congruent to a cube root of \(-n\) in
\(\mathbf Z_\ell\) modulo \(\ell^{g+h}\), and \(c=0\bmod
\ell^{m_\ell}\). If \(Y\) vanishes, exchange \(X,Y\) and \(b,c\)
in these prescriptions. In the first case the valuation of \(a\)
is at least \(\min(m_\ell,g+2h)>g+h\). Thus \(P K^2\) has valuation
strictly greater than \(g+h\), and \(T\) has valuation at least \(g+h\). It follows
that \(H\) and \(J\) have valuation exactly \(g+h\). This proves
integrality again. In particular the local calculations ensure
\(J\ne0\).

## Example at a fixed level

Take \(n=-39\), \(S=\{2\}\), \(h_2=h_3=1\). One instance is
\[
 q=4549,\quad p=47,\quad v=59,\quad u=6,\quad X=60,\quad Y=-13 .
\]
The prime tests give \(2^{1516}=1\) and \(47^{1516}=2804\) modulo
\(4549\), so one may orient \(\pi\) to give \(b(47)=1\).
Here \(X\) is divisible by four. With \(K=(96,-93,12)\), formula (3a)
has \(T=82068\), \(H=80730\), and gives
\[
           P'=(-484678,430635,16354)/95523 .
\]
As checked by **exampleLevel** in Lean, the denominator is
\(3\cdot17\cdot1873\), with none of these primes dividing the first numerator.
The factor of two has disappeared and two new primes have entered.

## Effectivity and what is missing

The constructions are effective by unbounded searches. For (1)
solve a finite linear condition. Search over \(q\) and its two
embeddings of \(\omega\) for the stated power-residue tests, then
over the translated lattice for prime values. On either elliptic
curve enumerate primitive rational points until one has integral
coordinates at three with \(X\equiv0\bmod3\). The proof establishes
termination and that the resulting point is oriented. The finite
group orders and CRT choices above require no global generators or
height bounds.

The integers \(u,v\) are auxiliary and \(u\) can have additional
prime divisors. Nothing bounds the denominator of either rank-one
generator away from the designated primes. Even the initial point
\(P/u\) has a forced factor \(3^{h_3}\) in its denominator, regardless
of the choice of nonzero coset. Formula (3a) can introduce new
prime factors through \(J\). A proof of global integral existence
still requires a way to avoid or remove those factors and all
remaining old factors, or another construction.
