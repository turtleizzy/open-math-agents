# Every quadratic polynomial coordinate on a noncube level

Let \(n\) be a rational noncube and let \(Z\in\mathbb Q[t]\)
have degree two. Complete the square, writing
\(Z=A(t-r)^2+c\).

**Classification.** There exist \(X,Y\in\mathbb Q(t)\), with
arbitrary degrees and arbitrary poles, satisfying
\[
                         X^3+Y^3+Z^3=n                           \tag{1}
\]
if and only if
\[
       c=0,\qquad
       n/A^3\in 16\mathbb Q^{\times6}
                           \ \cup\ (-432)\mathbb Q^{\times6}.    \tag{2}
\]
In particular allowing an arbitrary **polynomial** quadratic
coordinate gives exactly the levels \(2\mathbb Q^{\times3}\).
This excludes every level of 3-adic valuation one. The statement
also applies to a degree-two rational function with a single
geometric pole, by changing the parameter. With two distinct
poles the [quadratic rational-function criterion](quadratic_third_coordinate.md)
is different. For instance \(n=3\) admits the symmetric point
\((1,1,1)\) and hence such a rational-function family.
The classification imposes no restriction on isolated triples.

The case \(c=0\), including the rank and explicit positive
constructions, is in [the square-coordinate paper](square_coordinate_exact_sections.md).
Here the main issue is proving that the critical value \(c\)
must vanish. We give a paper proof by combining two descents and
then solving the resulting genus-four arithmetic condition.
The function-field descents in §§1–2 are paper proofs.
Lean verifies [the genus-four equation](Dec26RSGenusFour.lean),
[the arithmetic implication from (3) and (4)](Dec26RSQuadraticNec.lean),
and the identities for the converse.

Translate the parameter so that \(r=0\). Put
\[
              P=n-u^3,\qquad F=u^6-20nu^3-8n^2
\]
when \(u\) is introduced below. We prove the following two
necessary conditions.
\[
\begin{aligned}
                  n-c^3&=2v^3 \quad (v\in\mathbb Q),              \tag{3}\\
 c&=-\frac{u^4+8nu}{4P},\qquad PF\in\mathbb Q^{\times3},\qquad
 A=\frac{1}{4\epsilon k^2 P},
                   \quad \epsilon\in\{1,-3\},\
                   u\in\mathbb Q,\ k\in\mathbb Q^\times .         \tag{4}
\end{aligned}
\]

## 1. Two-descent at the finite branch point

This is the argument in
[the quadratic rational-function criterion](quadratic_third_coordinate.md),
using only the fiber over \(c\) and the fiber at infinity.

Let \(K=\mathbb Q(z)\), \(d=n-z^3\). Suppose that (3) fails.
For \(q=1\) and \(q=(z-c)/A\) consider
\[
              E^q:\qquad y^2=x^3-432d^2 q^3 .
\]
We claim neither has a finite \(K\)-point. Put \(2w^3=d\) and
\(e=12q w^2\). Then \(e^3=432d^2q^3\) and \(K(e)=K(w)\) has
degree three. On the smooth plane cubic \(\mathcal S\) with
equation \(2w^3+z^3=n\), the divisor of \(x-e\) would be even.
Indeed its norm is \(y^2\). Consider the places separately.

* At the zeros of \(d\) there is just one place above each,
  totally ramified.
* At a zero of \(q\) the fiber is irreducible by failure of (3).
  The same holds at infinity since the residue of \(w/z\)
  satisfies \(2(w/z)^3=-1\).
* Elsewhere \(d,q\) are units. A pole of \(x\) has even order
  by the equation. At integral \(x\), positive valuation is
  possible only at the unique linear factor reducing \(e\) to
  \(x\), if any, since the cubic defining \(e\) is separable
  modulo this place.

In the first two cases the unique place has odd residue degree.
In the last case a positive valuation would have residue degree
one. In each case the norm-square identity gives even parity.

Half the divisor is a rational class of order dividing two
in the Jacobian, whose equation is \(y^2=x^3-1728n^2\) by
[Fisher, Lemma 3.1](https://www.dpmms.cam.ac.uk/~taf1000/papers/ceselmer.pdf#page=3).
This has no rational two-torsion since \(n\) is a noncube.
The half-divisor is principal over \(\mathbb Q\), for example
by descent of the one-dimensional space of functions over
\(\overline{\mathbb Q}\) having this prescribed divisor.
Thus \(x-e\) is a square times a rational constant. The
norm shows that the constant is a square.

For clarity, the resulting descent in degrees can be done
without invoking finite generation. Let \(e_i\) be the conjugates
of \(e\), \(s_i\) the corresponding conjugates of a square root
of \(x-e\) in \(K(e)\). Set
\[
   x_1=x+\sum_{i<j}s_i s_j,\qquad
   y_1=(s_1+s_2)(s_2+s_3)(s_3+s_1).
\]
These expressions belong to \(K\). From
\(x_1-e_i=(s_i+s_j)(s_i+s_k)\) for distinct indices we get
a finite point of \(E^q\). Also
\[
  3x_1^2=2(s_1+s_2+s_3)y_1,\qquad
  (s_1+s_2+s_3)^2=x+2x_1 ,
\]
the first by differentiating the product at \(x_1\).
Thus with \(a=432d^2q^3\),
\[
                  x=\frac{x_1^4+8a x_1}{4(x_1^3-a)}.
\]
Adjoin \(\tau^3=d\) and divide both abscissas by \(q\tau^2\).
This becomes a constant rational map of degree four.
Neither abscissa is zero, since \(-3q^3\) is not a square
in \(K\). The normalized abscissas are nonconstant since \(d\)
has simple zeros. Iterating would divide a positive function
degree by four indefinitely. This proves the claim.

A pair in (1) would give a finite point of \(E^1\) over
\(\mathbb Q(t)\) by the Fermat-to-Weierstrass formula in
[the three-isogeny descent](Dec26RSNoSection.md).
Its sum with its conjugate under \(t\mapsto-t\) would be
a \(K\)-point and hence the origin. Thus its abscissa belongs
to \(K\) and its ordinate is negated by conjugation. Multiplying
them by \(t^2,t^3\), respectively, gives a finite \(K\)-point
of \(E^{(z-c)/A}\), again impossible. This proves (3).

## 2. Three-descent and the two cubic factors

Use \(\theta^3=n\) real, \(J^2=-3\),
\(F_0=\mathbb Q(J)\) and \(K_0=F_0(\theta)\).
Now \(D=n-(c+At^2)^3\) has degree six, rational cube leading
coefficient and only simple roots. Use §§2–3 of
[the three-isogeny descent](Dec26RSNoSection.md) with this \(D\).
We recall the precise implications needed here. In the notation
\(a=4D,\ b=3Ja\), the two curves are
\(E_d:y^2=x^3+d^2,\ d=a,b\), and classes are represented by
\(\delta_d=y+d\) modulo cubes at finite points with nonzero
abscissa over \(\mathbb Q(t)\). Use \(\mathbb Q(t)\) for the
first class, \(F_0(t)\) for the second.

Each class is represented by a constant times powers of the
irreducible factors of \(D\). At a simple zero of \(D\) where
the valuation is \(i\bmod3\), removing \(D^i\) leaves a cube
leading residue. For \(\delta_b\) the conjugate class is
inverse. For \(\delta_a\) the leading residue at infinity is
a cube, since \(D\) has cube leading coefficient. In that
reduction use \(t^4,t^6\) in place of \(t^{12},t^{18}\)
in the linked proof. If \(\delta_b\) is always trivial and
\(\delta_a\) is always a power of \(D\), the degree-nine
descent there excludes (1).

In particular a constant class of \(\delta_a\) must be trivial.
So must a constant class of \(\delta_b\). Indeed at a root
of \(D\) its constant must be a cube in a field of degree at
most two over \(K_0\). It is therefore a cube in \(K_0\).
The eigenspace argument of the linked proof makes its class
over \(F_0\) a power of \(n\), which must be trivial because
the product with its conjugate is a cube.

If \(D\) were irreducible over \(F_0\), both required class
restrictions would now follow. Thus \(D\) is reducible there.
A root \(t_0\) with \(t_0^2=(\theta-c)/A\) generates a field
containing \(K_0\) over \(F_0\). By reducibility it is in
\(K_0\). Its square is real, so \(t_0=\eta V\) with
\(\eta=1\) or \(J\), \(V\in\mathbb Q(\theta)\).
Write \(V=a_0+a_1\theta+a_2\theta^2\). Then
\(a_1^2+2a_0a_2=0,\ a_2\ne0\). Hence
\[
     t_0=\eta kL,\qquad
     L=u^2-2u\theta-2\theta^2,\quad
             u=a_1/a_2,\ k=-a_2/2 .
\]
The identity \(L^2=u^4+8nu+4P\theta\) gives the two formulas
for \(A,c\) in (4), with \(\epsilon=\eta^2\).

Let \(g,h\) be the monic cubics over \(F_0\) with roots the
conjugates of \(t_0,-t_0\), respectively. They are distinct
irreducibles. The two norm calculations
\[
   \prod_i L_i=F,\qquad
   \prod_{i<j}(L_i+L_j)=8P^2
\]
use the conjugates \(L_i\) of \(L\), since the pair sums are
the conjugates of \(3u^2-L=2P/(\theta-u)\).
Consequently
\[
          N_{K_0/F_0}\big(h(t_0)\big)
             =(\eta k)^9\,8F(8P^2)^2
                         \equiv PF \pmod{F_0^{\times3}} .         \tag{5}
\]

Suppose \(PF\) is not a rational cube, so it remains a noncube
over \(F_0\).
If \(\eta=1\), both cubics are rational. The two exponents for
\(\delta_b\) are zero modulo three by conjugation. For
\(\delta_a\), write the exponents of \(g,h\) as \(i,j\).
Removing \(D^i\) at \(t_0\) and taking the norm makes
\((PF)^{j-i}\) a cube by (5), forcing equality of the exponents.
The rational constant is then handled at infinity.
If \(\eta=J\), the cubics are conjugate and \(D\) is irreducible
over \(\mathbb Q\). The \(\delta_a\) condition follows immediately.
For \(\delta_b\) the exponents are \(i,-i\), so the same norm
test makes \((PF)^{-2i}\) a cube. Again both exponents are zero.
In both cases the norm of any constant in the residue calculation
is already a cube. We have obtained the two class restrictions
that exclude (1). This proves (4).

## 3. The genus-four equation

Take the cubic norm in
\(\theta-c=L^2/(4P)\). Thus \(n-c^3=F^2/(64P^3)\).
By (3), \(F^2=2(4Pv)^3\), so \(F\) has cube class four.
Combining with (4), write
\[
       P=2w^3,\qquad F=4W^3,\qquad w,W\in\mathbb Q^\times.
\]
In fact \(F\ne0\) as the norm of the nonzero element \(L\).
Substitute \(n=u^3+2w^3\) in \(F\) and put
\(a=u/(2w),\ b=-W/(2w^2)\). The resulting equation is
\[
                     b^3=1+18a^3+54a^6 .                         \tag{6}
\]

We prove that (6) forces \(a=0\). First \(a\) is integral at
two and three. If \(v_2(a)<0\) the right side has valuation
\(1+6v_2(a)\), impossible. If \(v_3(a)<0\), divide by
\((3a^2)^3\) to obtain a unit congruent to \(2\bmod9\),
also impossible for a cube.

Write \(a=A_0/B_0\) in lowest terms. Thus \(B_0\) is prime to
six. Clearing (6) shows \(C_0=B_0^2 b\) is integral, also prime
to six. In \(\mathbb Z[\sqrt3]\) we have
\[
 \xi=B_0^3+(9+3\sqrt3)A_0^3,\qquad \xi\bar\xi=C_0^3 .
\]
Here conjugation negates \(\sqrt3\). No prime above two or three
divides \(\xi\) because its norm is prime to six. At every other
prime a common divisor with its conjugate would divide
\(6\sqrt3 A_0^3\), then \(A_0\) and \(B_0\), impossible.
The ring is Euclidean for absolute norm, by rounding the two
rational coordinates to the nearest integers. The resulting
absolute norm error is at most \(3/4\). Hence \(\xi\) is a cube
times a unit. Lean uses a direct Bézout relation for the
conjugate factors from coprimality of the norm and trace,
then [Euclidean division and cube extraction](Dec26RSSqrtThree.lean).

All units are of the form \(\pm(2+\sqrt3)^j\). Indeed negative
norm is impossible for a unit by reduction modulo three.
After adjustment by a sign and a power we can assume
\(1\le v<2+\sqrt3\) in the real embedding. The coefficient
\((v-v^{-1})/(2\sqrt3)\) is then an integer in \([0,1)\), so
\(v=1\). Now cubes in the ring modulo three are scalars.
As \(\xi\) reduces to a nonzero scalar, the same must hold for
its unit factor. Since \(2+\sqrt3=-1+\sqrt3\bmod3\) and
\((\sqrt3)^2=0\bmod3\), this forces \(3\mid j\). We have
\[
                 \xi=(R+S\sqrt3)^3,\qquad \gcd(R,S)=1 .
\]
The [Lean proof of the unit step](Dec26RSUnitThree.lean)
instead reduces the absolute coefficient of \(\sqrt3\) by
multiplying by \((2\pm\sqrt3)^3\) until that coefficient is zero.
The gcd assertion follows from coprimality with the conjugate.
The two coefficients give
\[
           S(R^2+S^2)=A_0^3,\qquad
           R(R^2+9S^2)=B_0^3+9A_0^3.                            \tag{7}
\]
If \(S\ne0\), the first equation is a product of coprime
integers, so \(S=t^3,\ R^2+S^2=h^3\).
The rational point
\[
               x=h/t^2,\qquad y=R/t^3,\qquad y^2=x^3-1
\]
has \(y=0\), as proved below. But \(R=0\) makes the second
equation of (7) impossible since \(3\nmid B_0\).
Thus \(S=0\), and (7) gives \(A_0=0\).
This proves the assertion about (6).

## 4. The last rational point calculation

An elementary descent on \(y^2=x^3-1\) is
[verified in Lean](Dec26RSMinus.lean) by adjusting the
[descent for the other sign](Dec26PellDescent.lean).
Here are the details for convenience.
If \(y\ne0\), set \(r=x-1>0,\ Y=y/r\), so
\(rY^2=r^2+3r+3\). The [square-class calculation](Dec26PellClasses.lean)
makes \(r\) either a square or three times a square, so choose
a square \(X=u^2\) from \(r,3/r\). It satisfies
\(XY^2=X^2+3X+3\).
The positive one \(U\) of \(2X+3\pm2uY\) satisfies
\(4XU=U^2-6U-3\), since their product is \(-3\).
The same square-class calculation makes \(U\) a square or
three times one. The latter would give \(v^2=3w^4-6w^2-1\).
In lowest terms, clearing the denominator and reducing first
modulo three forces the denominator of \(w\) and the cleared
square root to be divisible by three. Modulo nine this forces
the numerator of \(w\) divisible by three too.

Hence \(U=w^2\). Take \(q=(U-3+2uw)/2\), so
\(qw^2=q^2+3q+3\) and \(q>0\). Choose a square \(z\) from
\(q,3/q\) as before. Then
\[
    zw^2=z^2+3z+3,\qquad
          4Xz(z^2+3z+3)=(z^2-3)^2 .
\]
The reduced denominator of \(z=a/b\) is strictly smaller than
that of \(X\). Indeed writing \(X=m/k\) in lowest terms gives
\(4mab(a^2+3ab+3b^2)=k(a^2-3b^2)^2\), hence \(b\mid k\).
If \(k=b\), then \(D=a^2+3ab+3b^2\) divides \((a^2-3b^2)^2\).
But \(D\) is coprime to \(b(a+2b)\) and
\(D-(a^2-3b^2)=3b(a+2b)\), so \(D\mid9\), impossible for
positive \(a,b\) since the first possible values are \(7,13\)
and all others are larger. This gives infinite descent.

## 5. Conclusion and converse

We have \(u=0\), hence \(c=0,\ n=P=2w^3\). Formula (4) gives
\[
                  n/A^3=16\epsilon^3(2kw^2)^6 .
\]
The two possibilities for \(\epsilon\) give (2).
Conversely divide all coordinates by \(A\) and use the
[explicit square-coordinate sections](SquareCoordinateExactSections.lean)
at the two levels in (2), then restore the translation.
Every \(n=2w^3\) occurs for some quadratic coordinate, for
example by taking \(A=w/2\).
