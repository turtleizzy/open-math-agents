# No quadratic polynomial pair sum at a noncube level

Here is a rational-function obstruction, without any hypothesis on
the degrees or denominators of the three coordinates. This is a paper
argument. It does not decide integral representability at a fixed level.

**Claim.** Let \(n\in\mathbb Q\) be a noncube. If
\[
 x^3+y^3+z^3=n,\qquad x,y,z\in\mathbb Q(t),
\]
then \(x+y\) cannot be a polynomial of degree one or two.

## A small elliptic calculation

We first establish
\[
 E:\quad y^2=x(x-1)(x-4),\qquad
 E(\mathbb Q)=\{O,(0,0),(1,0),(4,0)\}.                  \tag{1}
\]
We include details to make the rank calculation reproducible. Consider
\(E': Y^2=X(X+1)(X+9)\) and the rational maps
\[
 \phi(x,y)=(y^2/x^2,y(x^2-4)/x^2),\qquad
 \psi(X,Y)=(Y^2/(4X^2),Y(X^2-9)/(8X^2)).
\]
They take \(O,(0,0)\) to \(O\), as seen from their poles.
Substitution verifies that \(\phi:E\to E'\), \(\psi:E'\to E\), and
\(\psi\phi\) has abscissa \((x^2-4)^2/(4y^2)\), that of doubling on
\(E\). Thus the composite is doubling up to sign. Both maps respect
addition. Indeed, on a smooth cubic with a flex origin, addition is
addition of classes \(P-O\) of degree zero. Pushing forward a principal
divisor under a nonconstant map gives the principal divisor of the
function-field norm. Over algebraically closed constants the order of
the norm at a point is the sum of the orders over it, by taking a
product over the local branches with their ramification. Since the maps
preserve the origin, they induce precisely the indicated maps on point
classes. We recall below why the point representative is unique.

For \(x\ne0\) rational on \(E\), the only square classes possible
are \(1,2\). Indeed \(x>0\), and odd valuations occur only at 2, by
comparing valuations in the cubic for negative valuations and in
\(x(x^2-5x+4)\) for positive ones. If \(x=2a^2/b^2\) in class 2
with \(a,b\) coprime, then
\[
 (yb^3/(2a))^2=2a^4-5a^2b^2+2b^4 .
\]
The right side is 2 modulo 3, impossible. Thus \(x\) is square,
and the point has a preimage under \(\psi\). Solve
\(X^2+(10-4x)X+9=0\), with discriminant \(16y^2/x\), and take
\(Y=\pm2X\sqrt{x}\) with the appropriate sign. Also
\(\psi(-1,0)=(0,0)\).

For \(X\ne0\) on \(E'\), the corresponding square classes are among
\(1,-1,3,-3\), represented by points of order dividing four. For the
three nontrivial classes use \((-1,0),(3,12),(-3,6)\) respectively.
The latter two double to \((0,0)\), by the tangent formula. A point
in a nontrivial class can be translated by its indicated representative
to have square abscissa, or to be \(O\) or \((0,0)\). Indeed the
product of three nonzero abscissas on a nonvertical line is the square
of the line's intercept, including tangent multiplicities. Square \(X\)
gives a preimage under \(\phi\) by solving
\(x^2-(5+X)x+4=0\), with discriminant \(Y^2/X\), and setting
\(y=\pm x\sqrt X\). Also \(\phi(1,0)=(0,0)\).

Consequently every \(P\in E(\mathbb Q)\) equals \(2R+T\) with
\(4T=O\). Iterating gives \(4P=2^k(4R_k)\) for every positive \(k\).
Write \(H(P)=\max(|e|,f)\) for \(x=e/f\) in lowest terms with
\(f>0\), and \(H(O)=1\). Doubling is given by the homogeneous pair
\[
   ((e^2-4f^2)^2,\ 4ef(e-f)(e-4f)).
\]
The gcd is bounded by \(4\cdot4^2\cdot3^2\cdot12^2=82944\), by
bounding the gcd of the numerator against each factor separately.
On \(E(\mathbb R)\), either \(0\le x\le1\) or \(x\ge4\). Hence
\(|e^2-4f^2|\ge3H(P)^2/4\), so
\(H(2P)\ge H(P)^4/C\) with \(C=147456<60^3\), also at \(O\).
It follows that \(H(4R_k)\le C^{1/3}H(4P)^{4^{-k}}<60\)
for all sufficiently large \(k\).

The following exact enumeration yields only \((e,f)=(0,1),(1,1),(4,1)\)
in this range. It uses \((yf^2)^2=ef(e-f)(e-4f)\).

~~~python
from math import gcd, isqrt
pairs = []
for e in range(61):
    for f in range(1, 61):
        if gcd(e, f) != 1:
            continue
        j = e*f*(e-f)*(e-4*f)
        if j >= 0 and isqrt(j)**2 == j:
            pairs.append((e, f))
assert pairs == [(0,1), (1,1), (4,1)]
~~~

In particular \(4R_k\) is killed by two, hence \(4P=O\).
The same height inequality applied twice now gives \(H(P)<60\),
proving (1).

**Residue consequence.** Suppose \(A\) is a noncube rational,
\(\delta^3=A\), and \(\delta-A\) is a rational multiple of a square
in \(\mathbb Q(\delta)\). Then
\[
                     A\in\{1/2,-1/2,2,-2\}.             \tag{2}
\]
Indeed write the square as \((a+b\delta+c\delta^2)^2\).
Then \(b^2+2ac=0\), and \(a=0\) would force \(b=0\) and lose
the constant term. Normalize \(a=1\), put \(b=2t,c=-2t^2\), with
\(t\ne0\). The ratio of constant to linear term gives
\[
              1+4At-8At^3+4A^2t^4=0.
\]
Its discriminant in \(A\) forces \(q^2=(1-t^2)(1-4t^2)\) for
some rational \(q\). Now \((1/t^2,q/t^3)\in E(\mathbb Q)\),
so \(t=\pm1,\pm1/2\) by (1). Substitution gives (2).

## The cubic and its degree-zero classes

Set \(K=\mathbb Q(S)\), \(F=n-S^3/4\), and
\(L=K(\beta)\) where \(\beta^3=F\). This is the function field of
the smooth plane cubic
\[
                     \mathcal C:\ S^3+4\beta^3=4n.
\]
We use two elementary facts on this cubic. Over algebraically closed
constants, every divisor class of degree one has a unique point
representative. To see existence choose a flex \(O\). Since all
line sections are equivalent to \(3O\), two chords give
\(P+Q\sim R+O\), and the line through \(P,O\) gives
\(P+P'\sim2O\). These operations reduce any degree-one class to a
point. Distinct equivalent points would give a rational function
with just one simple pole, hence a degree-one parametrization. This
is impossible because \(dS/\beta^2\) is nonzero and regular even at
\(\beta=0\) and infinity, while the projective line admits no such
differential. The same argument works for the auxiliary elliptic
cubics above using \(dx/y\). In particular a Galois-invariant
degree-one class is represented by a rational point.

The second fact is that **no nonzero degree-zero class of order two
on \(\mathcal C\) is Galois invariant**. Here is a calculation which
also covers cube classes of 2. Fix \(u^3=2,\theta^3=n\), and a
primitive cube root of unity \(\omega\). Over the algebraic closure
use \(X=S/(u^2\theta),Y=\beta/\theta\), so \(X^3+Y^3=1\).
Take \(O=[1:-1:0]\). The line through \(O\) and a point has the
swapped point as third intersection, so the nonzero classes killed
by two are represented by \(T_i-O\), where
\(T_i=(\omega^i/u,\omega^i/u)\), \(i=0,1,2\).
The automorphism \(\tau(X,Y)=(\omega X,\omega^{-1}Y)\) satisfies
\[
                       \tau P-\tau O\sim P-O.
\]
In fact the third point of the chord through \(\tau P,O\) is
\((\omega^2Y,\omega X)\) for \(P=(X,Y)\), and this is also the
third point through \(P,\tau O\), by conjugating the swap by
\(\tau\). It suffices here to use this for the \(T_i\).

Since \(n\) is a noncube, \(\theta\notin\mathbb Q(\omega)\) by
degrees. Choose a Galois element fixing \(\omega\), sending
\(\theta\) to \(\omega\theta\) and \(u\) to \(\omega^k u\)
for some \(k\). On the original cubic the images of \(T_i,O\),
expressed in the same normalized coordinates, are
\(\tau^k T_{i+1},\tau^k O\). Thus the three nonzero classes are
cycled, proving the fact.

## A square-class test over the function field

For either \(g=1\) or \(g=(S-c)/a\) with \(a\ne0\) rational and
\(c\) rational, consider
\[
              E_g:\ V^2=U^3+27(gS)^3 F,\qquad
              f=U+3gS\beta,\qquad N_{L/K}(f)=V^2.      \tag{3}
\]
If \(E_g(K)\) contains an affine point, then for **some** such
point \(f\) is not a square in \(L\). We prove this directly.

If \(f\) is a square, take its three conjugate square roots \(r_i\),
choosing the common sign so that their product is \(-V\). Put
\(p=\sum r_i\), \(q=\sum_{i<j}r_i r_j\), both rational over \(K\).
Then \(p^2-2q=3U\), \(q^2+2pV=3U^2\), and
\[
                         (U+q,-V-pq)
\]
lies on \(E_g\) and doubles to \((U,V)\), by substitution and the
tangent slope \(-p\). No affine point has ordinate zero, since
\(F\) is not a cube in \(K\).

No affine point admits arbitrarily many successive halvings.
Over complex constants adjoin \(W^6=27(gS)^3 F\), irreducible
by a simple zero of \(F\) away from \(gS=0\). The normalized point
\((U/W^2,V/W^3)\) lies on \(y^2=x^3+1\) and has nonconstant
abscissa. Indeed the deck transformation multiplying \(W\) by a
primitive sixth root forces both coordinates to vanish if they are
constant, an impossibility. The abscissa of a double is
\((x^4-8x)/(4(x^3+1))\), a rational map of degree four.
Thus the degree of the abscissa as a function on the same cover
would be divisible by \(4^k\) after \(k\) halvings, impossible for
unbounded \(k\). This proves the square-class test.

For a point as in (3), the divisor of \(f\) has even orders
everywhere except possibly over \(S=c\) for nonconstant \(g\).

* Away from \(0,\infty\), the zeros of \(F\), and any zero of \(g\),
  poles of \(U\) give even orders by the equation. Otherwise at
  most one of the three branches at a geometric fiber can vanish,
  since the values of \(3gS\beta\) are distinct. Its order is even
  by the norm.
* A zero of \(F\) has only one point above it, so the norm again
  forces even order. Over zero and infinity the three points form
  one Galois orbit, since \(\beta^3=n\) and
  \((\beta/S)^3=-1/4\) in the respective residues. Equal orders
  with even sum are even.
* The same orbit argument works at \(c\) unless \(F(c)=d^3\)
  with \(d\in\mathbb Q^\times\). In this last case the order at
  \(P=(c,d)\) is even, and the only possible odd orders are at
  both \(Q=(c,\omega d)\) and \(Q'=(c,\omega^2 d)\).

If \(\operatorname{div}(f)=2D\), the degree-zero class of \(D\)
is Galois invariant and killed by two. By the preceding calculation,
\(D\) is principal. Hence \(f=\lambda h^2\) with
\(h\in L\), \(\lambda\in\mathbb Q^\times\). For the descent of
\(h\), a function over the algebraic closure with divisor \(D\)
is unique up to constants. Expand it in the basis
\(1,\beta,\beta^2\) over \(\overline{\mathbb Q}(S)\), with
a common reduced monic polynomial denominator, and normalize one
nonzero numerator coefficient to 1. This forces Galois invariance.
Taking norms in \(f=\lambda h^2\) shows \(\lambda^3\) square in
\(K\), hence \(\lambda\) square in \(\mathbb Q\). In particular
\(E_1(K)\) contains only the origin.

## The possible odd fiber

Suppose some \(E_g(K)\) has an affine point. By the square-class
test and the divisor calculation we must have \(g=(S-c)/a\),
\(c\ne0\), and
\[
                    \operatorname{div}(f)=Q+Q'-2D
\]
for a rational degree-one divisor \(D\). Write \(D\sim R\) for
a rational point \(R=(r,w)\) on \(\mathcal C\). No point at
infinity is rational. Since \(P+2R\) is equivalent to the line
section \(P+Q+Q'\), the tangent at \(R\) has third point \(P\),
by uniqueness of a degree-one representative. In particular
\(w\ne0\), since \(w=0\) would give a vertical tangent with
third point of ordinate zero. Its equation is
\[
                      \ell=r^2 S+4w^2\beta-4n=0 .
\]
The divisor of \((S-c)/\ell\) is \(Q+Q'-2R\). As above it follows
that
\[
                      f=\lambda h^2(S-c)/\ell ,
                 \quad h\in L,\quad \lambda\in\mathbb Q^\times .
\]

At \(S=0\) the term \(3gS\beta\) has order one. If \(U\) vanished
there, the order of \(f\) would be one as well, since its leading
coefficient could not cancel the irrational residue of \(\beta\).
Therefore \(U\) dominates, and \(f\) has rational leading coefficient.
Using \(S\) as uniformizer in the last displayed identity shows
that \(\ell(0)\) is a rational multiple of a square in the residue
field. Write \(\delta=\beta(0)/w\) and
\[
                    A=n/w^3=1+2(r/(2w))^3 .
\]
Then \(\delta^3=A\) and \(\ell(0)=4w^3(\delta-A)\).
By (2) we must have \(A\in\{1/2,-1/2,2,-2\}\). None of
\((A-1)/2=-1/4,-3/4,1/2,-3/2\) is a rational cube.
This rules out the odd fiber, and completes the proof that
every \(E_g(K)\) in (3) has only the origin.

## Return to the three coordinates

If \(S=x+y\), \(h=x-y\), then \(3Sh^2=4(F-z^3)\).
Thus \((U,V)=(-3Sz,9S^2 h/2)\) is an affine point of \(E_1\).
For a linear polynomial \(S\) this contradicts \(E_1(K)=\{O\}\).
For a quadratic, translate the parameter to write \(S=c+a t^2\),
so \(t^2=g=(S-c)/a\). The sum of this point and its conjugate
under \(t\mapsto-t\) lies in \(E_1(K)\), hence is the origin.
It follows that \(z\in K\), \(h=t h_0\) with \(h_0\in K\).
But now \((-3gSz,9g^2S^2h_0/2)\) is an affine point of
\(E_g(K)\), the final contradiction.
