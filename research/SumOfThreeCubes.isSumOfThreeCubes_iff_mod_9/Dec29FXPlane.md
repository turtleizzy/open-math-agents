# An obstruction at one irrational place with a rational plane of gradients

Let \(F(X)=\sum_{j=1}^3 X_j^3,\ J(X)=(X_j^2)_j\). Suppose \(n\) is
an integer and \(T(q)\in\mathbb Z^3\) for every positive integer \(q\),
with
\[
 q\mid r\ \Longrightarrow\ T(r)\equiv T(q)\bmod q,\qquad
                        F(T(q))\equiv n\bmod q^2.
\]
The resulting local limits \(U_p\in\mathbb Z_p^3\) have \(F(U_p)=n\).
All real norms below are maximum norms.

**Theorem.** Suppose \(n\) is not a cube. If at even one prime \(p\)
the local limit \(U_p\) does not belong to \(\mathbb Q^3\) and its
three squared coordinates are linearly dependent over \(\mathbb Q\),
then
\[
             \limsup_{q\to\infty}
             \frac{|T(q)|}{(q/\log\log q)^{3/2}}>0.                    \tag{1}
\]
If the projective coordinates of \(J(U_p)\) are in a quadratic field
embedded in \(\mathbb Q_p\), one already has
\[
                  \limsup_{h\to\infty}
                          |T(p^h)|/p^{3h/2}>0.                          \tag{2}
\]

In particular the power in the [four-line construction](Dec29FXQuadrilateral.md)
is optimal even if the quadratic requirement is relaxed to a single
rational linear relation at a single irrational place. For arbitrary
irrational limits with independent squares, (1) remains open. Rational
local points, including the [common rational center](Dec29Seven.md),
are outside the hypothesis at that place.

## Reduction and scalar comparisons

Fix \(p\) as in the theorem and write \(U=U_p,\ J=J(U),\ T_h=T(p^h)\).
Use \(v=v_p\), extended to vectors by the minimum of the valuations
of their coordinates. Constants can depend on the fixed local point
and on \(p\).

First, a rational projective \(J\) gives a stronger bound. Indeed, write
\(J=\lambda g\) for a nonzero integral vector \(g\). Taylor expansion
gives \(v(g\cdot(T_h-U))\ge 2h-O(1)\). If
\(|T_h|=o(p^{2h})\), comparison at consecutive indices makes
\(g\cdot T_h\) eventually constant by integrality. Hence \(g\cdot U\)
is rational, and \(n=\lambda g\cdot U\ne0\) makes \(\lambda\) rational
as well. Each \(U_j^2\) is rational. If an automorphism of the resulting
multiquadratic field moves any component, the nonempty set of nonzero
coordinates whose signs change has vanishing cube sum. It must consist
of two coordinates, since \(n\ne0\). The remaining coordinate has
rational square and nonzero rational cube \(n\), so is rational,
contrary to \(n\) being a noncube. Otherwise \(U\) was rational.

Now suppose the squared coordinates span a two-dimensional vector space
over \(\mathbb Q\) in \(\mathbb Q_p\). There is a primitive integral
vector \(R\) with \(R\cdot J=0\). Put \(W=R^\perp\) over the rationals,
let \(E\) have columns an integral basis of \(W\cap\mathbb Z^3\), and
write
\[
 \pi(T)=E^t T,\qquad A_h=\pi(T_h),\qquad
        J=p^\sigma E\alpha,\quad \alpha\in\mathbb Z_p^2\ \text{primitive}.
\]
The basis can be completed to an integral unimodular basis, by
primitivity. In particular \(\sigma\ge0\). The projective slope of
\(\alpha\) is irrational. Define
\[
   L_h=\{s\in\mathbb Z^2:\det(s,\alpha)\in p^h\mathbb Z_p\},\qquad
                     \lambda_h=\min_{0\ne s\in L_h}|s|.
\]
It has index \(p^h\). For \(s\in L_h\) and \(p^h\mid r\), Taylor
expansion gives
\[
             v\big(s\cdot(\pi(T(r))-\pi(U))\big)
                              \ge 2h-\sigma-v(3).                        \tag{3}
\]
Indeed \(T(r)-U\) is divisible by \(p^h\), its pairing with \(3J\)
by \(p^{2h}\), and \(s\) is a multiple of \(\alpha\bmod p^h\).

Assume for now that \(|T_h|=o(p^{3h/2})\). For any fixed \(C\), (3)
gives, for all large \(h\),
\[
       s\in L_h,\ |s|\le C p^{h/2}
                   \ \Longrightarrow\ s\cdot A_h=s\cdot A_{h+1}.       \tag{4}
\]
The difference of the two integers has absolute value \(o(p^{2h})\).

Call \(h\) balanced when \(\lambda_h\ge c p^{h/2}\), for a fixed
\(c>0\) chosen with \(2c^2\sqrt p<1\). At a balanced index there
are two independent vectors of \(L_h\) of size \(O(p^{h/2})\) by
the product bound for successive minima. Thus (4) gives
\(A_h=A_{h+1}\).

There cannot be one fixed value of \(A_h\) at infinitely many indices.
Otherwise \(\pi(U)=\pi(T_*)\) for an integral \(T_*\), so
\(U=T_*+tR\). The polynomial \(F(T_*+zR)-n\) has a multiple root
at \(t\). If it is nonzero, its degree at most three makes \(t\)
rational, a contradiction. If it vanishes identically, \(T_*,R\)
span a totally isotropic plane for the diagonal form with coefficients
\(R_j\), since the three nonconstant coefficients vanish. The vectors
are independent since \(F(R)=0\) and \(F(T_*)=n\ne0\). A nondegenerate
form in dimension three cannot have such a plane, so a coordinate of
\(R\) vanishes. Then the other two are opposite, and the corresponding
two coordinates of \(T_*\) are opposite by \(J(R)\cdot T_*=0\).
This would make \(n\) a cube.

If the projective gradient is quadratic irrational, normalize
\(\alpha\) to have one coordinate 1, using a unit multiple. The
nonzero determinant of \(s\ne0\) with \(\alpha\), multiplied by a
fixed clearing factor, is an algebraic integer in a quadratic field.
For \(s\in L_h\) its nonzero norm is divisible by \(p^h\) and has
absolute value \(O(|s|^2)\). Therefore every index is balanced upon
decreasing \(c\). This proves (2).

## Short directions between balanced indices

At two consecutive unbalanced indices, shortest vectors must be
parallel. Otherwise their determinant would be a nonzero multiple of
\(p^h\) with size \(<2c^2p^{h+1/2}<p^h\). There are infinitely many
balanced indices. An infinite unbalanced tail would give one fixed
primitive direction \(s\) whose least multiple in \(L_h\) eventually
grows as \(p^h\), by irrationality.

Let \(a<b\) be consecutive balanced indices, \(b\ge a+2\). A single
primitive vector \(s\in\mathbb Z^2\), up to sign, supplies the shortest
directions in the intervening unbalanced interval. Write
\(\nu=v(\det(s,\alpha))\). The least positive multiple in \(L_h\) is
\(s_h=p^{\max(h-\nu,0)}s\). Comparing at \(a,a+1\) shows \(\nu>a\),
since otherwise the least multiple at \(a+1\) would have length at
least \(p\lambda_a\). Comparing at \(b-1,b\) similarly gives \(\nu<b\).
Thus
\[
       |s|\asymp p^{a/2},\qquad
       p^{b-\nu}|s|\asymp p^{b/2},\qquad
                    \nu=(a+b)/2+O(1).                                  \tag{5}
\]
The vectors \(s_h\) have size \(O(p^{h/2})\) throughout \([a,b]\).
By (4) there is a single integer \(k\) with
\[
    s\cdot A_h=k\quad(a\le h\le b),\qquad |k|\ll p^{2a},\qquad
                      v(k-s\cdot\pi(U))\ge b+\nu-O(1).                  \tag{6}
\]
For the last bound apply (3) at \(b\) with \(s_b=p^{b-\nu}s\).

We next show that **\(b\ll a\)**. Put \(w=Es\). It is primitive,
and for some \(\lambda\in\mathbb Q_p^\times\) with \(v(\lambda)=-\sigma\),
\[
     v(w-\lambda J)\ge\nu,\qquad
     v(k-\lambda n)\ge\nu-O(1),\qquad v(w\wedge J)=\nu+\sigma .          \tag{7}
\]
These follow by matching a unit coordinate of \(\alpha\), using (6)
and the unimodular completion of \(E\).

We have excluded projective degree at most two by (2) and the first
case. If two nonzero components of \(U\) have cancelling cubes, their
ratio is \(-1\) or the negative of a primitive cube root of unity.
In the latter case their square ratio generates a quadratic field
and the third square ratio belongs to this same field by the rational
linear dependence. In the former case, say \(U_1=-U_2\), the unique
relation gives \(w_1=w_2\), \(U_3^3=n\). Then
\(k^3-nw_3^3\) is a nonzero integer for large \(a\), since
\(w_3\ne0\) by (7). By (6) its valuation is at least \(b+\nu-O(1)\)
and its size \(O(p^{6a})\), proving the bound here.

In the remaining cases there is no nonempty vanishing subsum of the
nonzero cubes of \(U\). If one coordinate vanishes, \(R\) is the
corresponding coordinate vector up to sign and \(w\) vanishes there
too. If all coordinates are nonzero, then
\[
                            \sum_j R_j^2 U_j\ne0.                       \tag{8}
\]
Otherwise the projective point \(U\) lies on the rational conic
\(\sum R_j X_j^2=0\) and the line \(\sum R_j^2 X_j=0\). When all
\(R_j\ne0\) the conic is smooth, so the projective coordinates
have degree at most two. When exactly two coefficients are nonzero,
write \(R\) proportionally as \((1,r,0)\). Substitution gives
\(r^4+r=0\), hence \(r=-1,\ U_1=-U_2\), already treated.


Consider the homogeneous polynomial of degree 12
\[
  \Psi(w,k)=
     \prod_{\varepsilon\in\{\pm1\}^3/\{\pm1\}}
            \left(k^3-n\left(\sum_j\varepsilon_j\sqrt{w_j}^{\,3}\right)^2
            \right).
\]
It has integer coefficients in \(w,k\), since the product is invariant
under every sign change of the formal square roots. It vanishes at
\((\lambda J,\lambda n)\), as seen over an extension containing a
square root of \(\lambda\). By (7), \(v(\Psi(w,k))\ge\nu-O(1)\).
Since \(|\Psi(w,k)|\ll p^{24a}\), the desired bound follows unless
\(\Psi(w,k)=0\).

In this last case \(v(k)\) is fixed by (7) for large \(a\). Choose
\(V_j\in\mathbb Q_p\) with
\[
          V_j^2=nw_j/k,\qquad v(V_j-U_j)\ge\nu-O(1).
\]
For nonzero entries this follows from local inversion of the square
near \(U_j\), and at a zero use \(w_j=0\). A vanishing factor of
\(\Psi\) gives \(\sum\varepsilon_j V_j^3=\pm n\) for some signs.
For large \(a\), any equality of this type must already hold with
the corresponding signs at \(U\), by the finite set of possible signs.
The absence of a vanishing subsum implies \(F(V)=n\).
We have \(R\cdot J(V)=0\), \(w=(k/n)J(V)\), \(w\cdot V=k\).

Write \(D'=U-V\). By the last identity of (7) and the approximation
to \(U\), \(v(D')=\nu+O(1)\). We claim that
\[
                        v\left(\sum_j V_j(D'_j)^2\right)=2\nu+O(1).
                                                                         \tag{9}
\]
Indeed, along any sequence with \(\nu\to\infty\), the normalized
vectors \(p^{-\nu}D'\) lie in a compact subset of
\(\mathbb Q_p^3\) missing zero. At any limit \(Z\), the first-order
parts of \(F(V)=F(U)\) and \(R\cdot J(V)=R\cdot J(U)=0\) give
\[
                  \sum U_j^2 Z_j=0,\qquad \sum R_j U_j Z_j=0 .
\]
When all \(U_j\ne0\), use the nondegenerate diagonal form with
coefficients \(U_j\). The Gram matrix on \(U,R\) is diagonal with
entries \(n,\sum R_j^2U_j\), both nonzero by (8). Its orthogonal
complement is a nondegenerate line. Thus \(\sum U_j Z_j^2\ne0\).
If one coordinate vanishes, work only in the remaining two coordinates,
since \(D'\) vanishes in that coordinate as well. The complement of
\(U\) is again a nondegenerate line since its value on \(U\) is \(n\).
This proves (9) by compactness.

Finally,
\[
      w\cdot U-k=(k/n)J(V)\cdot D'
        =-\frac{k}{n}\left(\sum V_j(D'_j)^2+F(D')/3\right).
\]
Its valuation is \(2\nu+O(1)\), since \(v(F(D'))\ge3\nu-O(1)\).
By (6) this forces \(b\le\nu+O(1)\), so \(b-a=O(1)\) by (5).
The bound \(b\ll a\) is proved in all cases.

## Changes in the projection

A change means consecutive balanced indices \(a<b\) with
\(A_a\ne A_b\). There are infinitely many changes by the earlier
nonconstancy argument, and \(b\ge a+2\) for all sufficiently late
changes by (4). For consecutive changes \((a,b),(c,d)\) we have
\(b\le c\) and \(A_b=A_c\). We show that **\(c\ll b\)**.

First suppose there is cancellation \(U_1=-U_2\) as above. The common
projection in particular fixes the third coordinate of \(T_b,T_c\).
Thus \((T_b)_3^3-n\) is a nonzero integer of size \(O(p^{9b/2})\)
divisible by \(p^c\), which suffices.

Otherwise we construct a rational vector \(V\) of projective height
at most \(p^{O(b)}\) with \(v(V-U)\ge c-O(1)\). If one component
of \(U\) is zero, the projection fixes the other two components
of \(T_b,T_c\). Take \(V\) from \(T_b\) by zeroing the missing component.
In the all-nonzero case, \(T_c=T_b+tR\) with integral \(t\) by
primitivity and the common projection. Write
\[
             f(z)=F(T_b+zR)-n=L z^3+B z^2+C z+D_0 .
\]
The coefficients are integers of size \(p^{O(b)}\). We have
\(v(f(t)),v(f'(t))\ge c\) by the congruence of \(T_c\) to \(U\).
The valuation of \(f''(t)/2\) is fixed for large \(c\), by (8).
Define
\[
         t_0=\frac{9L D_0-BC}{2(B^2-3LC)} .
\]
Under translation \(z\mapsto z+t\) the denominator is invariant and the
quotient changes to \(t_0-t\). In the translated coefficients the
denominator has bounded valuation and the numerator has valuation at
least \(c\). Thus \(v(t_0-t)\ge c-O(1)\), and \(V=T_b+t_0R\) works.
This computation also applies when \(L=0\).

Clear denominators in \(J(V)\) and remove common factors to get a
primitive integer vector \(g\) with \(|g|\le p^{O(b)}\).
Its projective congruence to \(J\) has precision \(c-O(1)\), since
the minimum valuation of \(J(V)\) eventually equals that of \(J\).
The primitive vector \(w\) for the next change \((c,d)\) has size
\(\asymp p^{c/2}\) and is also parallel to \(J\) to precision
\(c-O(1)\), by (5) and (7). If \(c\) exceeds a sufficiently large
fixed multiple of \(b\), the minors of \(g,w\) have size
\(O(p^{c/2+O(b)})\) and are divisible by \(p^{c-O(1)}\), so vanish.
Primitivity would then give \(g=\pm w\), impossible by the same size
bounds. This proves \(c\ll b\). In particular the starting indices of
any three consecutive changes are comparable by fixed factors.

## The all-moduli argument

Suppose now, toward a contradiction, that
\[
                       |T(q)|=o((q/\log\log q)^{3/2}).
\]
This implies the prime-power assumption used above. For any fixed
\(K>0\), any large balanced \(h\) and every integer \(1\le m\le K\log h\),
the comparison in (4) also works between \(T_h\) and \(T(p^h m)\).
Indeed their norms times \(p^{h/2}\) are \(o(p^{2h})\) uniformly in
that range. Using both short independent vectors and then compatibility
at \(m\) gives
\[
                         A_h\equiv\pi(T(m))\bmod m.                     \tag{10}
\]

For a change \((a,b)\), (6) says that \(A_b-A_a\) is a nonzero integral
multiple of \((-s_2,s_1)\), since \(s\) is primitive. That multiplier
is divisible by \(p^a\) and by every \(m\le K\log a\), by (10).
Recall that the lcm of \(1,\ldots,N\) is at least \(2^{N-1}/N\)
for \(N\ge2\). Indeed each binomial coefficient in row \(N-1\) divides
this lcm, since the floor formula for each prime valuation contributes
at most one per prime power up to \(N-1\). Removing powers of \(p\)
loses at most a factor \(N\). It follows from (5) that
\[
      p^{3b/2}\gg |A_b-A_a|
                 \gg p^{3a/2}\frac{2^{\lfloor K\log a\rfloor}}
                                        {(1+K\log a)^2}.
\]
Since \(K\) is arbitrary, \((b-a)/\log a\to\infty\) along the changes.

At the index \(\nu\) of (5), use \(s\) itself in (3). For every
\(1\le m\le a^2\), comparison of \(T_\nu\) and \(T(p^\nu m)\)
now gives equality of their pairings with \(Es\), since
\[
        p^{a/2}(p^\nu a^2)^{3/2}=o(p^{2\nu}).
\]
Consequently the affine line \(s\cdot X=k\) attached to that change
satisfies
\[
                   s\cdot\pi(T(m))\equiv k\bmod m
                                \quad (1\le m\le a^2).                   \tag{11}
\]

Take three consecutive changes starting at \(a,c,e\), in order.
The determinant of their three rows \((s_1,s_2,-k)\) is divisible
by every \(m\le a^2\) by (11), since the last column is a linear
combination of the first two modulo \(m\). Its size is
\(p^{O(a+c+e)}=p^{O(a)}\) by (5), (6) and both comparison bounds.
The lcm estimate makes this determinant zero.

But adjacent line normals are independent. Their sizes have ratio
tending to infinity by (5) and the increasing gaps, and they are
primitive. The first two lines intersect at the starting projection
of the middle change, and the last two at its ending projection,
by (6) and constancy between changes. These are distinct. Thus
the three lines cannot be concurrent, contradicting the zero
determinant. This proves (1).


## Verification scope

Five local Lean files check finite parts of this proof.

* [PlaneScalar](Dec29FXPlaneScalar.lean) proves the scalar divisibility
  with the content and the factor of three retained, exact equality
  under an explicit size inequality, mixed-modulus transfer, and the
  primitive direction multiplier with its divisibility.
* [PlaneRadical](Dec29FXPlaneRadical.lean) gives the integer polynomial
  without radicals and proves its factorization on scaled squares, its
  vanishing at the true scalar and the alternative of four signed
  squares. It uses the [signed quartic](Dec29FXGeiserField.lean).
* [PlaneHessian](Dec29FXPlaneHessian.lean) checks the Gram identity
  and nonvanishing on the tangent line when the first component of
  the tangent is nonzero, with the other cases obtained by permutation.
  It also checks the two-coordinate identity, exceptional substitution
  and second-order contact identity.
* [PlaneRecover](Dec29FXPlaneRecover.lean) verifies the translated
  quotient identities for the cubic, the modular recovery and squared
  direction formulas, and the cubic restriction and derivative.
* [PlaneLines](Dec29FXPlaneLines.lean) proves that the modular
  incidence conditions and the explicit inequality
  \((N+1)|\det|<2^N\) force equality of the two intersections on
  the middle line. It uses Mathlib's binomial lcm bound.

These compiled individually with the listed imports and the printed
axiom dependencies among the three standard permitted axioms. The
valuation, compactness, geometry-of-numbers and growth arguments, the
assembly of the hypotheses and the two limsup assertions are on paper.
