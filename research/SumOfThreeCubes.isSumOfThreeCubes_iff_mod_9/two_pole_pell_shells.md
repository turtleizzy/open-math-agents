# Denominators and moving boundary points on two-pole curves

## A fixed target and a supplied curve

Let a nonconstant rational map from the projective line to the cubic surface
\(X_n:x^3+y^3+z^3=nD^3\) over the rationals have exactly two geometric
poles conjugate over a quadratic field. In coprime homogeneous integer
coordinates for the map, its denominator is \(F=cQ^m\), where \(Q\) is a
primitive irreducible binary quadratic form with integer coefficients,
\(m>0\), and \(c\) is a nonzero integer. Each of the three numerators
\(P_i\) has homogeneous degree \(2m\). At least one numerator is nonzero at
both poles. Let \(R\ne0\) be the homogeneous resultant of this numerator
and \(F\).

For any primitive integer parameter \((a,b)\), put
\(h=Q(a,b)\). The greatest common divisor \(j>0\) of the four evaluated
forms divides \(R\). The positive least common denominator \(d\) of the
three rational affine coordinates therefore obeys
\[
 j d=|c h^m|,\qquad j\mid R .
\]
The resultant assertion at arbitrary positive degree, covering both
projective coordinate charts, has a Lean proof using the homogeneous
Bézout identities from the adjugate of the Sylvester matrix.
[TwoPolePellShells.lean](TwoPolePellShells.lean)

Suppose \(n\) is a noncube. At a boundary image at least one of the three
ordinary coordinate pair sums is nonzero. Choose that pair sum as an affine
function on the parameter line. It has a pole of order \(m\) at each of the
two conjugates. At every zero, the remaining affine coordinate cubes to
\(n\), so the residue field contains \(\mathbf Q(\sqrt[3]{n})\) and has
degree divisible by three. The zero divisor has degree \(2m\), hence
\(3\mid m\). It follows that every positive least common denominator belongs
to one of the finitely many rational cube classes
\(\{|c|/j:j>0,\ j\mid R\}\). Outside primes dividing
\(2cR\operatorname{disc}(Q)\), every prime factor of this denominator splits
in the quadratic pole field, and its valuation is exactly \(m v_p(h)\).
Indeed any such prime dividing \(Q(a,b)\) gives a projective root of
\(Q\) by primitivity, so its discriminant is a square modulo that prime.
Every squarefree denominator divides \(|c R^3|\) by the checked integer
lemma. In particular no finite list of these parametrizations supplies
points of unbounded squarefree denominator at the prescribed noncube
target. On the image curve, exceptional rational singular points without
rational preimages form a finite set.

If the two branches on the image normalization have the same rational
boundary image, permute coordinates to put it at the flex
\((1:-1:0)\). The functions \(x,y\) have pole order \(m\), and \(z\)
has strictly smaller order \(l\). It is nonconstant unless a plane cubic
of positive genus admits a rational parametrization, since \(n\) is a
noncube. Put \(S=x+y\). If \(S\) were zero the target would be a cube.
If \(S\) were a nonzero constant, then
\[
 z^3+(3S/4)(x-y)^2=n-S^3/4.
\]
For a nonzero right side this curve has genus one. For a zero right side
it is a cusp with a single pole on its normalization. Neither case gives
the prescribed two branches. Thus \(S\) has pole order \(a>0\) at both.
The identity \(S(x^2-xy+y^2)=n-z^3\) gives \(a+2m=3l\), since the
leading term in the second factor is three times the square of that of
\(x\). The earlier zero-divisor argument gives \(3\mid a\). Since
\(0<a<m\) and \(3\mid m\), the degree of the image is \(2m\ge12\)
when the parametrization is birational. In particular this applies
when the pole field is real quadratic and the Fermat boundary has rank
zero there. All its torsion points are already rational: the difference
of a point and its conjugate descends to the twist
\(Y^2=X^3-432d^3\), which has trivial rational torsion for positive
nonsquare \(d\). [Mordell-curve torsion table, Proposition 1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/9BCC27AD0EA056233BFF224A5EEEDD7A/S0010437X98000153a.pdf#page=4)

The formula gives an effective decision for integrality on an arbitrary
supplied chart, without first specifying a unit orbit. The condition
\(|c h^m|\mid |R|\) gives an explicit finite list of signed nonzero integer
values \(h\). For each one, solve \(Q(a,b)=h\) in primitive integer pairs
up to integral automorphisms of determinant one. Within each orbit, test
the three congruences \(P_i(a,b)\equiv0\pmod {|c h^m|}\). The
automorphisms induce matrices in a finite group modulo this modulus. The
test is exact for every orbit. For an indefinite form every success gives
infinitely many distinct rational parameter pairs and hence infinitely
many distinct affine points. For a definite form there are finitely many
pairs. A method returning all primitive orbit representatives is
`qfbsolve(Q,h,1)`. [PARI/GP documentation](https://pari.math.u-bordeaux.fr/dochtml/html/Quadratic_number_fields_and_binary_quadratic_forms.html#qfbsolve)

One can also obtain a complete finite list for an indefinite form by
elementary enumeration. Write \(Q=Aa^2+Bab+Cb^2\),
\(\delta=B^2-4AC>0\), and choose any integer solution
\(T^2-\delta U^2=1\) with \(T,U>0\). The matrix with rows
\((T-BU,-2CU)\) and \((2AU,T+BU)\) preserves \(Q\) and primitivity.
It multiplies \(\xi=2Aa+(B+\sqrt\delta)b\) by
\(\epsilon=T+U\sqrt\delta\). Since \(N(\xi)=4Ah\), each orbit has
a representative with
\(\sqrt{|4Ah|/\epsilon}\le |\xi|\le\sqrt{|4Ah|\epsilon}\).
Thus \(\delta b^2\le |4Ah|\epsilon<2T|4Ah|\). Enumerate these
\(b\) and solve \((2Aa+Bb)^2=\delta b^2+4Ah\) for \(a\), keeping
primitive pairs. Duplicates have no effect on the congruence test.

## A varying target and its quadratic pole cover

Let \(t\) be an indeterminate. Suppose a nonconstant rational map from
\(\mathbf P^1_{\mathbf Q(t)}\) into \(X_t\) has exactly two conjugate
geometric poles, and let \(L/\mathbf Q(t)\) be their quadratic residue
field. Then \(L\) has transcendental elements giving a nonconstant point
of the fixed Fermat elliptic boundary \(E\). In particular \(L\) cannot be
a constant quadratic extension. If \(L\) is the function field of a
geometrically integral curve \(B\) over the rationals, there is a
nonconstant morphism \(B\to E\).

To see the necessity of moving boundary images, set \(t=s^3\) and divide
the three affine coordinates by \(s\). This gives a rational family
mapping to the fixed smooth surface \(X_1\). The two poles are still
conjugate over \(\mathbf Q(s)\) since its degree over \(\mathbf Q(t)\) is
three. Suppose their images on \(E\) were constant. The anticanonical
divisor \(E\) gives a nowhere-zero logarithmic two-form \(\Omega\) on
\((X_1,E)\). Work over a characteristic-zero extension of the base
function field splitting the two parameter points, and put them at
\(u=0,\infty\). The derivation in \(s\) extends to this field. The
coefficient of \(ds\) in the pulled-back two-form is a relative one-form
on the parameter line. It is regular off the two poles by properness of
the map from the smooth parameter curve. At either pole, take local
surface coordinates \(v,w\), with \(v=0\) an equation of \(E\). A local
expression for \(\Omega\) is a unit times \(dv/v\wedge dw\).
The pullback of \(v\) is a power of the parameter times a unit, and the
value of \(w\) at the pole is constant. The residue is therefore zero.
Thus the relative one-form is holomorphic on the entire projective line
and vanishes. The full pullback of \(\Omega\) is zero. In characteristic
zero this rules out a dominant rational map to \(X_1\). The whole family
has image a single geometrically integral rational curve \(C\) defined
over the rationals.

The action \(s\mapsto\zeta_3s\) shows that \(C\) is stable under the
group scheme \(\mu_3\) acting by simultaneous scaling of the three affine
coordinates. This action is free in the affine part of \(X_1\), so its
action on the geometric normalization of \(C\) is nontrivial. An
automorphism of order three on the projective line in characteristic zero
has two fixed points. Both must lie over \(E\). The surjection from the
parameter line to the normalization has only two poles, so these fixed
branches correspond bijectively to the two parameter poles. The branches
are therefore conjugate over \(\mathbf Q(s)\), hence are a nonsplit pair
over the rationals as well.

The normalization has a rational point. For instance specialize the
rational parameters at a smooth rational image, which is possible
because the image is dense in \(C\). On a projective line the subgroup
fixing each point of a nonsplit quadratic pair is the one-dimensional
nonsplit torus. Over the quadratic field its character lattice is
\(\mathbf Z\), with the nontrivial Galois action by negation.
An action of \(\mu_3\) fixing both points induces an equivariant map from
this lattice to the constant character group \(\mathbf Z/3\mathbf Z\).
Negation on the source forces the map to be zero. This contradicts the
nontrivial action and proves that the boundary images must move. The same
proof covers a map of degree greater than one onto its image.

For a geometrically integral \(B:v^2=D(t)\), the sum of its two conjugate
boundary images is in \(E(\mathbf Q(t))=E(\mathbf Q)\), which consists
of the three rational flexes. Translate by a rational half of the sum.
The resulting nonconstant map takes the covering involution to elliptic
negation. In the model \(Y^2=X^3-432\) we obtain rational functions with
\[
 R(t)^3-432=D(t)H(t)^2,\qquad R(t)\ \text{nonconstant}.
\]
Consequently a genus-zero quadratic pole cover can never work. A
genus-one cover must have Jacobian isogenous over the rationals to
\(E\). This is a restriction on families varying rationally with the
target. For an isolated target it leaves the existence and selection of a
suitable two-pole curve open. The logarithmic-form argument and these
geometric conclusions are written proofs.

Only finitely many rational target values have split poles, since the
nonconstant map from \(B\) to \(E\) is finite and \(E(\mathbf Q)\) is
finite. The integral target values for any fixed quadratic pole field
are effectively finite. Indeed take a squarefree polynomial
\(D(t)\in\mathbf Z[t]\) as square-class representative. Genus at least
one forces its degree to be at least three. If
\(\mathbf Q(\sqrt{D(n)})=\mathbf Q(\sqrt d)\) for an integer \(n\)
and fixed squarefree integer \(d\), then \(dD(n)\) is an integer square.
This hyperelliptic equation has an effective height bound.
[Bérczes, Evertse and Győry, Theorem 2.2](https://arxiv.org/abs/1301.7168)

More quantitatively the pole fields at the first \(N\) positive integers
in any chosen integer progression assume \(\gg N/\log N\) different
values. Replace \(D(t)\) by its composition with the affine progression.
Apart from finitely many primes, every prime splitting completely in its
splitting field gives a simple root. Chebotarev supplies \(\gg N/\log N\)
such primes \(p\) between \(N/4\) and \(N/2\). Choose a root representative
\(1\le r\le p\). At least one of \(r,r+p\) has
\(v_p(D)=1\) by Taylor expansion. Its pole-field discriminant is divisible
by \(p\). Each such discriminant is \(O_D(N^{\deg D})\) and can be
divisible by at most a bounded number of primes in this interval. This
proves the stated lower bound without any squarefree-values assumption.
