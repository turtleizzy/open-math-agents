# An affine marginal with irrational real shifts has relative entropy

Use the finite-place setup of [Orbits](Dec30SCritOrbits.md).
This paper proof uses [Returns](Dec30SCritReturns.md) and
[Linear](Dec30SCritLinear.md).

**Proposition.** Suppose \(\mu\) on one affine coordinate is
ergodic under the simultaneous actions of \(S\), with
\(|S|\ge2\). Its linear projection \(\lambda\) has positive
entropy for some \(T_p\). If the real row
\(v_\infty=y_\infty g_\infty^{-1}\) is irrational almost surely,
then for some \(s\in S\)
\[
                         h_\mu(T_s)>h_\lambda(T_s).               \tag{1}
\]
Here irrational means outside \(\mathbb Q^3\), a property
unchanged by rational affine changes of basis.

Suppose instead that all the entropy rates are equal. By
[the linear proposition](Dec30SCritLinear.md), the linear
projection is invariant under every local linear group
\(\mathrm{SL}_3(\mathbb Q_r)\), \(r\in S\), and the common
entropy at \(r\) is \(6\log r\). The zero relative rate gives
a conull Borel set meeting each pure translation orbit at \(r\)
at most once, by [Returns](Dec30SCritReturns.md).

## Upper and lower motions

By the argument following
[(4) of Orbits](Dec30SCritOrbits.md#transferring-a-zero-relative-rate-to-individual-coordinates)
we have
\[
                c_\mu(T_r^{-1},V_r)=h_\lambda(T_r)=6\log r.
\]
This is the logarithm of the full index for the compact upper
group. Thus \(\mu\) is invariant under \(V_r\), acting by pure
upper linear matrices at \(r\). This conclusion uses a second
prime in the balanced-generator identity of Orbits.

Fix an auxiliary \(p\ne r\) with positive entropy, available by
the common rates. Apply [the single affine return argument](Dec30SCritReturns.md#lifting-an-affine-subgroup-without-pure-translations)
at \(r\). Conditional on the field \(L_x\) supplied there,
almost every conditional probability is invariant under \(V_r\)
and \(\exp L_x\), and still gives full measure to the conull
Borel set above. We claim that every \((\beta,\gamma)\) in
this field has \(\gamma=0\).

For a nonzero element the column \(\beta\) is nonzero. Change
basis in the pair of coordinates to make it the first unit
column, writing the two entries of \(\gamma\) as \(c,d\)
in that basis. The conditional probability is now invariant
under the affine elements with
\[
   g=I+tE_{21},\quad y=(t^2 c/2,\,tc,\,td),
       \qquad\text{and}\qquad g=I+t E_{12},\quad y=0
                    \qquad(t\in\mathbb Q_r).
\]
The group they generate projects onto
\(\mathrm{SL}_2(\mathbb Q_r)\) in the upper left block, and
projects injectively, since a nontrivial pure translation
preserving this conditional probability would contradict the
conull-set property. Thus this group is the graph of a row
function \(f\) on that \(\mathrm{SL}_2\) with
\(f(AB)=f(A)B+f(B)\), using the embedding with last entry one.
Its last coordinate is an additive homomorphism, hence zero.
Indeed conjugation by a diagonal rescales the parameter of an
elementary group by a nontrivial square, and an additive
homomorphism unchanged under this scaling vanishes there.
The elementary groups generate. For the first two coordinates
\(f_0\), commutation with the central element \(-I_2\) gives
\[
                 2 f_0(A)=f_0(-I_2)(I_2-A).
\]
At \(A=I_2+tE_{21}\) the second entry on the right is zero.
Thus both \(c,d\) vanish, proving the claim.

The resulting linear \(\beta\)-subspace is invariant as a field
under all generators by equivariance, since they act scalarly
on this subspace. It is therefore fixed almost surely by
ergodicity. The original probability is invariant under a
nonzero pure lower root group and all the upper groups.
In an appropriate basis it has the pure linear
\(\mathrm{SL}_2(\mathbb Q_r)\) invariance in the first two
coordinates.

Use the modified generator described in
[Linear](Dec30SCritLinear.md#a-pair-with-nonzero-pairing).
Its linear diagonal at \(r\) is
\(\operatorname{diag}(r^{-1},r^{-1},r^2)\) and its translation
scaling before the diagonal is \(r^{-8}\). The modified action
commutes with the pure linear \(\mathrm{SL}_2\).
In almost all its joint ergodic components with the other
generators, \(T_p\) still has positive entropy, just as in
Linear. The conull-set property at \(r\) also persists. By
Returns the components are invariant under some nonzero space
of pure linear transformations in entries \(31,32\).
The projective-line argument of Linear gives the full space,
and commutators with the groups already obtained give every
linear elementary group. Thus \(\mu\) is invariant under
\(\mathrm{SL}_3(\mathbb Q_r)\) acting purely linearly.
This applies at every finite place in \(S\).

## A Fourier argument on the affine fibers

We show that this much invariance at the finite places, together
with the original actions and irrational real shifts, forces
Haar probability on the translation fibers. We spell out this
step to avoid a classification theorem for actions on the torus.

Write \(G_\infty=\mathrm{SL}_3(\mathbb R)\),
\(G_f=\prod_{s\in S}\mathrm{SL}_3(\mathbb Q_s)\),
\(\Gamma=\mathrm{SL}_3(R)\) and
\[
     \mathcal T=\left(\mathbb R^3\times
                         \prod_{s\in S}\mathbb Q_s^3\right)/R^3
\]
with diagonal \(R^3\). This is a compact abelian group, since
one may first make the finite components integral by CRT, then
reduce the real row modulo \(\mathbb Z^3\). In coordinates
\(v_j=y_j g_j^{-1}\), the affine space is the quotient of
\(G_\infty\times G_f\times\mathcal T\) by
\[
      (g_\infty,g_f,v)\longmapsto
              (A g_\infty,A g_f,v A^{-1})\qquad(A\in\Gamma).
\]
The pure right linear actions at finite places leave \(v\)
unchanged. Combining these with the original generators
gives invariance under \(v\mapsto s^{-4}v\) for each \(s\in S\)
with the linear data fixed.

Lift the probability by summing over the discrete \(\Gamma\)
fibers. The lift is a Radon measure, by proper discontinuity on
the linear variables. It is invariant under right \(G_f\), so
it is a product with Haar measure on \(G_f\), by applying Haar
uniqueness to tests in the other two variables. The finite
linear groups are unimodular since their generating elementary
matrices each lie in a compact subgroup. Its remaining
factor on \(G_\infty\times\mathcal T\) is invariant under the
displayed \(\Gamma\)-action and the scalings. The real group
marginal is Haar up to an overall constant, since \(\Gamma\)
is dense in \(G_\infty\) by the elementary groups and density
of \(R\) in \(\mathbb R\). Disintegrate the remaining factor
as \(dg\,\eta_g(dv)\) using this Haar measure.

For \(w\in R^3\) a column, the character and its conditional
coefficient are
\[
 \chi_w(v)=\exp\left(2\pi i
       \left(v_\infty w-\sum_{s\in S}\{v_s w\}_s\right)\right),
                 \qquad F_w(g)=\int\chi_w(v)\,d\eta_g(v).
\]
Here \(\{b\}_s\) is the class of \(b\) modulo \(\mathbb Z_s\)
written in \(\mathbb Z[1/s]/\mathbb Z\).
The formula is unchanged by the diagonal \(R^3\), by the
partial fraction decomposition of rational numbers in \(R\).
We have
\[
        F_w(A g)=F_{A^{-1}w}(g),\qquad
        F_{s^4 w}(g)=F_w(g)                                    \tag{2}
\]
almost everywhere, simultaneously for this countable family.

For a positive integer \(d\) the function \(F_{d e_1}\) is
left invariant under the stabilizer of the first column \(e_1\)
in \(\Gamma\). This stabilizer is dense in its real counterpart
by the elementary generators in the last two coordinates and
the upper row. By continuity of translations in \(L^1_{\rm loc}\),
\(F_{d e_1}\) is invariant modulo null sets under the full
real stabilizer. Thus for some bounded measurable function
\(\phi_d\) on \(\mathbb R^3\setminus\{0\}\),
\[
                    F_{d e_1}(g)=\phi_d(g^{-1}e_1)
                             \quad\text{almost everywhere}.
\]
For example take local sections of \(g\mapsto g^{-1}e_1\)
and use Fubini in the corresponding product charts with the
stabilizer. Haar measure there is equivalent to the product
with Lebesgue measure on the column variable, by smooth local
coordinates. Invariance makes the function constant almost
everywhere along almost every fiber.

For every primitive integral column \(z\), (2) now gives
\[
                       F_{d z}(g)=\phi_d(g^{-1}z) .                \tag{3}
\]
Indeed take \(A^{-1}e_1=z\) with \(A\in\mathrm{SL}_3(\mathbb Z)\).
Using \(A^{-1}e_1=s^4e_1\) with \(A\in\Gamma\) gives
\(\phi_d(s^4 x)=\phi_d(x)\) for almost every \(x\).
Two distinct primes give a dense subgroup of positive dilations,
by irrationality of the ratio of their logarithms. Again by
continuity in local \(L^1\), \(\phi_d\) is invariant modulo null
sets for each fixed positive dilation.

Take \(a\) continuous with compact support away from zero
on \(\mathbb R^3\). As integers \(H\to\infty\),
\[
        H^{-3}\sum_{z\ {\rm primitive}} a(z/H)F_{dz}(g)\to0
                                        \quad\text{for a.e. }g.   \tag{4}
\]
To see this, choose representatives for \(v\) with integral
finite rows. The corresponding character for integral \(dz\)
then uses only \(d v_\infty z\), with \(v_\infty\) irrational
almost surely. The normalized sum over primitive columns
vanishes for each such \(v_\infty\). Use Möbius inversion, for
each fixed divisor the ordinary geometric sum in an irrational
coordinate and approximation of \(a\) by step functions on boxes.
The absolute tail over divisors \(j>J\) is
\(O_a(\sum_{j>J}j^{-3})\), by counting multiples of \(j\)
in the support and omitting zero. This proves (4) by dominated
convergence.

On the other hand, in (3) we can replace \(g^{-1}z\) by
\(g^{-1}z/H\), simultaneously for all these integers \(H\).
Multiply (4) by an arbitrary continuous compactly supported
function \(b(g)\) and integrate. The function
\[
        x\longmapsto a(x)\int b(g)\phi_d(g^{-1}x)\,dg
\]
is continuous with compact support away from zero. Indeed
near a fixed nonzero \(x_0\) write \(x=C_x x_0\) with
\(C_x\to I\) in \(G_\infty\), and translate \(b\).
The primitive Riemann sums tend to the integral of this function
times \(1/\zeta(3)>0\) by the same Möbius inversion.
Therefore the integral is zero for every \(a,b\). This gives
\(\phi_d(g^{-1}x)=0\) for almost all \((g,x)\), so \(\phi_d=0\)
almost everywhere. Equations (2)–(3) and clearing denominators
by fourth powers of \(S\)-units give \(F_w=0\) for every nonzero
\(w\in R^3\).

The characters used separate points. After making the finite
rows integral, integral columns detect the real row modulo
\(\mathbb Z^3\). If that row is zero, columns with a denominator
a power of one prime detect any nonzero component at that prime.
Thus by uniform approximation by characters the conditional
law \(\eta_g\) is Haar. In particular the original probability
is invariant under every pure translation at a finite place,
since in these coordinates such translations are additions
depending only on the linear data. This contradicts the conull-set
property and proves (1).
