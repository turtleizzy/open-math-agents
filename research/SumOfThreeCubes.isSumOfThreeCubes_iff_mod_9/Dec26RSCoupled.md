# Two norm representations separated by large rotation denominators

Use the [rotating conic](Dec26RSRotation.md) and the
[quartic and elliptic curve](Dec26RSCover.md). Here \(n\) is a fixed
admissible integer noncube, \(E=\mathbb Q(J)\) with \(J^2=-3\), and
\(M\ge1\) is fixed. For \(C=((x+y)+J(x-y))/2\) write
\(Q=C\bar C=x^2-xy+y^2\). An integral \(C\) means
\(C\in\mathcal O_E=\mathbb Z[(1+J)/2]\), or equivalently \(x,y\)
integral. For a rational norm-one angle \(\tau\) write \(d(\tau)\)
for the least positive integer making \(d(\tau)\tau\) integral.

**Theorem.** For infinitely many integers \(m\ne0\), there are
infinitely many integral \(z\) each admitting two integral Eisenstein
numbers \(C_1,C_2\) with
\[
        Q=C_1\bar C_1=C_2\bar C_2=(n-z^3)/m,\qquad
        \operatorname{Tr} C_1\equiv\operatorname{Tr} C_2
                                      \equiv m\bmod M.
\]
The two traces are distinct. The integers
\[
             d_1=d(C_2/C_1),\qquad d_2=d(C_2/\bar C_1)
\]
satisfy
\[
          d_1,d_2\asymp |z|^{3/2},\qquad
          \gcd(d_1,d_2)=O(1),\qquad
          d_i\mid Q .
\]
All primes of either \(d_i\) are \(1\bmod3\) and \(n\) is a cube
modulo each of them. Moreover
\[
             E_z:\quad Y^2=X^3-27nzX-27n(n+z^3)
\]
has two independent rational points whose sum and difference have
bounded denominators. The constants may depend on the selected
family at \(m\). The \(z\)'s are produced by one Pell recurrence
at each \(m\).

In particular the two norm representations cannot be obtained
from one another, even up to conjugation, by angles from a fixed
finite list. The congruence for the traces does not make either
trace equal to \(m\). This is a paper proof. The example at the end
includes [Lean identities](Dec26RSCover.lean) for both norms and
the integral points on \(E_z\).

## 1. Choosing the two branches

Start with an integral specialization of
[the rotating conic](Dec26RSRotation.md) at the prescribed modulus.
We may assume \(D_0=n-z_0^3\) has valuation one at an auxiliary
prime \(p>3,\ p\nmid n\). In fact at the prime of §3 there the
local choice was \(u=0,\ z=\eta,\ \eta^3=n\), with the conic
input \(T\) a unit. Since \(dz/dT=-3T/(2P)\) is a unit, we may
vary \(T\) by a multiple of \(p\) while preserving the required
divisibility of the initial Eisenstein number by the chosen prime
above \(p\). Take \(z-\eta\) of valuation exactly one, then use this
same open condition in the final approximation. If that construction
scaled by a removed cube factor, take \(p\) outside it as stipulated
there. The input \(T\) is nonzero. There are infinitely many distinct
choices of \(m\).

Write \(P_i=n-u_i^3,\ c_i=-(u_i^4+8nu_i)/(4P_i)\), and
\(F_i=u_i^6-20nu_i^3-8n^2\). Our first branch has parameters
\(u_1,T_{10}\), with
\[
    T_{10}^2=\frac43P_1(c_1-z_0).
\]
By [the quartic criterion](Dec26RSCover.md), the point of \(E_{z_0}\)
coming from these data has class \(\delta_{z_0}\). This is not a
square in \(K=\mathbb Q(\sqrt[3]n)\). Indeed \(p\) splits completely
in \(K\) by its choice in the construction. At either of the two
primes not satisfying \(\theta=z_0\bmod p\) in the corresponding
residue map, \(\delta_{z_0}=D_0/(\theta-z_0)\) has valuation one.

Thus the point is not a rational double. To see the necessary square
test directly, evaluate the tangent line used in doubling at the
root \(3r_{z_0}\) of the Weierstrass cubic. Its squared ordinate is
the product of two equal abscissa differences and the third difference.
As there is no rational two-torsion, neither of the two equal factors
vanishes. There is consequently no torsion either for our point, since
any rational torsion would have odd order.

The smooth quartic at \(z_0\) therefore has infinitely many rational
points arbitrarily close at the real place to \((u_1,T_{10})\).
For clarity, take that point as origin. The involution \(T\mapsto-T\)
gives a second point whose image under (2) of the quartic note is
the negative of the first image. Subtracting the first image makes
the morphism a homomorphism of elliptic curves. The second point
therefore has infinite order. Use differences of a convergent
subsequence of its multiples in the compact real group.

Choose one new point \((u_2,T_{20})\) with
\[
      T_{20}\ne0,\qquad c_2\ne c_1,\qquad P_2/P_1>0
                      \text{ and not a rational square}.
\]
For the last condition consider the cover defined by
\(v^2=(n-u^3)/P_1\) of that smooth quartic. It is branched at the
six points above \(u^3=n\) and at the two points at infinity.
Indeed there are no common roots with the quartic polynomial \(W\),
since \(W=-9nu\) when \(u^3=n\), and the cubic has poles of order
three at the two infinities. The cover is geometrically connected
and its normalization has genus five by Riemann–Hurwitz.
[Faltings, Satz 7](https://math.uchicago.edu/~drinfeld/Deligne%27s_conjecture_Manin_conf/Faltings_argument/Faltings.pdf#page=17)
makes the square exceptions finite. The other exclusions besides the
open sign condition are finite already on the quartic.

## 2. A Pell recurrence

Use the smooth conic
\[
           z=c_1-\frac{3T_1^2}{4P_1}
            =c_2-\frac{3T_2^2}{4P_2}.                            \tag{1}
\]
This is a Pell equation, since
\(T_2^2-(P_2/P_1)T_1^2=4P_2(c_2-c_1)/3\ne0\).
Starting at \((T_{10},T_{20})\), multiply the corresponding quadratic
number by powers of a positive norm-one unit greater than one in the
real quadratic field. There is an infinite subsequence retaining
integrality of \(z\) and the following additional conditions.

Put
\[
 C_i^*=\frac{3u_i^2z-u_i^3-2n+JT_i(u_i-z)}2,\qquad
 C_i=\lambda_i C_i^* .
\]
Then \(N C_i^*=P_i(n-z^3)\) by the conic identity. Choose
\(\lambda_1\in E\) from the initial rotated construction, so
\(N\lambda_1=1/(P_1m)\). Choose \(\lambda_2\in E\) making \(C_2=C_1\)
at the seed. This gives \(N\lambda_2=1/(P_2m)\), without needing
\(P_2m\) to be a rational square. Preserve integrality of \(C_i\)
and congruence to their seed values modulo \(M\mathcal O_E\).
All these conditions persist by taking a single positive power of
the unit as generator. Indeed clear denominators of the quadratic
number and of the finitely many polynomial formulas in its two
rational coordinates in an integral basis. Then take the unit
congruent to one modulo a sufficiently large multiple of these
denominators and \(M\), using finiteness and invertibility modulo
that integer. The resulting \(z\)'s have unbounded magnitude since
the norm is nonzero and the chosen power is expanding at one embedding.

The extra rotations indexed by subsets in the original construction
can also be retained on both branches by the same procedure. In
particular one can require any prescribed finite number on each
branch. Two distinct fixed angles on one branch give different
traces except at finitely many points, since the direction
\(C_i^*/\bar C_i^*\) is nonconstant. The next step proves separation
across branches.

## 3. Sizes of the angle denominators

Parametrize the smooth conic (1) using its rational seed. In
homogeneous parameters \([a:b]\), let
\([T_1:T_2:1]=[U_1:U_2:H]\) with three rational binary quadratics
having no common projective zero. Here the equality uses the
projective completion on the left. Scale the quadratics to integral
coefficients. For primitive integers \(a,b\) giving the Pell orbit,
put \(B=\max\{|a|,|b|\}\).

The values of \(H\) on this orbit are bounded. Indeed both \(T_i\)
have fixed bounded denominators, so \(H\) divides a fixed multiple
of each \(U_i\). The common gcd of all three forms on primitive
inputs is bounded. We use here and below the elementary homogeneous
resultant bound. For forms with no simultaneous projective zero,
Bézout identities on the two affine charts give fixed nonzero multiples
of pure powers of both parameters in the ideal of the forms after
clearing denominators. The same argument works over \(\mathcal O_E\)
with the common ideal in place of the gcd.

On the real unit parameter square boundary, near \(H=0\), each \(U_i\)
is bounded away from zero by (1) and the absence of common zeros.
Thus \(|T_i|\asymp B^2,\ |z|\asymp B^4\) for all sufficiently large
parameters in our sequence. The two forms \(H^3C_i\) have degree six
over \(E\). Each is nonzero wherever \(H=0\), by its leading term
from \(T_i z\). On the conic, their possible zeros are above
\(z^3=n\). Each such value of \(z\) has four preimages, the independent
sign choices of \(T_1,T_2\), all nonzero since \(c_i\) are rational.
All twelve points are simple zeros of the pulled-back \(n-z^3\).
Indeed (1) is unramified at each such point. For each \(i\) exactly
one sign of \(T_i\) makes \(C_i\) zero. The two signs interchange
the two conjugate factors of \(N C_i^*\), and they cannot both give
zero because \(T_i(u_i-z)\ne0\). Therefore \(H^3C_1,H^3C_2\)
have exactly three common roots, one over each cube root of \(n\).
The same holds for \(H^3\bar C_1,H^3C_2\).

After cancelling the common cubic, either quotient is represented
by a pair of coprime homogeneous cubics over \(E\). Clear their
coefficients to \(\mathcal O_E\). At primitive parameter values the
common ideal is bounded by the resultant argument. The denominator
cubic has absolute value \(\asymp B^3\), since the parameters normalized
to the unit square approach the zero set of \(H\), where the original
degree-six form never vanishes. The norm of the reduced denominator
ideal is thus \(\asymp B^6\). For a norm-one quotient in \(E\),
valuations at conjugate primes are opposite, so only split primes
occur and this ideal norm equals the least **rational integer**
denominator. This proves \(d_i\asymp |z|^{3/2}\).

Both \(d_i\) divide \(Q\) by multiplying the quotient by \(Q\).
Their common divisor is bounded. At a split prime, write \(h=v_p(Q)\),
and let \(e,f\) be the valuations at one of its primes of \(C_1,C_2\).
The denominator exponents are \(|e-f|,\ |h-e-f|\).
Both \(\min(e,h-e)\) and \(\min(f,h-f)\) are bounded in divisibility
by a fixed integer. Indeed \(H^3 C_i,H^3\bar C_i\) have no common
projective zero and \(H\) is integral. Applying the resultant bound
after clearing coefficients proves this assertion. Hence the minimum
of the two denominator exponents is bounded in the same sense.
The claim on cube residues follows from \(d_i\mid Q\).
Equal traces would force \(C_2=C_1\) or \(C_2=\bar C_1\), contradicting
the growing denominators. The argument is unchanged after any of
the additional fixed rotations, since these only scale the forms by
nonzero constants.

## 4. Independent points and the cancellation on the secant

On (1) put
\[
 X_i=3(n-c_i z^2)/(c_i-z),\qquad Y_i=(n-z^3)F_i/T_i^3 .
\]
These are points \(P_i^*\) of \(E_z\) by
[the quartic map](Dec26RSCover.md). At the seed both have nontrivial
class \(\delta_{z_0}\), so both are nontorsion. Thus they are
nontorsion as sections over the conic as well. Each involution
\(T_i\mapsto-T_i\) negates its own section and fixes the other,
proving independence over the function field. The curve is
nonisotrivial since its \(j\)-invariant is
\(-6912nz^3/(n-z^3)^2\). Thus its constant trace is zero.
[Silverman's specialization theorem, Corollary 9.6](https://swc-math.github.io/aws/2024/2024SilvermanNotes.pdf#page=61)
gives independence at all but finitely many rational points of the
conic.

The cancellation in the sum and difference can be read off over
\(K=\mathbb Q(\theta)\). Write \(L_i=u_i^2-2u_i\theta-2\theta^2\).
For the sum, the ordinate above \(3r_z\) on the secant is
\[
 \frac{(X_1-3r_z)Y_2-(X_2-3r_z)Y_1}{X_1-X_2}.
\]
Its square equals
\((X_1-3r_z)(X_2-3r_z)(X_3-3r_z)\), where \(X_3\) is the
abscissa of the sum. Use
\[
 X_i-3r_z=\delta_z L_i^2/T_i^2,\qquad
 X_1-X_2=\frac{3(c_2-c_1)(n-z^3)}{(c_1-z)(c_2-z)} .
\]
Consequently \(X_3-3r_z=w^2\), with
\[
 w=\frac{3}{16P_1P_2(c_2-c_1)}
     \left(F_2\frac{L_1}{L_2} T_1-F_1\frac{L_2}{L_1} T_2\right).
\]
This is linear in the two Pell coordinates, with constant denominators.
It gives \(X_3\) by the constant coefficient of \(w^2\) and the
ordinate up to sign by \(Nw\). For the difference change the sign
of \(T_2\). This proves the asserted denominator bound.

## 5. An integral example

Take \(n=108,\ m=36\) and let \(a^2-3b^2=1\). Put
\[
   z=-9b^2,\quad (u_1,T_1)=(-6,36a),\qquad (u_2,T_2)=(0,-36b).
\]
For \(C_i=(R_i+JV_i)/2\), take
\[
 \begin{aligned}
    43R_1&=99b^2+72a(3b^2-2),&
    43V_1&=216b^2-11a(3b^2-2),\\
       R_2&=9b^3,&V_2&=-2 .
 \end{aligned}
\]
These have \(36(R_i^2+3V_i^2)=4(108-z^3)\).
At \((a,b)=(7,4)\) both give the pair \((287,289)\) and both sums
are \(36\bmod54\). Preserve the input residues modulo
\(2\cdot43\cdot54\) by Pell powers. The prime 43 divides the
initial \(108-z^3\) exactly once and meets the nonsquare argument.
In this example the two secant points are **integral**, with
coordinates up to ordinate signs
\[
 X=108(6b^2+1-3ab),\qquad
 Y=-486(45b^3+12b-2a(12b^2+1)),
\]
using \(b\) and \(-b\) respectively. These follow by substitution
in the addition formulas and have independent classes in the
Mordell–Weil group over \(\mathbb Q\) for all but finitely many
parameters, by §4.

A separate [quadric construction](Dec26RSIntegralPell.md)
gets independent integral points on a companion curve at every
admissible fixed level with a locally soluble pair of cubes.
