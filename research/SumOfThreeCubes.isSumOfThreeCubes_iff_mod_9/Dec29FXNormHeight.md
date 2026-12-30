# Shorter balanced norm rows at every modulus

Use \(E=\mathbf Q(\omega)\), \(\omega^2+\omega+1=0\),
\(I=\mathbf Z[\omega]\), \(L=E(\theta)\), \(\theta^3=n\),
\(N=N_{L/E}\), \(Q(X)=X\bar X\), \(F(x+\omega y)=x+y\).
Fix a signed noncube integer \(n\not\equiv4,5\bmod9\) and
\(\xi\in\mathbf C^\times\), with one complex embedding of \(E\) fixed.

**Theorem.** For every \(\gamma>474/7\) and every positive integer
\(m\), there are integers \(x,y,z,h\), with \(X=x+\omega y\), satisfying
\[
 \begin{gathered}
       n=z^3+h Q(X),\qquad h\equiv F(X)\pmod m,\qquad
                  X/(1-\omega)\in NL^\times,\\
       |z|\asymp m^\gamma,\qquad X/z=-\xi+O(1/m),\qquad
                       h/z=-1/|\xi|^2+O(1/m),\\
                  \gcd(x,y)+\gcd(h,Q(X))\ll1.
 \end{gathered}
\]
One may retain the additional conclusions of
[Switch](Dec29AGISwitch.md) on the prime factors of \(n-z^3\),
local integral pairs, common prescribed root number, and prescribed
valuation two at a fixed finite set of sufficiently large
\(p\equiv23\bmod24\). Constants here may depend on these choices,
\(n,\xi,\gamma\).

More precisely, with \(R_m=\operatorname{rad}(m)\), the scale
\(m^\gamma\) can be replaced by any scale at least
\[
 m^{6+\epsilon}
 \max\{m^{432/11}R_m^{216/11},\ m^{216/7}R_m^{216/7}\}                 \tag{1}
\]
for fixed \(\epsilon>0\). On a fixed finite set of primes the
exponent \(474/7\) therefore drops to \(498/11\).

The [original theorem](Dec29AGIPencil.md) gives exponent 294,
with the additional arithmetic conclusions and exponents above 150
obtained in [Switch](Dec29AGISwitch.md). The reductions below use
the same polynomial construction and local inputs. The first change
is to choose one coordinate in a short interval and solve for the
polynomial parameter modulo each prime of \(m\). That step costs the
square root of the radical. The second change uses a double root to
reduce the cost of the simultaneous real approximation.

At \(Q(\xi)F(\xi)=1\), for example \(\xi=1\), one obtains an
integer defect \(h-F(X)\) divisible by \(m\) and of size
\(O(|z|/m)\). Its vanishing would give the three-cubes identity
at \(n\). The estimate is insufficient to force this.

## 1. Input and exceptional places

Write \(H,Z,W,\Delta\) for the polynomials and scalar of
[the norm pencil, Section 1](Dec29AGIPencil.md#1-polynomial-construction),
in the variable \(l\), with the choice of rational parameter from
[Switch](Dec29AGISwitch.md#simultaneous-parameter-choice). We use
\[
 Z^3-HQ(W)=n\Delta^3,\qquad W\in NL^\times,
\]
with the norm assertion at rational \(l\). All three polynomials
have degree six with the same leading coefficient, and the products
\(HQ(W)\) are squarefree. We will also use linear independence of
\(H,W,\bar W\) over \(\overline{\mathbf Q}\). In the notation
\(W=U+JV\), \(J=1+2\omega\), this follows from parity of \(H,U\),
oddness of \(V\ne0\), and
\[
          [l^4](U-H)=18T^3(1+T)^3\ne0,\qquad T=nt^3.
\]
Choose the fixed finite exceptional set \(S\) as in Switch, enlarged
to include all primes of bad reduction for the preceding assertions
and all primes below a sufficiently large absolute bound. We retain
the local choices and valuation conditions there.

Choose \(p_0,\pi,r_0\) as in
[the norm pencil, Section 5](Dec29AGIPencil.md#5-balancing-the-scale).
Thus \(p_0\notin S\) splits completely in \(L\),
\(Q(\pi)=p_0\), and at \(r_0\in\mathbf Z_{p_0}\) the component
of \(W\) corresponding to \(\pi\) has a simple zero. The other
component and \(H\) are units. For a large positive multiple \(k\)
of six set
\[
 B=p_0^{k/6},\qquad
 \eta=(1-\omega)NY/\pi^k,\qquad
 z=Z(l)/\Delta,\quad X=-\eta W(l),\quad h=-H(l)/(\Delta^3 Q(\eta)).
                                                                    \tag{2}
\]
Then \(h=F(X)\) at a local point is equivalent to
\[
 G(l,\eta)= H(l)-\Delta^3 Q(\eta) F(\eta W(l))=0.                    \tag{3}
\]
At each \(p\in S\), the input gives a choice of \(l_p\) and
\(Y_p\in L_p^\times\) solving (3) with \(\eta=(1-\omega)NY_p\),
making the outputs integral and \(HQ(W)\ne0\).

We can require \(G_l(l_p,\eta)\ne0\) at every such place. First
perturb \(l_p\), preserving (3) by a scalar change in \(\eta\)
near one, so that \(HW'-H'W\ne0\). This avoids finitely many
parameters. The scalar change exists since the right-hand product
in (3) is homogeneous of degree three in \(\eta\), nonzero there,
and cubing is locally open on units in characteristic zero. For
fixed \(l_p\) the same homogeneity gives a smooth one-dimensional
local family of \(\eta\)'s. On it \(G_l=0\) is the single linear
condition \(F(\eta(H W'-H'W))=0\). It is nontrivial also in the
split algebra, since \(F\) is nonzero on both coordinate lines
of that algebra. A line through zero meets the nonzero cubic
level in finitely many points. Thus one may avoid this condition.
All the small changes of \(\eta\) lift to \(Y_p\) since the
norm on elements from \(E_p^\times\subset L_p^\times\) is cubing.
The extra conditions at these places are open.

The local implicit function theorem now permits **fixed precision**
for \(Y/\pi^{k/3}\) near \(Y_p\), with \(l_p\) adjusted accordingly.
The adjustment retains the chosen open conditions. To make (2)
integral with \(h\equiv F(X)\bmod p^{v_p(m)}\), it suffices to impose
the adjusted \(l_p\) modulo \(p^{v_p(m)+O(1)}\). All constants
are independent of \(k,m\), by shrinking the fixed neighborhoods.

At \(p_0\) require only that \(Y\) be a unit in each component.
Write \(l=r_0+p_0^k u\). Modulo \(p_0\), \(h\) is zero and \(F(X)\)
is an affine linear function of \(u\) with nonzero slope and nonzero
constant term. Indeed one component of \(W/\pi^k\) is a nonzero
multiple of \(u\), the other a nonzero constant. All coefficients
of the functions of \(u\) are integral. Hensel lifting gives a unit
\(u\) solving \(h=F(X)\) exactly at \(p_0\). It suffices to impose
the corresponding \(l\) modulo \(p_0^{k+v_{p_0}(m)+1}\).

Clear a fixed denominator \(d\) on \(Y\), supported on \(S\).
In the basis \(1,\theta,\theta^2\) over \(I\) write
\[
       dY=A+\theta b+\theta^2 C,\qquad b=s+\omega v .                \tag{4}
\]
The conditions on \(Y\) above are met by specifying a residue
class for each of the six integer coordinates modulo a **fixed**
integer \(M_0\) supported on \(S\cup\{p_0\}\). The classes may
depend on \(k\).

## 2. A family of plane curves modulo the other primes

Put \(M=\prod_{p\mid m,\ p\notin S\cup\{p_0\}}p\). For each \(p\mid M\)
we will forbid a single polynomial equation of bounded degree in the
first five coordinates (the two of \(A\), the two of \(C\), and \(v\)).
For any remaining choice (3), as a polynomial equation in \(s,l\),
is absolutely irreducible of degree at most 15.

To see this work over \(\overline{\mathbf F}_p\). Under the two
embeddings of \(E\) let the components of \(N(dY)\) be
\[
 P_j(s)= A_j^3 + n(s+\omega_j v)^3+n^2 C_j^3
                     -3n A_j (s+\omega_j v) C_j,\qquad j=1,2.
\]
Here and below subscripts denote the components. With nonzero
constants \(\alpha,\beta\) the polynomial in (3) becomes
\[
         H(l)-P_1(s)P_2(s)
         \big(\alpha P_1(s) W_1(l)+\beta P_2(s) W_2(l)\big).          \tag{5}
\]
Its degree in \(s\) is nine, independent of the first five
coordinates. Specializing all five to zero gives
\(H(l)-n^3s^9(\alpha W_1(l)+\beta W_2(l))\). This is irreducible
over \(\overline{\mathbf F}_p(l)\) by Eisenstein. Indeed \(H\)
has six distinct roots, and by linear independence at least one
of them is not a zero of \(\alpha W_1+\beta W_2\).

Here is the uniformity of the polynomial exclusion. In the projective
coefficient space of bidegrees at most \((9,6)\), factorization with
two positive \(s\)-degrees summing to nine lies in a closed subset
defined by a fixed finite list of homogeneous equations over
\(\mathbf Z\). Take the finite union of images of multiplication
of pairs of projective coefficient spaces of bidegrees bounded by
\((j,a)\), \((9-j,6-a)\) for \(1\le j\le8,\ 0\le a\le6\).
These are closed images by
[properness](https://stacks.math.columbia.edu/tag/01W0),
and the description works on geometric points in every
characteristic. As the all-zero specialization has full \(s\)-degree
and is irreducible over the rational function field, some defining
equation is nonzero there. Pull it back to the five parameters.
This gives a nonzero polynomial over \(\mathbf F_p\) of bounded
degree, since (3) has coefficients over that field. Multiply this
polynomial by \(v\) to complete the exclusion.

When \(v\ne0\), the two \(P_j\) are not proportional, by their
coefficients of \(s^3,s^2\). A factor depending on \(l\) alone
would require (5) to vanish identically in \(s\) at some \(l_0\).
At a root of \(P_1\) this gives \(H(l_0)=0\), and then both
\(W_1(l_0),W_2(l_0)\) must vanish. This contradicts squarefreeness.
It proves the claimed irreducibility. The degree in \(l\) is six,
as seen by the same nonproportionality and the leading coefficients.

For these parameters let \(w_p(s)\) count the \(l\in\mathbf F_p\)
solving (3) for which \(G_l\ne0\) and \(H Q(W)Q(N(dY))\ne0\).
We have \(0\le w_p\le6\). Only \(O(1)\) points of the curve are
deleted, by Bézout, since \(G_l\) is nonzero of smaller degree in
\(l\), and the other exclusions are on boundedly many coordinate
lines. The Weil bound and the Bombieri bound for a linear coordinate
on the curve give
\[
 \frac1p\sum_s w_p(s)=1+O(p^{-1/2}),\qquad
 \left|\frac1p\sum_s w_p(s)e^{2\pi i a s/p}\right|
           \ll p^{-1/2}\quad(p\nmid a).                             \tag{6}
\]
See [von zur Gathen, Karpinski and Shparlinski, Sections 1–2,
especially the proof of Lemma 2.1](https://theory.cs.uni-bonn.de/marek/publications/paper_cc.pdf#page=5).
Both coordinates are nonconstant on the curve, and its degree is
less than \(p\). The constants in (6) are absolute. We include
the bounded exceptional primes in \(S\).

Set \(w(s)=\prod_{p\mid M}w_p(s)\), with the empty product one.
Its mean is \(\mu_M\gg m^{-o(1)}\). On any progression of \(J_0\)
consecutive indices with step prime to \(M\), the sum of \(w\) is
\[
                    J_0\mu_M + O(M^{1/2}m^{o(1)}).                   \tag{7}
\]
Indeed a Fourier coefficient of conductor \(b\mid M\) is
\(O(C_1^{\omega(M)} b^{-1/2})\) for an absolute \(C_1\), by
the Chinese remainder theorem and (6). At each \(b>1\) the total
absolute value of the nonconstant geometric sums of this conductor
is \(O(b\log(2b))\), by summing reciprocal distances to an integer.
This proves (7) by the divisor bound. Positive weight permits
solving the required congruence modulo every \(p^{v_p(m)}\) by
Hensel lifting in \(l\), with \(Y\) already fixed.

## 3. A nested choice of six intervals

Let the desired exponent of slack in (1) be \(\epsilon\). Choose
\(\delta>0\) with \(200\delta<\epsilon\). Define
\[
     D=m^\delta,\qquad R=D\sqrt M,\qquad
 B\asymp m^{2\delta}
       \max\{m^{6/11} M^{3/11},\ m^{3/7} M^{3/7}\},                  \tag{8}
\]
using the least permitted \(k\) with \(p_0^{k/6}\) at least the
expression on the right. We may choose each of the first five
coordinates, in order, from an interval of length \(D\) and the
last from an interval of length \(R\). The intervals may depend
on all previous entries. We now arrange these intervals inside
\([-C_2B,C_2B]\) so every choice in them achieves
\(\Delta\eta=\xi+O(1/m)\).

Divide \(A,b,C\) by \(B\), writing \(a,\tau,c\) for the normalized
variables. The target is
\[
          a^3+n\tau^3+n^2 c^3-3n a\tau c=W_*+O(1/m),\qquad
          W_*=\frac{d^3\pi^k \xi}{B^3\Delta(1-\omega)}.
\]
The modulus of \(W_*\) is fixed and positive. Write
\(\sigma=D/B,\ \rho=R/B\). Choose the first two intervals
near a complex cube root of \(W_*\), displaced a sufficiently large
constant times \(\sigma\) in normalized coordinates. This ensures
\(|a|\asymp1\) and \(|a^3-W_*|\asymp\sigma\) throughout.

The polynomial in \(\tau\) on the left minus \(W_*\) has a double
root \(\tau_0\) for a nearby value \(c_0\). Indeed put
\(c_0=\tau_0^2/a\) and solve
\[
           a^3-W_* -2n\tau_0^3 + n^2\tau_0^6/a^3=0 .
\]
There is a small root with \(|\tau_0|\asymp\sigma^{1/3}\), by the
nonzero linear coefficient as a quadratic in \(\tau_0^3\).
Take the next two intervals around \(c_0\), giving
\(|c-c_0|\ll\sigma\). At \(\tau=\tau_0\) the new polynomial has
value \(O(\sigma^{4/3})\). Write it as \(P(\tau)\). In the shift
\(u=\tau-\tau_0\), its cubic and quadratic coefficients are
\(n,3n\tau_0\). One of its three roots in \(u\) has modulus at
least \(|\tau_0|\), by their sum. Their product has modulus
\(O(\sigma^{4/3})\), so another root has modulus
\(O(\sigma^{1/2})\), also when the product is zero.

Thus at a root \(\tau_*\) we have
\[
       |\tau_*|\ll \sigma^{1/3},\qquad
       |P'(\tau_*)|=3|n||\tau_*^2-ac|\ll\sigma^{5/6}.
\]
Choose the last two intervals around \(\tau_*\), first the
\(\omega\) coefficient and then the real coefficient. The error
is \(O(\rho)\) in normalized coordinates, so the value is
\[
       O(\sigma^{5/6}\rho+\sigma^{1/3}\rho^2+\rho^3)=O(1/m).
\]
Indeed the first two terms are \(\sigma^{11/6}\sqrt M\)
and \(\sigma^{7/3}M\), controlled separately in (8). Also
\(\rho^3\le \sigma^{1/3}\rho^2\) since \(B/D\ge M^{3/4}\).
This proves the assertion on real approximation.

## 4. Selecting points in the intervals

The polynomial
\[
                 f(s)=N_{L/\mathbf Q}(dY)
\]
is of degree six in \(s\) with leading coefficient \(n^2\), and
its discriminant is a nonzero polynomial in the first five
coordinates, with integer coefficients. In fact the six roots
over the complex function field of these coordinates are
\[
           -\omega_j v-A_j/\theta_i-\theta_i C_j,\qquad
                   j=1,2,\quad \theta_i^3=n .
\]
These are distinct linear forms. The pairs of complex components
are independent linear coordinates over \(\mathbf C\).

Select the first five coordinates in order, with intervals as in
Section 3. Require their prescribed class modulo \(M_0\). Keep
the discriminant nonzero as a polynomial in the remaining
variables, and likewise each polynomial required to be nonzero
modulo \(p\mid M\) in Section 2. At one step the former condition
forbids boundedly many integer values, and each latter condition
forbids boundedly many residues modulo \(p\). Indeed one may
take any coefficient, in the later variables, which is nonzero
as a polynomial in the current variable. The bound \(C_3\) on
the numbers of exclusions is absolute, and \(S\) was enlarged
to include primes up to \(2C_3\). Inclusion-exclusion with CRT
therefore gives at least
\[
        \frac{D}{M_0}\prod_{p\mid M}(1-C_3/p)
           -O\big((C_3+1)^{\omega(M)}+1\big)>0
\]
choices at every step for all sufficiently large \(m\). Here
\(\omega(M)\ll\log m/\log\log m\) by the factorial lower bound
on the product of distinct primes. The argument is uniform in
the location of each interval.

For these fixed five coordinates the nonzero integer discriminant
of \(f\) has size \(O(B^{C_4})\) for a fixed constant \(C_4\).
For each of its prime factors outside \(S\cup\{p_0\}\) and
not dividing \(M\), forbid all roots of \(f\bmod p\) as residues
of \(s\). There are at most six per prime. The number of these
primes is \(O(\log m/\log\log m)\), by (8). Apply
inclusion-exclusion again, now with the weight \(w(s)\) of
Section 2 and preserving the prescribed class modulo \(M_0\).
For each choice of congruences in the expansion the count is
a sum over a progression with step prime to \(M\). Formula (7)
gives for the surviving weight
\[
            \frac{R}{M_0}\mu_M\prod_p(1-\nu_p/p)
                   +O(M^{1/2}m^{o(1)}) ,
\]
where \(\nu_p\le6\) counts the forbidden residues just described.
Indeed there are at most \(m^{o(1)}\) progressions, and rounding
lengths also costs at most \(m^{o(1)}\). As \(R=m^\delta\sqrt M\),
the main term dominates for large \(m\). Choose a surviving \(s\)
of positive weight. This achieves all the modular conditions at
the primes in \(S\cup\{p_0\}\) and dividing \(M\), subject to the
indicated congruences on \(l\).

Consider any further prime \(p\) with \(j_p=v_p(Q(NY))>0\).
It divides \(f(s)\) and does not divide the discriminant of \(f\).
The multiplication map by \(dY\) on the order \(I[\theta]\) modulo
\(p\) thus has nullity exactly one. Otherwise every cofactor
would vanish, forcing the derivative of its determinant \(f\)
with respect to \(s\) to vanish too. Since the order modulo
\(p\) is a product of finite fields, there is then one vanishing
component and that component has degree one. This supplies both
\(\theta\) and \(\omega\) in \(\mathbf F_p\), so \(p\) splits
completely in \(L\). In particular \(NY\) is nonzero in at
least one of the two components of \(I\bmod p\).

## 5. Height and arithmetic conditions

At each further prime just found require \(l\) to be a root
of \(H\bmod p^{j_p}\), available by the splitting just proved
and the pencil identity in [Section 1 of the original proof](Dec29AGIPencil.md#1-polynomial-construction).
The root is simple. The product of these prime powers divides
the nonzero field norm \(f(s)\), hence is \(O(B^6)\).

Clear a fixed denominator for \(l\) supported on \(S\).
Combine all the congruences on \(l\) by CRT, using Sections 1
and 2 at the previously treated primes. We obtain one progression
of step \(O(m p_0^k B^6)=O(mB^{12})\). At each further prime
we want **exact** valuation \(v_p(H(l))=j_p\). As the step
has valuation exactly \(j_p\), this forbids a single class of
the progression index modulo \(p\).

Let \(Z_*\) be any permitted scale in (1). Take
\(l\in[Z_*^{1/6},2 Z_*^{1/6}]\). The available length in the
progression index is
\[
          \gg Z_*^{1/6}/(mB^{12})
                    \gg m^{\epsilon/6-24\delta} .
\]
Again the number of forbidden classes is
\(O(\log m/\log\log m)\). The same elementary inclusion-exclusion
gives a choice satisfying all conditions for large \(m\).

At the further primes \(h\) is a unit by the exact valuation,
\(W\) is a unit in both components by squarefreeness, and \(X\)
is a unit in at least one component. At \(p_0\) it is a unit
in both components. At all remaining primes outside \(S\)
the scaling by \(\eta\) is a unit in both coordinates over
the algebraic closure of the residue field, so integrality
and the two coprimalities follow from squarefreeness of
\(HQ(W)\). At \(S\) the valuations of \(n-z^3\) are fixed
and both gcds divide \(n-z^3\). Thus the gcds are bounded and
all outputs are integers. The global relative norm condition
holds by \(3\mid k\) and the norm identity for \(W\).
The [local and root number arguments of Switch](Dec29AGISwitch.md#local-choices-and-signs)
apply unchanged, as \(l\) has the prescribed precision at \(S\)
and is integral outside \(S\).

Finally the leading terms yield
\[
          |z|\asymp l^6\asymp Z_*,\qquad
          W/Z=1+O(l^{-2}),\qquad H/Z=1+O(l^{-2}).
\]
Together with \(\Delta\eta=\xi+O(1/m)\), substitution into (2)
proves both real estimates. For each of the finitely many
smaller \(m\), apply the construction to a sufficiently large
fixed multiple and to the larger of the requested scale and
the corresponding threshold (1) for that multiple. This costs
at most a fixed change in the comparison constants. This
completes the proof.


## Lean coverage

[NormRoots](Dec29FXNormRoots.lean) proves a complex cubic small-root
estimate. [NormDouble](Dec29FXNormDouble.lean) proves existence of the
double root with explicit upper and lower bounds on its size,
and the exact two shift formulas. [NormCorrection](Dec29FXNormCorrection.lean)
proves existence of the corrected root and an explicit uniform
bound for all subsequent perturbations under the stated size
inequality on the correction radius. In Section 3 this inequality
holds with radius a sufficiently large constant times
\(\sigma^{1/2}\), since \(|c_0|\ll\sigma^{2/3}\),
\(|\tau_0|\asymp\sigma^{1/3}\), and \(|c-c_0|\ll\sigma\).
[NormScale](Dec29FXNormScale.lean) proves the exponent inequalities
in Sections 3 and 5 and the two endpoint exponents. Each module
includes axiom checks. These modules formalize these algebraic
and quantitative steps only. The local perturbation, choice of
intervals, sieve, geometric irreducibility, exponential sum bounds,
CRT and global theorem above remain paper arguments.
