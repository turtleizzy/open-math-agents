# One fixed elliptic product for the full progression of prime cutoffs

Write \(S_n\) for \(x^3+y^3+z^3=nw^3\) and use \(w=1\) for the affine
chart. Integrality at \(p\) refers to this chart. The theorem below is
on paper, with the center, secant identities and integer multiplier
lemmas verified in Lean.

**Theorem.** Let \(n\) be any noncube integer outside the two excluded
classes modulo nine. There are fixed
\[
 D=n-r^3,\qquad r\in\mathbf Q^\times,\qquad
 E_D,\ E_{nD},\qquad E_c:\quad s^2=1+cX^3/2,
\]
fixed non-torsion points \(P,Q\) of the respective curves over
\(\mathbf Q\), and a fixed dominant rational map
\[
               \Phi:E_D\times E_{nD}\dashrightarrow S_n
\]
defined over \(\mathbf Q\), with the following properties. For all
sufficiently large integers \(B\), write \(L_B=\mathrm{lcm}(1,\ldots,3B)\).
There are a fixed positive integer \(J\) and positive integers
\(t_B\to\infty\) with \(\log t_B=O(B)\) such that the rational points
\[
       R_B=\Phi\big([JL_B]P,[t_B L_B]Q\big)
\]
are defined and integral at every \(p\le B\). Every infinite subsequence
is Zariski dense. Their ordinary projective heights satisfy
\(\log\log(3H(R_B))=O(B)\).

For a certain fixed rational center \(C\) on \(S_n\), one may also
prescribe arbitrary sufficiently small neighborhoods of integral points
in the image of its tangent parametrization at any fixed finite set of
primes. The choices of \(J,t_B\) may depend on these extra conditions.
The product, map and points \(P,Q\) remain unchanged.

This extends the [Kummer construction](Dec29ICNKummer.md) to \(9\mid n\)
and allows the same product and map for all \(B\), at the cost of
two secant involutions. Compare the
[elliptic orbit using conjugate sections](elliptic_orbit_denominator_deletion.md).
Only finitely many primes are controlled at any one index. No global
integrality conclusion follows.

## A fixed center and a normalized secant

Put \(F(X)=x^3+y^3+z^3-nw^3\) and let \(m(X,Y)\) denote the corresponding
diagonal polar \(x_X^2 x_Y+\cdots-n w_X^2 w_Y\). For \(F(C)=0\) use
\[
 \tau_C(Q)=m(Q,C)C-m(C,Q)Q,\qquad
       H_C(U)= F(U)C-3m(U,C)U.
\]
Here \(\tau_C\) is the secant involution and \(H_C\) is the tangent
parametrization for \(m(C,U)=0\). We use a single \(C\) with
\(w_C\ne0\), all three squared spatial coordinates distinct, and the
property
\[
 \forall p\quad \exists U,A,s\text{ integral}\quad
 m(C,U)=0,\quad H_C(U)=sA,\quad s\ne0,\quad p\nmid w_A .               \tag{1}
\]
The [Lean theorem adelic_center](Dec29ICNKummerCenter.lean) proves this
directly from the [uniform center supply](UniformAllTargets.lean) and
the checked local tangent constructions. It uses no prime-values
theorem. The factor \(s\) is needed for the normalization at three.
Replacing \(U\) by \(U+\alpha C\) leaves \(H_C(U)\) unchanged, by
expansion using \(m(C,U)=F(C)=0\). Thus we can use affine directions
\(w_U=0\) in (1), after extending scalars to \(\mathbf Q\).

For any rational nonzero affine tangent direction \(U\), the denominator
\(w_{H_C(U)}=F(U)w_C\) is nonzero. Indeed any rational solution of
\(F(U)=0\) with \(w_U=0\) has a vanishing spatial coordinate and the
other two opposite, by Fermat's last theorem for the exponent three.
This is impossible by tangency and the distinct squares at \(C\).

For \(Q=C+hV\) on the surface, with \(V\) arbitrary, we have
\[
 \begin{aligned}
 \tau_C(\tau_C(Q))&=-m(C,Q)^3 Q,\\
 -3\tau_C(Q)&=h^3\big(H_C(V)-h F(V)V\big).                           \tag{2}
 \end{aligned}
\]
Expand using \(3h m(C,V)+3h^2m(V,C)+h^3F(V)=0\). In particular, after
removing the factor \(-h^3/3\), the denominator at \(h=0\) and an
affine \(V=xU\) equals \(x^3 F(U)w_C\).
[Checked secant identities](Dec29ICNKummerBlow.lean)

## A map with a prescribed differential at the center

First take the dominant rational map \(\Psi\) of the Kummer construction.
Its rational identities are valid for all \(n\ne0\). To obtain the two
non-torsion points without any local requirements, take \(v=1\) in its
sextic seed and let \(g\) run through positive integers. As there,
\(r\sim3/g\), \(b/c\to-1\) nontrivially, and the duplication invariants
\(-4b^3c^3/(b^3+c^3)^2\), \(4n(n-r^3)/r^6\) both become unbounded. The
height argument there supplies \(P,Q\) for any sufficiently large \(g\).

The independent multiples of \(P,Q\) are Zariski dense in the product.
Choose a rational point \(M\) of this grid at which \(\Psi\) is regular
with invertible differential and \(R=\Psi(M)\) satisfies
\(m(C,R)m(R,C)\ne0\). Such conditions cut out a nonempty open set by
dominance, characteristic zero and the properness of the two polar
conditions. The point \(W=\tau_C(R)\) is distinct from \(C,R\), and
the line through them meets the surface transversely at the three
points. Thus \(\tau_W\) interchanges \(R,C\) and is an isomorphism
on neighborhoods of these points, by the first formula in (2). Define
\[
       G(T)=\tau_W(\Psi(M+T)),\qquad \Phi(T)=\tau_C(G(T)).
\]
The map \(G\) is regular near the origin, \(G(0)=C\), and the
differential there is invertible. Work with affine representatives
normalized to \(w=1\) for \(G\) and \(C\). Let \(U_1,U_2\) be the
images of the two coordinate directions, using rational uniformizers
at the origins of the two curves. They form a basis of affine tangent
directions. The map \(\Phi\) is dominant, and its behavior near this
particular point of indeterminacy is given by (2).

## The fixed exceptional primes

Take a finite set \(T\) of primes containing 2, 3, both curves' bad
primes, primes in any extra prescribed conditions, and enough primes
that outside \(T\) the following hold.

* The affine \(C\) is integral and the two power series of the chosen
  uniformizers give ordinary integral formal coordinates near the
  identity. The series for \(G\) has integral coefficients there.
* The vectors \(U_i\) are integral and \(F(U_i)\) are units.

These are finite exclusions. For the first item one can use the usual
parameter \(-x/y\) on fixed short Weierstrass models and write each
coordinate of \(G\) near the origin with a denominator nonzero there.
Implicit expansion at the smooth marked point and inversion of the
denominators only require inverting finitely many integers. The
second item follows from the rational tangent observation above.

At each \(p\in T\) use (1) to choose an affine tangent direction whose
image is integral at \(p\), respecting any prescribed neighborhood.
Compactness of each local elliptic group gives an integer \(d>0\)
such that \([d]P,[d]Q\) are both in small formal logarithm groups at
every \(p\in T\). Write
\[
 \alpha_p=d^{-1}\log_p([d]P),\qquad
 \beta_p=d^{-1}\log_p([d]Q)
\]
using each formal logarithm normalized with leading term the chosen
parameter. They are nonzero since \(P,Q\) are non-torsion and the
logarithms are injective on these small groups. One can obtain these
logarithms directly by integrating the invariant differential near
zero, where its integral and the inverse series converge on sufficiently
small balls. Invariance gives additivity there.

As \(B\) grows, \(d\mid L_B\) and \(L_B\to0\) at each of these places.
For any fixed \(J\ne0\) and variable \(t\in\mathbf Z\), the first-order
formula
\[
 G([JL_B]P,[tL_B]Q)=
   C+L_B\big(J\alpha_p U_1+t\beta_p U_2+O_p(L_B)\big)
\]
holds uniformly in \(t\) by these convergent series. The directions
\(U_1+\lambda U_2\) are dense in the local tangent projective line.
Choose a slope \(\lambda_p\in\mathbf Q_p\) sufficiently close to the
desired direction. Choose a positive \(J\), supported on \(T\), such
that \(J\alpha_p\lambda_p/\beta_p\in\mathbf Z_p\) for each \(p\in T\).
By continuity of the normalized formula in (2), there is then a
residue class \(t\equiv a\bmod A\), with \(A>0\) supported on \(T\),
ensuring the desired integrality and proximity for all large \(B\).
Here CRT takes \(t\) sufficiently close to each of the listed local
integers. The nonzero limiting affine denominator at each chosen slope
also ensures that the rational map is defined.

## Selection at the growing primes

For \(p\le B\) outside \(T\), both \([L_B]P,[L_B]Q\) reduce to their
origins since each group order is at most \(2p+1\le3B\) by counting
ordinates. Let \(e_1(p),e_2(p)>0\) be the valuations of their respective
formal parameters. Both are finite since the points have infinite
order. Impose
\[
               p\mid t \quad\Longleftrightarrow\quad e_1(p)=e_2(p).
\]
Because \(J\) is a unit here, the parameter of \([JL_B]P\) still has
valuation \(e_1(p)\). The second parameter, that of \([tL_B]Q\), now
has valuation different from \(e_1(p)\). This follows just from
\([a](u)=au+O(u^2)\) with integral coefficients for integer \(a\).
Writing \(h=p^{\min(e_1(p),v_p(u_2))}\) for these final parameters,
the vector
\((G-C)/h\) is integral and reduces to a nonzero multiple of exactly
one of \(U_1,U_2\). Formula (2) then has unit normalized denominator.
This proves integrality at all the growing primes.

Let \(P_B\) denote the product of the primes up to \(B\) outside \(T\).
The congruence modulo \(A\) and all these divisibility choices are
simultaneously possible with
\[
                           AP_B<t_B\le2AP_B
\]
by CRT, taking nonzero residues at the other primes. This and the
estimate for \(L_B\) are [verified in Lean](Dec29ICNKummerSwitch.lean).
In particular \(\log t_B=O(B)\) because \(P_B\mid L_B\).

## Density and sizes

For clarity one can work throughout with ordinary logarithmic heights.
On either fixed elliptic curve and a fixed non-torsion point \(Z\), the
logarithmic height of the abscissa of \([k]Z\) is \(c_Z k^2+O(1)\)
for \(c_Z>0\). Indeed, on the abscissa line multiplication by \(a\)
has degree \(a^2\), by the degree on the complex torus and the two
degree-two projections. A fixed degree-\(d\) rational function on
the projective line changes height to \(d\) times the old height plus
a bounded error, by the two-chart resultant estimate. The limit of
\(4^{-j}\) times the abscissa height at \([2^j]Z\) therefore exists
and differs from the original height by a bounded amount, uniformly
in \(Z\). Applying multiplication by fixed \(k\) inside the limit shows
that the limit scales by \(k^2\). A zero limit would bound the heights of
all multiples, contrary to finiteness of rational numbers of bounded
height.

The two abscissa heights in our sequence both tend to infinity and
their ratio, second over first, tends to infinity because \(t_B\to\infty\).
No infinite subsequence can lie in a proper closed subset of the product.
Indeed the two abscissas would then satisfy a nonzero polynomial relation
on an infinite subsequence, since their joint projection is finite.
We may take coefficients in \(\mathbf Q\) by linear algebra on rational
inputs. Outside finitely many first abscissas, the rational-root bound
after clearing denominators gives a linear upper bound for the second
logarithmic height in terms of the first, a contradiction. Dominance
of \(\Phi\) proves the density claim for its outputs.

Finally the ordinates have logarithmic heights bounded linearly by
those of the abscissas, by the defining equations. Evaluating the fixed
rational map bounds \(\log H(R_B)\) by a constant times
\(1+L_B^2(J^2+t_B^2)\). This gives the stated estimate.
