# Sharp truncated moments and an obstruction for independent local choices

This optional paper argument uses the invariant measure theorem of
[Dec30BAMoment](Dec30BAMoment.md), including its extra homogeneous
orbit input. Neither that theorem nor the results here are Lean
proofs. We first calculate a real volume, independently of the
adelic argument. We then use it to test the logarithmic threshold
for averaged heights. Finally we apply the calculation to the
product distribution underlying the [finite sampler](Dec30QCDraw.md#finite-sampling).

## The real volume

Let \(\Lambda\) be a Haar random real unimodular lattice of rank
three, written in row coordinates. Choose the shift \(y\) in
\(\mathbb R^3/\Lambda\) either by Haar probability or uniformly
among the points of exact order \(d\ge1\). Denote the resulting
laws by \(M_{\rm torus}\) and \(M_d\) respectively, and write \(M\)
for any one of these laws. Put
\[
 \rho=\min_{z\in\Lambda+y}\|z\|_\infty,\qquad
 r(a)=\operatorname{dist}(a,\mathbb Z),\qquad
 m(M)=\mathbb E[r(yc)^3\mid\Lambda],
\]
where \(c\) is any primitive column of the dual lattice. The
conditional law of \(yc\bmod1\) depends only on \(M\), since one
can complete \(c\) to a dual basis.

**Claim.** Uniformly in \(M\), as \(B\to\infty\),
\[
 \begin{split}
 M\{\rho>B\}
   &=\frac{2m(M)}{3\zeta(3)}B^{-3}+O(B^{-9/2}),\\
 \mathbb E_M\min(\rho^3,B^3)
   &=\frac{2m(M)}{\zeta(3)}\log B+\kappa(M)+O(B^{-3/2}),
 \end{split}                                                       \tag{1}
\]
with \(\kappa(M)\) bounded absolutely. The constants satisfy
\[
 m(M_1)=0,\qquad m(M_{\rm torus})=\frac1{32},\qquad
 \frac1{39}\le m(M_d)\le\frac1{14}\quad(d\ge2).                    \tag{2}
\]
Both endpoints for nonzero torsion occur, at \(d=3\) and \(d=2\)
respectively. The same expansion holds for a probability mixture
of these laws by averaging \(m\) and \(\kappa\).

### Two elementary real lattice facts

We use Euclidean lengths in this subsection. In dimension \(j\)
equal to two or three, a lattice has covering radius
\[
               \ll_j 1/\lambda_1(\Lambda^*) .                    \tag{3}
\]
Indeed choose a shortest vector, then a shortest vector in the
orthogonal projected lattice, and continue recursively. Each
choice is primitive, so one obtains a basis upon lifting. The
successive orthogonal lengths \(a_i\) satisfy
\(a_{i+1}\ge\sqrt{3}\,a_i/2\), since a lift in the preceding
projected lattice can have component along its shortest vector
reduced to at most \(a_i/2\) in absolute value. Nearest integer
rounding along the orthogonal directions, working backwards,
gives covering radius \(\ll_j a_j\). The last dual basis vector
has length \(1/a_j\). This proves (3). Also \(a_1\ll_j1\)
for a unimodular lattice, by multiplying the lengths.

For the second fact, take a Haar unimodular lattice \(\Delta\)
of dimension \(j\) and sum over **all** marked primitive vectors
\(v\in\Delta\), with both signs counted. The measure on \(v\)
is \(dv/\zeta(j)\). Given \(v\), the projection of \(\Delta\)
onto \(v^\perp\), in orthonormal coordinates, has the law of
\[
                |v|^{-1/(j-1)}\Delta_0                           \tag{4}
\]
for a Haar unimodular lattice \(\Delta_0\) of dimension \(j-1\).
This conditioning refers to the counting measure on marks
integrated against the lattice probability.

Here are details including the normalization. In row coordinates
let \(G=\mathrm{SL}_j(\mathbb R)\), \(\Gamma=\mathrm{SL}_j(\mathbb Z)\)
and \(H\) the stabilizer of the first coordinate row. Counting
primitive marks unfolds \(\Gamma\backslash G\) to
\((\Gamma\cap H)\backslash G\), since \(\Gamma\) acts transitively
on primitive integer rows. In a local smooth choice of rotation
\(k(\omega)\) with first row \(\omega\), use matrices
\[
    \begin{pmatrix}1&0\\ u&D\end{pmatrix}
    \begin{pmatrix}t&0\\0&t^{-1/(j-1)}I\end{pmatrix} k(\omega),
    \qquad v=t\omega .
\]
Haar volume is a constant times
\(du\,dD\,t^{j-1}dt\,d\omega\), with \(dD\) Haar measure on
\(\mathrm{SL}_{j-1}(\mathbb R)\) and \(d\omega\) surface measure.
Indeed the diagonal factor acts on \(u\) with determinant
\(t^{-j}\), giving the left Haar density on the fiber of the
direction map. Right rotations give the surface factor. The
integral changes of basis in \(H\) act as
\((u,D)\mapsto(z+Lu,LD)\) with \(z\) integral and
\(L\in\mathrm{SL}_{j-1}(\mathbb Z)\). The resulting fiber over
\(v\) has finite volume by induction from dimension one. This
also proves finiteness of the unmarked Haar volume in dimension
\(j\), since every lattice has some primitive vector of bounded
length by the previous paragraph. We get (4) from the \(D\) block
and the measure \(c_j\,dv\) on marks for some \(0<c_j<\infty\).

Summing over positive multiples gives \(c_j\zeta(j)\,dv\) for
all nonzero vectors. For each lattice the number in a ball of
radius \(R\), divided by \(R^j\), tends to the unit ball volume
by tiling with any bounded fundamental parallelepiped. For
\(R\ge1\) these ratios are bounded by
\(O_j(1+\lambda_1(\Delta)^{-(j-1)})\). In fact if the rank of
the vectors in the ball is below \(j\), pack in their span using
the minimum distance. Otherwise select \(j\) independent vectors
of length at most \(R\), generating a sublattice of index \(l\).
In each of the \(l\) cosets of that sublattice tile by its
parallelepiped of volume \(l\) and diameter at most \(jR\).
At most \(O_j(R^j/l)\) tiles per coset meet the original ball.
The bound is integrable since the primitive count already gives
\(\Pr(\lambda_1(\Delta)<\delta)\ll_j\delta^j\). Dominated
convergence proves \(c_j=1/\zeta(j)\).

### Computation of the tail

Apply (4) to the dual lattice, whose Haar law follows by inverse
transpose. For a marked primitive dual column \(c\) put
\(t=|c|_2\), \(\omega=c/t\), \(r=r(yc)\). In the plane
\(c^\perp\) the dual of \(\Lambda\cap c^\perp\) is the
orthogonal projection of \(\Lambda^*\). This follows by taking
a basis whose first vector pairs to one with \(c\) and whose
other vectors span \(\Lambda\cap c^\perp\). Thus the projected
dual minimum is \(t^{-1/2}S\) where, given \(c\), \(S\) has
the shortest length law of a Haar unimodular plane lattice.
In particular
\[
               \Pr(S\le u)\ll u^2,\qquad \mathbb E S^{-1}<\infty .
\]
The variable \(r\) is independent of \(S\) conditionally on \(c\)
and their joint law is independent of \(c\).

The affine points pair with \(c\) to give exactly \(yc+\mathbb Z\).
The closest of the corresponding real planes has distance
\(r/\|c\|_1\) in maximum norm, achieved by a signed multiple of
the coordinate sign vector of \(c\). Inside this plane (3) bounds
the distance to the nearest affine point. Hence
\[
  \frac r{\|c\|_1}\le \rho
               \le \frac r{\|c\|_1}+C\frac{\sqrt{t}}{S}.          \tag{5}
\]
Let \(N_B\) count the primitive dual columns with \(B\|c\|_1<r\).
The unit ball for the one norm has volume \(4/3\), so
\[
                 \mathbb E N_B=\frac{4m(M)}{3\zeta(3)B^3}.       \tag{6}
\]
The event \(N_B>0\) implies \(\rho>B\). Moreover
\(\mathbb E[N_B1_{N_B>2}]\ll B^{-6}\). Indeed in this case
each mark counted has \(t\le1/(2B)\) and an independent dual
vector of length at most \(1/(2B)\), forcing
\(S\le\sqrt{t}/(2B)\). Integrate the bound \(O(t/B^2)\)
against \(dc/\zeta(3)\) over this ball. Since marks occur in
opposite pairs, we have the lower bound
\[
            M\{\rho>B\}\ge \tfrac12\mathbb E N_B-O(B^{-6}).
\]

Conversely if \(\rho>B\), by (3) a shortest dual column and
its negative have \(t\le C_0/B\), with \(C_0\ge1\) absolute.
Both satisfy by (5)
\[
          Bt\|\omega\|_1<r+C_1 B^{-3/2}/S .
\]
Count all marks satisfying these two inequalities. In addition
to the marks in \(N_B\), their expected count is
\(O(B^{-9/2})\). To see this, integrate first in
\(u=Bt\in[0,C_0]\) against \(B^{-3}u^2du\), fixing
\(\omega,r,S\). The newly allowed interval has length at most
\(C_1 B^{-3/2}/S\) since \(\|\omega\|_1\ge1\). Then use
\(\mathbb E S^{-1}<\infty\). This proves the matching upper
bound with the stated error, including when \(r\) has atoms.
Equation (6) proves the first line of (1). Integrating
\(3B^2 M\{\rho>B\}\) from zero to the clipping threshold proves
the second, since the error beyond the threshold integrates
to \(O(B^{-3/2})\).

### Torsion constants

The continuous shift gives \(2\int_0^{1/2}u^3du=1/32\).
For a uniform residue modulo \(k\), divided by \(k\), the mean
cube of its distance to the integers is
\[
 u_k=\begin{cases}
 (1-2/k^2+1/k^4)/32&k\text{ odd},\\
 (1+4/k^2)/32&k\text{ even}.
 \end{cases}
\]
This follows by summing cubes. For exact order \(d\) the row of
three residues is uniform among primitive rows modulo \(d\).
Inclusion and exclusion gives
\[
 m(M_d)=\frac1{J_3(d)}\sum_{h\mid d}\mu(h)(d/h)^3u_{d/h},
 \qquad J_3(d)=d^3\prod_{p\mid d}(1-p^{-3}).
\]
Writing \(E(k)=k^{-1}\prod_{p\mid k}(1-p)\), the correction
\(J_3(d)(32m(M_d)-1)\) is
\[
 \begin{cases}
    -2\varphi(d)+E(d)&d\text{ odd},\\
    4\varphi(d)&4\mid d,\\
    10\varphi(k)-E(k)&d=2k,\ k\text{ odd}.
 \end{cases}
\]
For odd \(d\ge5\) it follows that
\(1>32m(M_d)\ge1-2(2d+1)/d^3>32/39\), using
\(|E(k)|\le1\) and \(J_3(d)\ge d^3/2\). For even \(d\ge4\)
we get \(1<32m(M_d)\le1+2(5d+1)/d^3<32/14\).
Direct substitution at \(1,2,3\) finishes (2).

## Limits of averaged cubic representatives

Fix a nonzero level \(n\), a cofinite set \(\mathcal P\) outside
\(3n\), and for now moduli supported on \(\mathcal P\). For
\(U=(U_p)_{p\in\mathcal P}\) with \(F(U_p)=n\) and
\(F(Z)=\sum Z_j^3\), write
\[
 \begin{split}
   \mathcal C_U(q)&=\{Z\in\mathbb Z^3: Z\equiv U\bmod q,\
                                  F(Z)\equiv n\bmod q^2\},\\
   A_U(q)+y_U(q)&=q^{-4/3}\mathcal C_U(q),\\
   \rho_U(q)&=\min_{Z\in\mathcal C_U(q)}\|Z\|_\infty/q^{4/3},
           \qquad \sigma_U(q)=\lambda_1(A_U(q)).
 \end{split}
\]
Here \(A_U(q)\) is the unimodular difference lattice, and we
use maximum norm minima throughout this application. Consider
any sequence of joint laws \(\Pi_i\) of \((U,q)\) satisfying
\[
 \|(S_s)_*\Pi_i-\Pi_i\|_{\rm TV}\longrightarrow0,\qquad
 S_s(U,q)=(U,s^3q) \qquad(s\in\mathcal P).                         \tag{7}
\]
In particular the systems can be deterministic and vary with
\(i\), or can be drawn independently of a multiplicatively
Følner modulus. Asymptotic invariance of the modulus marginal
alone does not justify (7).

Map a sample to the adelic affine point \(x_q(U)\) of
[the coset construction](Dec29FXAffineRigid.md#applying-the-result-to-the-integer-cosets).
All selections there can be made measurably, using a first
available integral basis and representative in fixed enumerations
and an elementary completion of a primitive column in the chart
given by its first unit entry. The map intertwines multiplication
by \(s^3\) with \(T_s\). Any subsequential vague limit \(\nu\)
is therefore invariant. Write \(a\le1\) for its total mass and
\(a_1=\nu(Z)\) for its zero section mass. If \(a>0\),
[the invariant measure theorem](Dec30BAMoment.md#statement) gives
the real affine law as a mixture of the laws in (1) after
normalization. Write \(a_d,a_{\rm torus}\) for the masses
**before** normalization. The nonzero torsion orders use only
primes outside \(\mathcal P\).

Let \(H_i(B)=\mathbb E_{\Pi_i}\min(B^3,\rho_U(q)^3)\). If
\(\nu\) is the vague limit along \(i_j\), then for \(B\ge2\)
\[
 \begin{split}
 \liminf_j H_{i_j}(B)
   &\ge\int\min(B^3,\rho^3)\,d\nu\\
   &=\frac2{\zeta(3)}
       \left(\frac{a_{\rm torus}}{32}+
                  \sum_{d\ge2}a_dm(M_d)\right)\log B+O(1).
 \end{split}                                                       \tag{8}
\]
The inequality follows by taking continuous compactly supported
minorants. It is an equality with an ordinary limit if \(a=1\),
by weak convergence. The error is absolute. The same statement
at \(a=0\) uses zero coefficients. Consequently
\[
 \liminf_{B\to\infty}\frac{\limsup_i H_i(B)}{\log B}
                       \ge\frac{2(a-a_1)}{39\zeta(3)}.            \tag{9}
\]
In particular **arbitrarily slow divergence** of the truncated
third moment is allowed by the zero section argument whenever
the left hand side is zero. This includes growth
\(o(\log B)\). If that side vanishes, for each \(\delta>0\)
\[
            \Pi_i\{\min(\rho_U(q),\sigma_U(q))\ge\delta\}\to0 .
\]
Indeed the event maps into a compact set disjoint from the zero
section, by properness over the real linear space and the lattice
compactness criterion. If \(\sigma_U(q)\) is tight away from zero,
then \(\rho_U(q)\to0\) in probability. Escape of the linear
lattice would prevent this last inference. When arbitrary bad
prime factors are allowed as in Dec29FXAffineRigid, replace
\(q^{-4/3}\) in the normalization by \(D(q)^{1/3}q^{-4/3}\).
Since \(1\le D(q)\ll_n1\), vanishing of the left side in (9)
is unaffected.

The nested limits matter. A moving cutoff \(B_i\to\infty\)
with \(H_i(B_i)=o(\log B_i)\) alone cannot justify (9) with
zero left side. For example take the Haar affine law and move
all the mass with \(\rho>\log B_i\) to a fixed zero shift.
Its weak limit is the original Haar law, but the moving truncated
moment is \(O(1+\log\log B_i)\). This example illustrates the
limit issue at the level of real laws. A version using actual
cubic samples is given below.

## Independent local sampling forces the full logarithm

Suppose \(n\ne0\) is admissible. Use a cofinite set \(\mathcal P\)
of good primes for the [finite sampler](Dec30QCDraw.md#finite-sampling),
also omitting divisors of \(6nc\) for the fixed nonzero integer
\(c\) there. Use the following product law on the local points.

* Independently at each \(p\in\mathcal P\), choose slopes
  \((a_p,b_p)\bmod p\) uniformly on the sampler set
  \(S_p\subset(\mathbb F_p^\times)^2\), where
  \(|S_p|\ge p^2/24\). Lift them with independent uniform
  subsequent digits in both coordinates.
* Use a local lift \(U_p\) satisfying
  \[
      F(U_p)=n,\qquad
      c^2 U_{p,0}^2=a_p U_{p,2}^2,\qquad
      c^2 U_{p,1}^2=b_p U_{p,2}^2 .
  \]
  Choose one realizing triple modulo \(p\) for each slope pair.
  First lift the unit ratios \(U_{p,0}/U_{p,2}\) and
  \(U_{p,1}/U_{p,2}\) by the two square equations, and then lift
  \(U_{p,2}\) by the cubic equation. The coefficient multiplying
  \(U_{p,2}^3\) is a unit since \(p\nmid n\). The derivatives
  in all these lifts are units, so \(U_p\bmod p^e\) for \(e\ge1\)
  depends only on the slopes modulo \(p^e\).

Let \(q\) be independent of \(U\), supported on \(\mathcal P\),
and distributed by any \(\pi_i\) asymptotically invariant under
multiplication by each fixed \(s^3\), \(s\in\mathcal P\).
The laws \(\Pi_i\) then satisfy (7).

**Claim.** The real affine laws converge weakly to \(M_{\rm torus}\).
In particular
\[
  \lim_{i\to\infty}H_i(B)
        =\frac{\log B}{16\zeta(3)}+\kappa(M_{\rm torus})
                    +O(B^{-3/2})\qquad(B\to\infty).              \tag{10}
\]
This conclusion applies even if \(n\) has an integral representation.
It concerns independent local draws. It makes no assertion that a
particular coherent system with smaller heights cannot be chosen.

### Excluding every fixed torsion order

For \(d\ge1\) put \(\rho_d(q)=\min\{\|z\|_\infty:z\in
A_U(q)+d y_U(q)\}\). Before scaling, this coset is
\[
          \mathcal C_U^{[d]}(q)=dZ_q+
                    (\mathcal C_U(q)-\mathcal C_U(q))
                          \qquad(Z_q\in\mathcal C_U(q)).
\]
Thus it depends only on \(U\bmod q\). If \(b\mid q\), the coset
at \(q\) is contained in that at \(b\), by the corresponding
inclusion for \(\mathcal C_U\). Every point in the new coset
is congruent to \(dU\bmod q\). These facts hold even if \(d\)
and \(q\) have common factors.

Fix \(d\), \(\delta>0\) and \(p\in\mathcal P\) with \(p\nmid d\).
For deterministic \(b\), put \(q=bp^3\), \(e=v_p(b)\). The
unscaled difference lattice at \(q\) contains \(p^6\) times
that at \(b\), by the linear congruences in
[(4) of the coset argument](Dec29FXAffineRigid.md). Consequently
\(\sigma_U(q)\le p^2\sigma_U(b)\). Suppose
\[
                \sigma_U(q)>\delta,\qquad
                \rho_d(q)<\delta/(3p^6).                         \tag{11}
\]
A minimizer for \(\mathcal C_U^{[d]}(q)\) belongs to the base
coset at \(b\) and has norm below \(\delta b^{4/3}/(3p^2)\).
It is the unique base minimizer, since twice this norm is below
\(\sigma_U(b)b^{4/3}\). Select a base minimizer \(Z_b\) by any
fixed tie rule.

Condition on the other primes and on the two slopes at \(p\)
modulo \(p^e\). The triple \(Z_b\) is now fixed. For (11) to
hold, \(Z_b\equiv dU_p\bmod p^{e+3}\) is necessary. Since
\(d,U_{p,2}\) are units, this determines both slopes modulo
\(p^{e+3}\). For \(e\ge1\) this has probability at most \(p^{-6}\).
For \(e=0\) the probability is at most \(24p^{-6}\) using the
size of \(S_p\). Thus (11) has probability at most \(24p^{-6}\)
uniformly in \(b\).

Average over \(b\sim\pi_i\) and use (7). Inequalities (11) are
open conditions on the real affine lattice, since multiplying a
shift by \(d\) is continuous on the torus bundle. Every vague
limit \(\nu\) therefore satisfies
\[
             \nu\{\sigma>\delta,\ \rho_d=0\}\le24p^{-6}.
\]
Send \(p\) to infinity, then \(\delta\) to zero. This eliminates
all mass of order dividing \(d\), including order one. The
argument applies to each fixed \(d\), so the invariant measure
theorem leaves only the continuous shift law after normalization.
This step needs no tightness assumption.

### Ruling out escape

At the good primes Taylor expansion gives the concrete formula
\[
  A_U(q)=q^{-1/3}\{(x,y,z)\in\mathbb Z^3:
            ax+by+c^2z\equiv0\bmod q\},                           \tag{12}
\]
where \(a,b\) combine the local slopes by CRT. The finite
distribution of \((a,b)\bmod q\) is the same as in
[the incidence estimate](Dec30RN.md#averaging-1-in-a-short-box).
Indeed the reduced slopes are independent at distinct primes,
and in the finite sampler the higher digits are uniform on
their product by CRT.

We show, uniformly in \(q\) and \(0<\delta<1\), that
\[
              \Pr_U(\sigma_U(q)<\delta)\ll_n\delta^{5/2}.         \tag{13}
\]
The event is empty if \(\delta q^{1/3}<1\). Otherwise let
\(X=\lceil\max(1,c^2)\delta q^{1/3}\rceil\). If the event
occurs then \((x,y,c^2z)\) gives a nonzero vector of norm at
most \(X\) satisfying the standard slope test. For \(X\ge q^{1/6}\)
and \(q\) sufficiently large, apply
[(3) of Dec30RN](Dec30RN.md#averaging-1-in-a-short-box) to bound
its probability by \(O_n(X^3/q)=O_n(\delta^3)\). The additional
condition there holds since
\((\tau(q)24^{\omega(q)})^{16}=q^{o(1)}\).

For \(X<q^{1/6}\), group all nonzero test triples \(w\) by
\(g=\gcd(q,w_0,w_1,w_2)\le X\). There are at most
\(27(X/g)^3\) triples per group. After dividing by \(g\), a
hit at each \(p\mid q/g\) requires one of the first two
coordinates to be a unit modulo \(p\). At the first digit a
line has at most \(p\) points of \(S_p\), and every further
digit costs \(1/p\). The probability for the fixed triple
is at most \(24^{\omega(q)}g/q\). Summing over \(g\) gives
\(O_n(24^{\omega(q)}\delta^3)\). Since \(\delta<q^{-1/6}\),
the subpower factor is \(O(\delta^{-1/2})\). Enlarging constants
for the finitely many remaining \(q\) proves (13).

By properness over the real linear lattice and (13), all
subsequential limits have mass one. The exclusion of torsion
therefore gives the same real law \(M_{\rm torus}\) for every
limit. This proves the claim and (10) by bounded continuous
testing at fixed \(B\), followed by (1).

### Conditioning and moving cutoffs

The conclusion (10) remains true if the joint laws are replaced
by any laws satisfying (7) with densities uniformly bounded
relative to the independent sampling laws. Tightness and the
bound for (11) transfer with only a fixed multiplicative loss.
The same reasoning works with uniformly integrable densities,
by first discarding the part above a fixed threshold. In
particular one can condition on any event of the local systems
alone with probability bounded below, even varying with the
index. For every fixed bounded continuous real affine test
function, its \(\pi_i\)-average for a random \(U\) converges
in probability to its \(M_{\rm torus}\)-integral. Otherwise
one could condition on a positive or negative deviation bounded
away from zero along a subsequence of positive probability,
contradicting the preceding assertion.

For any sequence \(B_i\to\infty\), (10) implies \(H_i(B_i)\to
\infty\) by comparison with each fixed cutoff. The precise
coefficient in (10) also holds for some sufficiently slow
increasing diagonal \(B_i\), by using integer cutoffs one at a
time. There is no lower logarithmic rate valid for all moving
cutoffs. Take finite Følner boxes with maximal modulus \(Q_i\to
\infty\). The coset contains a representative of norm at most
\(q^2\) by reducing modulo \(q^2\). Thus \(H_i(B)\le Q_i^2\)
for every \(B\). Taking \(B_i=\exp(Q_i^3)\) gives
\(H_i(B_i)=o(\log B_i)\) despite (10).
