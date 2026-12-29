# Nonrational limits at a positive density of primes

Put \(F(X)=\sum X_i^3,\ J(X)=(X_i^2)_i,\ [W,X]=W\cdot J(X)\).
Use maximum norms.

**Theorem.** For any nonzero integer \(n\) outside \(4,5\bmod9\),
there is a single \(U\in\widehat{\mathbb Z}^3\) with \(F(U)=n\), and
integer representatives \(T(q)\) at **all** positive moduli, satisfying
\[
    T(q)\equiv U\bmod q,\qquad F(T(q))\equiv n\bmod q^2,\qquad
    \|T(q)\|\ll_\epsilon q^{7/5+\epsilon}
\]
for every \(\epsilon>0\). At a set of primes of relative natural
density \(1/2\) the three entries of \(J(U_p)\) are linearly independent
over \(\mathbb Q\). In particular \(U_p\) is not rational at any of those
primes. At the remaining primes \(U_p\) equals a single rational point
\(P\). One can require this last equality at any prescribed finite set
of primes.

Here and below the implicit constants can depend on the construction
and on the level. This extends the [all-moduli estimate](Dec29Seven.md)
in which the local limits away from a finite set are all rational.
The new construction has a fixed tangent-plane condition
\([U_p,P]=n\) everywhere, despite varying on a set of primes of
positive density. It does not attain the smaller exponent and constant
of the [recovery criterion](Dec29FXMeshConverse.md).

## Choosing a node

We can take \(P=A/D_0\), where \(A=(X,Y,Z)\), \(D_0\ne0\) are integral,
\(XYZ\ne0,\ F(A)=nD_0^3,\ (D_0,6nXYZ)=1\), avoiding in \(D_0\)
the prescribed primes. We further require
\[
                        -n P_1P_2P_3\notin\mathbb Q^{\times2}.       \tag{1}
\]
For \(n=m^3\) use \(P=(9m,-8m,-6m)\). Otherwise use the integral
binary cubic pencil of the [uniform construction](UniformAllTargets.lean),
with [pencil conditions](UniformPrimeProgressions.lean) and
[base condition](UniformFirstBaseFree.lean). We recall why a
specialization with (1) follows. In homogeneous variables \((x,y)\)
the four coordinates have an irreducible cubic denominator \(D(x,y)\)
with coprime first and last coefficients, and one numerator with
bounded gcd with it at primitive arguments. In particular the map is
nonconstant. No coordinate ratio is constant, since on fixing it a
nonconstant remaining pair would map the parameter line to a smooth
plane cubic, impossible in characteristic zero. Here the noncube
assumption excludes a zero right side. Consequently the three
numerators are individually coprime to the denominator over
\(\mathbb Q[x,y]\). Their resultants have only finitely many prime
divisors. Include these primes, those of \(6n\) and the prescribed
ones in a finite set \(E\).

Pick a prime outside \(E\) where \(D(x,1)\) has a simple root. There
are infinitely many by the elementary fact that a nonconstant integral
polynomial has infinitely many prime divisors of its values, excluding
the finitely many primes of its discriminant. To recall that fact, if
all primes were in a finite list of product \(L\), fix a nonzero value
\(c=f(a)\). Then \(f(a+cLt)/c\) is integral and \(1\bmod L\), yet
unbounded. At the chosen prime prescribe a lift of the root with
valuation of the value exactly one. At each \(p\in E\) choose the
endpoint \((1:0)\) or \((0:1)\) where the denominator is a unit.
Use \(y\) equal to the product of the primes requiring \((1:0)\),
and choose \(x\) by CRT with the stated projective residues. Then
\((x,y)=1\). Avoid the finitely many roots of the numerators. This
gives the required coprimalities, and at the chosen prime the quantity
in (1) has valuation \(-3\).

Take
\[
 L=X^2,\quad e=L A-(nD_0^3,0,0),\quad u=(Y^2,-X^2,0),\quad w=(0,0,1).
\]
Thus \(e,u\) span the plane of directions annihilating \(J(P)\).
Let \(M\) have rows \(e,u,w\). Its determinant is \(X^2 Z^3\).
The quadratic on that plane given by \(V\mapsto [P,V]\) has
discriminant square class (1). Indeed \(P\) is orthogonal to the
plane for the diagonal bilinear form of \(P\), and has norm \(n\).
In particular \(Q(s)=[P,se+u]\) is irreducible quadratic.
Let \(C(s)=F(se+u)\). It is coprime to \(Q\). A common root
would give an affine line of constant level through \(P\), and the
four cubes of the coordinate forms and the parameter homogenizing
coordinate would have to cancel in proportional pairs. This follows
by the Vandermonde determinant on up to four distinct linear forms
in two variables, after grouping proportional forms. The line would
require the cube of some coordinate of \(P\) to equal \(n\). Our
noncube assumption or the explicit choice at a cube excludes this.

## Local choices

At the primes of \(D_0\) use exactly the branch in
[the all-moduli construction](Dec29Seven.md#the-local-directions).
Here \(a=[e,U_p]\) is a unit, \(t=[u,U_p]/a\) ranges over one
fixed residue class modulo \(p\), and \(g=[w,U_p]/a\) has integral
Taylor coefficients there with \(g'\) an isometry. Write \(h_p=0\)
for these primes.

At each remaining sufficiently large prime where \(Q\) splits, omitting
the prescribed finite set, select one of its roots \(s_0\) in
\(\mathbb Z_p\) and put \(t_0=-s_0\). These primes have relative natural
density \(1/2\) by the prime number theorem in progressions for the
nontrivial quadratic character of (1). We can and do omit the finitely
many primes where any of the coprimalities or nonvanishings below fail
on reduction. In particular \(M\) is invertible, \(Q'(s_0),C(s_0)\)
and \(P_3\) are units, and \(p\ge5\). Set
\[
             h_p=\lceil\log p\rceil .
\]
Prime divisors of \(D_0\) and the selected split primes together will
be called the variable primes. At every other prime take \(U_p=P\).

We describe the varying branch at a selected split prime. Put
\[
 V=se+u,\quad r=-3Q(s)/C(s),\qquad U_p=P+rV,\quad a=[e,U_p].
\]
It satisfies \(F(U_p)=n,\ [U_p,P]=n\), and
\[
          [V,U_p]=r^2 C/3,\qquad a=-r'r C/3,\qquad
                 t=[u,U_p]/a=-s-r/r' .                              \tag{2}
\]
The first identity follows by expansion, and the next by differentiating
the level. The last uses \([V,U_p]=s a+[u,U_p]\). Here \(r\) has a
simple zero with unit derivative at \(s_0\). Thus \(t\) has derivative
\(-2\) at \(s_0\), and gives a bijection of residue classes onto
\(t_0+p\mathbb Z_p\). Indeed its power series about \(s_0\) has integral
coefficients with invertible linear term and the inverse follows
recursively. As functions of \(t\),
\[
          v_p(a)=v_p(t-t_0),\qquad
          g(t)=\frac{[w,U_p]}a=\frac{\lambda}{t-t_0}+H(t-t_0)
\]
with \(\lambda\) a unit and \(H\) having integral coefficients.
Choose \(t=t_0+p^{h_p}\xi_p\), with \(\xi_p\) uniform in the units
whose reductions belong to a set containing one element from each
opposite pair of nonzero residues. Then \(U_p\equiv P\bmod p^{h_p}\).
The function
\[
   \xi_p\longmapsto p^{h_p}g(t_0+p^{h_p}\xi_p)
       =\lambda/\xi_p+p^{h_p}H(p^{h_p}\xi_p)
\]
and its derivative are both isometries on the allowed set, by taking
differences and using that the sum of any two allowed units is a unit.
Its derivative is everywhere a unit. The Taylor coefficients about
each allowed point are integral.

Use independent choices at all the variable primes, with uniform
higher digits at the primes of \(D_0\) as well. Almost surely there is
no nonzero rational linear relation among \(1,t,g(t)\) at any variable
prime. At a split prime the pole and local invertibility exclude any
identity, and at the primes of \(D_0\) the derivative property excludes
one. Each relation has only finitely many solutions since both functions
come from rational parameters on the tangent cubic. Countable union
over relations and primes gives the assertion. Since \(M\) is invertible
over \(\mathbb Q\), this proves the independence property.

## A denominator depending on the precision

For any positive integer \(B\) supported on variable primes put
\[
                   D=D(B)=\prod_{p\mid B}p^{h_p}.
\]
When \(p\mid D_0\) take \(t_0=0\). At the primes of \(B\) write
\[
      t=t_0+D\xi,\qquad f(\xi)=D g(t_0+D\xi).
\]
At each \(p\mid B\) the change from the previous choice to \(\xi\)
amounts to a unit rescaling. The function \(f\) has integral Taylor
coefficients, and \(f'\) preserves distances on the allowed classes.
At \(p\mid D\) also \(f\) preserves distances and \(f'\) is a unit.
Use CRT for all these functions. The number of equally likely
residues of \(\xi\bmod B\) is \(B^{1-o(1)}\), since the losses are
at most a fixed factor at each prime, with a further fixed factor
at the primes of \(D_0\). We use the usual divisor bound
\(\tau(B)\le B^{o(1)}\), which follows for each fixed \(\eta>0\)
by bounding \(k+1\le p^{\eta k}\) away from finitely many primes,
and using a constant at each remaining prime.

Two consequences of \(h_p\to\infty\) will be useful. For every
\(\eta>0\),
\[
       \sum_B(DB)^{-\eta}<\infty,\qquad
           \operatorname{rad}(B)\ll_\eta D^\eta.                    \tag{3}
\]
The first follows by the Euler product, since the sum over positive
exponents at \(p\) is \(p^{-\eta(h_p+1)}/(1-p^{-\eta})\).
The second follows one prime at a time. All sums over moduli \(B\)
or \(N\) in the probabilistic argument use only the variable primes.

If \(d\mid D\), the lattice \(j\equiv t_0 m\bmod d\) in
\(\mathbb Z^2\) has minimum \(\gg\sqrt d\). Indeed the fixed
homogeneous quadratic corresponding to \(Q(-T)\), cleared of
denominators, is nonzero on every nonzero integer pair and its
value is divisible by \(d\). Hence the number of nonzero pairs of
size at most \(Y\) is \(O(Y^2/d)\), by separation, including when
\(Y\) is below the minimum.

Consequently if \(1\le Y<B\),
\[
 \Pr\big[\rho(B)\le Y\big]\ll B^{o(1)} Y^2/B,\quad
 \rho(B)=\min_{(m,j)\ne(0,0),\ j\equiv tm\bmod B}\max(|m|,|j|).       \tag{4}
\]
First suppose \(m\) is coprime to \(B\). Put \(d=(D,B)\). There
are \(O(Y^2/d)\) possible pairs from the congruence modulo \(d\),
and each allows at most \(d\) residues of \(\xi\bmod B\).
For \(l=(m,B)\) divide both coordinates and the modulus by \(l\),
and use the unit bound at \(B/l\) with \(Y/l\). The value \(m=0\)
is impossible, and the resulting divisor sum costs \(B^{o(1)}\).
Equation (3) and summation over \(B\) now give almost surely
\[
                     \rho(B)\gg_\epsilon \sqrt B\,(DB)^{-\epsilon}
                                                                    \tag{5}
\]
for every \(\epsilon>0\). We take countably many positive \(\epsilon\)
tending to zero. Summable event probabilities imply only finitely
many occurrences by bounding the probability of any tail.

## The paired lattices

Let \(B=N^2,\ D=D(N),\ d=(N,D)\). We study
\(S=GD\le\sqrt N\), with \(G\) a positive integer coprime to \(N\).
For allowed \(\tau\bmod N\) use arbitrary lifts of \(t_\tau=t_0+D\tau\),
\(f_\tau=f(\tau), f'_\tau=f'(\tau)\) to precision \(N^2\), taking
these three evaluations at one common lift. For \(m,j,k\in\mathbb Z\)
let \(\mathcal L_{\tau,G}\) consist of \((m,j,k/S)\) satisfying, for
some \(\delta\bmod N\),
\[
      j\equiv m t_\tau+ND\delta,\qquad
      k\equiv Gm f_\tau+NG f'_\tau\delta \pmod {N^2}.                \tag{6}
\]
The parameter \(\delta\) is uniquely determined since
\((D,G f'_\tau,N)=1\). The covolume is \(N^3/S\). Its scaled dual
\(\mathcal D_{\tau,G}=N^2\mathcal L_{\tau,G}^*\) is the lattice of
integers \((a,b,c)\) satisfying
\[
 \begin{split}
 S&\mid c,\\
 a+bt_\tau+(c/D)f_\tau &\equiv 0\bmod N^2,\\
 D b+(c/D)f'_\tau &\equiv 0\bmod N .
 \end{split}                                                        \tag{7}
\]
Indeed (6) is generated by the two columns in \(m,\delta\) and
the changes by \(N^2\) in \(j,k\). The dual has covolume \(N^3 S\).
Cross products in \(\mathcal L\) lie in \((N/S)\mathcal D\);
those in \(\mathcal D\) lie in \(NS\mathcal L\), by determinants.

Write \(\lambda_{\tau,G},\mu_{\tau,G}\) for their minima.
We use the [three-dimensional box bound](Dec29Seven.md#three-lattice-bounds)
\[
 \#\{v\in \mathcal L:\|v\|\le R\}
 \ll 1+R/\lambda+ R^2 S/(N\mu)+R^3 S/N^3,                           \tag{8}
\]
and its dual with \(\lambda,\mu\) interchanged and \(S\) replaced
by \(1/S\). The four terms bound the respective cases of rank
zero, one, two and three. The cross product bound gives the least
area in rank two.

First,
\[
                     \sum_\tau 1/\lambda_{\tau,G}
                                  \ll N^{1/2+o(1)}.                 \tag{9}
\]
When \(m=j=0\) a nonzero vector has \(|k|/S\ge N/S\ge\sqrt N\).
Otherwise the projection satisfies the congruence in (4) at \(N\).
Thus all minima are at least one, and the number of \(\tau\) with
minimum at most \(Y<\sqrt N\) is \(\ll Y^2 N^{o(1)}\) by (4).
Summing the reciprocals over dyadic ranges proves (9).

We claim
\[
          \sum_{G\le\sqrt N/D,\ (G,N)=1}\sum_\tau 1/\mu_{\tau,G}
                         \ll N^{o(1)}\sqrt{N/D}.                    \tag{10}
\]
Here the gain with \(D\) will be essential. When \(c=0\), (7)
gives \((a,b)=(N/d)(a',b')\) with \(a'+b't_0\equiv0\bmod d\).
Every nonzero vector of this type has size \(\gg N/\sqrt d\),
by the same quadratic lower bound as in (4). Thus the contribution
from minima attained in this way is
\(O((\sqrt N/D)\sqrt d)=O(\sqrt{N/D})\). Minima at least \(N\)
cost at most \(\sqrt N/D\).

For the remaining minima, every witness is in \(\mathcal D_{\tau,1}\)
and determines \(G\) up to a divisor of the nonzero \(c\). We count
pairs consisting of \(\tau\) and one such vector of size at most
\(Y\le N\). Necessarily \(d\mid c/D\), since \(f'_\tau\) is a unit at
the primes of \(D\). Write \(c=D d l\), \(l\ne0\). Then
\[
                    (D/d)b+l f'_\tau\equiv0\bmod N/d .
\]
With \(g=(l,N/d)\) we have \(g\mid b\), since \(D/d\) is coprime
to \(N/d\). Given \(b,l\), there are at most \(d g\) choices of \(\tau\)
by the isometry property, and \(O(1)\) of \(a\) at each such \(\tau\).
For each \(g\) there are at most \(2Y/(D d g)\) choices of \(l\)
and \(3Y/g\) of \(b\) whenever a nonzero \(l\) occurs. Thus the number
of these pairs is
\[
                              \ll N^{o(1)}Y^2/D.                    \tag{11}
\]
In particular, summing reciprocal minima for \(G=1\) up to
\(Y=\sqrt{N D}\), and using the trivial count \(N\) for larger
minima, gives
\[
                        \sum_\tau1/\mu_{\tau,1}
                                \ll N^{o(1)}\sqrt{N/D}.
\]
Here the horizontal vectors cost \(O(\sqrt d)\), which is allowed
because \(d\le D\le\sqrt N\).

For \(\sqrt{N D}\le Y\le N\), apply the dual of (8) at \(G=1\)
using (9) and the last estimate. The number of pairs is bounded by
\[
 \ll N^{o(1)}
  \left(N+Y\sqrt{N/D}+\frac{Y^2\sqrt N}{ND}+
                                      \frac{Y^3}{N^2D}\right)
 \ll N^{o(1)}Y\sqrt{N/D}.
\]
For \(Y\le\sqrt{N D}\) this same bound follows from (11).
Summing dyadic ranges and allowing the divisor multiplicity of \(G\)
proves (10).

## Excluding simultaneous short vectors

Fix \(0<\eta<1/4\). Take a dyadic range \(U\le S<2U\) with
\(S=GD\le\sqrt N,\ (G,N)=1\), and put
\[
                      R=N^{6/5-\eta}U^{-2/5}.
\]
We count allowed \(\xi\bmod N^2\) giving, at any such \(G\),
\[
 (m,N)=1,\qquad j\equiv mt,\qquad k\equiv Gm f(\xi)\pmod{N^2},
 \qquad \max(|m|,|j|,|k|/S)\le R.                                  \tag{12}
\]
Each witness with \(\xi\equiv\tau\bmod N\) lies in (6) by Taylor
expansion, using \(\delta=m(\xi-\tau)/N\). Each point at fixed
\(G\) determines at most one allowed \(\xi\bmod N^2\). Use \(j/m\)
at primes where \(D\) is invertible and \(k/(Gm)\) with the isometry
of \(f\) where it is not.

There are \(O(U/D)\) possible \(G\) in any nonempty range.
Summing (8) with (9) and (10), the count is
\[
 \ll N^{o(1)}
 \left(
    NU/D+ RU\sqrt N/D +\frac{R^2 U}{\sqrt{N D}}
                                +\frac{R^3 U^2}{N^2D}\right)
 \ll N^{2-\eta+o(1)}D^{-1/2}.                                     \tag{13}
\]
For the last inequality the four terms without the \(D\)-factors
are bounded respectively by \(N^{3/2},N^{2-\eta},N^{2-2\eta}\)
and \(N^{2-3\eta}\), using \(U\le\sqrt N\).
Divide by \(N^{2-o(1)}\) and sum over the dyadic ranges and all \(N\).
This is summable by (3), with \(B=N\). Almost surely no such witness
occurs at large \(N\), simultaneously for a countable sequence
\(\eta\to0\) with its own thresholds. Fix local choices with these
properties, (5) and the stated independence of the squared entries.

## Applying the count at all moduli

For a given positive \(q\), call a variable prime active if
\(v_p(q)>h_p\). Put
\[
        B=\prod_{p\ {\rm active}}p^{v_p(q)-h_p},\qquad
        D=D(B),\qquad q=G D B=S B.
\]
In particular \((G,B)=1\). At active primes use \(J_0=J(U_p)\)
locally, which is primitive there. At the remaining prime powers
in \(q\) use for \(J_0\) the primitive rational direction
\(J(A)/\gcd_i A_i^2\), since \(U_p\equiv P\) at that precision.
The combined direction is primitive modulo \(q\), and \(J(U)\)
is a local multiple of it. Put
\[
 \Lambda=\{v\in\mathbb Z^3:v\equiv k_0 J_0\bmod q\text{ for some }k_0\},
 \qquad
 \Gamma=\{w'\in\mathbb Z^3:w'\cdot J_0\equiv0\bmod q\}.
\]

We first suppose \(S<B^{1/4}\). For \(0\ne v\in\Lambda\)
we can write
\[
  M v=(Sm,Sj,k),\quad j\equiv tm,\quad k\equiv Gm f(\xi)\pmod B.     \tag{14}
\]
Indeed the first two entries vanish modulo \(G\). At an active
prime the first two entries of \(M J_0\) are \(a,at\), with
\(a\) of valuation \(h_p\), and the last entry is \(ag\).
Dividing the first congruence by \(p^{h_p}\) and using the
definitions of \(t,f\) gives (14) locally.

If \(m=j=0\) then \(|k|\ge B\), sufficient since \(q<B^{5/4}\).
Otherwise let \(l=(m,B)\). Divide \(m,j,k,B\) by \(l\), denoting
the results by primes. Then \((m',B')=1\). Keep \(S\) unchanged
and put \(D'=D(B')\), \(G'=S/D'\). The reduced congruences have the
form (14) with \(B',D',G'\), since at retained primes the expressions
\(t\) and \(G f=Sg\) are unchanged. In particular \(G'\) is
coprime to \(B'\). We show
\[
      \max(S|m'|,S|j'|,|k'|)\gg_\epsilon (S B')^{3/5-\epsilon}.      \tag{15}
\]

Write \(B'=N^2 b\) with \(b\) squarefree, so
\(b\ll_\eta (D')^\eta\) for each \(\eta>0\) by (3).
If \(S\ge\sqrt N\), use (5) at \(B'\), including the trivial
case \(B'=1\). This bounds the left side below by
\[
       \gg_\eta S\sqrt{B'}(S B')^{-\eta}
        \ge (S B')^{3/5-\eta} b^{-1/10}
\]
up to the same constant, since \(S^4\ge N^2=B'/b\).
Otherwise restrict the congruences to \(N^2\), again replacing
\(D',G'\) by \(D(N),S/D(N)\). The exclusion of (12) gives
\[
     \max(S|m'|,S|j'|,|k'|)
       \gg_\eta S^{3/5} N^{6/5-\eta}
       =(S B')^{3/5} b^{-3/5} N^{-\eta}.
\]
Bounded exceptional \(N\) have bounded \(S\) in this case,
so a constant suffices. Taking \(\eta\) small proves (15).
Multiplication by \(l\) gives
\(\|v\|\gg_\epsilon q^{3/5-\epsilon}\), since \(M\) is fixed.

The [lattice transference estimate](Dec29Seven.md#three-lattice-bounds)
now supplies three independent elements of \(\Gamma\) of size
\(O_\epsilon(q^{2/5+\epsilon})\). For clarity, cross products in
\(\Gamma\) are in \(\Lambda\), and \(\Gamma\) has index \(q\).
If the minimum in \(\Lambda\) is \(a_0\), the shortest length \(b_0\)
in \(\Gamma\) satisfies \(a_0\ll\sqrt{q b_0}\) by finding a vector
off a shortest line in a box of radius \(C\sqrt{q/b_0}\) by
pigeonhole. Now a box of radius \(C' q/a_0\) contains
\(\gg (C'q/a_0)^3/q\) vectors by the same argument, ruling out
rank at most two by (8) in its general lattice form, for large \(C'\).
Start with any integer representative of \(U\bmod q^2\), and subtract
integer combinations of \(q\) times the three vectors, by rounding in
their real basis. The height is \(O_\epsilon(q^{7/5+\epsilon})\).
These changes preserve the cubic congruence by expansion, since
the directions are in \(\Gamma\).

When \(S\ge B^{1/4}\), first choose a representative of
\(U\bmod q^2\) on the rational plane \([T,P]=n\).
The primitive integral normal has integral constant term since the
plane contains a point in every \(\mathbb Z_p^3\).
A correction by \(q^2\) times a multiple of a Bézout vector for that
normal therefore suffices. The plane directions
\(m e+j u\) with \(m+t j\equiv0\bmod B\) belong to \(\Gamma\).
The minimum of this two-dimensional congruence lattice is \(\rho(B)\)
by switching and negating coordinates. Its index is \(B\), so
pigeonhole in a box of radius \(C B/\rho(B)\) gives two independent
pairs, since the number on one line is at most one plus twice the
radius divided by \(\rho(B)\). By (5) these vectors have size
\(O_\epsilon(\sqrt B\, q^\epsilon)\). Round in the plane relative to
\(P\) with \(q\) times those vectors. The result has size
\[
       O_\epsilon(q^{1+\epsilon}\sqrt B)
                         =O_\epsilon(q^{7/5+\epsilon}).
\]
At every \(q\) take a representative of minimum size with the two
required congruences, independently of \(\epsilon\). All these
representatives give the same \(U\) at their respective precisions,
hence are compatible.

## Lean coverage

[MovingSlope](Dec29FXMovingSlope.lean) checks the level and slope
identities (2) and the factorizations giving the slope derivative
and simple pole at the node, after clearing denominators and assuming
the displayed equations for \(r,r'\).
[MovingBases](Dec29FXMovingBases.lean) constructs integral bases
for (6) scaled by \(S\) and for (7), verifies membership in both
directions, and proves the pairing, determinant and cross product
identities. The prime and node choices, local analysis, lattice
counts, probability bounds and the simultaneous construction are
on paper. The integral determinant calculations for a strengthened
estimate are covered in [Cluster](Dec29FXCluster.md).
