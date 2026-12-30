# Sharpness of the exponent for the quadratic tangent construction

This short paper argument uses the systems of local points from
[Dec30BAAnchor](Dec30BAAnchor.md). Fix \(n\ne0\) and \(m\ge2\)
such systems, with pairwise coprime denominators \(D_i>1\).
Write \(A_i/D_i\) for their respective rational anchors, \(U_{i,p}\)
for their assigned local points, and
\[
  M_i(q)=\min\{\|Z\|_\infty: Z\in\mathbb Z^3,\
              Z\equiv U_i\bmod q,\quad F(Z)\equiv n\bmod q^2\}.
\]
Here the minimum ranges over all ambient representatives.
We prove that infinitely many \(q\) satisfy
\[
       \min_{1\le i\le m}M_i(q)
                  \gg \left(\frac q{\log q}\right)^{1+1/(2m)}.    \tag{1}
\]
Thus no strict decrease of the height exponent in the upper
bound is possible by changing representatives for these fixed
systems. This is a statement for the construction, with no
corresponding lower bound claimed for general systems.

## Separation at a balanced modulus

For each \(i\) choose a prime \(p_i\mid D_i\) and let \(k_i\)
be the first power of \(p_i\) at least \(K\), with \(K\to\infty\).
Put \(q_0=\prod_i k_i\). Then \(q_0\asymp K^m\), \(k_i\asymp K\),
and \(k_i\) is the entire part of \(q_0\) supported on \(D_i\).
All the primes \(p_i\) are outside \(6n\).

Every representative at \(q_0\) for system \(i\) satisfies
\[
       J(A_i)\cdot Z-nD_i^2\equiv0\pmod{q_0^2/k_i}.               \tag{2}
\]
At \(p_i\) this holds modulo \(k_i\) since the assigned point
is on the tangent plane of \(A_i/D_i\). At \(p_j\), \(j\ne i\),
the local point is \(A_i/D_i\) itself. Taylor expansion at that
point and the cubic congruence give the tangent equation modulo
\(k_j^2\) since \(3D_i\) is a unit there.

We have \(q_0^2/k_i\gg K^{2m-1}\) and
\(q_0\sqrt K\ll K^{m+1/2}\). Since \(m\ge2\), (2) forces
exact equality in the plane equation for any representative of
norm at most \(q_0\sqrt K\) once \(K\) is large.

Two such representatives differ by \(q_0 V\) with \(V\) in
the integral difference plane. In the basis \(E_0,E_1\) from
Dec30BAAnchor, the coordinates of \(V\) lie in the rank-two
correction lattice \(L_{k_i}\), by subtracting the cubic
congruences and reducing at \(p_i\) after division by \(q_0\).
The quadratic norm argument gives \(\|V\|_\infty\gg\sqrt K\)
if \(V\ne0\). Choose a fixed \(0<c<1\) sufficiently small for
all \(m\) systems. For each system there is therefore **at most
one** representative at \(q_0\) of norm below \(c q_0\sqrt K\).

## A short range of multipliers

Put \(D=\prod_i D_i\), and test all \(1\le b\le B\) prime to
\(D\), where \(B=\lceil C\log K\rceil\) for a fixed large \(C\).
Suppose every such \(b\) permits some \(i\) with
\(M_i(q_0 b)<c q_0\sqrt K\), and assign \(b\) to one such \(i\).
Its witness is a representative at \(q_0\), so all witnesses
assigned to the same \(i\) are a single point \(Z_i\).
Every \(b\) assigned there divides all entries of
\(D_i Z_i-A_i\), because the local point at every prime of
\(b\) is \(A_i/D_i\). This vector is nonzero as the anchor
has nontrivial reduced denominator. Thus the least common multiple
of the assigned \(b\)'s is \(O(q_0\sqrt K)\) for each \(i\),
using one for an empty list. It follows that
\[
       \operatorname{lcm}_{b\le B,\ (b,D)=1} b
                   \ll K^{m(m+1/2)}.                             \tag{3}
\]

On the other hand \(\operatorname{lcm}(1,\ldots,B)\ge2^{B-1}\).
Indeed each \(B\binom{B-1}j\) divides this least common multiple.
For each \(p^a\le B\) the difference of factorial valuation
summands is
\[
   \left\lfloor\frac B{p^a}\right\rfloor
   -\left\lfloor\frac j{p^a}\right\rfloor
   -\left\lfloor\frac{B-1-j}{p^a}\right\rfloor\le1 ,
\]
and larger powers contribute zero. Take the largest binomial
coefficient and use the sum \(2^{B-1}\). Removing the primes of
\(D\) costs a factor at most \(B^{\omega(D)}\). This contradicts
(3) for sufficiently large fixed \(C\) and \(K\to\infty\).

Consequently a tested \(q=q_0 b\) has all \(M_i(q)\ge c q_0\sqrt K\).
Since \(q_0\gg q/\log q\) and \(\sqrt K\asymp q_0^{1/(2m)}\),
this proves (1).
