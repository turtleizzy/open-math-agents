# Rounding to a real pole of the rotated secant

Let \(n\) be cube-free, \(n\equiv2,3,6,7\bmod9\), with \(n\ne\pm2\).
Use the [exact test](Dec30QCExact.md) for a rational input of the
rotated secant. Write
\[
  g=p/(dc),\quad z=b/c,\quad B=b^3,\quad N=nc^3,\quad
  \Theta=8B^2+11BN+8N^2.
\]
Fix a compact subset of \((\mathbb R^\times)^2\) containing
\((g,z)\). This note concerns **all successful inputs** in that set.
The constants in estimates can depend on the set and on \(n\).

**Theorem on paper.** Put
\[
 \Delta(g,z)=(4z^3+5n)g^6-(4z^6+10nz^3+13n^2)g^3+(z^3-n)^3.
\]
Then
\[
                 |\Delta(g,z)|\ll (cd)^{-21/20}.                 \tag{1}
\]
On a compact set where the real roots \(r\) of \(\Delta(r,z)=0\)
that meet the set are simple, every sufficiently large \(cd\) has
\[
               |p-cd\,r|\ll (cd)^{-1/20}
\]
for some such root at the given \(z\), allowing a small neighborhood
of the set for the root. Thus \(p\) is given by ordinary nearest-integer
rounding on one of at most two real branches. This is an asymptotic
restriction. The argument uses Siegel's theorem and gives no effective
threshold. It neither finds a successful input for every level nor
bounds arbitrary integral triples.

## The input equations

Here \(b\ne0\), \(c,d>0\), \(\gcd(b,c)=\gcd(p,bcd)=1\), and
\[
 pv=B-N,\qquad 2p^2+9bct=d^3v,\qquad d\mid\Theta .
\]
Define
\[
 J=9b^2t^2v-3pnc(p^2+6bct)-3n^2d^3c^4,\qquad Z=3pn(B+N).
\]
By the test, \(J\mid Z\), \(JZ\ne0\), \(\gcd(d,J)=1\) and the
output pair sum is \(S=d^2 Z/J\). The [pole identity](Dec30QCApproachPole.lean)
is
\[
             \Delta(g,z)=9g^3 J/(d^3 c^4).
\]
It will suffice to show \(|J|\ll c^{59/20}d^{39/20}\).
On the compact set we have
\[
 |b|\asymp c,\qquad |p|\asymp cd,\qquad |v|\ll c^2/d,\qquad |t|\ll d^2.
\]

## Two sets of points

Assign weights to the six variables as follows.

|Variable| \(b\) | \(c\) | \(p\) | \(v\) | \(t\) | \(d\) |
|---|---:|---:|---:|---:|---:|---:|
|First|1|1|1|2|0|0|
|Second|0|0|1|−1|2|1|

Use the quotient over \(\mathbb Q\) by the two input equations.
On the chart \(b=d=1\), the normalized variables are
\[
 C=c/b,\quad P=p/(bd),\quad V=dv/b^2,\quad R=t/d^2,
 \qquad PV=1-nC^3,\qquad 2P^2+9CR=V.
\]
Use \(J_0=J/(b^4d^3),\ Z_0=Z/(b^4d)\). The common zeros of
\(J_0,Z_0\) are the following 27 geometric points, nine per row.

| \(P\) | \(nC^3\) | further specification |
|---|---:|---|
|0|1|\(27R^3=n\)|
|\(P^3=1\)|−1|\(R=0\)|
|\(P^3=-8\)|−1|\(R=-P^2/(4C)\)|

Indeed \(Z_0=3Pn(1+nC^3)\). At \(P=0\), \(J_0=3C(27R^3-n)\).
At \(nC^3=-1\) we have \(9C^2P^3J_0=-(P^3-1)(P^3+8)\).
[Pin calculation](Dec30QCApproachPins.lean)
The two functions \(J_0,Z_0\) are local parameters at each point.
In the first row use the local coordinates \(P,R\), in the last two
use \(P,C\). All the displayed roots are simple.

The other chart uses \(b=p=1\). It has coordinates
\[
   C=c/b,\quad D=bd/p,\quad V_*=pv/b^3,\quad R_*=b^2 t/p^2.
\]
Here \(V_*=1-nC^3,\ 9CR_*=D^3 V_*-2\).
The functions \(D,\Theta_0=\Theta/b^6=8+11nC^3+8n^2C^6\)
cut out six simple points at \(D=0\), since \(C\ne0\) there and
the sextic is squarefree.

## Interpolation

Take a form \(\Phi\) of weights \((5900,5375)\). Impose order 2000
at the 27 points on the first chart and order 1475 at the six
points on the second. The number of rational linear conditions is at most
\[
                 27\binom{2001}{2}+6\binom{1476}{2}=60558300 .     \tag{2}
\]
Indeed each point is smooth on its chart. Over the algebraic closure
these are the Taylor coefficients in two variables of total degree below
the given order. Both sets of conditions are defined over \(\mathbb Q\).
Equivalently the forms lie locally in the respective powers of
\((J_0,Z_0)\) and \((D,\Theta_0)\). These are also the powers of the
ideals on the two affine charts, since membership can be tested at
each maximal ideal and the ideals are units off their listed points.

Use monomials
\[
 b^a c^{5900-a-j-2l} p^j v^l t^k d^{5375-j+l-2k},\quad
 a=0,1,2,\quad j,e=0,1,\quad l=2i+e,\quad
 0\le i<1474,\quad 0\le k<2688+i .
\]
There are \(12\cdot737\cdot6849=60572556\), by pairing \(i\)
and \(1473-i\). All exponents are nonnegative.
[Indices, count and linear kernel](Dec30QCApproachCount.lean)

They are independent in the quotient. For instance use a monomial
order with weights \(3,1,3,1,1,1\) in the table order and break ties
lexicographically. The leading monomials \(b^3,p^2\) are coprime,
so the two equations give a Gröbner basis. In particular the quotient
is free of rank six over \(\mathbb Q[c,v,t,d]\). Both \(b\) and \(p\)
are non-zero-divisors. For \(b\) its multiplication matrix is invertible
at \(c=1,v=t=0,d=1\), and for \(p\) take \(c=v=d=1,t=0\).
Thus after inverting \(b,c,p,d\), where \(t,v\) can be eliminated,
independence persists. Homogeneity preserves it upon setting \(b=d=1\)
since the two scalings can normalize any nonzero \(b,d\).

Consequently a nonzero \(\Phi\) exists. Clear fixed coefficient
denominators. On the first chart the ideal membership yields
\(J^{2000}\mid A (bd)^a\Phi\) at successful inputs, for a fixed
integer \(A\ne0\) and an exponent \(a\ge0\). This follows by clearing
denominators in an expression as a sum of multiples of
\(J_0^i Z_0^{2000-i}\), using \(J\mid Z\). On the second chart it gives
\(d^{1475}\mid A (bcp)^k\Phi\) after increasing \(A\), using
\(d\mid\Theta\). The two extra factors can be removed at a cost
depending only on \(n\) and the exponents. Indeed \(b\) divides
\(3n-Ju\) for some integer \(u\), \(\gcd(d,bc)\mid 2\),
and \(\gcd(d,pJ)=1\).
[Clearing both charts](Dec30QCApproachTransfer.lean)
Hence
\[
                   J^{2000}d^{1475}\mid A'\Phi
\]
with \(A'\) fixed and nonzero. If \(\Phi\ne0\) at the point, use
\(|\Phi|\ll c^{5900}d^{5375}\) to get the claimed estimate on \(J\).
Otherwise the input lies on one of finitely many fixed plane curves
in \((g,z)\), by independence and elimination.

## Removing the curves

Suppose an infinite sequence on one such curve violates the bound
on \(J\) by an unbounded factor. Pass to a subsequence tending to
a fixed input of the compact set. Then \(cd\to\infty\).
The limit either has \(\Delta=0\) or has bounded \(S\) on the sequence.
In fact a bounded \(S\) anywhere on the sequence gives bounded integral
outputs by the linear return equations and the compactness assumptions.
This gives only finitely many inputs. For a fixed output the
[inverse equation](Dec30Secant.md) gives finitely many \(z\) because
\(S\ne0\) and \(S^3+4u^3\ne0\), where \(u\) is the third output.
At fixed \(z\) there are finitely many \(p,d\) by the divisor tests.
Thus \(|S|\to\infty\) after passage to a subsequence.

Take the geometrically irreducible curve containing the sequence.
It is defined over \(\mathbb Q\), since a distinct Galois conjugate
would meet it in finitely many points. On its smooth normalization,
\(S\) is a nonconstant rational function with infinitely many integral
values at rational points. By [Siegel's theorem in the form of Levin,
Theorem 1.1](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.818.pdf#page=2)
the normalization is \(\mathbb P^1\) and there are at most two
geometric poles. We can pass to a limiting pole on the real normalization.
At it \(g,z\) are both finite and nonzero.

Write \(z=b/c,\ g=p/r\) with primitive homogeneous binary forms over
\(\mathbb Q\), using degrees \(h\) and \(h+k\) for the two pairs.
Now \(b,c,p,r\) are all nonzero at the limiting pole and \(h>0\) by
the finite test at fixed \(z\). At primitive integral arguments of
height \(L\), the values of either pair differ from the corresponding
primitive integer pair by a factor in a fixed finite subset of
\(\mathbb Q^\times\), by the nonzero resultant. In particular
\[
                        c_{\rm input}\asymp L^h,\qquad
                        c_{\rm input}d_{\rm input}\asymp L^{h+k}.
\]

In these homogeneous forms \(d=r/c\), \(v=(b^3-nc^3)/p\),
\(t=(d^3v-2p^2)/(9bc)\) and \(\Theta/d\) are polynomials.
For each quotient in order, its values along the sequence have
bounded denominators by the input equations and the two finite
sets of factors. Reduce the quotient of forms to lowest terms.
A nonconstant remaining denominator would be bounded in value by
the resultant and the bounded denominators of the values. This
is impossible since it does not vanish at the limiting parameter.
In particular \(k\ge0\). The equations now imply pairwise coprimality
over the algebraic closure for \(p,b,c,d\).

The plane parametrization
\[
                              [p:db:dc]
\]
is birational onto the curve and has degree \(h+k\). Let \(\omega\)
be a primitive cube root of unity. Translate by
\(\sigma:[X:Y:W]\mapsto[X:Y:\omega W]\).
In the chart \(b=d=1\), this multiplies \(C\) by \(\omega\),
\(R\) by \(\omega^{-1}\), fixes \(P,V\) and multiplies \(S\)
by \(\omega^{-1}\). The translate is distinct. Otherwise this
operation would permute the at most two poles of \(S\) on the
normalization and hence fix both individually, contrary to the
limiting pole having finite nonzero \(z\).

Use [Bézout and the blow-up formula for plane intersections](https://gradmath.org/wp-content/uploads/2022/09/GJM2022-Chalmoviansky.pdf).
In each of the groups below the translate and the original have
the same multiplicity at each point. We count multiplicities as
sums over branches of the smaller order of the two local parameters.

* The zeros of \(b,c,p\) give three groups of three points on the
  coordinate lines, with respective total multiplicities \(h,h,h+k\).
  Their ratios are \(2(X/W)^3=-n,\ 2(X/Y)^3=1,\ n(W/Y)^3=1\),
  respectively. Each total is exact, since the input equations make
  the difference from the indicated ratio vanish at least to the
  order of the zero of the coordinate. In the middle group \(\sigma\)
  fixes every point. The other triples are Galois conjugate since
  \(n/2,n\) are noncubes.
* The zeros of \(d\) give multiplicity \(k\) at \([1:0:0]\).
  After blowing up, use \(D=Y/X\) and \(C=W/Y\). The six points
  of the second chart contribute total multiplicity \(k\) again
  since \(\Theta_0\) vanishes to at least the order of \(D\).
  The roots of \(8+11nC^3+8n^2C^6=0\) have
  \(nC^3=((1\pm\sqrt{-15})/4)^3\).
  A Galois automorphism fixing \(\omega,\sqrt{-15}\) and sending
  \(\sqrt[3]n\) to \(\omega^{-1}\sqrt[3]n\) therefore acts on them
  as \(\sigma\). It exists since the fixed field generated by the
  two indicated square roots has degree a power of two over
  \(\mathbb Q\) and \(n\) is a noncube.
* Let \(N_S\) be the degree of \(S\) on the normalization.
  Its expression \(d^2 Z/J\) uses forms of degree \(4h+3k\).
  There is no common zero of \(J\) with \(b\) or \(d\).
  For \(b=0\) use \(2p^3=-nd^3 c^3\). For \(d=0\) use
  \(9c^2 J=p^3(4B+5N)\) there and \(\Theta=0\).
  Thus the 27 points on the first chart have total multiplicity
  \(4h+3k-N_S\) from the common zeros of \(J,Z\).
  In the first row the points are on the blow-up of the three
  points at \(p=0\). Indeed \(V=(1-nC^3)/P\) is a slope coordinate
  there and \(R=(V-2P^2)/(9C)\). The equality of the total follows
  from the local parameters \(J_0,Z_0\) already verified.
  On the 27 points the automorphism acting on \(\sqrt[3]n\)
  above acts as \(\sigma\) by the table.

These are disjoint groups of ordinary or infinitely near points.
Using Cauchy's inequality on each group, the total intersection gives
\[
 (h+k)^2\ge
 \frac{2h^2+(h+k)^2}{3}+k^2+\frac{k^2}6+
                    \frac{(4h+3k-N_S)^2}{27}.
\]
It follows that \(20N_S>21(h+k)\).
[Degree comparison](Dec30QCApproachDegrees.lean)

A rational function of degree \(N_S\) on \(\mathbb P^1\) has
multiplicative height comparable to \(L^{N_S}\), again by the
resultant. Since \(S\) is integral and unbounded we obtain
\[
             |J|=|d^2 Z/S|\ll L^{4h+3k-N_S}
                   \ll c^{59/20} d^{39/20}
\]
in the original integer inputs. This contradicts the exceptional
sequence and proves (1). At simple real roots the final rounding
statement follows by the mean value theorem, or directly by
factoring the difference of two values of \(\Delta\).

## Verification

The proof of (1) uses the written interpolation and curve arguments
above. The following Lean modules, with prefix `Dec30QC`,
check the indicated algebraic and numerical steps using Lean 4.33.1.

* `ApproachPins` proves the table conditions and determinant identities.
* `ApproachCount` proves the monomial indices, the exact counts and the
  kernel assertion for a linear map of the indicated dimensions.
* `ApproachDegrees` proves the strict degree comparison from the
  intersection inequality with five arrays of multiplicities.
* `ApproachTransfer` imports `Dec30QCExactIff` and proves the simultaneous
  divisibility after clearing the charts.
* `ApproachPole` imports `Dec30QCApproachTransfer` and checks the pole
  identity, discriminant and real spacing test.

The first three use only Mathlib. Every checked declaration named by
the axiom-print commands has axioms among `propext`, `Classical.choice` and `Quot.sound`.
