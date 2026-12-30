# A modulo nine restriction on polynomial sections of a cyclic cubic

The second [degree fourteen identity](Dec30NXFull.md) belongs to
a family with three integer polynomials \(a,b,c\) satisfying
\[
                  T^3 a b^2+b c^2+c a^2=3T.                       \tag{1}
\]
At an integer \(w\) the three terms have cube product.
For instance a specialization of (1) has
\[
 a=T^3-T^2+2T+1,\quad
 b=-T^4+T^3-2T^2-2T-1,\quad
 c=-T^5+T^4-2T^3-T^2-T+1 .
\]

**Theorem.** Let \(3\nmid w\) and suppose the three terms in (1)
specialize to cubes modulo nine. Then \(c(0)=0\). In particular all
three terms are multiples of \(w\). If the terms are primitive,
\(|w|=1\). If they are integer cubes, \(w\) is itself an integer cube.

See the Lean 4.33.1 proofs
[Section.vanish and Section.primitive](Dec30NXKCommon.lean),
[Section.exact](Dec30NXKGlobal.lean) in
`ThreeCubesResearch.NX.Klein`.
The checks use only `propext`, `Classical.choice`, and `Quot.sound`.
The last implication is special to the polynomial identity.
For example at level six one has \((-1)^3+(-1)^3+2^3=6\).
The theorem does not exclude individual solutions at any level.

## The change of variables

Write
\[
 \Phi(x,y,z)=xy^2+yz^2+zx^2,\qquad x=Ta,\ y=T^2 b,\ z=c.
\]
Thus \(\Phi(x,y,z)=3T^3\), with each of the three terms multiplied
by \(T^2\) relative to (1).

Suppose \(c(0)\ne0\). By (1) we have \(b(0)c(0)+a(0)^2=0\).
If \(3\mid c(0)\), then \(3\mid a(0)\). Differentiating (1) at zero
and eliminating \(b(0)c(0)\) gives
\[
      b'(0)c(0)^2-c'(0)a(0)^2+2c(0)a(0)a'(0)=3,
\]
whose left side would be a multiple of nine.
Hence \(z(0)\not\equiv0\bmod3\).
[The argument at zero](Dec30NXKOrigin.lean).

Modulo three, \(x,y,z\) have no nonconstant common divisor.
Indeed if a nonzero polynomial \(\bar H\) divides all three,
lift it to \(H\) over the integers and write each of \(x,y,z\)
as \(H\) times a polynomial plus three times another.
Expansion gives \(3T^3=H R+27 S\).
First reduce modulo three, so all coefficients of \(R\) are divisible
by three. Divide the equation by three and reduce again to get
\(\bar H\mid T^3\), impossible for a nonconstant divisor by the
value of \(z(0)\). [Reduction](Dec30NXKReduce.lean).

## The chart in characteristic three

Use these three homogeneous polynomials in two variables.
\[
 U=-p(q-p)^2,\qquad V=-p^2(q+p),\qquad W=(q-p)(q+p)^2.
\]
Every primitive solution of \(\Phi=0\) over \(\mathbb F_3[T]\)
with first entry nonzero has the form \(U,V,W\).
To see this, write \(y-x=dh,\ z-x=dk\) in characteristic three,
with \(h,k\) coprime if the differences are not both zero.
Then \(x(h+k)^2+dhk^2=0\) and \((h+k)^2\mid d\). The quotient
\(g=d/(h+k)^2\) divides all three entries, so \(g^3=g\).
Take \(p=gh,\ q=g(h+k)\). The constant diagonal follows by
putting \(q=0\). [Parametrization](Dec30NXKSplit.lean).

The values of (1) are cubes modulo nine, and sum to \(3w\)
with \(w\) a unit modulo three. Thus they are all one modulo nine
or all minus one modulo nine. Consequently at \(w\), the three
terms of \(\Phi\) are also equal modulo nine and all are units
modulo three. This forces
\[
                    x+y+z\equiv3x\bmod9                           \tag{2}
\]
at \(w\). One can check this in \(\mathbb Z/9\mathbb Z\) as in
[the finite test](Dec30NXKSelect.lean). Indeed \(x,y,z\)
are equal modulo three, \(xy\equiv z^2\bmod9\), and
\((z-x)^2\equiv0\bmod9\), giving (2).

## A repeated root

Lift the parameters to integer polynomials \(p,q\) and write
\(x=U+3i,\ y=V+3j,\ z=W+3k\). The exact identity
\(U+V+W=q^3-3p^3\), together with (2), gives at \(w\)
\[
                q\equiv0,\qquad i+j+k\equiv0\pmod3 .
\]
Indeed \(3\mid q\) gives \(x\equiv-p^3\bmod3\).
[Values and lifting](Dec30NXKLift.lean).

Expand \(\Phi\), divide by three and reduce to
\(\mathbb F_3[T]\). This gives
\[
 (T+p^3)^3=q^3
 \left[p^3q^3+(p^3-p^2q)(i+j+k)+q^2(pi-pj+qj)\right].
\]
[Expansion](Dec30NXKlein.lean).
The bracket and \(q\) both vanish at \(w\bmod3\).
This would force \(T+p^3\) to have a multiple root. Its derivative
is one. [Repeated root contradiction](Dec30NXKJet.lean).

It follows that \(c(0)=0\), proving the divisibility statement.
If the three terms are individual integer cubes, let \(g\)
be the positive gcd of their roots. Then \(w\mid g^3\mid3w\).
As \(3\nmid w\), one necessarily has \(g^3=|w|\).
