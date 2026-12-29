# A dyadic denominator obstruction for a polynomial section

**Theorem on paper.** Suppose \(x,y,z\in\mathbb Q_2[T]\) satisfy
\[
 x^3+y^3+z^3=T,\qquad x(0)=1,\quad y(0)=-1,\quad z(0)=0.           \tag{1}
\]
Then \(s=x+y\) does not belong to \(\mathbb Z_2[T]\). Also each of
\(x,y\) has a coefficient with 2-adic valuation at most \(-6\).

For a rational polynomial section, the normalization always exists.
At zero Fermat's theorem for exponent three gives the vector
\((a,-a,0)\) up to permutation, with \(a\ne0\) by differentiation.
Substitute \(a^3 T\) and divide the coordinates by \(a\).
Thus, in this normalization, some coefficient of the pair sum has even
denominator, and some coefficient of each large coordinate has denominator
divisible by 64. This complements the [denominator bound at three](Dec27IDWeights.md).
It does not decide existence of a section, or of an integer point at any
prescribed level.

## Three residue calculations

In this paragraph the field is \(\mathbb F_2\). The following facts about
polynomials in \(u\) will be used.

1. If \(r^2+r+q^3=a+b u\), then \(r,q\) are constant and \(b=0\).
Indeed for \(q\) nonconstant one has \(2\deg r\le3\deg q\).
Differentiating shows \(q'=0\) since otherwise \(q^2q'\) has larger
degree than the other terms. Thus \(q=Q^2\) and \(r+b u=R^2\);
contraction gives the same equation for \(R,Q\), contradicting descent.
For constant \(q\) the assertion follows by degree. Adding a term
\(d u^2\) on the right merely replaces \(r\) by \(r+du\) and \(b\) by
\(b+d\), so in that case \(r+du,q\) are constant and \(b=d\).

2. If
\[
                u(r^2+r+q^3+a)+r+b=0,                             \tag{2}
\]
then \(r,q\) are constant. In fact \(2\deg r\le3\deg q\).
Multiply the derivative by \(u\) and add (2) to get
\(u^2q^2q'=u(u+1)r'+r+b\). Degree comparison forces \(q=U^2\).
Set \(A=u(r+a+b+U^3)\). Then
\(A^2+(u+1)A=u(u+1)(U^3+a)\), whence \(A=(u+1)Y\) and
\[
                 (u+1)(Y^2+Y)=u(U^3+a).                           \tag{3}
\]
We claim \(U\) is constant. Otherwise \(2\deg Y=3\deg U\).
Differentiation yields
\[
 U^2 J=(u+1)^2Y'+a,\qquad J=U+u(u+1)U'.                            \tag{4}
\]
If \(J\ne0\), degree comparison forces \(\deg U=2,\ J=1\), and then
\(U=1+u+u^2,\ a=1\) by (3) at \(u=1\).
But (3) now gives \(Y^2+Y=u^6+u^3+u^2\), contrary to the linear case
above after shifting \(Y\) by \(u^3+u\).

Thus \(J=0,\ a=0\) and \(U=u(u+1)E^2\) because \(U'\) is a square.
For \(B=u^2(u+1)E^3\), (3) gives \(Y^2+Y=B^2\), so
\((Y+B)^2+(Y+B)=B\). This gives (3) again with \(u+1\) in place
of \(u\), with \(uE\) in place of \(U\), and \(Y+B\) in place of
\(Y\). Since \(0<\deg(uE)=\deg U/2\), descent proves the claim.

3. Allow \(a+c u+d u^2\) in place of \(a\) in (2), and suppose
\(\deg r\le5\). Then \(r+du,q\) are constant and \(c=d\).
First replace \(r\) by \(r+du\), so \(a,c\) change to \(a+d,c+d\)
and the quadratic term disappears. Now \(\deg q\le3\) by comparison,
and the differentiated equation has just one extra term \(c u^2\)
on the right. Again \(q'=0\). If \(q\) is nonconstant then \(\deg q=2\)
and \(\deg r=3\). But \(u(u+1)r'\) now has degree four, impossible.
If \(q\) is constant, (2) with the linear perturbation forces \(r\)
constant and \(c=0\).

## Weights and the opposite pair

Write \(v=v_2,\ v(0)=+\infty\), and
\(v_h(f)=\min_i(v(f_i)+ih)\) where \(f_i\) is the coefficient of
\(T^i\). At a rational weight \(h\), substitute \(T=2^h u\), divide by
the indicated power of two and reduce. This uses compatible powers in a
totally ramified extension, with residue field still \(\mathbb F_2\).
We call the result an initial polynomial if the chosen weight is attained.
When the weight is not attained but gives a lower bound, the reduction is
zero. Rational functions below are used only where the denominator reduces
to a monomial after scaling, with the numerator divisible by the
corresponding power of \(u\). In those formulas \(s/T\) reduces to one.

For every \(h\ge0\) one has
\[
             A=v_h(x)=v_h(y)<v_h(s),v_h(z).
\]
Indeed, the minimum of the three coordinate valuations is at most zero.
At \(h=0\) it is strictly negative since (1) over \(\mathbb F_2[T]\)
is impossible by evaluating at a primitive cube root in \(\mathbb F_4\),
where every cube is zero or one. Thus at any rational \(h\ge0\) the
leading triple has cube sum zero. It has exactly two nonzero entries,
equal to one another as polynomials. For this, a nonconstant projective
ratio would give a rational parametrization of the smooth Fermat cubic
in characteristic two, impossible by Lüroth's theorem, and a constant
ratio is over \(\mathbb F_2\). Equivalently one can use polynomial
Fermat for exponent three. The pair is fixed, since changing it requires
a three-way tie at a rational breakpoint. It is \(x,y\) for large \(h\).

We have \(s_1=1/3\). From
\[
                 3sx^2-3s^2x+s^3+z^3=T                            \tag{5}
\]
at weight zero, writing \(A_0=v_0(x), B_0=v_0(s), C_0=v_0(z)\),
we get \(2A_0+B_0=3C_0\) since \(B_0\le0\).
In particular if \(A_0\ge-5\) then \(B_0\ge-2,\ C_0\ge-4\).
In the rest of the proof suppose either

* \(s\) is integral, with no degree or denominator restriction on the
  original coordinates, or
* \(A_0\ge-5\), so \(v(s_i)\ge-2\) for all \(i\).

## The change of variables

In the fraction field put
\[
 R=(x-1)/s,\quad U=z/s,\quad Y=(x-1)/2,\quad W=s/2,\quad
 E=T-3s+3s^2-s^3,\quad D=E/(12s).
\]
These are regular at zero. Expanding (1) gives
\[
 \begin{aligned}
 T&=3s+3(2R-1)s^2+(3R^2-3R+1+U^3)s^3,\\
 Y^2+(1-W)Y+W^2 U^3/3&=D .                                       \tag{6}
 \end{aligned}
\]
Write \(R_0=R(0)\), so \(E_2=6R_0 s_1^2\). A second version is
\[
 R^2-R+U^3/3+2(R-R_0)/s
       =(E-6R_0s^2)/(3s^3)=:\Psi.                                \tag{7}
\]

Here is the continuity argument used repeatedly for (6).
Suppose for \(h\ge h_0\ge1\) we have \(s/T\) of initial polynomial one
and \(v_h(D)\ge0\), strictly positive for \(h>h_0\). Then
\[
                v_h(Y)\ge0,\qquad 2(h-1)+3v_h(U)\ge0               \tag{8}
\]
throughout this range. Otherwise the minimum of the first weight and
one third of the second would be zero at some rational \(h>h_0\)
since it is positive at large \(h\). Reducing gives
\(\bar Y^2+\bar Y+u^2 L^3=0\), where a nonzero reduction occurs in at
least one of the two positions. In the last term \(L\) is the reduction
of \(U\) at weight \(-2(h-1)/3\). Substitute \(u=v^3\) and apply
residue calculation 1 with \(q=v^2 L(v^3)\). Since \(Y(0)=0\), both
reductions vanish, a contradiction. The same reasoning covers an
interval of equality by taking its largest endpoint.

## Excluding early coefficients

In the case \(A_0\ge-5\), first exclude \(v(s_2)=-2\). By (5) in
degree two, \(s_2=-2x_1/3+1/9\), so \(v(x_1)=-3\).
Set \(T=4u\), and \(M=2x(4u), P=s(4u)/4, N=z(4u)\).
The first two are integral with \(\bar P=u+u^2\) and
\(\bar M\) of degree at most two and order one. Equation (5) reads
\[
                  3P M^2-24P^2 M+64P^3+N^3=4u .
\]
Thus \(N\) too is integral, and \(\bar P\bar M^2=\bar N^3\).
At \(u=1\) this forces both \(\bar M,\bar N\) to vanish by orders.
Then the left side at \(u=1\) is divisible by eight, impossible.

If \(v(s_2)=-1\), at \(h=3\) the reduction of \(D\) is \(u\), and the
hypotheses for (8) hold for \(h_0=3\). Indeed \(s_iT^i\) for \(i\ge3\)
has weight at least \(3i-2>h+2\) there, and the quadratic and cubic
powers of \(s\) are also heavier. The last term of (6) disappears since
\(2(h-1)=4\) and \(v_h(U)\) is integral. Thus \(\bar Y^2+\bar Y=u\),
impossible. Consequently \(s_2\) is integral in both cases.

Still in the bounded denominator case, exclude \(v(s_3)=-2\).
At \(h=1\) we would have \(v_h(s)=1\) with initial polynomial \(u+u^3\).
Since \(v(x_1)\ge-1,\ -3\le A=v_h(x)\le0\).
If \(A=0\), then \(3v_h(z)\ge1\), necessarily strictly. By (5)
the square of the initial polynomial of \(x\) times \(1+u^2\)
would equal one. If \(A<0\), (5) gives \(3v_h(z)=1+2A\), so \(A=-2\).
The initial polynomial of \(x\) then has order \(m=2\) or \(3\).
But its square times \(u+u^3\) would be a cube, forcing \(3\mid2m+1\),
a contradiction.

Now \(v(s_3)\ge-1\), and \(s/T\) has initial polynomial one for \(h\ge1\).
Apply (8) successively at the following weights.
In each row, if the inequality on the left holds, \(D\) is integral
at that weight, strictly positive in valuation above it, and has the
indicated reduction. The preceding rows have already been excluded.
\[
\begin{array}{c|c|c}
 \text{condition}& h_0&\bar D\\ \hline
 v(E_2)=0 &2&u\\
 v(s_3)=-1 &3/2&u^2\\
 v(s_4)=-2 &4/3&u^3
\end{array}
\]
For instance in the second row the term \(s_3T^3\) has weight \(7/2\),
and the later terms have weight at least four. Only the displayed term
survives after division by \(12s\). The other rows follow from
\(E=T-3s+3s^2-s^3\) in the same way. In all three rows
\(-2(h_0-1)/3\) is outside the value group
\(\mathbb Z+h_0\mathbb Z\), so \(W^2 U^3\) disappears.
No positive-degree monomial is \(Y^2+Y\) for a polynomial over
\(\mathbb F_2\), as follows by its lowest and highest positive degrees.
Thus
\[
        v(E_2)\ge1,\quad R_0\in\mathbb Z_2,\quad
        v(s_3)\ge0,\quad v(s_4)\ge-1.                               \tag{9}
\]

## The critical weight and the next break

At \(h=1\) apply (8) again. Then \(R,U\) are integral at this weight.
In (6), \(\bar W=u,\ \bar Y=u r\) and \(\bar U=q\).
The reduction of \(D\) has shape \(b u+a u^2+c u^3+d u^4\), where
\(c=1\) exactly when \(v(s_4)=-1\), and \(d=1\) exactly when
\(v(s_5)=-2\). Indeed the terms of \(s\) of degree at least four
all have weight at least three, and in \(s^2,s^3\) they cannot
contribute at that weight. Dividing by \(u\) gives (2) with
\(a+c u+d u^2\) in place of \(a\).
If \(s\) is integral, residue calculation 2 applies.
Otherwise \(A_0\ge-5\) implies \(\deg r\le5\), since a surviving
term of \(Y\) has exponent at most six. Residue calculation 3 applies.
Thus \(c=d,\ q\) is constant and \(r+du\) is constant.

For \(0<h<1\) use (7). First suppose \(s\) is integral. Then
\(\Psi\in\mathbb Z_2[[T]]\) since its numerator vanishes to order at
least three and \(s/T\) has unit constant term. Thus at any positive
weight its reduction is constant. If \(R,U\) fail to be integral at
any positive weight below one, at the first boundary of integrality
as \(h\) decreases at least one has nonconstant reduction. The first
boundary is strictly below one because the reductions at one were
constant. At the boundary the term \(2(R-R_0)/s\) disappears, and
residue calculation 1 contradicts a nonconstant reduction. Thus
\(x=1+sR,\ z=sU\) are integral at all positive weights, hence their
coefficients are integral. This contradicts \(A_0<0\). This proves
the first assertion of the theorem.

It remains to treat \(A_0\ge-5\) with \(s\) nonintegral. Define
\[
                   h_c=\max_{i\ge4,\ s_i\ne0}
                            \frac{-v(s_i)}{i-3}.
\]
By (9) we have \(0<h_c\le1\). If \(h_c=1\), the result at weight
one shows \(v(s_4)=-1,\ v(s_5)=-2\). Otherwise all reductions at one
are constant. On \(h_c<h<1\) the argument for (7) still applies:
the nonintegral terms of \(s\) have weight strictly above \(3h\), so
discarding them preserves the constant reduction of \(\Psi\).
Consequently \(R,U\) are integral down to \(h_c\). At \(h_c<1\) the
reduction of \(\Psi\) acquires exactly the terms \(u^{i-3}\) for
which \(v(s_i)+(i-3)h_c=0\). Indeed those terms in \(s\) have weight
\(3h_c\), and all their contributions through \(s^2,s^3\) have larger
weight.

Write \(h_c=p/l\) in lowest terms. Each nonconstant term in the last
reduction comes from \(v(s_i)=-1\) or \(-2\), so \(p=1\) or \(2\).
The reductions of \(R,U\) are polynomials in \(v=u^l\) by the ordinary
integral coefficient valuations. If \(p=2\) the right side of (7) is
affine linear in \(v\), impossible by residue calculation 1. If \(p=1\)
the nonconstant part consists of \(v,v^2\) or both, so both must occur
by the same calculation. The reduced \(R\) is a constant plus \(v\).

Together with the weight-one case we have, for some \(l\ge1\),
\[
 h_c=1/l,\quad v(s_{l+3})=-1,\quad v(s_{2l+3})=-2 .
\]
At this weight \(v_{h_c}(x-1)\ge h_c\), with equality terms possible
only in degrees \(1,l+1\), as follows from \(x-1=sR\).

## The final angular contradiction

Put \(e=l+1\) and \(h=1/e\). By the definition of \(h_c\) and
\(v(s_i)\ge-2\), the initial polynomial of \(s\) at weight \(h\)
is \(u(1+u^{2e})\) and \(v_h(s)=h\). If \(A=v_h(x)=0\), then
\(3v_h(z)\ge h\) by (5), and equality is impossible in the value group
\((1/e)\mathbb Z\).
Thus a polynomial square times \(1+u^{2e}\) would equal one.

Otherwise \(A=-k/e<0\) and \(3v_h(z)=(1-2k)/e\), forcing \(k\equiv2\bmod3\).
For every active exponent \(i\) of \(x\) put \(j=-v(x_i)\).
Then \(1\le j\le5,\ i=je-k\). The estimate at \(h_c=1/(e-1)\)
gives \(i\ge j(e-1)+1\). Equality could occur only at \(i=1\)
or \(e\). The former would force \(j=0\), the latter \(j=1\) and
\(k=0\). Thus \(i\ge j(e-1)+2\) and \(k\le j-2\le3\). It follows that
\(k=2\), and the active exponents belong to \(\{4e-2,5e-2\}\).

Let \(M\) be this initial polynomial of \(x\). By (5),
\(u(1+u^{2e})M^2\) is a cube. If only one term of \(M\) survives, its
multiplicity at \(u=1\) in the product is \(2^{1+v_2(e)}\).
If both survive then \(M=u^{4e-2}(1+u^e)\), and the multiplicity is
\(2^{2+v_2(e)}\). Neither is divisible by three. This proves the
second assertion.

## Scope of verification

The Lean modules use the namespace ThreeCubesResearch.ICN.Dyadic.

* [DyadicAS](Dec29ICNDyadicAS.lean), [DyadicDescent](Dec29ICNDyadicDescent.lean)
  and [DyadicFace](Dec29ICNDyadicFace.lean) verify the all-degree
  obstruction (2), including the derivative identity and descent in (3).
* [DyadicRegular](Dec29ICNDyadicRegular.lean),
  [DyadicSmall](Dec29ICNDyadicSmall.lean) and
  [DyadicShift](Dec29ICNDyadicShift.lean) verify the two other
  residue calculations and the expansion in (6).
* [DyadicWall](Dec29ICNDyadicWall.lean) verifies nonexistence of the
  polynomial identity over \(\mathbb F_2\), two slope restrictions,
  denominator separation and the integer divisibility contradiction.
  [DyadicRoot](Dec29ICNDyadicRoot.lean) verifies the multiplicity
  obstruction to \(X^j(1+X^m)\) being a cube for every \(m>0\).

The steps using Gauss valuations, specialized pair choices and
coefficient support are on paper. The full dyadic theorem has not been
formalized.
