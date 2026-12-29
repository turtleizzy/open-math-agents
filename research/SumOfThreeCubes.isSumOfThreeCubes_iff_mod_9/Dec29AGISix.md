# Once-punctured elliptic sources at degree six

Consider using a polynomial map from an affine elliptic curve with one
puncture. Such a map would avoid introducing poles away from the puncture
and might transfer a known integral point.

**Theorem.** Among the classes in
\(\mathbb Q^\times/\mathbb Q^{\times 3}\) that are not sums of two
rational cubes, at most finitely many admit the following data. For some
representative \(n\), take a smooth projective genus-one curve over
\(\mathbb Q\), a rational point \(O\), and rational functions \(x,y,z\)
over \(\mathbb Q\), regular away from \(O\), with
\[
       x^3+y^3+z^3=n,\qquad
       \max(\operatorname{pole}_O(x),\operatorname{pole}_O(y),
                  \operatorname{pole}_O(z))=6.
\]
The bound is ineffective. It concerns a particular potential means of
constructing triples, and leaves open the existence of individual
integer triples.

The [Lean file](Dec29AGISix.lean) checks polynomial identities through
the elimination and exceptional components. A separate [SymPy
script](Dec29AGISix.py) reproduces the exact eliminations and the
finite-field checks used below. The geometry and finiteness arguments
are paper proofs.

## The quadric containing the image

By the exponent-three Fermat theorem we can permute the coordinates so
that \(S=x+y\) and \(Z=z\) have pole order below six and \(W=x-y\)
has order six. We have
\[
                      S^3+3SW^2+4Z^3=4n .
\]
The function \(S\) cannot vanish identically since \(n\) is a noncube.
If \(S\) is constant, \(4n-S^3\ne0\) since \(n\) is not a sum of two
rational cubes. The displayed equation then gives a map to a smooth
genus-one curve, on which the coordinate \(Z\) has pole order two.
On the source \(Z\) has pole order four at a single point. This would
give a degree-two map ramified there, contrary to Riemann–Hurwitz.
Thus \(S\) is nonconstant, and pole comparison forces orders three
and five for \(S,Z\). Their coprime degrees show that the image map
is birational.

In the smooth projective cubic surface \(X_n\) the image curve has
degree six and is linearly equivalent to twice the hyperplane class.
Here is the divisor argument. For \(\theta^3=n\) the Galois action
\(\theta\mapsto\omega\theta\) fixing a primitive cube root of unity
\(\omega\) exists since \(n\) is a noncube. On the geometric divisor
classes it acts as a generator of the deck group of the projection to
the three numerator coordinates. This follows by checking the 27
lines, which generate the geometric Picard group. Explicitly the lines
are given by \(x+\omega^i y=z-\omega^j\theta H=0\) and permutations,
where \(H\) is the homogenizing coordinate. For an invariant class
the pullback of its pushforward therefore triples the class. Our
curve pushes forward to a plane divisor of degree six, and the
geometric Picard group is torsion-free.

Consequently the curve is a quadric section. Indeed restriction of
quadrics gives the complete system on the cubic, and the one-dimensional
space cutting out this rational divisor descends to \(\mathbb Q\).
At infinity the quadric cuts out six times the rational flex, hence is
proportional there to \(S^2\) by the tangent line at the flex. By the
pole orders its equation can be written
\[
                        W=\alpha S^2+\beta S+\gamma Z+\delta,
                         \qquad \alpha\ne0 .                      \tag{1}
\]
We must have \(\gamma\ne0\). Otherwise \(4Z^3\) is a quintic in
\(S\). The triple cover of the \(S\)-line has a branch at infinity and
exactly two other branches by Riemann–Hurwitz. The quintic must have
root multiplicities \(1,4\) or \(1,1,3\). Its unique root of
multiplicity at least three is rational. At this root the level is a
sum of two rational cubes.

## Coordinates on the source

Scaling \(S,W,Z\) together by \(\alpha\) gives (1) with leading
coefficient one and changes the level by a rational cube. Take a
function of pole order two by Riemann–Roch. The basis with pole orders
\(0,2,3,4,5\) expresses \(Z\) as \(S\) times a nonconstant linear
polynomial in this function, plus a polynomial of degree at most two.
Changing the order-two function by a rational affine transformation
gives a function \(X_0\) and
\[
             Z=(X_0+d_0) S+r X_0^2+t_0 .
\]
When the residual polynomial is linear instead, we have
\(Z=(S+m)X_0+t_0\) after a different choice of constants.

This linear case is impossible. All points above \(S=-m\) have the
same rational image, with \(Z=t_0\) and \(W\) given by (1). Every
generic line through \((-m,t_0)\) in the \(S,Z\)-plane vanishes
along the whole degree-three fiber, with multiplicity, since
\(Z-t_0=(S+m)X_0\). Thus the restriction of the cubic level equation
to the smooth graph (1) has multiplicity at least three at that image.
The two gradients are proportional there, with a nonzero scalar, and
the Hessians restricted to the common tangent space are proportional
with the same scalar by the chain rule. The quadric Hessian has rank
one. The cubic Hessian \(6\operatorname{diag}(x,y,z)\) is nondegenerate
on the tangent plane when \(xyz\ne0\), since its normal \((x,y,z)\)
has squared length \(6n\ne0\). A zero coordinate at this rational
point again gives a sum of two rational cubes.

Hence \(r\ne0\). Substitute \(X_0=r^2 q,\ S=r^3 Y,\ W=r^6 w,\ Z=r^5 z\)
after the first scaling. Rename the coefficients to obtain
\[
\begin{split}
 eY^3+3Yw^2+4z^3&=4N,\qquad e=r^{-6},\quad N=\alpha^3 n/r^{15},\\
 z&=(q+d)Y+q^2+t,\qquad w=Y^2+\beta Y+\gamma z+\delta,\\
 Y^2+TY&=c,\qquad T=a q+b,\qquad
 c=c_3 q^3+k q^2+c_1q+c_0.
\end{split}                                                       \tag{2}
\]
The last equation follows from the pole-order basis through order six,
with \(c_3\ne0\). Here and below \(\gamma\ne0\) remains true. We
keep \(q\) as the variable on the degree-two quotient of the source.

Put \(X=q+d,\ R=q^2+t\). Since \(Y=0\) would give \(R^3=N\), the
cubic \(c\) has no rational root. Taking a point at a root of \(c\)
with \(Y=0\) gives \(R^3-N=cD\) for a cubic \(D\). This argument is
valid in the affine model in (2), since an irreducible quadratic
relation for the function \(Y\) over \(\mathbb Q(q)\) divides every
polynomial identity, by monic division. Write
\[
 w=U+VY,\quad U=c+\gamma q^2+u-c_0,\quad
 V=vq+h,\quad v=\gamma-a,\qquad B=4X^3+3V^2+e.
\]
Expansion gives
\[
\begin{aligned}
 eY^3+3Yw^2+4z^3-4N
 &=(Y^2+TY-c)(BY-4D)+Y(AY+J)+4(R^3-N-cD),\\
 A&=6UV-BT+12RX^2+4D,\\
 J&=cB+3U^2+4DT+12R^2X .
\end{aligned}
\]
Thus \(A=J=0\). Their leading terms give
\[
         c_3=-4/3,\quad a=3-2v,\quad\gamma=3-v,\quad v\ne3 .
\]
Since \(R^3-N\) is even and the irreducible cubic \(c(q)\) is not
proportional to \(c(-q)\), we have \(D=-9c(-q)/16\). Comparing
coefficients gives
\[
 P_4=-8c_1/3-k^2-16t/3=0,\qquad
 P_2=c_1^2-2kc_0-16t^2/3=0,\qquad N=t^3+9c_0^2/16 .              \tag{3}
\]

## Elimination

Subscripts of \(A,J\) denote coefficients in ascending order in \(q\).
Successive linear elimination of \(d,b,c_1,t,e,u\) by
\(J_5,A_3,J_4,P_4,J_3,A_1\) has pivots
\(-16,-4,-4,-16/3,-4/3,-6(v-3)\). In particular
\[
  16t=16hv-k^2+4kv^2-8kv+2v^4-8v^3+20v^2-12v .
\]
If \(k=0\) then (3) gives \(t=c_1=0\). This forces either \(v=0\)
or \(8h=-v^3+4v^2-10v+6\). In each case the resultant of \(A_0,J_0\)
in \(c_0\), clearing the powers of \(v-3\), is nonzero as a
polynomial in the remaining parameter, and \(J_0\) has a nonzero
constant leading coefficient in \(c_0\) after this clearing. Thus this
case gives at most finitely many data.

For \(k\ne0\), eliminate \(c_0\) by \(P_2\). Set
\[
    F=128k(v-3)A_0,\qquad H=4096k^2(v-3)^2 J_0 .
\]
These are integral polynomials in \(k,v,h\), and the leading term of
\(F\) in \(h\) is \(768v^2 h^3\). The exact resultant satisfies
\[
 \operatorname{Res}_h(F,H)
 =\pm 2^{40}3^9 k^4v^8(v-2)^2(v-3)^4(2k-v^2+2v)^4 G(k,v).          \tag{4}
\]
The sign is chosen so that the coefficient of \(k^{10}\) in \(G\)
is \(8192(v-3)^2(v-1)\). Equation (4) defines \(G\) without a long
coefficient list.

For \(v=0\) the polynomial \(H\) becomes
\(1728k^4(4h-2k-3)^2\). For \(v=2\) the gcd of \(F,H\) in
\(\mathbb Q[k,h]\) is \(4h+3\) up to a constant, and on
\(2k=v^2-2v\) their gcd in \(\mathbb Q[v,h]\) is
\(v(8h+3v^3-12v^2+18v-6)^2\) up to a constant. Away from the common
factors two plane polynomials have only finitely many common zeros.
On these factors with \(k\ne0\) we get either \(t=-k^2/16\) or
\(t=-9k^2/16\). Both force \(N=0\) by (3), excluded here.

## The degree-ten component

The constant term of \(G\) in \(k\) is
\(v^8(v-2)^8(4v^2-33v+66)^2\), coprime to the leading coefficient.
At \(v=4\) modulo 13, monic normalization gives the irreducible
polynomial
\[
 k^{10}+5k^9+4k^8-2k^7+k^5+5k^4+k^3+3k+5.
\]
This proves irreducibility over \(\mathbb Q\). Modulo 13 the
discriminant \(\operatorname{disc}_k G\) has 32 distinct simple
geometric roots away from the zeros of the leading coefficient.
The [exact calculation](Dec29AGISix.py) uses polynomial gcds, and
Hensel lifting gives at least 32 such roots in characteristic zero.

If \(G\) is geometrically reducible, every rational point lies in the
finite intersection locus of conjugate components. Otherwise on its
smooth projective normalization the projection to \(v\) has degree ten.
Each of those 32 simple discriminant zeros forces ramification.
Indeed locally the polynomial can be made monic, and any contribution
to its discriminant from a nonmaximal order has even valuation.
Riemann–Hurwitz now gives \(2g-2\ge -20+32=12\), hence \(g\ge7\).
Faltings' theorem and finiteness of the singular locus prove finiteness
of rational points here too. As \(v\ne0\) in the remaining case,
each point leaves only finitely many \(h\) by the leading coefficient
of \(F\). This finishes the proof since \(N\) in (3) has the original
cube class.
