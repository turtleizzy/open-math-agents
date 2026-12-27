# No cubic polynomial coordinate at any level of 3-adic valuation one

Let \(n\in\mathbb Q\) satisfy \(v_3(n)=1\). Suppose
\(H\in\mathbb Q[t]\) has degree three, and at some rational argument \(t_0\)
we have \(v_3(H(t_0))\ge0\).

**Theorem.** There are no \(U,V\in\mathbb Q(t)\) with
\[
                         U^3+V^3+H^3=n .
\]
There is no restriction on the poles or the degrees of \(U,V\).
In particular, even a pole of a companion is allowed at \(t_0\).

This removes the auxiliary prime hypothesis in
[the cubic-coordinate argument](Dec26RSCubicCoordinate.md).
The new input is a trace on the *isogenous* curve. The theorem concerns
a rational-function identity. It leaves the existence of isolated
integer triples open.

The proof is on paper. In addition to the checks in the earlier argument,
Lean verifies the base-curve computation and the algebraic trace test in §3.

## 1. Where the trace enters

We can multiply the three coordinates by a common integer prime to three,
multiplying the level by its cube. We may therefore suppose \(n\) and
\(H(t_0)\) are integers. Write
\[
      z=H(t),\quad D=n-z^3,\quad K=\mathbb Q(z),\quad L=\mathbb Q(t).
\]
Then \([L:K]=3\), and the place \(z=\infty\) is totally ramified, with
rational residue field. The polynomial \(D\) in \(t\) has nine simple roots.
A critical point of \(H\) has degree at most two whereas a cube root of \(n\)
has degree three.

Here are the precise inputs from [the earlier proof](Dec26RSCubicCoordinate.md).

* By §1, if the identity exists, some point with nonzero abscissa on one
  of the two curves
  \[
          E_a:y^2=x^3+16D^2,\qquad E_b:y^2=x^3-432D^2
  \]
  over \(L\) has nonconstant descent exponents at the roots of \(D\).
  For the first curve they are the orders of \(y+4D\) modulo three.
  For the second use \(y+12\sqrt{-3}D\) over the field with \(\sqrt{-3}\).
* Over a fixed cube root \(\theta\) of \(n\), there are three roots \(t_i\)
  of \(H(t_i)=\theta\). The exponents there are either all different, or
  exactly two agree and the point is on \(E_a\). To see why these three
  suffice, the automorphisms fixing the cube roots of unity act transitively
  on the three choices of \(\theta\) and preserve the exponents.
* Sections 2–4 of that proof exclude the all-different case, condition (3)
  there, at three alone. This includes every critical disc. We do not
  use §5 or the cofactor condition (2) of that proof.

We exclude the other case for **every** point on \(E_a(L)\) with \(x\ne0\).

## 2. Geometric proof

First,
\[
                     E_a(K)=\{O,(0,4D),(0,-4D)\}.
\]
Indeed \(n-z^3\) is irreducible over \(\mathbb Q(\sqrt{-3})\) and cannot
be a sum of two rational function cubes by the
[cyclic residual theorem](Dec26CyclicResidual.md) at \(z=0\).
For \(x\ne0\), the point on the other twist with coordinates
\[
       X=\frac{x^3+64D^2}{x^2},\qquad
       Y=\frac{y(x^3-128D^2)}{x^3}
\]
would give such a pair \((36D\pm Y)/(6X)\).
If \(X=0\), then \(D=(-4D/x)^3\).
[Lean base case](Dec27TraceBase.lean) · [Lean transfer](Dec27TraceTwist.lean)

On the smooth projective models consider
\[
 C:\ W^3=n-H(t)^3\longrightarrow B:\ W^3=n-z^3,\qquad
                  (t,W)\mapsto(H(t),W).
\]
This is a cubic cover. The cyclic extensions on the two sides each have
degree three by the presence of simple zeros. A point \((x,y)\) as above
defines a morphism
\[
                P:C\longrightarrow E:\ Y^2=X^3+16,\qquad
                     (X,Y)=(x/W^2,y/W^3).
\]
Sum its three values over each fiber of the cover, counted with multiplicity.
This is a morphism \(B\to E\). For example, take the sum at the generic
point using the group law and then extend. At any particular point,
passing to a common local splitting extension and reducing the three
conjugates gives the indicated fiber sum, since addition on the constant
curve commutes with specialization.

This sum comes from \(E_a(K)\), since generically it is the field trace
of \((x,y)\) followed by the same scaling by \(W\).
It is therefore constant, one of \(O,(0,4),(0,-4)\).
At the rational point at infinity \(W/z\to-1\), the three points above
coalesce at one rational point. Indeed the function \(W/H(t)\) has a
simple branch of the equation for its cube near \(-1\) in the coordinate
\(1/t\), and \(1/H(t)\) has order three. So the sum there is three
times a point of \(E(\mathbb Q)\). The only such points are \(O,(0,\pm4)\),
all killed by three. The affine assertion is
[checked in Lean](Dec27TraceBase.lean) using the exponent-three Fermat
theorem on the isogenous curve. Thus the sum is \(O\).

At \(W=0,\ z=\theta\), the three distinct points above have parameters
\(t_i\). At any of these use orders on the \(t\)-line.

* If \(\operatorname{ord} x\le0\), the image is \(O\) and the order of
  \(y+4D\) is a multiple of three. For a pole use
  \(2\operatorname{ord} y=3\operatorname{ord} x\).
* If \(\operatorname{ord} x\ge1\), then \(y/D\) reduces to \(4\) or
  \(-4\), giving the corresponding point \((0,\pm4)\).
  In the positive case \(y+4D\) has order one. In the negative case
  it has order \(-1\bmod3\), by \((y+4D)(y-4D)=x^3\).

Consequently the labels in \(\mathbb Z/3\) are exactly the image points
under the identification sending \((0,4)\) to \(1\). They sum to zero.
Three such labels are all equal or all distinct.
This excludes the last alternative in §1 and proves the theorem.

More generally this trace argument applies to a polynomial \(H\) of
any degree \(m\) with simple residual zeros. The sum of the \(m\) labels
is the label of \(mP_\infty\). For \(3\mid m\) this is always zero.

## 3. Independent algebraic proof of the trace constraint

This version uses polynomial division and reduction of a single polynomial
at infinity. It shows directly that the norm of \(y+4D\) is a cube.
We detail it to identify what is certified in Lean.

Scale \((x,y)\) at infinity by dividing by \(z^2,z^3\) respectively.
If this pair reduces to a finite point on \(Y^2=X^3+16\), then it reduces to
\((0,\pm4)\). Translate by a corresponding point of
\(\{O,(0,\pm4D)\}\) over the base to make the reduction \(O\).
One can do this directly as in [the degree descent](Dec26RSNoSection.md),
using the replacement
\[
       d=4D,\qquad r=(y-d)/x,\qquad
       x'=r^2-x=-2d(y-d)/x^2,\qquad y'=-d-rx' .
\]
Here \(y'+d=2d(y-d)^2/x^3\), so each exponent increases by one
modulo three. If the scaled point reduces to \((0,4)\), the new
abscissa has a pole after scaling (since \(d/z^3\) reduces to \(-4\)).
If it reduces to \((0,-4)\), then it first goes to \((0,4)\) and then
to \(O\). To check the signs, when \(y/z^3\) agrees with \(d/z^3\)
the scaled \(y-d\) vanishes to three times the order of the scaled
\(x\), so the replacement is finite with scaled ordinate reducing to
the negative of \(d/z^3\). When they are opposite the scaled abscissa
has a pole. At most two replacements suffice, and their effect on the
sum of three exponents vanishes modulo three.

Write the new point again as \(x,y\). The abscissa generates \(L/K\).
Otherwise \(y\) too belongs to \(K\), since the degree is odd,
contradicting §2. Put
\[
       g(X)=X^3-sX^2+t'X-u=\operatorname{minpoly}_K(x),\qquad
       y=A x^2+B x+C .
\]
All three conjugates of \(x/z^2\) have poles. The elementary symmetric
functions of their inverses give
\[
                 -t'z^2/u,\qquad sz^4/u,\qquad -z^6/u
\]
with each tending to zero at infinity (the signs encode polynomial
coefficients). Also \(u\ne0\).

Suppose \(A\ne0\). Then \(g\) divides
\((A X^2+B X+C)^2-X^3-d^2\), so the remaining root is rational over
\(K\). It must be zero by the [base-twist result](Dec27TraceTwist.lean).
Thus \(C^2=d^2\), and the monic polynomial of \(1/x\) has coefficients
\[
  (U,V,J)=(-t'/u,s/u,-1/u)
       =\frac1{2BC}\big(B^2+2AC,\ 2AB-1,\ A^2\big).
\]
In particular \(2BC\ne0\) since \(uA^2=-2BC\).
[Division and fourth intersection](Dec27TraceFourth.lean)

For this triple the following expression vanishes identically.
\[
 \begin{split}
 \mathcal R(d,U,V,J)={}&d^6(256UVJ^2-64V^3J-512J^3)\\
                      &+d^4(64U^3J-16U^2V^2-32UVJ-192J^2)\\
                      &+d^2(-8UV-24J)-1.
 \end{split}
\]
For instance eliminate \(B\) from
\(B^3-2CUB^2+2VC^2B+C=0,\ 8JCB^3-(1+2VBC)^2=0\).
The [Lean identity](Dec27TraceEliminant.lean) uses direct substitution.

By homogeneity we can replace \((d,U,V,J)\) with
\((d/z^3,Uz^2,Vz^4,Jz^6)\). The last three entries vanish at infinity
and the first is regular, giving the impossible residue \(-1=0\).
Thus \(A=0\).
[Valuation step](Dec27TracePole.lean) · [Combined implication](Dec27TraceRegular.lean)

For the line \(y=Bx+C\) comparison gives
\(s=B^2,\ t'=-2BC,\ u=C^2-d^2\). Hence
\[
    N_{L/K}(y+d)=(C+d)^3+B(C+d)^2s+B^2(C+d)t'+B^3u=(C+d)^3 .
\]
[Coefficient and norm calculation](Dec27TraceLine.lean)
Taking the order at \(z=\theta\) over algebraically closed constants
gives precisely that the sum of the three orders above is zero modulo
three. The fiber is unramified, so this last assertion also follows by
multiplying the three simple local expansions.

The Lean theorem **line_at_pole** takes the polynomial divisibility,
\(u\ne0\) and the three strict valuation inequalities as hypotheses and
deduces the line and its coefficients. The function-field interpretation,
the reduction to poles and the earlier local analysis of distinct labels
are mathematical arguments outside that Lean theorem.
