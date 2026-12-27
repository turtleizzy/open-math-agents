# An integer square test on a pencil of binary cubics

The following equivalence uses the exact predicate in Formal Conjectures.
For **every signed integer** \(n\), a representation as a sum of three integer cubes exists if and only if one of these conditions holds.

* There is a representation with each coordinate at most \(64n^2\) in absolute value.
* For \(m=n\) or \(m=-n\), there are integers \(U,y,k,s\) satisfying
  \[
    m\ne0,\qquad m=Uk+y^3,\qquad 0<U\le s,\qquad y\le0,\qquad
    8m^2<s,\qquad (s-y)^2\le k                                      \tag{1}
  \]
  such that the following quartic in \(s\) is a square in \(\mathbb Z\).
  \[
  \begin{aligned}
    L &= Us+3(k+y^2-Uy), & J &= sL-3m,\\
    H &= U^2-3U(s-y)+3(s-y)^2-k, &
    \Delta &= J^2-4msH .                                           \tag{2}
  \end{aligned}
  \]

This is [all_levels](Dec27PencilAll.lean). There is also a version using a single rational direction, below. The existence of either kind of witness for every allowed residue remains open.

## Why a square forces a solution

Under (1) one has \(L\ge3k,\ k\ge1,\ |H|\le 2k\).
If \(w^2=\Delta\), put \(e=|w|-sL\).
We have \(sL\ge12|m|\) and
\[
  3\big|ms(6L+4H)\big|\le26|m|sL .
\]
It follows that \((sL-5|m|)^2\le w^2\le(sL+5|m|)^2\), hence \(e^2\le25m^2\).
But
\[
           e^2-9m^2=-2s(Le+3mL+2mH).
\]
Its absolute value is at most \(16m^2<2s\), so \(e=\pm3m\). The two choices give \(H=0\) or \(H=-3L\), and the latter contradicts \(3|H|\le2L\). Finally
\[
    (s-y)^3+y^3+(U+y-s)^3-m=UH .
\]
Thus an exact triple is recovered. Conversely, if the displayed triple represents \(m\) then \(H=0\), giving a square. See the [identities](Dec27Pencil.lean), [square gap](Dec27PencilGap.lean) and [criterion](Dec27PencilCriterion.lean).

## Covering all signs and sizes

Zero has an immediate bounded witness. For \(n\ne0\), negate if necessary and reorder any triple to obtain \(a^3+b^3+c^3=m\), \(c\le b\le0\).
If \(a+c<0\), then
\[
  a^2+c^2\le 2(a^2-ac+c^2)\le -2(a^3+c^3)\le 2|m|
\]
and if \(a+c=0\), use \((0,b,0)\). When \(a+c>0\), the largest absolute coordinate is \(a\). Suppose \(a>64m^2\). If \(a+b\le8m^2\), then \(-8c\ge-8b\ge7a\) so \(512m\le-174a^3\), a contradiction. This puts \(U=a+c,\ y=b,\ k=a^2-ac+c^2,\ s=a+b\) in (1). See [sorted](Dec27PencilSigns.lean) and [signed](Dec27PencilAll.lean).

## Where the pencil comes from

Use the binary cubics \(T,E\) of the [lattice transfer](Dec27Factor.md) with the parameters of (1). The cubic \(sT-mE\) has discriminant \(-27m^2\Delta\). Its Hessian determinant divided by \(-36m\) has discriminant \(\Delta\). In the coefficient convention of [hessian](Dec27PencilHessian.lean), this quadratic is
\[
 \begin{aligned}
  G(p,q)={}&[m+s(sy-k-2y^2)]p^2\\
          &+[-m+s(Uy-Us+3k+y^2)]pq\\
          &+[-2m+s(U^2-2Uy+3y^2)]q^2 .
 \end{aligned}
\]
In (1), the square test is equivalent to the existence of integers \((p,q)\ne(0,0)\) with
\[
 s(Uq-py)\big(p(Us-2Uy+y^2)-q(U^2-2Uy+3y^2)\big)
 = m\big(U(p-2q)(p+q)-sp(p-3q)\big).
\]
Indeed, right minus left is \(UG(p,q)\). Any rational null direction forces an integer square. Conversely on an exact triple \((x,y,z)\), with \(x=s-y,\ z=U+y-s\), the two linear forms defining the lattice give the factorization
\[
 G(p,q)=\big(p(s(x-z)+z^2)+q(y^2+z^2-x^2)\big)\big(pz+q(s-2z)\big).
\]
In particular \((2z-s,z)\) is a nonzero null direction. See [split and balanced](Dec27PencilRoot.lean).

## Four elementary parabolas

The quartic has square leading and constant coefficients. To look for rational points one can match the first two terms of its square root at one end and one term at the other. Coefficient comparison in (2) gives, up to overall sign,
\[
  J-\frac{6m(s-v)}U\quad(v=0,U),\qquad
  J-\frac{X}3,\quad J-\frac{Y}3,
\]
where
\[
  X=2s(U^2-6Uy+12y^2+8k)-18m,\qquad
  Y=2s(k-3y^2-3Uy-U^2).
\]
The first two match the leading and cubic coefficients after squaring. The last two match the constant and linear terms.

Under (1) none of these can square to \(\Delta\) except the choice \(v=U,\ s=U\). In that case \(U+y-s=y\), so two coordinates coincide. Indeed the [estimates](Dec27PencilShift.lean) give \(3s|m|<UJ\) and \(X>0\). At a square one has \(\Delta=J^2\) and \(Y>0\). Now \(X+Y+6Us^2=6J\), so \(0<X,Y<6J\), excluding the last two ordinates. For the first two, \(6m(s-v)\) would have to equal \(0\) or \(2UJ\), and the size bound forces \(s=v\). The [Lean exclusions](Dec27PencilTangents.lean) are about exactly these four expressions. Other rational points and choices of \(U,y\) remain available.
