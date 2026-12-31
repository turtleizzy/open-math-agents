# Classifying the two independent labels in degree four

The [quartic Pell construction](Dec30VTQuartic.md) tests two linear
factors. Its one-parameter shape is forced in the following ansatz,
even before imposing any divisibility on the coefficients.

## Shape over the rationals

Take \(s,t\) as independent variables. After permuting the summands
consider
\[
 n s(s+pt)^3+c t(qs+t)^3+e s^2t^2=n(s^2+a st+b t^2)^2,\qquad
 n c e=d^3\ne0.
\]
The normalization presumes the first linear factor inside a cube
is nonzero on \(t=0\), the second nonzero on \(s=0\). Their leading
constants can be absorbed into the two prefactors. Likewise the
coefficient of \(s^2\) in the quadratic can be made one by absorbing
its square into the level.

[Shape.classify_level](Dec30VTShape.lean) gives \(b\ne0\),
\(c=n b^2,\ p=bq\), and rational \(h,m\) with
\[
 p^2=b h,\quad 2a=p(3+h),\quad d=nb\,m(h-1),\quad
 (4m^3-1)h=4m^3+8.
\]
Set \(z=d/(nb)\), so \(e=nb z^3\). In this normalization
[Shape.classify](Dec30VTShape.lean) proves both directions.

Indeed set \(r=bq\). Coefficient comparison gives
\[
 3bp+r^3=2ba,\quad 3br+p^3=2ba,\quad
 b z^3=a^2+2b-3p^2-3r^2.
\]
If \(p\ne r\), then \(3b=p^2+pr+r^2\). Hence
\(2ba=6b(p+r)-(p+r)^3\) and
\[
           4(b z)^3=((p+r)^2-4b)^3 .
\]
As \(4\) is a rational noncube, this forces \((p+r)^2=4b\),
hence \(p=r\), a contradiction. With \(p=r\), put \(h=p^2/b\).
The last comparison becomes \(4z^3=(h-1)^2(h+8)\). This gives
the formulas with \(m=z/(h-1)\).

To compare with [Chart](Dec30VTForm.lean), denote its parameters by
\(\alpha,\beta,\sigma,\ell,k\), with \(\alpha\ne0\).
Substitute
\[
 s=P/n,\quad t=V,\quad p=\alpha\beta/n,\quad
 b=\alpha^3\beta/n^2,\quad h=\beta/\alpha,\quad
 m=nk/(\beta-\alpha).
\]
This recovers the chart identity. Conversely \(h\ne0\) since
otherwise \(z^3=2\). At any prescribed nonzero level \(n\), rescaling
\(t\) to set \(p=h/n\) gives \(\alpha=1,\ \beta=h,\ k=z/n\)
and the same rational shape. The integrality and coprimality
conditions on a chart are additional hypotheses.

## Local cost

Using the [single sequence](Dec30VTStream.md) of primes, the price of
testing the two linear factors drops to
\[
      3^t\ll_{\text{chart},\epsilon}
          (i+1)^{4+\epsilon} S^{1/6+\epsilon}
\]
for any unsuccessful passing point on a fixed chart with \(\alpha\ne0\).
Here \(S\) is the largest absolute value of its three entries and
\(i\) is the starting index of the block of length \(t\). In detail,
write \(L\) for [Chart.factor](Dec30VTFourth.lean).
For every \(u\ge1\), [Chart.gate](Dec30VTLines.lean) gives
\[
 (3^t)^{12u}\le (3^{E(u)}(i+1)^{12u+4})^4(LS)^{2u+1}
\]
where \(E\) is [Log.overhead](Dec30VTFare.lean).
The point must be ready, and each of \(P,\beta^2 V\) must be a
nonzero cube at every test prime. If the third summand is a noncube
then one of the labels is a noncube. Its support product is bounded
by \(\max(|P|,|\beta V|)\), whose fourth power is at most \(LS\).

[Chart.Path.early](Dec30VTLines.lean) applies this directly to the
[passing progressions](Dec30VTBlock.lean). Finding a point on one
of those progressions that beats this bound remains open. The shape
classification gives no bound on that first point.

Lean 4.33.1 reports only `propext`, `Classical.choice` and
`Quot.sound` for `Shape.classify`, `Shape.classify_level`,
`Chart.gate` and `Chart.Path.early` in `ThreeCubesResearch.VT`.
