# Necessary conditions for the Eisenstein chord

Use the [notation and rational rotation (3)](Dec27GEHesseSwitch.md),
where \(n\) is an integer and \(x,p,d,t\) rational. Thus
\[
  4n=4x^3+p^3-9pd^2,\qquad t(p^3-2x^3-n)=3(n+x^3),\qquad
  X=-(1+t)x,\quad L=tp,\quad \delta=(2+t)d.
\]

## What integrality forces

Let \(t=a/b\) be reduced. Suppose \(X,L,\delta\) are integers.
The rational formulas imply
\[
   n a^2(a+3b)(a+b)^3=
     b^3\big(L^3(a+b)^3+(2a+3b)X^3a^2\big).
\]
Taking divisors of this identity gives
\(b^3\mid n,\ a+b\mid X,\ a^2\mid L^3\).
In particular \(x\in\mathbb Z\) unless \(a+b=0\), when
\(x^3=L^3-2n\) and the same conclusion holds.
Also \((a+2b)p\) is integral, since it satisfies the monic equation
\[
        z^3=9(b\delta)^2 z+4(a+2b)^3(n-x^3).
\]
Combining this with \(ap=bL\) proves \(2p\in\mathbb Z\).
[Lean proof](Dec27GEHesseInverse.lean)

Here are two further observations on paper. If \(L\equiv\delta\bmod2\)
then **\(p\) is integral**. Otherwise \(2p\) is odd, so
\(p^3-2x^3-n\) has valuation \(-3\) at two. Therefore \(t\) is
divisible by eight in \(\mathbb Z_2\), and \(L=tp\) is even.
The first relation of (3) forces \(v_2(d)=-1\), giving odd
\(\delta\), a contradiction. In this case one also has
\(p d\in\mathbb Z\). Indeed \((3pd)^2=p(p^3+4x^3-4n)\)
is integral. If \(3\mid a\) then \(3\nmid a+2b\) and \(d\) is integral
at three. Otherwise \(3\mid p^3-2x^3-n\), hence \(3\mid (3pd)^2\),
giving the claim.

## A restriction, including sign changes

If \(9\mid n\), then \(27\mid n\) is necessary even when
\(x,p,d,t\) are rational and \(X,L,\delta\) are only required to
be integers. [Lean proof](Dec27GEHesseNine.lean).
To see this, double \(x,p,d\) and multiply \(n\) by eight, so
the first two inputs are integral. If \(3\nmid a+2b\), multiply
the inputs by \(a+2b\) to clear \(d\) as well. Reducing (3)
modulo nine gives \(3\mid p,x\) in these variables, which suffices.
If \(3\mid a+2b\) then \(3\nmid ab\).
The row \(a(p^3-2x^3-n)=3b(n+x^3)\) first gives
\(3\mid p^3+x^3\), hence \(9\mid p^3+x^3\). Thus \(9\mid3(a+b)x^3\),
forcing \(3\mid x,p\), and the row implies \(27\mid n\) again.

Even changing signs of coordinates of the integral output cannot
give a level divisible by nine but not by 27. This extension is
on paper. By overall negation it suffices to consider changing one
sign. A change that could reach such a level would have to subtract
twice a unit cube from a level \(n\equiv\pm2\bmod9\), by the
preceding paragraph. We claim
\[
                         3\mid X,\qquad 9\mid\delta
                  \qquad(n\equiv\pm2\bmod9).
\]
Indeed set \(D=p^3-2x^3-n\). We have \(3\nmid b\) and \(x,p,pd\)
are integral. Suppose first \(3\mid p\). If \(3\mid a\) then
\(d\) is integral at three and \(4n\equiv4x^3\bmod9\), impossible.
Otherwise \(3\mid D\), so \(x^3\equiv n\bmod3\).
For the two residues \(n\equiv\pm2\bmod9\) this implies
\(9\mid 2x^3+n\). Now \(9\mid D\) while \(3b(n+x^3)\)
has valuation one, a contradiction. Thus \(p\) is a unit and \(d\)
is integral at three. Modulo nine in (3) we get \(3\mid x\) and
\(p^3\equiv4n\bmod9\). This proves \(3\mid X\) and \(3\parallel D\).
Finally
\[
                 4 D\delta=9p d(p^2-d^2).
\]
At three the right side is divisible by 27, since \(p\) is a unit.
This gives the claim. Now only a sign change among the last two
coordinates could cancel the level modulo nine. Their difference
is already zero modulo nine, so their cubes agree modulo 27,
ruling out the required level after the change.
