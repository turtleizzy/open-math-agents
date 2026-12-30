# A gap even with infinitely many rational points

For an integer \(n\) and a proposed pair sum \(h\), consider two tests.

* The local test asks for \(x+y=h\) exactly and
  \(x^3+y^3+z^3\equiv n\bmod m\) for every nonzero integer \(m\).
* The norm test asks for \(n=z^3+h(x^2-xy+y^2)\) exactly and
  \(x+y\equiv h\bmod m\) for every such \(m\), with arbitrarily
  large \(|z|\) at each modulus.

In both tests the variables are integers and may depend on the
modulus. The norm test implies the local test by replacing \(y\)
by \(h-x\). Call \(h\) small for \(H\) if no prime greater
than \(H\) divides \(h\).

## Two conclusions

For every \(H\) there are arbitrarily large negative levels in
absolute value, \(n\equiv6\bmod9\), with all these properties.

1. The only small pair sum passing the local test is \(h=1\).
   It passes the norm test.
2. The curve \(x^3+y^3+z^3=n,\ x+y=1\) has infinitely many
   rational points. Every rational point has \(z\) of even reduced
   denominator. For each \(k\) there is a point with \(2^k\) dividing
   that denominator.
3. In every integral solution at this level each of the three
   pair sums has a prime divisor greater than \(H\).

[AGap.gap](Dec30NXAGapGlobal.lean) is a Lean proof. The existence of
an integral solution at every constructed level is open.
One represented example for \(H=5\), checked in
[AGap.example_level](Dec30NXAGapExample.lean), is
\[
   -450710151150=(-25795)^3+8024^3+25301^3 .
\]

Replacing item 2 by absence of any rational point on that curve
gives the qualitative [FixedGap](Dec29FXFixedGap.md) theorem.
[DGap.gap](Dec30NXDGapGap.lean) proves this second theorem as well,
using [Dirichlet's theorem](Dec30NXDGapProgression.lean) and a
[least-denominator argument](Dec30NXDGapCubes.lean).
For a prime \(p>2,\ p\equiv2\bmod9\), any rational sum of two
cubes equal to \(p\) would give a primitive Eisenstein factor of
norm \(p w^3\) by [mark_exists](Dec26Image63Mark.lean).
This contradicts inertness. Then \(n=(1-p^2)/4\) cannot have
a rational triple with pair sum one by
[gap_no_pair](Dec29FXFixedGap.lean).
The quantitative estimate using Linnik in FixedGap remains on paper.

## The common congruences

In both results take \(4n=1-p^2\), requiring
\(p\equiv2\bmod9,\ p\equiv5\bmod32\). At each prime \(5\le q\le H\)
choose \(c_q\) not three times a square modulo \(q\). Such a class
exists since the map \(r\mapsto3r^2\) takes equal values at
\(1,-1\). Impose \(p\equiv1-2q^2c_q\bmod q^3\).
Then \(n\equiv6\bmod9,\ n\equiv2\bmod8\) and
\(n\equiv q^2 c_q\bmod q^3\).
[Residue](Dec30NXDGapResidue.lean), [Level](Dec30NXDGapLevel.lean).

The [local test](Dec30NXDGapLocal.lean) forces \(h\equiv1\bmod3\)
and \(h\equiv2\bmod8\) when \(h\) is even. If \(q\mid h\), then
\(q\mid z\) in a test modulo \(q^3\). Since
\[
       x^3+y^3+z^3=z^3+h(h^2-3hx+3x^2),
\]
one has \(q^2\parallel h\). Indeed, a single factor would force
\(q\mid x\) and \(q\mid y\), impossible. For \(h=(qr)^2\), division
by \(q^2\) gives \(c_q\equiv3(rx)^2\bmod q\), also impossible.
[Stops](Dec30NXDGapStops.lean).

If \(h\) is small its shape is thus \(\pm r^2\) or \(\pm2r^2\).
The congruence modulo three forces \(r^2\) or \(-2r^2\). The latter
fails the test modulo eight. Any prime divisor of the square
would give the contradiction just proved, leaving \(h=1\).
[Square](Dec30NXDGapSquare.lean), [Eliminate](Dec30NXDGapEliminate.lean).
This value passes the [norm test](Dec30NXSolid.md) for all \(n\)
in the indicated class.

## Keeping infinitely many rational points

For the first result choose integers \(r,t\) with
\[
             U=16r^2+3t^2,\qquad p=rU .
\]
Then \(x=(4+tU)/8,\ y=(4-tU)/8,\ z=-U/4\) give one rational
point. In the coordinates \(X=-12z,\ Y=36(x-y)\) the curve becomes
\[
                 Y^2=X^3-432p^2.
\]
Start with \(X=3U,\ Y=9tU\), both odd. Write \(X=A/L^2,\ Y=B/L^3\)
and \(j=-432p^2 L^6\). The replacement
\[
  A'=A^4-8jA,\qquad B'=A^6+20jA^3-8j^2,\qquad L'=2BL
\]
preserves the equation and the oddness of \(A,B\), and increases
the power of two in \(L\).
[Double](Dec30NXAGapDouble.lean), [Rational](Dec30NXAGapRational.lean).

Require also that \(p\) be a norm \(a^3+2b^3+4c^3-6abc\).
Then every rational pair summing cubically to \(p\) has a pole
at two by [the dyadic norm obstruction](Dec26NormAtTwo.lean).
If \(z\) were integral at two in the curve with \(x+y=1\), so
would \(x,y\), since \(x^3+y^3=3x^2-3x+1\). As \(n\) is even,
\(z\) would be a unit. The pair
\[
         (p+x-y)/(-2z),\qquad (p-x+y)/(-2z)
\]
would be integral at two and its cubes would sum to \(p\).
[Parity](Dec30NXAGapParity.lean), [Pole](Dec30NXAGapPole.lean).
For the example above one can use \(r=1,\ t=669,\ p=1342699\),
the norm of \(111-5\sqrt[3]2-7\sqrt[3]4\).

## Constructing the norm

For integers \(a,c,s,k\) write
\[
 L=a^3+4c^3,\quad K=3(s^2+4ac),\quad r=kL,\quad t=kKs .
\]
Then \(p=r(16r^2+3t^2)\) is the norm of the triple
\((kKa,2kL,kKc)\). The values \(a=1,c=0,s=1,k=47\) give both
congruences at two and three.

Let \(q\ge5\) be prime. Over \(\mathbf F_q\) take
\(u^3+4v^3-6uv=6\), whose existence we prove below.
Try \(a=u,c=v,s=2,k=1\). Then \(K=2L\), giving
\(p=64L^3\). If \(L=0\), then \(uv=-1\) and \(u^6=16v^6\).
Use \(a=v,c=s=0,k=1\) instead to obtain \(p=(u^2v)^3\).
Either way the value is a nonzero cube. Varying \(k\) multiplies
this value by \(k^3\), so a simple root lifts to give any prescribed
value congruent to one modulo \(q\). Apply CRT in the four entries.
Varying \(k\) in the resulting progression gives arbitrarily large
\(|p|\). [Form](Dec30NXAGapForm.lean), [Lift](Dec30NXAGapLift.lean),
[CRT](Dec30NXAGapCRT.lean), [Global](Dec30NXAGapGlobal.lean).

## A finite-field calculation

For \(q=5,7,11,13\) one can take \((u,v)=(0,4),(1,1),(0,6),(0,2)\),
respectively. For larger primes suppose no such point exists.
Then for every \(v\) the cubic in \(u\) has nonzero square
discriminant
\[
              -108(1-2v^3)(9-2v^3).
\]
For a nonsquare discriminant apply the
[Frobenius argument](Dec27QuadCubic.lean). A zero gives an
explicit root \(-2v^2\) or \(3/v\). At \(v=0\) it follows that
\(-108\) is a square. Setting \(h=(q-1)/2\) now gives
\[
             (1-2v^3)^h=(9-2v^3)^h
\]
for every \(v\). Choose either \(j=\lfloor(q-1)/6\rfloor+1\) or
the next integer. Multiply by \(v^{q-1-3j}\) and sum over units.
Only the \(j\)th binomial term survives since
\(0<q-1-3j\) and \(q-1-3j+3h<2(q-1)\).
Its coefficient \((-2)^j\binom hj\) is nonzero, so
\(9^{h-j}=1\) at both consecutive indices. This would give
\(9=1\). [Moments](Dec30NXAGapMoments.lean),
[Translate](Dec30NXAGapTranslate.lean), [Hesse](Dec30NXAGapHesse.lean).

All formal results above use Lean 4.33.1. The final statements
in namespaces `ThreeCubesResearch.NX.DGap` and `ThreeCubesResearch.NX.AGap`
have printed axioms limited to propext, Classical.choice and
Quot.sound.
