# A quartic coordinate and three integral images

Fix a positive integer \(n\), and set
\[
 D_m:\ U^3+mV^3=n,\quad W_{nm}:\ Y(Y+nm)=X^3.
\]
For all large \(H\) there are \(\gg_n H^{1/12}\) positive
integers \(m\asymp H,\ m\le H\), in distinct rational cube
classes, having the following properties.

* There are three representations \(m=A_i^3-nd_i^3\)
  with integers \(A_i,d_i\), with \(d_0=1\),
  \(A_i\asymp H^{1/3}\) and
  \(|d_1|,|d_2|\asymp H^{1/4}\).
* The three resulting integral points
  \((n A_i d_i,-n A_i^3)\) on \(W_{nm}\) are pairwise
  independent. The corresponding rational points
  \((A_i/d_i,-1/d_i)\) on \(D_m\) are collinear, the first
  integral. In particular \(D_m\) has rational rank at least two.
* No prime \(p\equiv5\bmod12\) outside \(n\) divides \(m\).
  Every prime of \(m\) outside \(3n\) admits a cube root of
  \(n\) modulo that prime.
* If \(n\not\equiv\pm3\bmod9\) and \(n\not\equiv4,5\bmod9\)
  and \(n\not\equiv\pm3\bmod7\), we can additionally ensure
  integral points of \(x^3+y^3=m\) over every \(\mathbf Z_p\).

This gives a larger count and a third integral image in
comparison with [the integral Pell orbit](Dec29ICNPell.md).
The Pell orbit allows arbitrary compatible coordinate
progressions and has control of the rank of the pair equation,
which is missing here. The general integer problem would be
solved at a level \(n\) by a single integral pair
\(x^3+y^3=m\) from this construction, using
\((A_0,-x,-y)\). That further condition is not established.

For an integer \(q>0\), set
\[
        t=3nq,\quad u=9n^3q^4,\quad h=9n^2q^3,\quad J=27n^4q^6 .
\]
Then
\[
       m=u^3-n=n(J^2-1)=(u\pm t)^3-n(1\pm h)^3.                  \tag{1}
\]
Adding and subtracting the two symmetric cube equations,
the conditions for (1) are
\(ut^2=nh^2,\ 3u^2t+t^3=3nh+nh^3\), solved by
\(h=t^3/(3n),\ u=t^4/(9n)\).
Take the pairs \((u,1),(u+t,1+h),(u-t,1-h)\).
The identities
\[
          3(u\pm t)\mp t(1\pm h)=\pm2t,\qquad
                         h=3n q^2 t
\]
show that each gcd divides two. The projective points
\([A_i:-1:d_i]\) are collinear since the last two have
midpoint the first on the chart with second coordinate \(-1\).
All three ratios \(A_i/d_i\) have logarithmic absolute height
\(4\log q+O_n(1)\). As in
[the three-point argument](Dec29ICNSextic.md#three-collinear-points-of-equal-leading-height),
the images on the fixed Fermat cubic with a flex as origin
have canonical heights \((4/3)\log q+O_n(1)\). The sum is
zero and each off-diagonal pairing is
\(-(2/3)\log q+O_n(1)\). The positive two-by-two determinants
give pairwise independence, preserved under the map to
\(W_{nm}\) since this map is an isogeny followed by a torsion
translation over the algebraic closure.

Since \(J=3(3n^2q^3)^2\), an odd prime dividing \(J-1\)
makes three a square, and an odd prime dividing \(J+1\)
makes minus three a square. Neither is possible for
\(p\equiv5\bmod12\) by quadratic reciprocity. The cube root
assertion is immediate from \(u^3-n=m\). For the local assertion
use \(q\equiv0\bmod7\), giving \(m\equiv-n\bmod7\) and
\(m\equiv-n\bmod9\). Apply the [local pair test](Dec29ICNPell.md#choosing-the-seed-and-preserving-parity).

Finally use \(q\) between \(cH^{1/12}\) and
\(2cH^{1/12}\) for a sufficiently small fixed \(c>0\).
If two of the resulting \(m\)'s were in the same cube class,
write \(a^3-n=d r^3,\ b^3-n=d s^3\) with \(a,b,d>0\),
\(0<r<s\), all integral. Then
\((as)^3-(br)^3=n(s^3-r^3)>0\), so
\((as)^2<ns^3\). This is impossible for large \(H\) since
\(a^2\gg H^{2/3}\) and \(s\ll H^{1/3}\).
This proves the count.

[Lean](Dec29ICNQuarticOrbit.lean) verifies the three
representations, gcd and factor identities and the gap inequality.
The heights, isogeny, local conditions and count are on paper.
