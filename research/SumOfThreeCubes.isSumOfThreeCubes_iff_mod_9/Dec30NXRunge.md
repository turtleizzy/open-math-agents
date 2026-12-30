# Height on the branch with a rational cubic root

[Dec30NXRunge.lean](Dec30NXRunge.lean) proves the statements below.
No step assumes a bound on all representations.

Fix \(n\in\mathbb Z\) which is not a cube. Consider
representations \(x^3+y^3+z^3=n\) with \(c=y+z>0\) and \(A=y-z\).
Impose the extra condition that
\[
                        cL^3+9xL+9A=0                              \tag{1}
\]
has a rational root. This includes the exact square centers in the
[fractional translation](Dec30NXFraction.md), using \(L=3a/B\)
for the sign convention of that note.

**Theorem.** Along this branch \(|A|=o(c^2)\) as \(c\to\infty\).
More precisely, for any real constant \(R\) only bounded pair sums \(c\)
occur when \(c^2\le R|A|\). There are only finitely many such triples
outside \(c^3=4n\), in particular when \(n\) is not twice a cube.
The branch need not contain every triple. The theorem does not settle
existence on any missing level.

## Integral coordinates

Write \(L=r/B\) in lowest terms, \(B>0\). By (1), \(B^2\mid c\).
Put \(c=B^2v\), so \(v>0\). Then \(9\mid vr^3\) and \(3\mid vr^2\).
Define
\[
          t=x+vr^2/3,\qquad 9BA=r(2r^2v-9t).
\]
Since \(A\equiv c\bmod2\), one has \(rt\equiv B^3 v\bmod 2\).
Exchange \(y,z\) and negate \(r\) if necessary to ensure \(rt\ge0\).
Now take integers
\[
             2u=B^3v-rt,\qquad 2w=B^3v+rt .
\]
By expansion
\[
 n=t^3+uvw,\qquad 4n-c^3=t^2(t+3x).
\]
Here \(w>0,\ u\ne0\). Define
\[
             \mu=u/B,\qquad Z=c\mu=Bvu .
\]
Then \(Z\) is a nonzero integer, \(Z^2\ge c\),
\(c-\mu=w/B\ge c/2\), and \(n=t^3+c\mu(c-\mu)\).

## A discrete quantity

Use three auxiliary integers
\[
    m=-t^2-uvr,\qquad k=-ut-rm,\qquad \chi=nu+mk .
\]
Direct calculation gives
\[
 \begin{split}
  tm&=u^2v-n,\qquad m^3+n^2=uv\chi,\\
  t^3\chi&=u^5v^2-3nu^3v+4n^2u-n^2B^3v.                           \tag{2}
 \end{split}
\]
The crucial quantity is \(Q=(\chi+14nu)/B\). In fact \(16Q\) is integral.

For this, reduce modulo \(B\). By coprimality in the formula for \(9BA\),
\(2r^2v\equiv9t\). Also \(2u\equiv-rt\), so
\(4m\equiv5t^2\) and \(4k\equiv-3rt^2\). Multiplying the first
congruence by \(t^2\) and substituting \(rt=w-u\), \(n=t^3+uvw\)
gives \(t^3\equiv-8n\). Thus
\[
       16mk\equiv-15rt^4\equiv30ut^3\equiv-240nu,
\]
as required. By (2),
\[
 \begin{split}
   m^3+14ntm+15n^2 &= Q Z,\\
   \mu(\mu^4-14n\mu+Q)c^2+
     (11n\mu^3-Q\mu^2-n^2)c+18n^2\mu-nQ &=0 .                    \tag{3}
 \end{split}
\]

## Bounded \(\mu\) is impossible at unbounded height

Suppose \(c\to\infty\) on a sequence with \(\mu\to\alpha\in\mathbb R\).
Divide the second line of (3) by \(\mu c^2\) and rearrange.
\[
 Q\left(1-\frac{\mu}{c}-\frac{n}{Zc}\right)
  =-\mu^4+14n\mu-\frac{11n\mu^2}{c}+\frac{n^2}Z-\frac{18n^2}{c^2}.
\]
Because \(|Z|\to\infty\), the discrete quantity \(Q\) converges and
is eventually constant. If \(Q=0\), the first line of (3) gives
\(m\mid15n^2\), fixing \(m\ne0\) up to finitely many choices.
It also bounds \(t\), impossible since
\(|n-t^3|=|Z|(c-\mu)\ge c/2\).
Thus \(Q\ne0\), and \(\alpha\ne0\).

Write \(X=\mu,\ W=1/c\) and set
\[
 \begin{split}
 a(X)&=X(X^4-14nX+Q),\\
 b(X)&=11nX^3-QX^2-n^2,\qquad d(X)=18n^2 X-nQ,\\
 F(X,W)&=a(X)+W b(X)+W^2 d(X),\\
 G(X,W)&=X^4-14nX+Q+W(11nX^2-QX)+18n^2W^2 .
 \end{split}
\]
Equation (3) gives \(F(X,W)=0\), so
\(XG=n^2W+nQW^2\). Hence \(G=O(W)\) on the sequence.

Here is an elementary Runge construction. Divide \(G^{11}\) by the
monic polynomial \(F\) in \(X\) and take its remainder \(M\).
It has \(X\)-degree at most four. Choose a nonzero rational polynomial
\(S(W)\) of degree at most ten so that, in \(SM\), the coefficients of
all \(X^iW^j\) with \(0\le j\le10,\ i+j>10\) vanish. There are at most
\(1+2+3+4=10\) homogeneous conditions on eleven coefficients.
Discard terms having \(j>10\). The resulting polynomial \(P\) has
total degree at most ten and satisfies
\[
                  P=SG^{11}+F V+W^{11}U
\]
for rational polynomials \(U,V\). On our sequence \(P=O(W^{11})\).
But \(c^{10}P(Z/c,1/c)\) has bounded denominator, so it is eventually
zero. Divide \(P\) by \(W^h\), where \(h\) is the order of \(S\) at
zero, obtaining \(P_0\). This is still a polynomial, and \(P_0(0,0)\ne0\),
since \(M(0,0)=G(0,0)^{11}=Q^{11}\).

It remains to see that \(P_0\) cannot vanish on the sequence. Reducing
in the other variable, for some \(e\ge0\) and polynomials \(L,T,V_0\)
one has
\[
             d^e P_0=L(X)+W T(X)+F V_0 .
\]
Here \(L(0)=(-nQ)^e P_0(0,0)\ne0\). Infinitely many distinct
\(X\) occur. Indeed at a fixed \(X\) the nonzero polynomial \(F(X,W)\)
has at most two roots in \(W\). The three coefficients cannot vanish
together, as \(d=0\) forces \(Q=18nX\) and then
\(a=X^2(X^3+4n),\ b=-n(7X^3+n)\).
Thus the polynomial \(dL^2-bLT+aT^2\) vanishes identically. This would give
\[
                  (2dL-bT)^2=(b^2-4ad)T^2 .
\]
The discriminant \(D=b^2-4ad\) takes a negative value. For real
\(s^3=n\),
\[
 D(-s)+D(-s/2)=-s^4(316Q^2+8892Q s^4+67679s^8)/64<0
\]
by completing the square. This forces \(T\) to vanish on an interval,
hence identically, contradicting \(d(0)L(0)\ne0\).
This proves the asserted impossibility.

## Returning to the height

Let \(N=|n|\), \(R\ge1\), and suppose \(c^2\le R|A|\).
For \(c>4N+32R^4\) one has \(4n-c^3\ne0\). The identities above give
\[
   t^2\le2c^3,\qquad c^5\le2R^2|x|^3.
\]
For the latter, use \(4x^3=4n-c^3-3cA^2\).
Consequently \(t^6\le8c^9\le |x|^6\), and
\(2|x|t^2\le|4n-c^3|\le2c^3\). This gives
\(|t|^3\le2Rc^2\), so \(|\mu|\le2(N+|t|^3)/c^2\le2+4R\).
An unbounded sequence of such \(c\) would have a subsequence with
convergent \(\mu\), which was excluded. For bounded \(c\) with
\(4n\ne c^3\), the identity \(t^2(t+3x)=4n-c^3\) gives finitely many
\(t,x\), hence finitely many \(A,y,z\).

## Verification

The Lean namespace is `ThreeCubesResearch.NX.Root`. The entry points
`subquadratic`, `finite_regular`, and `finite_large` print
only `propext`, `Classical.choice`, and `Quot.sound` with Lean 4.33.1.
[RootBound](Dec30NXRootBound.lean) passes from a rational root to the
integral equations. The [height](Dec30NXSignal.lean) and
[trace](Dec30NXTrace.lean) lead to a [bounded ratio](Dec30NXCollapse.lean).
The [degree-ten construction](Dec30NXCorner.lean) and
[resultant argument](Dec30NXResultant.lean) combine in
[NoLimit](Dec30NXNoLimit.lean) to forbid a nonzero limiting ratio.
[RootBox](Dec30NXRootBox.lean) gives a finite region for the triples.
