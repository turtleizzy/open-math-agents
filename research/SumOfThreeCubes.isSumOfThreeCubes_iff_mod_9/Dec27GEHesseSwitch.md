# An Eisenstein chord with a moving integer multiplier

Fix a signed integer \(n\). A sufficient condition for an integral
three-cube representation is to find **any** integers \(u,v,x\)
for which, putting \(p=u+v,\ k=u^3+v^3-x^3\), one has
\[
                 n=p^3-2x^3-3k,\qquad k\mid p^3-x^3.             \tag{1}
\]
In fact write \(kh=3puv\), possible since \(p^3-x^3=k+3puv\).
Then the output is
\[
                   (1-h)x,\qquad hu-p,\qquad hv-p.              \tag{2}
\]
[Lean verification](Dec27GEHesseSwitch.lean)
covers the integer implication, the rational rotation below and
examples. Finding an input to (1) at every admissible level is open.

For example \(u=6,v=5,x=7\) gives \(k=-2,\ h=-495,\ n=651\) and
\[
                  3472^3+(-2981)^3+(-2486)^3=651 .
\]
Taking \(u=x,v=1\) gives the whole family
\((x+1)^3-2x^3-3\). The small value of \(k\) in these examples is
unnecessary in the criterion.

## The rotation

More generally, over the rationals, take
\[
           4n=4x^3+p^3-9p d^2,\qquad
           t(p^3-2x^3-n)=3(n+x^3).                              \tag{3}
\]
Then with \(X=-(1+t)x,\ L=tp,\ \delta=(2+t)d\) one has
\(4n=4X^3+L^3+3L\delta^2\). Thus \(X,(L+\delta)/2,(L-\delta)/2\)
give a rational triple, and this definition suffices whenever
\(X,L,\delta\) are integral with \(L\equiv\delta\bmod2\).
For (1) use \(d=u-v,\ t=h-2\).

To derive this, let \(r^2=-3\) and \(\omega=(-1+r)/2\). The first
relation in (3) places
\[
              Q=\left(\omega^2x,\ \omega(p+rd)/2,\
                                    \omega(p-rd)/2\right)
\]
on the cubic surface. Write \(Q=A+rB\). The third point on the
line through \(Q,\bar Q\) is \(A+\lambda B\), where
\[
 \lambda=-3\frac{\sum A_i B_i^2}{\sum B_i^3}
    =3\frac{n+pd^2}{n-2x^3+3pd^2}.
\]
These formulas apply when the denominator is nonzero. In this case
\((\lambda-1)/2=t\), giving the stated coordinates up to swapping
the last two. The polynomial identity in Lean also covers a zero
denominator whenever the second equation of (3) holds.
