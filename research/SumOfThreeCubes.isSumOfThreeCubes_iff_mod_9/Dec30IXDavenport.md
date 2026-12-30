# Two-ninths displacement at multiples of six

For each \(n\in6\mathbf Z\) there is a positive constant \(C_n\) and there are integer rows
\[
 3c(H^2-4j)=4(n-x^3)-c^3,\qquad H^2-4j\equiv c^2\pmod4
\]
with \(H,|c|,|j|\) arbitrarily large, with a signed pair sum \(c\), and with
\[
             0<4|j|<H,\qquad
             |j|\le C_n H^{2/9},\qquad
             |3cj|\le15 C_n H^{4/9}.
\]
When \(v_3(n)=1\) one can also impose \(3^k\mid j\) at any prescribed precision \(k\), with the same \(C_n\). The explicit output satisfies
\[
      y+z=c,\qquad y-z=H,\qquad x^3+y^3+z^3=n+3cj .
\]
In particular the square test \(H^2-4j\) fails for these rows, since the shift is nonzero and smaller than the adjacent square gaps. Precision at three does not force equality. The general existence problem remains open.

## Prescribing the level modulo the pair sum

Use the moving Davenport polynomials
\[
 \begin{split}
 P(u)&=2u^4+12u^3+42u^2+70u+63,\\
 Q(u)&=u^3+4u^2+10u+6,\qquad f(u)=4u^2+13u+32.
 \end{split}
\]
Their identity \(uP(u)^2-4Q(u)^3=-27f(u)\) is checked again here. For \(n=6m\) take
\[
 \begin{aligned}
 c&=4b^6+3m, & H&=b^3P(c)/9, &x&=-b^2Q(c)/3,\\
 12j&=(12m-13)b^6+9m^2-8 .
 \end{aligned}
\]
The specific constant \(3m\) in \(c\) makes \(n+8b^6=2c\). Consequently
\[
 4x^3+c^3+3cH^2
   = c^3-b^6 f(c)
   = 24m+c\big((12m-13)b^6+9m^2-8\big).
\]
For \(b\equiv1\bmod3,\ b\equiv m\bmod2\), all entries are integral and \(H\equiv c\bmod2\). In fact \(c\equiv1\bmod3\), which gives \(9\mid P(c)\) and \(3\mid Q(c)\). Also \(P(c)\) is odd, and \(b^6\equiv m^2\bmod4\). Thus \(y=(c+H)/2,\ z=(c-H)/2\) are integers as well.

For \(C=|12m-13|+|9m^2-8|\) and \(b\ge\max(3|m|,14+C)\) one has
\[
     3b^6\le c\le5b^6,\qquad b^{27}\le H,\qquad b\le |j|\le C b^6.
\]
These give both asserted exponents. The constant \(C_n\) uses \(m\) or \(-m\) according to the choice of sign below.

## Lifting the displacement

If \(v_3(n)=1\), use the sign with \(m\equiv1\bmod3\). Negating \(x,y,z\) and interchanging \(y,z\) switches \(n,c\) to \(-n,-c\), preserving \(H,j\). Write \(m=1+3r,\ b=1+3t\). Then \(12j=9V_r(t)\), where
\[
 \begin{split}
 V_r(t)&=t+r(3m+7)+3G_m(t),\\
 G_m(t)&=(8m-9)t+(12m-13)(5t^2+20t^3+45t^4+54t^5+27t^6).
 \end{split}
\]
Starting with a root modulo \(3^k\), replace \(t\) by \(t-V_r(t)\) to obtain a root modulo \(3^{k+1}\). The new value is three times a difference of two values of \(G_m\) at congruent inputs. Adding multiples of \(3^k\) to the final root fixes the parity of \(b\) and gives arbitrarily large \(b\). The resulting divisibility \(3^{k+1}\mid j\) follows since \(4j=3V_r(t)\).

## Verification

* [Polynomial identities and integral rows](Dec30IXDavenport.lean)
* [Growth and the two bounds](Dec30IXDavGrowth.lean)
* [Contraction and congruences](Dec30IXDavLift.lean)
* [Theorem rows](Dec30IXDavRows.lean)

The Lean files were checked in Lean 4.33.1. Their reported axioms are subsets of \(\{\mathrm{propext},\mathrm{Classical.choice},\mathrm{Quot.sound}\}\).
