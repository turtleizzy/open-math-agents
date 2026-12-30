# A signed square pair sum at all nonzero multiples of three

**Theorem.** Fix \(0\ne n\in3\mathbf Z\). There exists \(C_n>0\) such that for
\(k=0\), and for **every** \(k\ge0\) if \(9\nmid n\), there are integer rows
\[
  3c(H^2-4j)=4(n-x^3)-c^3,\qquad H^2-4j\equiv c^2\pmod4
\]
with \(|c|,H,j\) arbitrarily large and
\[
 \begin{gathered}
     |c|=w^2,\qquad 3^k\mid j,\qquad 0<4j<H,\\
     j^{553}\le C_n(3^k)^{437}H^{194},\qquad
     |c|^{553}\le 10^{18}9^{48}H^{48}.
 \end{gathered}
\]
The integers \(y,z\) with \(y+z=c,\ y-z=H\) satisfy
\[
       x^3+y^3+z^3=n+3cj,\qquad
       |3cj|^{553}\le 3^{553}10^{18}9^{48} C_n(3^k)^{437}H^{242}.
\]
At fixed precision the displacement exponent is \(194/553\approx0.35081\),
including **odd** \(n\equiv\pm3\bmod9\). The total error exponent is
\(242/553\approx0.43761\). These rows put \(H^2-4j\) strictly between
\((H-1)^2\) and \(H^2\). They leave the exact existence question open.

## A norm with a lift modulo its square

We take the degree-eight polynomial from
[Elkies's account of Hall's construction](https://people.math.harvard.edu/~elkies/M263.12/index.html)
and normalize the degree-twelve polynomial to clear denominators.
\[
\begin{aligned}
 Q(T)&=T^8-2T^7+7T^6-6T^5+11T^4+4T^3+12T+1,\\
 P(T)&=2T^{12}-6T^{11}+24T^{10}-38T^9+78T^8-48T^7+
 60T^6+72T^5\\
 &\hspace{2em}{}-30T^4+120T^3+27T^2+9T+29,\\
 f(T)&=4T^5-5T^4+18T^3-3T^2+14T+31,\\
 4Q^3-P^2&=-27f .
\end{aligned}
\]
Put \(W(u)=-\operatorname{Res}_T(P,f-u)/2\) and
\(R(m,s)=s^{12}W(m/s)\), a binary form of degree 12.

The key fact is a simultaneous lift. For an explicit positive integer
\(D\), if \(w\mid R(m,s)\) and \(\gcd(w,mD)=1\), then
\[
     w\mid P(T),\qquad w^2\mid s f(T)-m                        \tag{1}
\]
have a common integer solution \(T\). Here \(w\) can be composite, with
arbitrary prime multiplicities.

Indeed \(R(m,s)\equiv-16m^{12}\bmod s\) and \(4\mid D\), so \(s\) is
invertible modulo \(w\). Write \(u=m/s\bmod w\), whence \(W(u)=0\bmod w\).
An explicit polynomial remainder sequence for \(P,f-u\) ends in a
linear polynomial and a multiple of \(W(u)\). Bézout identities against
\(W\) ensure invertibility modulo \(w\) of the four needed leading
coefficients. Solve the linear polynomial and go backwards to the two
initial polynomials. A further identity
\(A(T)P(T)+B(T)f'(T)=2746782576\), with the constant dividing \(D\),
allows a linear correction \(T\mapsto T+wq\) to get (1).

## A progression preserving precision at three

Negate the level initially when \(n\equiv3\bmod9\), to use \(n\equiv6\bmod9\)
or \(n\equiv0\bmod9\). Choose a large \(d\equiv1\bmod6\) and fix
\(A=R(4n,d^6)>0\). Then \(A\equiv1\bmod3\). Choose a positive even
\(L\equiv1\bmod3\) divisible by every prime other than 3 dividing \(4nD\).
Starting with \(b=d,\ w=1\), keep
\[
      b\equiv1\bmod6,\quad w\equiv1\bmod3L,\qquad R(4n,b^6)=A w.
\]
The move \(b'=b+3mALz\) changes \(b^6\) by a multiple of \(9mAL\), so
\(w'\equiv w\bmod9mL\). More precisely
\[
  (b')^6\equiv b^6+18mz,\qquad (w')^6\equiv w^6 \pmod{27m}.
\]
For \(n\equiv6\bmod9\), initially \(9\mid w^6-13b^6-4n\). Whenever this
difference is \(9mr\), take \(z=-r\) to lift the divisibility to \(27m\).
This gives \(3^{k+1}\mid w^6-13b^6-4n\) at the requested precisions.
Using further moves with \(m=3^k\) makes \(b\) arbitrarily large.

Now apply (1) with \(m=4n,\ s=b^6\), and choose the representative \(T\)
by the Chinese remainder theorem so that
\[
    T\equiv-1\bmod 3^{k+1},\qquad
    3^{k+1}w^2\le T\le2\cdot3^{k+1}w^2.
\]
Take
\[
 c=w^2,\qquad 3x=-b^2Q(T),\qquad
 9wH=b^3 P(T),\qquad
 12w^2j=w^6+b^6 f(T)-4n.
\]
Since \(f(-1)=-13\), (1) and the congruence at three give the required
divisibility for \(j\) at every odd prime. Also \(3\mid Q(T),\ 9\mid P(T)\).
For all \(T\), \(P(T)\) is odd and \(f(T)\equiv-1\bmod4\), giving the
remaining integrality and parity. The Hall identity gives the row.
Restore the original sign, when needed, by negating \(x,c\) and replacing
\((y,z)\) by \((-z,-y)\).

## Bounds and verification

For sufficiently large \(b\) the proof gives
\[
 b^{72}\le A w,\quad w\le10^9 b^{72},\qquad
 b^3T^{12}\le9wH,\qquad b^6T^5\le12w^2j,\qquad w^2j\le b^6T^5.
\]
The exponent comes from the exact cancellation
\[
   (b^6 T^5)^{553}=(b^3T^{12})^{194}(b^{72})^{38}T^{437}.
\]
It gives \(C_n=9^{194}A^{38}6^{437}\) for the chosen sign.

[The theorem, the square gap and the total error](Dec30IXHallRows.lean)
are checked in Lean 4.33.1. The proof uses the following modules.

* [Hall identity and remainder sequence](Dec30IXHallPoly.lean),
  [Bézout certificates](Dec30IXHallBezout.lean),
  [joint root and lift](Dec30IXHallRoot.lean),
  [homogeneous norm](Dec30IXHallNorm.lean).
* [Norm growth](Dec30IXHallNormGrowth.lean),
  [precision at three](Dec30IXHallHensel.lean),
  [unbounded progression](Dec30IXHallSeed.lean),
  [choice of the second parameter](Dec30IXHallWindow.lean).
* [Integrality](Dec30IXHallIntegral.lean),
  [square test and signed triple](Dec30IXHallForm.lean),
  [height estimates](Dec30IXHallBounds.lean),
  [strict gap](Dec30IXHallGap.lean),
  [exponents](Dec30IXHallPower.lean).

The checked proof uses explicit polynomials and certificates. It has
no dependency on computing a resultant inside Lean. The printed axioms
are subsets of \(\{\mathrm{propext},\mathrm{Classical.choice},\mathrm{Quot.sound}\}\).
