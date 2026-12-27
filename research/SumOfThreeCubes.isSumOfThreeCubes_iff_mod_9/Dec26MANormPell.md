# Moving the third coordinate while preserving every inert valuation

Take any signed integers \(n,a\) with \(P=n-a^3\ne0\), and any positive integer \(M\). There are arbitrarily large \(|z|\) with
\[
 z\equiv a\bmod M,\qquad n-z^3=P(A^2+3B^2),\qquad
 (A,B)\equiv(1,0)\bmod M,\qquad \gcd(A,B)=1.
\]
The factor \(A^2+3B^2>1\) is coprime to \(6MP\), and every prime dividing it is \(1\bmod3\). These assertions are proved in Lean in [transport](Dec26MATransport.lean). Thus at every prime \(2\bmod3\) and every prime of the initial residual, the entire valuation is preserved. Iterating gives as many distinct new split primes as desired.

Let \(J=1+2\omega=\sqrt{-3}\), \(Q(C)=C\bar C\) on the Eisenstein integers and \(\ell(x+y\omega)=x+y\). If \(P=m Q(C)\), choose \(C'=C(A+JB)\). Then \(n-z^3=m Q(C')\). In particular **the unique reduced multiplier** in [canonical](Dec26DivideCore.lean) stays unchanged. The gcd of the two coefficients of \(C'\) equals that of \(C\). Indeed \(A+JB=(A+B)+2B\omega\) is primitive by parity and \(\gcd(A,B)=1\). At a prime dividing \(Q(C)\), multiplication by \(A+JB\) is invertible modulo all powers of that prime. At all other primes multiplication by \(C\) is invertible.

There is a further simultaneous assertion proved below on paper. For any finite list of nonempty open arcs of the complex unit circle, we can choose a **single** such \(z\) with representatives \(C'_i\) of all these directions, preserving the gcd and \(C'_i\equiv C\bmod M\) for each representative. Here a direction is the complex number divided by its absolute value. The tolerance is fixed before the height is chosen. Exact integer trace remains separate.

## The identity

For a rational \(b\) put
\[
 h=a-b,\quad R=n-b^3,\quad T=R-3hb^2,\quad E=4h^3R-T^2,\quad
 G=E(2R+T)+4PRT.
\]
Take \(U^2=1+3EV^2\), and set
\[
 K=1-12PRV^2,\qquad z=b+hK,\qquad
 A=UK,\qquad B=V(2R+KT).
\]
The two sides of \(P(A^2+3B^2)=n-z^3\) both equal
\[
                 PK^2+(1-K)(R+KT+h^3K^2).
\]
In fact [norm_homogeneous](Dec26MANormPell.lean) proves the homogeneous version over a commutative ring with arbitrary coefficient \(D\) in place of three. To see the link to the [product of elliptic curves](Dec26GUProductMap.md), set
\[
 J_0=n-ab^2,\qquad Y_0=J_0^2-4bn(a-b)^2.
\]
No square root of \(Y_0\) is needed. We have \(E+4PR=3Y_0\) and \(G=9J_0Y_0-8PR^2\). In the algebra with \(\theta^3=n\), the element
\[
 \Gamma=J_0+2bh\theta+2h\theta^2
\]
has elementary symmetric functions \(3J_0,3Y_0,G\). In particular
\[
 A+JB=N_{\theta}(U+J\Gamma V),\qquad
 (\theta-a)(U^2+3\Gamma^2 V^2)=\theta-z.
\]
Expanding \(\Gamma^2=-E+4hR(\theta^2+a\theta+a^2)\) gives the second identity.

The key to primitivity is the pair of identities
\[
 K(1-6PTV^2)+6PV B=1,\qquad
 (G-12EPRTV^2)U^2-3E^2 VB=G.
\]
For integer \(b\), the condition \(G\mid V\) now gives \(\gcd(A,B)=1\) since \(U^2-3EV^2=1\). See [primitive](Dec26MANormPell.lean).

A single choice \(b=a-3P\) works for every \(P\ne0\). Indeed
\[
 \frac RP=9a^2-27aP+27P^2+1>0,\quad \frac TP=27aP-54P^2+1,
 \qquad \frac E{P^2}=243a^2P^2-54aP+216P^2-1>0.
\]
The three quotients are respectively \(1,1,-1\bmod3\). Hence \(G/P^3\equiv1\bmod3\), and \(3E\) has odd valuation at three. Apply [large_solution](CubicGapPell.lean) with modulus \(|6MPG|\) to obtain \(U\equiv1,V\equiv0\) and arbitrarily large positive \(V\). The norm is 1 modulo \(|6MP|\). Primitivity ensures it has no inert prime factors, and \(z=a-12hPRV^2\) is unbounded.

## Simultaneous directions

The same construction works at every rational \(b=a+3P t\) where the denominator of \(t\) is prime to three, \(hR\ne0\) and \(E>0\). The same three quotient congruences still hold, by substituting \(b=a+3Pt\) in their definitions. Choose a positive integer \(s\) with \(3Es^2\) integral. It is positive and nonsquare by the odd valuation. Apply the Pell theorem to \(U^2-3Es^2v^2=1\), setting \(V=\pm sv\). Impose \(U\equiv1,v\equiv0\) modulo a sufficiently high fixed multiple of \(6MP\) and of every numerator and denominator of the nonzero constants \(h,R,T,E,G\). This clears the denominators in \(A,B,z\), making \(A\equiv1,\ B\equiv0,\ z\equiv a\) at all primes in that multiple, to any prescribed fixed precision. Outside those primes the two displayed identities still prove primitivity since \(G\) is a unit. Thus all the original conditions persist.

With \(U>0\) and \(v\to+\infty\), the limiting directions of \(A+JB\) are
\[
              \operatorname{sgn}(-PR)\frac{\sqrt E\pm iT}{\sqrt{E+T^2}}.
\]
After one preliminary step \(|a|\) is arbitrarily large. Then \(T=0\) has a real root \(b/a\) near \(3/2\), using \((b/a)^2(3-2b/a)=n/a^3\). At this root \(R=3hb^2\), \(E=12h^4b^2>0\), and \(PR>0\). Move \(b/a\) along the component of \(E>0\) toward its upper endpoint. Throughout this component \(hR\ne0\). At any finite endpoint \(T\ne0\), since \(E=T=0\) would require \(h=0\) or \(R=0\). The first forces \(P=0\). In the second case \(T=0\) forces \(b=0\) or \(h=0\), and \(b=0\) lies outside the interval being traversed. At infinity \(E\sim3a^2b^4\) and \(T\sim2b^3\). In either case \(|T|/\sqrt E\) becomes unbounded. By continuity, density of the permitted rational \(b\), and the two signs, every direction in the closed semicircle centered at \(-1\) can be approximated. The next \(|z|\) may still be taken as large as desired.

Consequently a block of two steps can approximate any angle modulo \(2\pi\). Each factor can be conjugated without changing \(z\). For prescribed angles \(\alpha_1,\ldots,\alpha_r\), take blocks with angles close to
\[
 \phi_i=(\alpha_1-\alpha_{i+1})/2\quad(1\le i<r),
 \qquad \phi_r=\alpha_1-\arg C-\sum_{i<r}\phi_i ,
\]
where \(C\) now includes the preliminary step. Use the product of all the blocks for the first representative, and conjugate only block \(i\) for representative \(i+1\). The errors can be made smaller than the widths of the prescribed arcs divided by \(4r\). The factors have pairwise coprime norms by construction. This proves the simultaneous assertion with the stated gcd properties.

## The integer trace left to attain

For \(L\) primitive with \(3\nmid Q(L)\), write \(S=\ell(C\bar L)\), \(W=(C\bar L)_{\rm re}-(C\bar L)_{\rm im}\). It suffices that
\[
                   K(SU+3WVT)+6WVR=m Q(L)^2.                \tag{1}
\]
This is [hit](Dec26MANormPell.lean), using the automatic divisibility in [primitive_hit](Dec26DividePrimitive.lean).

One limitation concerns linear choices of \(L\). For integer \(b\), suppose \(L=lU+qV\) with \(l,q\) integral Eisenstein numbers. Reducing (1) modulo \(V\), then using \(U^2\equiv1\), gives
\[
                   V\mid \ell(C\bar l)-mQ(l)^2.
\]
If \(l\) is itself primitive and \(3\nmid Q(l)\), either \(|V|\) is bounded by the absolute value of this fixed integer or the initial residual already gives a solution. The bound is independent of \(b\) and \(q\). It also applies if an additional term divisible by \(V\) is used. This leaves choices of \(L\) with varying initial coefficients or denominators, and the general trace equation, open.
