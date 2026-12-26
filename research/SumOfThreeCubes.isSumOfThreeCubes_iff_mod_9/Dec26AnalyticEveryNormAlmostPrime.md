# Squarefree almost-prime coordinates with large split divisors at every admissible noncube

For every fixed admissible noncube integer \(n\), there are a sign \(s\) and a fixed positive square \(A_n\), supported on at most two primes \(2\bmod3\), each to exponent two, with the following property. For all large \(Y\), there are \(\gg_n\sqrt Y/\log Y\) distinct signed integers \(z\) with

\[
     Y/(\log Y)^5< |z|\le Y,\qquad
     |n-z^3|= A_n R,\qquad p\mid R\ \Longrightarrow\ p\equiv1\bmod3
\]

for rational primes \(p\). The absolute coordinate \(|z|\) itself is a squarefree prime or semiprime. The Fermat slice at **each** of these coordinates has integral points over every \(\mathbb Z_p\) and odd \(3^\infty\)-Selmer corank. It has positive odd rational rank using the [external finiteness input](Dec26IntegerCoordinateBSD.md). In particular its rational \(3\)-descent has a realized nontorsion point under that input. Its maximal divisor supported on split primes is \(R\gg_n Y^3/(\log Y)^{15}\). This supplies more than the \((|n-z^3|/2)^{2/3}\) required by the quadratic norm bound. It does not prescribe any of those rational points' abscissae.

The proof extends [the almost-prime primitive norm construction](Dec26AnalyticNormAlmostPrimeCoordinates.md). The new choice is an optional, single odd inert square in the residual. It lets us choose \(|z|\) odd and prime to three at every level and simultaneously retain the negative root number.

## A norm seed with an optional inert prime

Choose \(m=sn\) in residue class \(0,2,6\) or \(8\bmod9\). Write \(\theta^3=m\), \(E=\mathbb Q(\sqrt{-3})=\mathbb Q(\omega)\), and \(N(U,V)=U^2-UV+V^2\). Introduce rational parameters \(h,r\), \(r\ne0\):

\[
 C_h=h^2+hr+r^2,\quad a=\frac{1-m+h^3-r^3}{3r},\quad b=h+r,\quad
 A=2a+C_h,\quad T=N(a,A)+m(2h+r).
\]

The polynomial identity

\[
 N(a+bY+Y^2,A+rY)=T+Y+(Y^3-m)(Y+2h+r)
\]

shows \(M=T^3+m=N_{E/\mathbb Q}(\eta_0)\) for \(\eta_0=N_{E(\theta)/E}(a+b\theta+\theta^2+\omega(A+r\theta))\). At \(r=1\) these are the [original seed formulas](uniform_primitive_norm.md).

For the optional prime we need

\[
                  F(T)=T^6+20mT^3-8m^2
\]

to vanish modulo some inert prime. Let \(c=\sqrt[3]m\) be real. There exist real parameters with \(T=-c\): use positive \(r\) and \(h\) defined by

\[
       2h+r=-c-\frac1{3c^2},\qquad
       r^2=\frac{27m^2-18m-1}{27c^4}.
\]

The numerator is positive for every nonzero integer \(m\). Substitution gives \(C_h=(2h+r)c+2c^2\). Writing \(a'=-(h+r)c-c^2\) makes both \(a'+bc+c^2\) and \(2a'+C_h+rc\) zero. Expanding \(3ra'\) gives \(1-m+h^3-r^3\) using \(3c^2(c+2h+r)=-1\), so \(a'=a\). The polynomial identity at \(c\) yields \(T=-c\). Hence \(F(T)=-27m^2<0\) here. For any nearby fixed positive \(r\), \(F(T(h,r))\) remains negative at some real \(h\) and tends to \(+\infty\) as \(h\to+\infty\). It has a real algebraic root in \(h\) when \(r\) is rational.

Choose two different primes \(p_0,q_0>7\) splitting completely in a fixed field containing \(\omega,\sqrt[3]m,\sqrt[3]{m-1}\), away from \(6m(m-1)\). The noncube hypothesis ensures \(m\ne1\). Choose \(r=p_0^a/q_0^b\), \(a,b>0\), arbitrarily near the required real parameter, congruent to 1 modulo a sufficiently high fixed power of \(2\cdot3\cdot5\cdot7\). Indeed take common multiples of the multiplicative orders for both exponents and use the irrationality of \(\log p_0/\log q_0\). We may avoid finitely many extra values of \(r\): the two rational coordinate polynomials of \(\eta_0(h,r)\) have nonzero resultant in \(h\) at \(r=1\) by the explicit seed resultant, hence generically. Their leading coefficients at degree nine are \(-1/(9r^3)\) and \(-2/(9r^3)\), from \((1+2\omega)^3\).

Complex conjugation on the normal closure of the polynomial \(F(T(h,r))\), composed with \(E\), fixes a real root and acts nontrivially on \(E\). Chebotarev supplies an odd prime \(\ell\equiv2\bmod3\) outside any specified finite set where this polynomial has a root. Exclude discriminants and coefficient denominators of a separable irreducible factor with a real root and the primes of \(6mp_0q_0\). Choose the class of \(h\bmod\ell\) at such a root. There \(T,M,C=T^4-8mT\) are units. In fact the possibilities \(T^3=0,-m,8m\) give values \(-8m^2,-27m^2,216m^2\) respectively for \(F(T)\). If no odd inert square is required one can simply use \(r=1\) and the original primitive seed.

## Integral control of the seed outside the one split denominator prime

For variable integer \(h\), the only possible denominators at this stage occur at \(3,p_0,q_0\). At \(2,3,5,7\) choose the original seed classes, including the [seven table with unit output coordinate](Dec26AnalyticNormAlmostPrimeCoordinates.md). With \(r\equiv1\) sufficiently closely at these primes, all required congruences and integrality persist by the formulas, imposing \(h\equiv m\bmod3\). The choices at seven hold for every \(m\bmod7\), including the new sign class \(m\equiv2\bmod9\) at three. At \(p_0\), lift a nonzero simple root \(h^3=m-1\bmod p_0^a\). Varying its next digit prescribes the residue of the integral \(a\)-coefficient \((1-m+h^3-r^3)/(3r)\) freely. The seed \(T\) as a polynomial in that coefficient has degree two and leading coefficient three modulo \(p_0\). Taking \(p_0>11\) leaves a choice with \(T\) and \(M\) both units.

At all other primes dividing \(m\), choose \(T\ne0\) so that \(M\) is a unit. Outside the small primes and \(p_0,q_0\) the polynomial \(T(h,r)\) has degree six with leading coefficient \(1/(3r^2)\), so at most six classes are excluded. At the remaining primes dividing the cleared seed resultant, avoid simultaneous zero of the coordinates of \(\eta_0\). Its first coordinate has degree nine and nonzero leading coefficient at all such primes above seven. At \(\ell\) the seed norm is already a unit. Thus CRT gives arbitrarily large \(h\), making \(T,M,C\) positive and \(F(T)\ne0\) as a rational number, with all the specified properties. Outside \(q_0\), \(M\) is an integral primitive Eisenstein norm, prime to \(6m\).

At \(q_0\), \(h\) is integral and \(v(r)=-b\). The leading terms of \(a,A\) in negative valuation are \(-r^2/3,r^2/3\). Thus \(T\) has leading term \(r^4/3\), of valuation \(-t=-4b\). We have \(v(M)=-3t\). As the Eisenstein integers are principal, choose a fractional \(\eta\in E\) of norm \(M\) with component valuations \((-t,-2t)\) at the two primes over \(q_0\). At a split prime \(p^e\parallel M\) in the numerator use \((e,0)\) in either order. All other valuations are zero. The norm of this fractional generator equals \(M\) exactly because its finite valuations agree and both numbers are positive.

## A quadratic coordinate with the assigned residual

Use the [quadratic substitution](quadratic_primitive_norm.md)

\[
   H(\theta)=2\theta^2-2T\theta-T^2,\quad
   P(w)=N_{E(\theta)/E}(w+H(\theta)),\quad
   Z=(C+3u^2)/(4M),\quad \Phi=P(u\sqrt{-3})/(2\eta)^3 .
\]

Then \(N_{E/\mathbb Q}(\Phi)=Z^3+m\). The identity \(H(\theta)^2=C+4M\theta\) gives uniqueness of the vanishing geometric \(H(\theta_i)\) at a common zero of \(P(u\sqrt{-3})\) and its conjugate when \(p\nmid6mM\): equating the two squares forces the same cubic root, whence \(u=0\) and \(P(0)=0\). Away from the denominators one has \(P(0)=-F(T)\). At the selected \(\ell\), exactly one \(H(\theta_i)\) vanishes. Its root \(\theta_i\) lies in \(\mathbb F_\ell\) by uniqueness and lifts to \(\mathbb Z_\ell\) by simplicity of the original cubic. Choose \(v_\ell(u)=1\). Then \(H(\theta_i)+u\sqrt{-3}\) has valuation exactly one, since after division by \(\ell\) the first summand is rational and the second has residue outside \(\mathbb F_\ell\). All other factors are units, so \(v_\ell(Z^3+m)=2\). Also \(Z\) is a unit at \(\ell\).

At the split denominator prime \(q_0\), choose a unit \(Z_*\in\mathbb Z_{q_0}\) with \(Z_*^3+m\) a unit. There exists \(u_*\in\mathbb Q_{q_0}\) satisfying \(3u_*^2=4MZ_*-C\), because the right side divided by \(3T^4\) is \(-1/3\bmod q_0\), a nonzero square there. Choose the sign so that \(u_*\sqrt{-3}/T^2\equiv1\) in the first embedding. For each of the three integral roots \(\theta_i\) in \(\mathbb Z_{q_0}\), \(H(\theta_i)/T^2\equiv-1\). The three factors in the conjugate \(P(-u_*\sqrt{-3})\) all have valuation \(-2t\). Their product with \(P(u_*\sqrt{-3})\) is \(64M^3(Z_*^3+m)\), so the latter has valuation \(-3t\). With the chosen component valuations of \(\eta\), both coordinates of \(\Phi\) in the local split algebra are units. All these conditions persist on a sufficiently small \(q_0\)-adic neighborhood of \(u_*\).

At split numerator primes of \(M\) and other exceptional primes away from \(2,3,7,\ell,q_0\), use exactly the [unit and primitivity choices](Dec26AnalyticNormAlmostPrimeCoordinates.md). The proofs use only \(p\)-integrality of \(T\) at the prime in question. Exclude zero for \(u\bmod p\) at the additional good primes dividing the numerator of \(P(0)\), and the at most two residues making \(Z=0\). At \(2\) take \(u\) odd if \(m\) is even, and \(u=2w\) with \(w\) odd if \(m\) is odd. In both cases \(Z\) is odd. In the second case \(T\) is even, \(\Phi\) is integral at two, and \(v_2(Z^3+m)=2\) by the [dyadic calculation](Dec26AnalyticNormCoordinateLocal.lean). At \(3\), \(Z\equiv T\equiv1-m\not\equiv0\bmod3\). At seven use the stated table. A residual divisible by an introduced inert prime or seven gives smooth local pairs lifting \((1,-1)\). All other local companions follow from the earlier Fermat tests.

These are finitely many open conditions on \(u\). Simultaneously satisfy them in \(u_0\in\mathbb Z[1/q_0]\), and then take \(u=u_0+Lk\) with \(L\) a sufficiently divisible positive integer. Its prime divisors need comprise only \(2,3,7,\ell,q_0\), primes of \(M\) or \(P(0)\), and any additionally requested finite set where \(|Z|\) is to remain a unit; at further primes above three avoid the at most two roots of the quadratic coordinate. After enlarging the exponents at these primes, \(Z\) is an integer polynomial with fixed unit constant class at the primes of \(L\). Outside \(L\) its leading coefficient \(3L^2/(4M)\) is a unit and the prime exceeds three. The two rational coordinates of \(\Phi\) are integral, with no common prime beyond those explicitly allowed, by the local conditions and the common-zero argument. The positive residual therefore has the asserted entirely split factor after removing the designated inert squares.

## Rank sign and the almost-prime count

The residue \(Z^3+m\bmod9\) is \(1\) when \(m\bmod9\in\{0,2\}\) and \(7\) otherwise. It remains so on removing cube factors, as all of these are supported on split primes. There is a factor \(2^2\) exactly when \(n\) is odd. Include the single optional \(\ell^2\) precisely to make the number \(r_{\rm in}\) of inert prime divisors odd for residual class 1, and even for class 7. The sign in the [cubic-twist formula](Dec26IntegerCoordinateBSD.md) is then \(-1\). The exceptional cube-free constants \(1,2\) cannot occur: in class 1 there is an inert square, and neither constant is class 7. This yields the stated Selmer parity and conditional-on-finiteness positive rational rank.

Finally the quadratic polynomial \(Z\) has positive leading coefficient, negative discriminant since \(C>0\), and no fixed prime divisor. Apply [Lemke Oliver's Theorem 1 and its positive quantitative lower bound](https://lemkeoliver.github.io/papers/04-Quadratic.pdf) as in the first construction. Take \(k\le X=c_n\sqrt Y\) with sufficiently small positive \(c_n\). Removing all \(k<X/(\log Y)^2\) costs \(o(X/\log X)\), so the retained coordinates satisfy the claimed lower bound on \(|z|=Z\) for large \(Y\). Counting eventual distinct positive values yields the theorem.

The estimates, construction by Chebotarev and almost-prime theorem are paper arguments. The [new generalized algebraic identities](Dec26AnalyticVariableNormSeed.lean) and [finite congruences](Dec26AnalyticNormCoordinateLocal.lean) have separate project-local Lean checks. Known methods here still leave the exact requirement that an Eisenstein representation of some divisor of \(R\) have the prescribed sum of its coordinates.
