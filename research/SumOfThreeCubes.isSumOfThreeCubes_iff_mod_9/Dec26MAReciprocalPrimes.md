# Two divisor tests for a matched slope

Keep the hypotheses and notation of [coupled descent](Dec26MAReciprocalRanks.md). Let
\[
 n=r^3+dg^3c^3+d^2g^3a^3-3drg^2ac,\quad
 \Theta=(au)^2-au\,cv+(cv)^2,\quad \Phi=nc^3+dv^3.
\]
In particular \(u^3+dv^3=nH\) and \(na^3-v^3=g\Theta\). Impose the other output condition \(Z=-(rC+c^2u d/J)/R\in\mathbb Z\), and write \(R=w/b\) in lowest terms with \(b>0\). The actual slope ratio of the two Fermat coordinates is \(a:c\). These tests concern their common numerator and their poles.

## At a common pole

For **every** rational prime \(\ell\mid b,\ \ell\nmid gd\), the following hold.
\[
 \ell\equiv1\bmod3,\qquad \ell\nmid Hnacuv,\qquad
 \ell^{v_\ell(b)}\mid\Theta,\qquad
 H,\ n\in\mathbb F_\ell^{\times3}.                                 \tag{1}
\]
There is a stronger test using the selected classes of the two twists. Choose the unique prime of \(\mathbb Z[\omega]\) above \(\ell\) with \(\omega\equiv -cv/(au)\). In the local multiplicative group modulo cubes one needs, for some \(j\in\mathbb Z/3\),
\[
          \kappa(P)=d^j,\qquad \kappa(Q)=d^{2(j-1)}.                 \tag{2}
\]
For example when \(d\) is a cube there, **both** classes must be cubes there. This tests the same two global classes at every pole. The congruences for \(H,n\) lift by Hensel to the entire part of \(b\) prime to \(gd\).

In fact write \(k=v_\ell(b)>0\). The match has no pole at 2 or 3 by the proof in the previous note, and no pole above a prime dividing \(H\) with \(g\) a unit there. Indeed the only pole case allowed there by \(J\) has \(v_\ell(J)=-2k\), which gives a pole in \(X\). Thus \(H\) is a unit. All of \(A,C,R\) have valuation \(-k\), with \(A/C\) a cube root of unity modulo \(\ell^{3k}\). The case \(A/C\equiv1\bmod\ell\) is excluded by the same \(J\) calculation. Hence \(\ell\equiv1\bmod3\). Use
\[
                    H X=au A+cv C .
\]
This gives \(au(A/C)\equiv-cv\bmod\ell^k\). Both coefficients are units by \(au+cv=gH\), proving the orientation and the divisibility in (1). The identity \(na^3-v^3=g\Theta\) gives the assertion for \(n\).

For a pole of \(F_m\) at a prime split in \(K\), with \(m\) a unit, the branch \(x/y\equiv-\omega^j\) gives local class \(m^j\). For \(j=1\) substitute \(x+\omega y=m/((x+y)(x+\omega^2 y))\) into \(\kappa\), cancel the cube \(y^3\), and use
\[
              \frac{-\omega^2}{(1-\omega)(\omega^2-\omega)^2}
                        =\frac{-1}{(1-\omega)^3}.
\]
The branch \(j=2\) follows by inversion; \(j=0\) gives 1 directly. These residue tests suffice for local cubes since \(\ell\ne3\). The branches of \(P,Q,L\) at the chosen prime are \(j,j-1,1\) respectively. Thus (2) holds and the global equality from coupled descent gives \(dH=d^{j+2(j-1)}=d\) modulo cubes, proving the extra restriction on \(H\).

In the primitive case \(g=1\), if \(d\mid a\) as in the flexible unit construction then no prime of \(d\) divides \(b\). Indeed \(H\) is a unit there, and \(HX=au A+cv C\) excludes a pole since \(cv=gH-au\) is a unit. Here all primes of \(b\) are covered by (1). In this case \(b\) is also the positive denominator \(q\) of \(\lambda=(A-C)/H\) in [the finite test](Dec27Reciprocal.md). At a pole \(\lambda\) has the same pole order. At primes of \(H\) the integrality of \(X\) forces \(d/J\) integral, and elsewhere a pole of \(\lambda\) requires a pole of \(A,C\), hence of \(R\).

## At a common zero

Let \(e_0\) be the largest positive integer such that \(e_0^3\mid d\). There is a companion integer divisor,
\[
                       \frac{w}{\gcd(w,e_0^2ac)}\mid\Phi.                \tag{3}
\]
Outside \(dac\), every prime \(\ell\mid w\) has \(d,n\) nonzero cubes modulo \(\ell\). In its residue field put
\[
                   k=-\frac{da^2v}{c^2u}.
\]
Then
\[
                   k^3=da^3/c^3,\qquad
         \frac{k-\omega}{k-\omega^2}\in\mathbb F_{\ell^2}^{\times3}. \tag{4}
\]
At a split prime it is equivalent to test the cube in \(\mathbb F_\ell\), since the extension degree is two. One can take either choice of \(\omega\).

To prove (3), set \(B_0=nc^6+dv^3(da^3+c^3)\). Direct expansion gives
\[
 d^2a^3c^3\Phi =R^3(B_0-H^2Z^3)+3d a^2c^2uv A C R Z.             \tag{5}
\]
Indeed \(c^2u A+da^2v C=-HRZ\), \(c^6u^3+d^3a^6v^3=HB_0\), and \(c^3u^3+d^2a^3v^3=H\Phi\). Cube the first relation and use the two matching equations. Fix a prime with \(e=v_\ell(w)>2v_\ell(e_0)+h\) where \(h=v_\ell(ac)\), and write \(i=v_\ell(d)\). If \(3\nmid i\) the first equation forces \(e\le\lfloor i/3\rfloor\) since \((c,d)=1\), impossible. Thus \(i=3v_\ell(e_0)\). Now \(v_\ell(AC)=i+h\) by the matching equations since \(3e>2i+3h\). Hence the right side has valuation at least \(\min(3e,2i+3h+e)\), giving \(v_\ell(\Phi)\ge e-2i/3-h\), as claimed.

Outside \(dac\) we have \(A,C\) units, \(C^3=dc^3\bmod\ell\) and \(A/C=k\bmod\ell\), since \(c^2u A+da^2v C=-HRZ\) forces both \(u,v\) units by primitivity. Thus (3) also makes \(n\) a nonzero cube. These primes are outside 6 by the hypotheses. The factors \(A-\omega C,A-\omega^2 C\) are units by the analysis at \(H\) in the previous note and by \(A^3-C^3=D\) elsewhere. Now \(\kappa(P),\kappa(Q)\) both reduce to \(-\omega\), so \(\kappa(L)\) must reduce to \(\omega^2\) modulo cubes, giving (4).

## The third inverse unit

The integer in (3) has another interpretation. Put \(\theta^3=d,\ \beta=r+g c\theta+g a\theta^2\). Then
\[
 \Phi=N(cr+ar\theta+gac\theta^2),\qquad
           \beta^3-n=3g\theta\beta(cr+ar\theta+gac\theta^2).        \tag{6}
\]
In the [third inverse family](Dec27ReciprocalBack.lean) with \(g=1\), let \(\pi=z+\theta,\ \rho=n/\pi^3,\ \beta=\pi\rho^3\). For example for \(n=3m,\ 3\nmid m,\ z=mk_0,\ 40\mid k_0,\ k_0\equiv1\bmod3\) the hypotheses on the source hold. Indeed \(y=m^2 k_0^3,\ d=m(3-y)\), and \(c=S(y)\) is coprime to \(d\) since \(S(0)=1,\ S(3)=-8\) and \(3-y\) is odd. Also \(6\mid a\) by the displayed \(T\) in the linked Lean file, and its primitive theorem supplies the remaining coprimalities. In the entire third inverse family (6) gives
\[
                  27d\,\Phi=n^2 N(\rho^8-1).
\]
Take a prime \(\ell\mid w\) away from \(dacHz\). The root \(\theta=kc/a\) in (4) satisfies \(cr+ar\theta+ac\theta^2=0\bmod\ell\). Indeed \(cu\theta+dav=0\) and its left side factors as \(\theta(a\theta-c)(cr+ar\theta+ac\theta^2)\) after substituting \(d=\theta^3\). Here \(a\theta-c\ne0\) by the assumption on \(H\). Thus
\[
 \rho=\frac{z^2-z\theta+\theta^2}{(z+\theta)^2}\in\mathbb F_\ell,
 \qquad \rho^8=1,\quad \rho\ne1 .
\]
The product of the conjugate \(\pi\)'s is \(n\ne0\bmod\ell\), so all divisions are legitimate. The condition \(\rho\ne1\) uses \(3z\theta\ne0\).

Condition (4) now requires that the cubic
\[
                            T^3-3\rho^3 T+1                         \tag{7}
\]
have a root in \(\mathbb F_\ell\). In fact write \(\beta_i=\beta(\omega^i\theta)\) and \(\zeta=\beta_1/\beta_0\). Since \(\beta_0^3=n=\beta_0\beta_1\beta_2\), Fourier inversion gives
\[
 k=\frac{1+\omega\zeta+\omega^2/\zeta}{1+\omega^2\zeta+\omega/\zeta}
   =\omega^2\frac{\zeta-\omega}{\zeta-\omega^2}.
\]
The first denominator is nonzero because \(c\theta\) is a unit. Thus \((k-\omega)/(k-\omega^2)=\omega\zeta\). As \(\beta=n^3/\pi^8\), this has the cube class of \(U=\omega(z+\omega\theta)/(z+\theta)\). Together with its conjugate \(U'\) obtained by exchanging \(\omega,\omega^2\) this gives \(U+U'=-1,\ UU'=\rho\). Pick \(v_0^3=U\) in \(\mathbb F_{\ell^2}\) and use \(v_1=\rho^3/v_0\), so \(v_1^3=U'\). At a split prime we may choose \(v_0\in\mathbb F_\ell\). At an inert prime the norm \(v_0^{\ell+1}\) is the unique cube root of \(\rho\) in \(\mathbb F_\ell\), namely \(\rho^3\). Thus in both cases \(v_0+v_1\in\mathbb F_\ell\) gives (7).

The extra tests give obstructions only. Even prescribing the allowed primes of \(b,w\) leaves the exact matching equations and both output conditions to solve.

## A large part of the denominator must split

Suppose further that \(\kappa(Q)=1\), for example when \(d\) is odd and has only one split prime. Write \(d^2=e_2^3d_2\) with \(e_2>0\) and \(d_2\) cube-free. Put
\[
 (R/(ae_2),A/(ae_2))=(B/T,E/T),\quad (B,E,T)=1,\quad T>0,\qquad
 T=\frac{|a|e_2 b}{\gcd(a e_2,w)} .
\]
The formula for \(T\) follows since a common prime divisor of \(B,T\) would also divide \(E\). There is a positive divisor \(T_1\mid T\) with
\[
 B^2-BE+E^2=3T_1^3,\qquad
                 108T_1^9\ge d_2^2 T^6.                             \tag{8}
\]
Every prime of \(T_1\) is split in \(K\), prime to \(3d_2\), and has \(d_2\) a nonzero cube in its residue field. If \(|d|\) is a prime power all those primes must be \(1\bmod9\). Thus the condition on \(H\) at poles in (1) can be combined with a lower bound on the product, with multiplicity, of primes meeting simultaneous splitting tests. Part of \(T_1\) can come from \(ae_2\). For squarefree \(d\) one has \(e_2=1,\ d_2=d^2\), so \(d\) itself must be a nonzero cube at these primes.

Indeed at 3 we know \(3\mid T\), \(R/A\equiv-1\bmod3\), so \(V=B^2-BE+E^2\) has valuation one there. At any \(\ell\mid d_2\), \(B,E\) must be units by primitivity and \(1\le v_\ell(d_2)\le2\). If \(\ell\mid V\) then \(\ell\) is split and at a chosen prime above it the valuation of \(\kappa(Q)\) is \(\pm v_\ell(d_2)\) modulo three, impossible. Every prime of \(V\) outside 3 therefore divides \(T\) with \(v_\ell(V)=3v_\ell(T)\), since \((B+E)V=d_2T^3\) and \((B+E,V)\mid3\). These primes are split and use a nonidentity infinity branch. The local calculation in (2) forces \(d_2\) to be a cube at each of them. Finally \((B+E)^2\le4V\) yields the lower bound.

To see the stronger prime power assertion, \(\kappa(Q)=1\) implies
\[
                 B+\omega E=t\,\omega^2(i+\omega j)^3
\]
for \(t\in\mathbb Q^\times,\ i,j\) coprime integers. In fact the quotient of \((B+\omega E)/\omega^2\) by its conjugate is a cube. Its cube root \(\xi\) has norm one and is a quotient of conjugates by taking \(1+\xi\) when \(\xi\ne-1\), or \(\sqrt{-3}\) otherwise. Taking a primitive integral representative gives the assertion. Put \(L=i+j,\ M=i-2j,\ S=2i-j=L+M\). Then
\[
 d_2 T^3=-t^3 LMS(i^2-ij+j^2)^3,\qquad
 L^2+LM+M^2=3(i^2-ij+j^2).
\]
After removing the common factor \(\gcd(L,M)\), the three factors \(L,M,S\) are pairwise coprime, and their product has cube class \(d_2\). When \(|d|\) is a prime power each factor is individually a signed cube times a power of that prime. For \(\ell\mid T_1\) one has \(\ell\mid i^2-ij+j^2\) by taking the quotient of conjugates above, whose valuation at a prime over \(\ell\) is nonzero. As \(\gcd(L,M)\mid3\), \(L/M\) is a nontrivial cube root of unity modulo \(\ell\). At the same time \(d_2\) is a cube there, hence its unique prime factor is also a cube there. This shows \(L/M\) is a cube, proving \(9\mid\ell-1\).

## Lean interface and the distinction between numerators

Write the integral order coefficients as \(s=gc,\ t=ga\) and use \(u=dg a^2-cr,\ v=ar-g c^2\). In the [finite test](Dec27Reciprocal.md), denote its fourth integer by \(w_0\), reserving \(w\) for the numerator of \(R\) in lowest terms. The precise conversion is
\[
 R=\frac{w_0}{gq},\qquad C=\frac{f}{gq},\qquad
 A=\frac{f+p g^3H}{gq},\qquad w_0 b=(gq)w.
\]
It follows by substituting into (1) of the [incidence note](Dec26MAFourth.md) and using the test condition \(pJ(f,f+pg^3 H)=dq^3\). The coefficient in \((A-C)/H\) is \(pg^2/q\), so \(q\) need not be the denominator of \(R\).

The following results are in Lean, with \(d=e_0^3d_0\) and \(d_0\) cube-free. The prime restrictions elsewhere in this note are unnecessary for them.

* [The norm calculation](Dec26MANumeratorForm.lean) proves (5) and the equalities of the two norms. In the notation of the test,
\[
 nr^3-(r^2-dst)^3=d g^3\Phi=d(ns^3+dV^3),\qquad V=tr-s^2=gv .
\]
* [Cancellation](Dec26MANumeratorReduce.lean) and [the test theorem](Dec26MANumeratorTest.lean) give \(w_0\mid gq\,e_0^2ac\Phi\) assuming only \(H\ne0\) and a test. This gives \(w\mid e_0^2ac\Phi\) for \(g\ne0\). The reduction in Lean expresses this by \((w,b)=1,\ w_0 b=gq w\). It proves a stronger version of (3) at the primes dividing \(d\) without assuming \((d,c)=1\).
* If \((a,c)=(d,c)=(u,v)=(p,q)=1\), then \(\gcd(w_0,q)\mid g^3\). Indeed a common divisor \(l\) divides both \(f\) and \(f+p g^3H\) by the two cubic equations. The linear matching congruence gives \(l\mid g^2 a u,\ g^2 c v\). Hence \(l\mid g^2 a c\) by Bézout, then \(l\mid g^3d a^3,\ g^3 c^3\) by the formulas for \(u,v\). This proves the claim. In particular
\[
        w_0\mid g^4 e_0^2 a c\Phi .
\]
For \(g=1\) the fraction \(w_0/q\) is already reduced up to its sign. For cube-free \(d\) the conclusion then reads \(w_0\mid ac\Phi\).
