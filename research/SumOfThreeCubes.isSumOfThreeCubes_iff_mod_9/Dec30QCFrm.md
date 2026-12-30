# Reflected norms and an exact test for keeping the real factors

For a signed noncube \(n\), use [the deformation](Dec30QCPiv.md)
\[
 F_k(r,y,z)=r^3+y^3+z^3-3k(y+z)(r^2-rz+z^2).
\]
The following normalization gives a test involving one imaginary
coefficient. Every \(F_1\) point admits factors from **two real
lattices**, even where the moduli have common factors. A necessary
and sufficient condition controls transfer to \(F_0\) with the first
pair of factors unchanged. In particular even \(n\) with \(8\nmid n\)
require a change in the real data. The unrestricted transfer remains
open.

## The norm test

Write \(K=\mathbb Z[\theta], L=K[\omega]\), with
\(\theta^3=n,\ \omega^2+\omega+1=0\). Use \(\sigma\theta=\omega\theta\),
\(\sigma\omega=\omega,\ U^\#=(\sigma U)(\sigma^2U),\ NU=UU^\#\).
Conjugation fixes \(\theta\). Write
\(\rho(a+\omega b)=a,\ \iota(a+\omega b)=b\) and \(Q(d)=d\bar d\).
Thus \(\iota\) means the integer coefficient of \(\omega\).

Choose \(1\le c\le6|n|\) and take \(d\) from the finite union of
\(1\le d\le6|n|\) in \(\mathbb Z\) and the Eisenstein integers
\(3\bar\omega c^2 q^2\) with \(0<Q(q)\le2239488n^2\).
Seek \(r,z\in\mathbb Z,\ A,B\in K,\ E,G\in L\) with \(r\ne0\).
Put \(\beta=r+\omega z,\ S=NA\).
The [frame equations](Dec30QCFrmBase.lean) are
\[
 AB=c(\theta-r),\qquad
 EG=d\big((\sigma A)^\#-\bar\omega\sigma B\big),\qquad
 NE=3\bar\omega c^2d^2\beta.
\]
The [test](Dec30QCFrmIff.lean) is
\[
 D_k=\iota(\bar d NG)+Q(d)(1-k)r=0 .
\]
A frame passing the test exists exactly when \(F_k=n\) has a solution
with \(r\ne0\). The forward direction recovers the same \(r,z\) and
gives \(S=c(y+z)\). Conversely, any point lifts by rescaling the
[earlier factors](Dec30QCFrmEncode.lean). For \(k=0\) this is the
original representation question.

Here is the calculation. Put
\[
 \begin{aligned}
 V&=c(1-k)r+\omega(S-cz-kc(r-z)),\\
 R&=(cr)^3+(S-cz)^3+(cz)^3-3kSc^2 Q(\beta)-c^3n,\\
 U&=\bar d(cNG-\bar\omega d V).
 \end{aligned}
\]
Then \(\iota U=cD_k\). Taking norms in the mixed product after
multiplication by \(\sigma A\) gives
\[
 3cS\beta U=\omega Q(d) R,\qquad
 3c^2 S Q(\beta)D_k=Q(d)rR.
\]
Thus \(D_k=0\) forces \(R=0\). The rational number \((S-cz)/c\)
is integral by the same [monic equation](Dec30QCFrmScalar.lean)
as before. If \(S\ne0\), multiplying the first identity by
\(\bar\omega\) also gives \(z\iota U=r\rho U\). Hence
\[
             r\mid c\gcd(r,z)D_k .
\]
We can [replace the test](Dec30QCFrmGap.lean) by \(S\ne0\) and
\(|c\gcd(r,z)D_k|<|r|\). This gives the
[same equivalence](Dec30QCFrmFinal.lean).

## Real data on the nodal branch

Let \(F_1(r,y,z)=n\). Put \(s=y+z,\ s'=s-r\). Then
\[
 n=-s^3-s'^3+3ss'y,\qquad F_1(-r,y,z-r)=n .
\]
Both \(s,s'\) are nonzero. Take [short real factors](Dec30QCProjFactor.lean)
at \((r,y,z)\) and \((-r,y,z-r)\). Thus \(NA=cs,\ NP=a s'\),
\(s\mid A(r),\ s'\mid P(-r),\ AB=c(\theta-r)\) with \(c,a\)
in the ordinary bounds above. The [mixed-plane lemma](Dec30QCPivCross.lean)
applies with
\[
 x=\bar\omega r,\quad v=-\omega r,\quad w=s+\omega r,\qquad
 x^3+v^3+w^3-n=3ss'(w-y).
\]
Indeed \(v+w=s,\ x+w=s'\). It gives an
[integral \(E\)](Dec30QCFrmSplit.lean) filling the mixed equation
with \(d=a,\ G=\sigma^2 P\). Then
\[
 (\bar\omega r+s)^3-n=3ss'\bar\omega\beta
\]
gives the third frame equation. Since \(NG=a s'\), the test holds
automatically. This [construction](Dec30QCFrmReal.lean) works even
at \(r=0\).

The [recurrence](Dec29FXReciprocal.md) now supplies frames of this
type with \(|r|>M,\ M|r|^3<z^2\) for every \(M>0\) and every noncube.
On these frames \(D_0=a^2r\) is never zero.

## What can be kept when changing the test

Take \(F_0(r,y,z)=n,\ r\ne0\) and real factors as above. At fixed
\(r,A,B,c\), allowing new \(E,G,d,z\), an entry passing the test at
\(k=1\) exists if and only if
\[
                   r-(y+z)\mid y^2+yz+z^2 .
\]
Indeed every short real factor at any \(F_k\) point can be
[completed](Dec30QCFrmJoint.lean) using the bounded Eisenstein twist.
The real factor conditions depend on \(y,z\) only through \(s\).
The identity
\[
 F_0(r,y,z)-F_1(r,u,s-u)
   =3s\big((r-s)(r+u)+y^2+yz+z^2\big)
\]
proves both implications.

For every prime \(p\equiv2\bmod 3\) dividing \(r-s\), the criterion
forces \(p\mid y,z,r\) and \(p^3\mid n\) by the inert norm property.
Also \(r-s\equiv n\bmod 2\). Consequently, for even \(n\) with
\(8\nmid n\), **no** passing frames at \(k=0\) and \(k=1\) can
share both \(r\) and the ratio \(NA/c\), even with arbitrary nonzero
twists and without the shortness conditions. See
[the obstruction](Dec30QCFrmInert.lean).

## Verification

Lean 4.33.1 checks all eleven modules under Dec30QCFrmFinal. The
direct imports outside the family are Dec30QCPivIff, Dec30QCPivFixed
and PrimeDirectionPairContent. In ThreeCubesResearch.QC.Frm the
axiom checks for Frame.scalar, Frame.divides, together, real,
close_target, nodal_supply, at_factor, same_factors, inert and
incompatible report only propext, Classical.choice and Quot.sound.
