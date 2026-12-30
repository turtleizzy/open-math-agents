# Propagating one shared factor to integral coordinates for all 27 lines

Put \(\omega^2+\omega+1=0\), \(\theta^3=n\), \(I=\mathbf Z[\omega]\),
\(\pi=1-\omega\), \(L=\mathbf Q(\theta,\omega)\), with \(\theta\) real.
Write \(\sigma\) for the automorphism fixing \(\omega\) and sending
\(\theta\) to \(\omega\theta\), and a bar for complex conjugation.
Use
\[
       h^\#=\sigma h\,\sigma^2 h,\qquad Nh=h h^\#,\qquad
       R= I+I\theta+I\theta^2/\pi .
\]
For \(3\mid n\), \(R\) is an order stable under \(\sigma\) and the bar.
Indeed \(\pi^2=-3\omega\), \(\bar\pi=-\omega^2\pi\),
\(\theta(\theta^2/\pi)=n/\pi\) and \((\theta^2/\pi)^2=n\theta/\pi^2\).

## Theorem

Suppose \(3\parallel n\), \(3\nmid d\), \(x,y,z,d\in\mathbf Z\),
\(\gcd(x,y,z)=1\), and \(x^3+y^3+z^3=nd^3\). Write
\[
 t=d\theta,\quad s=x+y+z,\qquad a=y+z,\quad b=x+z,\quad c=x+y .
\]
Suppose \(A,B,C\in\mathbf Z[\theta]\) and \(U\in R\) satisfy
\[
 ABC=s-t,\qquad NA=a,\quad NB=b,\quad NC=3c,\qquad
 A U\bar U=t-x,\quad NU=y+\omega z .                                \tag{1}
\]
The new factors
\[
 V=\frac{\omega^2(U^\#-A\bar U)}{\sigma^2 C},\qquad
 W=\frac{U^\#-\omega A\bar U}{\sigma B}                                \tag{2}
\]
belong to \(R\) and satisfy
\[
 \begin{aligned}
 B V\bar V&=t-y,& NV&=x+\omega z,\\
 C W\bar W&=3(t-z),& NW&=3\omega^2(x+\omega^2 y).
 \end{aligned}                                                       \tag{3}
\]
All factors in (1) are nonzero since \(s-t,t-x\ne0\).

They fit together as follows. Take indices in \(\mathbf Z/3\mathbf Z\),
writing \(0,1,2\) in that order. Put
\[
 X_{ij}=\sigma^i(A,U,\bar U)_j,\qquad
 Y_{kl}=\sigma^k(B,V,\bar V)_l,\qquad
 Z_{mp}=\sigma^m(C,\bar W,W)_p.
\]
The three products down column \(j\) in these arrays are
\(y+\omega^j z,\ x+\omega^j z,\ 3\omega^j(x+\omega^j y)\).
The products along row \(i\) are
\(\omega^i t-x,\ \omega^i t-y,\ 3(\omega^i t-z)\).
For \(e=k\) if \(i\ne k\) and \(e=m\) otherwise, we have
\[
  X_{i,k-m}Y_{k,i-m}Z_{m,i-k}
      =\omega^e\left(\omega^{-i}x+\omega^{-k}y+\omega^{-m}z-t\right). \tag{4}
\]
Thus all 45 products are explicit.

In geometric terms \(X_{ij}\) labels the line
\(x=\omega^i t,\ y+\omega^j z=0\) on the split projective cubic.
Similarly \(Y_{kl}\) labels \(y=\omega^k t,\ x+\omega^l z=0\)
and \(Z_{mp}\) labels \(z=\omega^m t,\ x+\omega^p y=0\).
The planes corresponding to row and column products cut the associated
three lines by the difference or sum of two cubes. The plane in (4)
does so by applying
\[
        u^3+v^3+w^3-(u+v+w)^3=-3(u+v)(v+w)(w+u)
\]
to \(u=\omega^{-i}x,\ v=\omega^{-k}y,\ w=\omega^{-m}z\). These give
45 distinct tritangent planes.

**Application on paper.** Given the [shared-lift prime-denominator
result](Dec29Ryley.md), every cube-free \(n\) with \(3\parallel n\)
admits the complete array at arbitrarily large positive prime \(d\).
Use \((x,y,z)\) equal to the old \((z,x,y)\), take \(A,B,C\) to be
the old \(A,V,W\), and \(U\) to be the old relative factor. Primitivity
of the projective point and cube-freeness give \(\gcd(x,y,z)=1\):
any common prime divisor would divide \(d\).
The factor \((1+2\omega)^{-1}\) in the old coefficient bound is
associated to \(\pi^{-1}\). This application retains the external inputs
of that result. The propagation itself is elementary. It supplies no
choice of \(d=1\).

## Algebraic propagation

The construction is suggested by the
[Hermitian determinant](Dec27CRThreeNorm.md). Write
\[
 H=\begin{pmatrix}
  3A&\bar\pi\,\sigma B&\sigma^2 C\\
  \pi\,\sigma^2 B&C&\sigma A\\
  \sigma C&\sigma^2 A&B
 \end{pmatrix}.
\]
In fact its adjugate equals \(-q\bar q^{\,t}\) with
\(q=(\bar U,-W,-\pi V)^t\). The identities needed to check its entries
are proved directly below.

For \(T^3=u^3+v^3+w^3\) with \(\sigma T=\omega T\) and
\(u,v,w\) rational, set \(P_j=w+\omega^j(u+v-T)\) for \(j=1,2\).
Then
\[
 \begin{aligned}
 P_1P_2(u+v+w-T)&=3(u+v)(T-u)(T-v),\\
 NP_2&=3(u+v)(u+\omega w)(v+\omega w),\\
 NP_1&=3\omega^2(u+v)(u+\omega^2 w)(w+\omega v).
 \end{aligned}
\]
For the first, expand \(w^3+(u+v-T)^3\). For the other two, expand
\((w+\omega^j(u+v))^3-T^3\). Now (2) gives
\[
    U\sigma^2 C\, V=z+\omega^2(c-t),\qquad
    U\sigma B\, W=y+\omega(b-t).                                     \tag{5}
\]
Taking \(N\) in each equality proves the right hand column of (3).
Multiplying each by its conjugate and by \(s-t=ABC\) gives the left
hand column, after canceling \(NC(t-x)\) and \(NB(t-x)\) respectively.
Consequently
\[
      U\bar U=A^\#-BC,\qquad V\bar V=B^\#-AC,\qquad
      W\bar W=C^\#-3AB .                                              \tag{6}
\]
The remaining off-diagonal identity is
\[
                  \sigma A\,V\bar W=\omega^2 x+y+z-t .                \tag{7}
\]
Indeed multiply the first identity in (5) by the conjugate of the second
and by \(NA=a\). Expansion using \(t^3=x^3+y^3+z^3\) gives
\((t-x)(s-\omega^2t)(\omega^2 x+y+z-t)\). Cancel the two nonzero
factors. Equations (5)–(7) give the stated adjugate by taking minors.

For the last essentially different product in (4), use (2) to find
\[
\begin{aligned}
 (s-t)\bar U\,\sigma V\,\sigma^2 W
   &=\omega^2\big((t-x)(y+\omega z-\omega(\omega^2t-x)-(\omega t-x))
                   +\omega(y+z)(y+\omega^2 z)\big)\\
   &=(s-t)\omega(x+\omega^2 y+\omega z-t).
\end{aligned}
\]
Here the first equality follows by multiplying out
\(A\bar U(C\,\sigma V)(B\,\sigma^2 W)\).
For \(i=0\), the nine cases now follow from \(ABC=s-t\), (5), (7),
this last calculation and their conjugates and rotations. Applying
\(\sigma\) increments \(i,k,m,e\) simultaneously and proves (4).

## Integrality by Bézout

We must allow the two divisor factors in (2) to have common primes
with \(U\). There is no coprimality hypothesis on them.

First, both \(UV,UW\) belong to \(R\). Indeed (5) gives
\[
 UV=\sigma^2(AB)-C\sigma C/\pi,\qquad
 UW=\sigma(AC)-\pi B\sigma^2 B .
\]
The constant coefficient of \(C\) in the power basis is divisible by 3
since \(NC=3c\) and \(3\mid n\). Thus \(C=3q+\theta j\) with integral
\(q\) and \(j\in R\), and \(C\sigma C/\pi\in R\) by the definition
of the order. Also \(3cV,bW\in R\) on multiplying (2) by the norms
of its denominators.

Put \(D_j=(\bar U)^\#-jAU\). Conjugating (2) and using (6) gives
\[
 D_1 V=\omega^2\sigma C(B^\#-AC),\qquad
 D_{\omega^2}W=\sigma^2 B(C^\#-3AB).
\]
The common identity
\[
 3x^2=A^\# U^\# D_j+
                 U\big(j NA\, U^\#-A\bar U(t+2x)\big)                 \tag{8}
\]
comes from
\(A^\# U^\#(\bar U)^\#=(t-x)^\#=t^2+tx+x^2\).
Therefore \(3x^2 V,3x^2 W\in R\).

For \(v=V,h=c\), or \(v=W,h=b\), we have proved
\(Uv,3hv,3x^2v\in R\). The ideal \((x,h,U)\) is the unit ideal,
since \(NU=y+\omega z\), \(h=x+y\) or \(x+z\), and \(x,y,z\) are
primitive. From \(1=rx+qh+lU\) one gets
\(1=r^2x^2+(1+rx)(qh+lU)\), proving \(3v\in R\).
Finally \(x,y,z\) are all units with the same residue modulo three
by the hypothesis modulo nine on the level. Thus \(NU\) is invertible
modulo \(3R\), as \(1+\omega=-\omega^2\). So \((3,U)=R\), proving
\(v\in R\).

## Verification scope

The theorem ThreeCubesResearch.ICN.FullGrid.Row.grid in
[GridRows](Dec29ICNGridRows.lean) verifies the three arrays lie in a
specified subring and all 45 products hold, in a field with the stated
automorphisms. Its abstract hypotheses are Row and Row.Integral.
They include the displayed equations in (1), the level and nonvanishing
conditions, stability of the subring, a Bézout relation for \(x,y,z\),
invertibility of \(NU\) modulo three, and divisibility of \(C\sigma C\)
by \(\pi\) in that subring. The latter two sufficient mark checks are
in [GridOrder](Dec29ICNGridOrder.lean). The identification of the
specific number field and order, the elementary integer congruences,
the matrix interpretation, the geometric labels and the application
to prime denominators are on paper.

* [GridBase](Dec29ICNGridBase.lean) and [GridLift](Dec29ICNGridLift.lean)
  check (2), (3), (5) and the cubic calculations.
* [GridMinor](Dec29ICNGridMinor.lean) and [GridIntegral](Dec29ICNGridIntegral.lean)
  check (6)–(8) and the integral propagation using the Bézout argument.
* [GridCorners](Dec29ICNGridCorners.lean) and [GridPlanes](Dec29ICNGridPlanes.lean)
  check the mixed formulas and all index rotations.
