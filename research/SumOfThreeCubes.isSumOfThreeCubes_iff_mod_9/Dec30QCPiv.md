# A family containing both the three-cube and nodal equations

Let \(n\) be a signed integer that is not a cube. For every integer \(k\)
put
\[
   Q(r,z)=r^2-rz+z^2,\qquad
   F_k(r,y,z)=r^3+y^3+z^3-3k(y+z)Q(r,z).
\]
There is one system of nine quadratic equations and three cubic equations
in twenty integer variables with the following properties.

* A single scalar in the last equation chooses the deformation \(k\).
  For **every** \(k\) the system is equivalent to an integer
  representation of \(n\) by \(F_k\) with \(r\ne0\).
* At \(k=0\) this is precisely the integer three-cube question. At
  \(k=1\) there are unbounded integer solutions using **one fixed pair of
  twists**. On these points the error in the last scalar equation at
  \(k=0\) has cube arbitrarily small relative to \(z^2\).
* On the \(k=1\) points that error is always nonzero. Their construction
  applies even to inadmissible levels. Passing to \(k=0\) on all
  admissible noncubes remains open.

The [previous projection](Dec30QCProj.md) used homogeneous equations
and reduced levels. The present equations are inhomogeneous and a
different coordinate is missing. All noncubes work directly.

## The system

Use \(K=\mathbb Z[\theta]\), \(L=\mathbb Z[\theta,\omega]\) with
\(\theta^3=n,\ \omega^2+\omega+1=0\), the rotation
\(\sigma\theta=\omega\theta,\ \sigma\omega=\omega\),
\(U^\#=(\sigma U)(\sigma^2U)\) and \(NU=UU^\#\).
For \(u=u_0+\omega u_1\in\mathbb Z[\omega]\), write
\(\rho(u)=u_0\) and \(Q(u)=u\bar u\). Thus
\(Q(r+\omega z)=Q(r,z)\). The projection \(\rho\) extracts an
integer coefficient.

Choose \(c\) and \(q\in\mathbb Z[\omega]\) with
\[
    1\le c\le6|n|,\qquad 0<Q(q)\le2239488 n^2.
\]
Put \(T=3\omega c q^2\), and use variables
\(A,B\in K,\ E,H\in L,\ r,z\in\mathbb Z\), with \(r\ne0\).
The [equations](Dec30QCPivBase.lean) are
\[
\begin{aligned}
 AB&=c(\theta-r),\\
 EH&=q\big(\omega(\sigma A)^\#-\sigma B\big),\\
 NE&=q(r+\omega z),\\
 D_k&=\rho(\bar T NH)-Q(T)c(1-k)r=0.
\end{aligned} \tag{1}
\]
There are no conditions on divisibility or primitivity.

## Integral decoding

Write \(s=NA,\ U=r+\omega z\). The first two equations give
\[
 (\sigma A)EH=q(cr+\omega s-\omega c\theta).
\]
Take the norm and cancel \(q\). Expanding and using \(NE=qU\) gives
\[
\begin{aligned}
 sU\big(NH-T V_k\big)&=q^2 R_k,\\
 V_k&=c(1-k)r+\omega\big(s-cz-kc(r-z)\big),\\
 R_k&=(cr)^3+(s-cz)^3+(cz)^3-3ksc^2Q(r,z)-c^3n .
\end{aligned}
\tag{2}
\]
After multiplication by \(\bar U\bar T\), the \(\rho\)-coefficient is
\[
             s Q(r,z) D_k=-3crQ(q)^2 R_k .                       \tag{3}
\]
Thus \(R_k=0\). See [the norm identity](Dec30QCPivNorm.lean)
and [the scalar identity](Dec30QCPivScalar.lean).

The rational number \(y=(s-cz)/c\) now satisfies
\[
         y^3=3kQ(r,z)y+n-r^3-z^3+3kzQ(r,z).
\]
It is integral by monicity, so \(s=c(y+z)\) and \(F_k(r,y,z)=n\).
Also \(s\ne0\), since otherwise \(r^3=n\). Hence (2) gives
\(NH=T V_k\), including its second ordinary coefficient.
See [integrality](Dec30QCPivClear.lean) and
[the full norm](Dec30QCPivIff.lean).

## The reverse direction at every integer deformation

Take \(F_k(r,y,z)=n\), \(r\ne0\). Both
\[
        y+z\mid n-r^3,\qquad Q(r,z)\mid n-y^3
\]
hold because the additional term contains both factors. Use the
[short real and Eisenstein vectors](Dec30QCPivLattice.lean) to get
\(A,B,E,c,q\) as above with
\[
 NA=c(y+z),\quad y+z\mid A(r),\quad
 U\mid E(y),\quad AB=c(\theta-r),\quad NE=qU .
\]

To fill the mixed equation, the [mixed-plane lemma](Dec30QCPivCross.lean)
allows any residual divisible by the product of both moduli. It works
over any domain. Explicitly, suppose
\[
 x^3+y^3+z^3-n=(y+z)(x+z)e,\qquad NP=l(y+z),\quad
 y+z\mid P(x),\qquad PZ=l(x+y+z-\theta).
\]
Let \(J=P^\#\) and write
\((\theta-x)J=(y+z)V\) by adjugate division. Evaluation at \(y\)
gives
\[
   Z(y)=(x+z)\big(V_1+(x+y)V_2+(x+y-z+e)J_2\big)
\]
provided \(l(y+z)\ne0\). Thus if also \(NF=m(x+z)\),
\(x+z\mid F(y)\), \(x+z\ne0\), a second adjugate division gives
an integral \(H\) with \(FH=m Z\).

Apply this at \(x=\bar\omega r,\ e=3k\omega\bar U,\ P=\sigma A,\)
\(Z=(\sigma A)^\#-\bar\omega\sigma B,\ F=E,\ m=\omega q\).
It gives the second equation of (1). Now \(R_k=0\) by hypothesis
and (3) gives \(D_k=0\). See [encode](Dec30QCPivLift.lean).
This argument permits common factors of \(y+z\) and \(U\).

## What is attained

Putting \(a=y+z,\ t=r-a\) gives
\[
               F_1(r,y,z)=t^3-a^3-3tay .
\]
Use the [integral recurrence](Dec29FXReciprocal.md) at \(a=-u\).
For every signed noncube one fixed pair \((c,q)\) gives, for every
\(L>0\), solutions of (1) at \(k=1\) satisfying
\[
\begin{gathered}
 NH=-\omega T c t,\quad
 (n,t)=(n,t-r)=1,\qquad
 L<\min(|t|,|r|),\quad |t|^4\le6|y|,\quad L |r|^3<z^2 .
\end{gathered}
\]
Here \(D_0=-cQ(T)r\). This proves the relative estimate stated above
by increasing \(L\). The same formula shows why the absolute error
grows along this construction. See [rows](Dec30QCPivRows.lean)
and [fixed](Dec30QCPivFixed.lean).

## Verification

All ten modules are included by `Dec30QCPivFixed`. Outside this
family the project imports are `Dec30QCProjFactor`, `Dec30QCCoxBase`,
`Dec26GridCriterion`, `Dec26GUProduct` and `Dec29FXRecSector`.
In namespace `ThreeCubesResearch.QC.Piv`, Lean 4.33.1 reports only
the standard axioms for `Factors.scalar`, `Packet.decode`, `encode`,
`Packet.full`, `ready_iff`, `pointwise`, `criterion` and `fixed`.
[The equivalences](Dec30QCPivIff.lean) include the global assertion
about levels admissible modulo nine. Only its reduction to the
\(k=0\) test is asserted.
