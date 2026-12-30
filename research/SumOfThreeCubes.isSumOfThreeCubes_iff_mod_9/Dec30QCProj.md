# Twelve homogeneous quadrics suffice

For each [reduced](Dec30QCSolidIff.lean) signed noncube \(n\), the
three-cubes problem has the following equivalent formulation. Choose
twists from a finite set specified by the level. Solve **12 homogeneous
quadrics** in **21 integer coordinates** and set a single cubic
coefficient to the prescribed value. The coordinates need no additional
conditions.

This sharpens [the two-column criterion](Dec30QCCox.md). We discard
one six-coordinate factor and use an integral projection to keep three
of the final six scalar equations. The decoding theorem now includes
zero values of the cubic coefficient and arbitrary signed levels.

## Test

In \(K=\mathbb Z[\theta]\), \(L=\mathbb Z[\omega,\theta]\), with
\(\theta^3=n,\ \omega^2+\omega+1=0\), use
\(Q(E)=E\bar E,\ \sigma\theta=\omega\theta,\ \sigma\omega=\omega\),
\(P^\#=(\sigma P)(\sigma^2P)\) and \(NP=PP^\#\). The bar fixes
\(\theta\). For \(U\in L\), put
\[
       \sigma^2 U=G+(2+\omega)J,\qquad
       \mathcal P U=J+\theta G,\qquad G,J\in K .
\]
This integral projection satisfies
\(\mathcal P((\sigma A)U)=A\mathcal P U\) for \(A\in K\).

Fix any positive integer \(M\), for instance 1. Take
\(1\le c\le6|n|\) and a primitive Eisenstein twist \(q\) from
[Pool](Dec30QCSolidPool.lean) at level \(n\) and modulus \(30cM\).
Primitivity means that its two ordinary coordinates are coprime.
Require \(b=Q(q)\ne0\) and \(\gcd(30cM,b)=1\).
The set of allowed pairs \((c,q)\) is [finite](Dec30QCProjMenu.lean).

Use \(A,D,V\in K\), \(E,H\in L\), and impose the equations
\[
\begin{aligned}
 AV&=c(D^\#-bQ(E)),\\
 \bar q(\sigma A)H&=c(\bar q E^\#-\omega D\bar E),\\
 \mathcal P\big(b\bar q E H-b^2(\omega-1)(\sigma A)^\#\big)
   &=\mathcal P\big(\sigma(DV)\big).
\end{aligned}
\tag{1}
\]
There are \(3+6+3=12\) ordinary quadratic equations.
The remaining coefficient test is
\[
          w=[\theta]\big(DQ(E)\big)=b.                            \tag{2}
\]
See [the projection](Dec30QCProjMap.lean) and
[the equations](Dec30QCProjQuad.lean).

## Recovering all coordinates

For this direction let \(n\) be any signed level, assume (1), and
require only \(bc\ne0,\ \gcd(c,b)=1\) and primitivity of \(q\).
Set \(T=DQ(E),\ \gamma=\bar q NE=X+\omega Z,\ Y=-T_0\).
Multiply the projected equation by \(A\) and substitute the other two
equations. The resulting equality says
\[
 \mathcal P\left(bc\gamma-b^2(\omega-1)NA-cND+
                   bc(\sigma T-\omega T)\right)=0.
\]
The inverse rotation of the last parenthesis is
\[
    T-\omega\sigma^2 T=(1-\omega)T_0+(2+\omega)T_2\theta^2.
\]
Thus, writing the entire argument after inverse rotation as
\(G+(2+\omega)J\), the vector \(G\) is a scalar, while \(J\)
is a scalar plus a multiple of \(\theta^2\). The projection forces
both to vanish. Equivalently
\[
 T_2=0,\qquad b NA=c(Y+Z),\qquad ND=b(X+Z).
\]
Taking norms of \(T\) gives
\(X^3+Y^3+Z^3=nw^3\). These deductions are
[checked coefficientwise](Dec30QCProjOutput.lean).

For a real integer \(u\), the condition \(\bar q\mid c u\) forces
\(b\mid u\) by multiplying by \(q\) and using both coprimalities.
Multiplication of the second equation of (1) by \(E\) shows
\(\bar q\mid cT\). Consequently \(b\mid Y,w\), and the formula for
\(NA\) forces \(b\mid Z\). Finally \(\bar q\mid\gamma\) gives
\(b\mid X\). The [full decoder](Dec30QCProjClear.lean) yields
\(X=bx,\ Y=by,\ Z=bz,\ w=bd\), with
\[
       x^3+y^3+z^3=nd^3,\quad
       NA=c(y+z),\quad ND=b^2(x+z),\quad
       NE=q(x+\omega z),\quad DQ(E)=b(d\theta-y).
\]
In particular (2) gives the required integral solution.

## Lifting and the primitive twist

Take a primitive representation, permuting it so \(3\nmid x+z\).
For the first factor use the [short norm lift](Dec27TriShort.lean)
on \(y+z\) and evaluation at \(x\). It gives \(A\) with
\(NA=c(y+z)\), \(y+z\mid A(x)\). An integral \(B\in K\) satisfies
\(AB=c(\theta-x)\) by [adjugate division](Dec30QCProjFactor.lean).
For the other factor use the [avoiding line](Dec30QCSolidPool.lean)
on \(\beta=x+\omega z\), at modulus \(30cM\).
Its base gives \(E,q\) with \(NE=q\beta\) and \(\beta\mid E(y)\).

Here is why the chosen twist is primitive. Each point on the line
has the form \(E+iR\) with \(\beta\mid R(y)\), and
\(N(E+iR)=q_i\beta\), \(q_0=q\).
If a rational prime \(p\) divided \(q\), then \(p^2\mid Q(q)\).
[Norm polarization](Dec30QCSolidPerturb.lean) gives \(q_p\equiv q\bmod p\),
hence also \(p^2\mid Q(q_p)\), contrary to the collision exclusion.
See [primitive](Dec30QCProjPrime.lean). The ordinary
[column lift](Dec26GridLift.lean) gives \(D\) with
\(DQ(E)=b(\theta-y),\ ND=b^2(x+z)\).

Now [fill_both](Dec30QCProjFill.lean) applies the
[mixed-plane lemma](Dec30QCCoxFill.lean) twice. The new
integral factors satisfy the first two equations of (1) and
\[
 DV=b^2(A^\#-B),\qquad
 EH=\omega q\big((\sigma A)^\#-\bar\omega\sigma B\big).
\]
These imply the third equation even before projection. The row identity
for \(D\) gives (2).

## Scope and verification

[encode and menu_finite](Dec30QCProjMenu.lean) cover all primitive
representations with the indicated ordering. The
[pointwise and global equivalences](Dec30QCProjIff.lean) use reduction
by admissible cube factors. The remaining assertion is existence
of a point satisfying both (1) and (2) on every admissible reduced
noncube level.

All nine `Dec30QCProj*.lean` modules are imported by or included in
`Dec30QCProjIff`. External project imports are `Dec27TriShort`,
`Dec30QCCoxRead`, `Dec30QCSolidPath`, `Dec30QCSolidPerturb`,
`Dec30QCSolidFinite` and `Dec30QCSolidIff`.
In namespace `ThreeCubesResearch.QC.Proj`, Lean 4.33.1 reports
only `propext`, `Classical.choice` and `Quot.sound` for
`encode`, `decode`, `menu_finite`, `represents`, `search_iff`
and `criterion`.
