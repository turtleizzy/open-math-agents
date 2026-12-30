# Two linked cubic orders give a homogeneous quadric criterion

For every reduced noncube \(n\), the existence of three integer cubes
summing to \(n\) is equivalent to the following test. Choose one pair
of twists from an explicit finite set. In **27 integer coordinates**
solve **18 homogeneous quadratic equations** and prescribe **one
cubic coefficient**. No divisibility or nonvanishing condition on the
coordinates is needed. Even before prescribing that coefficient, every
point where it is nonzero decodes to an integral homogeneous solution.

The proof is formalized in Lean. Existence at every admissible level
remains open.

## Equations

Put \(K=\mathbb Z[\theta]\), \(L=\mathbb Z[\omega,\theta]\),
\(\theta^3=n\), \(\omega^2+\omega+1=0\).
Conjugation fixes \(\theta\) and exchanges \(\omega,\omega^2\).
The rotation \(\sigma\) fixes \(\omega\) and sends \(\theta\) to
\(\omega\theta\). Write
\[
 Q(B)=B\bar B,\qquad P^\#=(\sigma P)(\sigma^2 P),\qquad
 N P=P P^\#,\qquad \beta(y,z)=y+\omega z.
\]
For any chosen positive integer \(M\) take \(a\in\mathbb Z\) and
\(q\in\mathbb Z[\omega]\) subject to
\[
 C=2239488n^2,\quad 0<a\le C,\qquad
 0<b=Q(q)\le 34992(8|n|)^4(6aM)^6C,\quad
 \gcd(6aM,b)=1.
\]
One can simply use \(M=1\).

The unknowns are \(A,D,V\in K\) and \(B,E,H\in L\). Impose
\[
\begin{aligned}
 DV&=b^2(A^\#-aQ(B)),\\
 AV&=a^2(D^\#-bQ(E)),\\
 EH&=\omega q\big((\sigma A)^\#-\bar\omega a\,\sigma Q(B)\big),\\
 \bar q (\sigma A)H&=a^2\big(\bar q E^\#-\omega D\bar E\big).
\end{aligned}
\tag{1}
\]
The coefficient test is
\[
 w=[\theta](A Q(B))=a. \tag{2}
\]
See [Quad and mark](Dec30QCCoxQuad.lean) and
[Menu](Dec30QCCoxMenu.lean).

## Reading an integer solution

Assume only (1), \(w\ne 0\), \(ab\ne0\) and \(\gcd(6a,b)=1\).
Eliminating \(V,H\) by multiplication gives
\[
 u-P=v-T,\qquad u-\bar\omega\sigma P=\bar\omega\gamma-T,
\]
where
\[
\begin{aligned}
 P&=b^2 a A Q(B), & T&=a^2 b D Q(E),\\
 u&=b^2 N A,& v&=a^2 N D,&
 \gamma&=a^2 b\bar q\,N E .
\end{aligned}
\]
Comparing quadratic coefficients first gives
\(P_2=T_2=\omega P_2\), hence \(P_2=T_2=0\). Therefore with
\(d=b^2aw\) there are integers \(X,Y,Z\) satisfying
\[
 P=-X+d\theta,\quad T=-Y+d\theta,\quad
 u=Y+Z,\quad v=X+Z,\quad \gamma=X+\omega Z .
\]
Since \(N T=vQ(\gamma)\), one obtains
\(X^3+Y^3+Z^3=nd^3\).

In particular \(Y+Z\ne0\), since otherwise \(n\) would be a rational
cube and hence an integer cube. The identity
\(N P=u b^4a^3 Q(NB)\) now gives
\[
 b^4\mid Y^2-YZ+Z^2,\qquad b^2\mid Y+Z .
\]
The difference between four times the first quadratic form and the
square of the second linear form is \(3(Y-Z)^2\), so coprimality with
six gives \(b^2\mid Y,Z\). The formulas for \(P,T,\gamma\) give all
the other divisibilities. Hence \(k=a^2b^2\) divides \(X,Y,Z,d\).
Writing the quotients as \(x,y,z,m\) gives
\[
 w=am,\qquad x^3+y^3+z^3=nm^3,\qquad
 \begin{array}{ll}
 AQ(B)=a(m\theta-x),&DQ(E)=b(m\theta-y),\\
 NA=a^2(y+z),&ND=b^2(x+z),\quad NE=q\beta(x,z).
 \end{array}
\tag{3}
\]
In particular (2) sets \(m=1\). See
[view](Dec30QCCoxQuad.lean),
[View.read](Dec30QCCoxRead.lean),
[separate_norm](Dec30QCCoxSeparate.lean),
[Scaled.cleared](Dec30QCCoxScale.lean) and
[decode](Dec30QCCoxDecode.lean).

## Constructing the two columns

Start with a primitive representation and permute it to make
\(3\nmid x+z\). If three divided every pair sum it would divide all
three integers. The first four real equations in (3) with \(m=1\),
together with \(NE=q\beta(x,z)\), come from two evaluation lattices.

For the first, [short_lift](Dec26GridCriterion.lean) gives
\(A,B,p\) with \(NB=p\beta(y,z)\), \(a=Q(p)\le C\),
\(AQ(B)=a(\theta-x)\), and \(NA=a^2(y+z)\).
For the second, write \(\beta=\beta(x,z)\), \(r=6aM\). A short vector
\(P_0\) satisfies \(\beta\mid P_0(y)\),
\(NP_0=q_0\beta\), \(e=Q(q_0)\le C\).
The earlier [local selection](Dec30QCSolidStart.lean) gives a seed
\(J\) with \(\beta\mid J(y)\), \(NJ=q_1\beta\) and \(Q(q_1)\)
coprime to \(r\). By [index](Dec30QCSolidDivide.lean) there is an
integral \(U\) such that \(UP_0=eJ\).

Reduce the six coordinates of \(U\) to \(1,\ldots,er\) by taking
\(S=U+erV_0\), then let \(E=J+rV_0 P_0\). The polarization of
the norm on this lattice gives \(NE=q\beta\) with
\(q\equiv q_1\bmod r\), and \(eE=SP_0\) gives
\(e^5Q(q)=Q(NS)\). Applying the weighted norm bound with
\(|n|\le s^3\le8|n|\) and size parameter \(ser\) yields
\(Q(NS)\le34992(8|n|)^4(er)^6\). This proves the stated upper bound
and coprimality for \(b\). Now [lift_grid](Dec26GridLift.lean)
provides the matching \(D\). See
[bounded](Dec30QCCoxBound.lean) and
[avoid](Dec30QCCoxAvoid.lean).

## Integrality of both filling variables

The key to (1) is a general mixed-plane identity, proved over any
commutative domain in [fill](Dec30QCCoxFill.lean). Write
\(s=x+y+z,\ e_0=y+z,\ e_1=x+z\) and assume \(x^3+y^3+z^3=n\).
For cubic-order elements \(P,D,U,T\), suppose
\[
 NP=\lambda e_0,\quad ND=\mu e_1,\quad
 e_0\mid P(x),\quad e_1\mid D(y),\qquad
 PU=\lambda(s-\theta),\quad DT=\mu c(s-\theta)
\]
with \(e_0e_1\lambda\mu\ne0\). There is an integral \(V\) with
\(DV=\mu U\) and \(cPV=\lambda T\).

Indeed, with \(J=P^\#\), one has \(e_0 U=(s-\theta)J\). Evaluation at
\(y\) gives
\[
 e_0 U(y)= e_1\left((J_0-xJ_1)+(x+y)(J_1-xJ_2)
                      +e_0(x+y-z)J_2\right).
\]
The first two differences in the parentheses are multiples of
\(e_0\) by [divides_adjoint](Dec26GridCubic.lean) applied at \(x\).
Thus \(e_1\mid U(y)\) even if the two moduli have common factors.
Now \(UD^\#=e_1 V\) by [between](Dec30QCSolidDivide.lean).
Multiplying by \(D\) gives the first equation, and cancellation of
\(D\) gives the second.

Apply this first to the two real factors with
\(P=A,\lambda=a^2,\mu=b^2,c=1\). The needed evaluations are proved
by [eval_real](Dec30QCCoxGrid.lean). Apply it again over
\(\mathbb Z[\omega]\) to \((\bar\omega x,y,z)\) using
\(P=\sigma A\), the second factor \(E\),
\(\lambda=a^2,\mu=\omega q,c=\bar q\).
These give \(V,H\) as in (1), with the prescribed \(w=a\).
See [real_fill](Dec30QCCoxGrid.lean),
[eis_fill](Dec30QCCoxArms.lean) and
[encode](Dec30QCCoxMenu.lean).

## Scope and replay

A level is [reduced](Dec30QCSolidIff.lean) when it has no factorization
\(n=p^3r\) with \(p\) prime and \(r\) admissible modulo nine.
Every representation at such a level is primitive. The earlier
descent handles all other levels, and integer cubes are immediate.
The [pointwise and global equivalences](Dec30QCCoxIff.lean) use this
reduction. To solve the conjecture by this route it remains to prove
the existence of a point of (1) with (2) on every admissible reduced
noncube level.

Lean 4.33.1 checks the 14 modules imported by or including
`Dec30QCCoxIff`. External project imports are
`Dec26GridCriterion`, `Dec26GridLift`, `Dec30QCSolidDivide`,
`Dec30QCSolidFamily`, `Dec30QCSolidReserve` and `Dec30QCSolidIff`.
In `ThreeCubesResearch.QC.Cox`, the checked declarations
`menu_finite`, `encode`, `decode`, `represents`, `search_iff` and
`criterion` each report only `propext`, `Classical.choice` and
`Quot.sound`.
