# Recurrent lower bounds for the shortest gradient observation

Let \(F(X)=\sum X_i^3\), \(J(X)=(X_i^2)_i\), and use the maximum norm.
A row is a sequence \(T(q)\in\mathbb Z^3\) for positive integers \(q\)
satisfying \(T(r)\equiv T(q)\pmod q\) if \(q\mid r\), and
\(F(T(q))\equiv n\pmod{q^2}\). Assume the critical height bound
\[
                  \|T(q)\|^3\le Cq^4
\]
for all sufficiently large \(q\), with arbitrary constant \(C\).
Fix a prime \(p\), write \(U_j=T(p^j)\), and consider the lattices
\[
 \Lambda_j=\{v\in\mathbb Z^3:\exists c\in\mathbb Z,\
                         v\equiv cJ(U_j)\pmod{p^j}\}.
\]
Use the following independence condition at \(p\). For every nonzero
\(L\in\mathbb Z^3\) there is a depth \(j\) with
\(p^j\nmid L\cdot J(U_j)\). This says the three squares of the
coordinates of the local limit are linearly independent over \(\mathbb Q\).

**Theorem.** If \(n\) has no representation by three signed integral
cubes, at every prime satisfying independence there are arbitrarily
large \(j\) for which
\[
               p^{2j}<j^{700000}\|v\|^3
               \qquad (0\ne v\in\Lambda_j).
\]
In particular, a row with the stated growth, independence at one prime,
and a nonzero vector reversing this strict inequality at every sufficiently
large depth at that prime gives an integral solution.

The two statements [infinitely and small_criterion](Dec30QCReturnInfinity.lean)
are proved in Lean, including the quantitative recurrence argument and
the algebraic separation estimate below. The bound is deliberately weak.
It does not force the shortest vector to have size comparable to
\(p^{2j/3}\) within a constant factor. The general existence of the rows
required by the criterion is open.

## Distant observations on the same line

Suppose for contradiction that \(n\) has no representation and that
for every sufficiently large \(j\) there is \(0\ne v_j\in\Lambda_j\)
with \(j^{700000}\|v_j\|^3\le p^{2j}\). Then \(n\) is a noncube.
Set \(K=10^{10}\). By the [strip rank theorem](Dec30QCPatch.md), for
all sufficiently large \(a\) any three of the observations
\[
                 v_j\cdot X=v_j\cdot U_j,\qquad a\le j\le K(a+1)
\]
have vanishing determinant of their normals and vanishing Cramer
numerators. Indeed \(K(a+1)\le a^2\), so \(p^j\le 2^{a^3}\)
for \(a\ge p\). Also \(v_j\cdot U_j=v_j\cdot U_{j+1}\) by the
[one-step comparison](Dec30QCReturnFreeze.lean).

For arbitrarily large \(a\) the vectors \(v_a,v_{Ka}\) are parallel.
Otherwise these pairs are always independent from some point on.
Their planes are equal at consecutive starting depths by the strip
rank theorem. A fixed nonzero integral normal \(L\) then annihilates
every sufficiently late \(v_j\). For a nonzero coordinate \(v_{j,i}\),
\[
         v_{j,i}(L\cdot J(U_j))\equiv J_i(U_j)(L\cdot v_j)
                         \equiv 0\pmod{p^j}.
\]
Since \(\|v_j\|\le p^{2j/3}\), this implies
\(p^{\lfloor j/3\rfloor}\mid L\cdot J(U_j)\), contradicting independence.
See [Run.echo](Dec30QCReturnEcho.lean).

Choose such \(a\), and take \(W\) primitive along \(v_a\). The same
cancellation shows that \(W\times J(U_j)\equiv0\pmod{p^j}\)
through at least \(j=10^6a\), using \(v_{Ka}\). Let \(b\) be the last
depth with this property. It exists by independence and compatibility.
Primitivity implies \(J(U_j)\) is a multiple of \(W\) modulo \(p^j\)
for \(j\le b\). Independence applied to individual coordinates and
pairwise differences ensures all \(W_i\) are nonzero and pairwise distinct.

For \(a\le j\le b\), the vector \(nW\) belongs to \(\Lambda_j\)
since \(nW\equiv(W\cdot U_j)J(U_j)\pmod{p^j}\).
The one-step comparison applies to \(nW\) through this interval
using the original shortness of \(v_a\), giving
\[
  W\cdot U_b=W\cdot U_a=t,\qquad nW\equiv tJ(U_b)\pmod{p^b},
  \qquad \|W\|\le p^a,\quad |t|\le p^{4a}.
\]
See [Core.slope](Dec30QCReturnCore.lean) and [Run.stop](Dec30QCReturnStop.lean).

## Two nearby rational points

[Recovery from the normal](Dec30QCReturnCenter.lean) yields a rational
point \(A/D\) of level \(n\) with
\[
 A\equiv DU_b\pmod{p^{b-240a}},\quad
 \max(\|A\|,|D|)\le p^{240a},\qquad W\cdot A=Dt,\qquad J(A)=kW,\quad k\mid n.
\]
In particular all \(A_i\ne0\). To reconstruct a coordinate \(u\) of
\(U_b\), let \(x\) be the corresponding entry of \(W\) and \(y,z\) the
other two. Put \(d=n^2t^3+(nx)^3-(ny)^3-(nz)^3\).
The [radical identity](Dec30QCReturnRadical.lean) gives
\[
             4nt^2(nx)d\,u\equiv
             d^2+4n^2t^3(nx)^3-4(ny)^3(nz)^3\pmod{p^b}.
\]
The factor \(d\) cannot vanish since this would force the small
nonzero \(2((nx)^3-(ny)^3)((nx)^3-(nz)^3)\) to vanish modulo \(p^b\).
Clearing all three denominators and reducing the common factors loses
at most \(240a\) digits. The high precision forces the level, gradient
and plane identities exactly. The divisor bound follows by primitivity
of \(W\) and reduction of the rational point.

Replace \(v_b\) by \(nW\), which satisfies the same size condition
because \(b\ge10^6a\) and \(b^{700000}\le p^b\) eventually. Put
\(u=v_{3b+3}\). It is independent of \(W\), since parallelism would
force \(W\) to track the gradient through depth \(b+1\). Thus
\[
     e=W\times u\ne0,\qquad p^b\mid e,\qquad
     \|e\|\le p^{2b+a+3}.
\]
In the interval \([b,Kb]\), take the last observation off the
terminal line spanned by \(v_{Kb}\), and call its index \(m-1\).
Then \(v_{m-1}\) and \(v_m\) are independent, with \(v_m\) parallel
to \(v_{Kb}\). The one-step comparison means \(U_m\) satisfies both
observations. The vanishing Cramer numerators put it on every
observation in this interval. In particular
\[
    W\cdot U_m=t,\qquad u\cdot U_m=u\cdot U_{3b+3},\qquad
    |u\cdot U_m|\le p^{10b},\qquad e\cdot v_m=0.
\]
See [Turn.charge](Dec30QCReturnCharge.lean) and
[Joint.ann](Dec30QCReturnJoint.lean).

A second rational point \(P/E\) of level \(n\) satisfies
\[
   p\nmid E,\qquad P\equiv EU_{b+1}\pmod{p^{b+1}},\qquad
   W\cdot P=Et,\qquad e\cdot J(P)=0.
\]
There are two cases, combined in [Bridge](Dec30QCReturnBridge.lean).

* When \(m\ge10^5b\), cancellation gives
  \(p^{\lfloor m/3\rfloor}\mid e\cdot J(U_m)\). Restrict the cubic to the
  line cut out by \(W,u\), clearing a nonzero coordinate of \(e\).
  Its leading coefficient \(F(e)\ne0\) by Fermat's theorem for cubes
  and the distinct entries of \(W\). The resulting cubic and its
  derivative vanish to high precision. For a polynomial
  \(Lx^3+Bx^2+Cx+D_0\) use the approximate multiple root
  \((9LD_0-BC)/(2(B^2-3LC))\), or \(-B/(3L)\) if this denominator
  vanishes. The small coefficients allow exact recovery by size.
  See [touch_late](Dec30QCReturnTouch.lean).
* When \(m\le10^5b\), a primitive normal \(N\) along \(v_m\)
  tracks the gradient through depth \(2000m\) by the terminal
  observation. Recover \(P/E\) by the same radical formula.
  Since \(J(P)=k'N\) with \(k'\mid n\), one has
  \(\|P\|^2\le |n|\|N\|\le p^{a+m}\).
  This bound and the level control the denominator well enough to
  promote \(W\cdot P\equiv Et\pmod{p^m}\) to equality.
  Also \(e\cdot N=0\). See [touch_early](Dec30QCReturnEarly.lean).

The points are distinct, since equality would force
\(W\times J(U_{b+1})\equiv0\pmod{p^{b+1}}\) using \(p\nmid E\).

## A fourth-degree height estimate

Write \(DP-EA=zv\) with \(v\) primitive. Then \(J(A)\cdot v=0\).
For any nonzero integral \(R\) perpendicular to both gradients,
and any \(L\ge\max(1000,\|A\|)\), [Chord.quartic](Dec30QCReturnQuartic.lean)
gives
\[
                          \|v\|^4\le L^{474}\|R\|.
\]
Here is the algebra behind the estimate. Set \(H=F(A)\),
\(f=F(v)\), \(c=A\cdot J(v)\). The chord identity \(zf=-3Ec\)
and orthogonality imply that
\[
           M_i=H(2f A_i v_i-3c v_i^2)+3c^2 A_i^2
\]
is perpendicular to \(R\) and to \(A\), hence parallel to
\(S=R\times A\ne0\). Thus a bounded combination of the quartics \(M_i\)
can be compared with the corresponding combination of \(S_i\).

In more detail, contracting by \(v\) gives \(-Hcf\). Further
[identities](Dec30QCReturnMoments.lean) give
\(2H^2 A_i f^2 v_i\) and \(3c^2(Hv_i^2-cA_i^2)\) as combinations of the
\(M_i\). Apply the quadratic
\((\sum X_i)^2-2\sum X_i^2\) to \(X_i=3c^2H(A_i^2v_i)^2\), for
which it vanishes, and then to \(Y_i=3c^3(A_i^3)^2\).
This places \(9c^6\Delta\) in the same ideal, where
\(\Delta=\prod_{\rm four\ signs}(\pm A_0^3\pm A_1^3\pm A_2^3)\)
uses the all-positive and three single-negative choices.
All factors are nonzero by Fermat's theorem for cubes.

The [fifth-degree identity](Dec30QCReturnFifth.lean) writes
\(H(H-A_j^3)(H-A_k^3)v_i^5\) as a combination of \(c,f\), for
\(\{i,j,k\}=\{0,1,2\}\). Its fixed factor is nonzero because \(n\)
is a noncube. Raising to the seventh power makes every term contain
\(c^6\) or \(f^2\). Multiply by \(v_i\) and clear all fixed factors.
This gives a common nonzero \(K_0\) for which \(K_0v_i^{36}\) is
a combination of \(M_j\) with coefficients homogeneous of degree
32 in \(v\). With \(l=S_r\) a maximal coordinate in absolute value
and \(d=M_r\), the [coefficient accounting](Dec30QCReturnPower.lean)
gives \(lK_0v_i^{36}=d y_i\) with
\(|y_i|\le\|S\|L^{472}\|v\|^{32}\). Primitivity gives \(d\mid lK_0\)
and \(d\ne0\). Evaluating at a maximal coordinate of \(v\) proves
the bound since \(\|S\|\le L^2\|R\|\).

Finally \(p^{b-240a}\mid z\), hence \(p^{b-240a}\mid3c\) since
\(p\nmid E\). The fifth-degree identity and chord identity exclude
\(c=0\). Consequently [separation](Dec30QCReturnSeparation.lean)
gives
\[
                 p^{2(b-240a)}\le L^{478}\|R\|.
\]
Taking \(R=e/p^b\) and \(L=p^{250a}\) contradicts \(b\ge10^6a\).
This is the [final inequality](Dec30QCReturnClash.lean).

## Verification

The 51 Lean modules prefixed Dec30QCReturn form one import chain
ending at Dec30QCReturnInfinity. Its other direct dependencies are
Dec30QCPatchRank, Dec30AxesReduce and Dec29FXPlaneRecover.
The checked declarations use only propext, Classical.choice and
Quot.sound. No assertion about removing the independence hypothesis
is needed for this theorem.
