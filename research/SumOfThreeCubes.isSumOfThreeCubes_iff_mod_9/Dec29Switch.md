# When a rational center has to be integral

Let \(F(X)=X_0^3+X_1^3+X_2^3\), \(J(X)=(X_i^2)_i\), and use the maximum norm. For an integer \(n\), suppose that a family \(T(q)\in\mathbb Z^3\) at all positive integers satisfies
\[
 q\mid r\Longrightarrow T(r)\equiv T(q)\pmod q,\qquad
 F(T(q))\equiv n\pmod {q^2}.
\]
A center consists of \(A\in\mathbb Z^3\), \(D\in\mathbb Z\setminus\{0\}\) and \(E\ge1\) with \(DT(q)\equiv A\pmod q\) for every \(q=1+Er,\ r\ge0\). In particular \(F(A)=nD^3\) by [agreement on the progression](Dec29RootBarrierLevel.lean).

**Theorem.** If \(n\) is a noncube, the family has a center and
\[
 \|T(q)\|^b\le C q^{a+b}\quad(q\text{ sufficiently large}),\qquad
 a,b\in\mathbb N,\quad 500a<193b ,
\]
then \(D\mid A_i\) for all three coordinates. Thus \(A/D\) is an integer solution. At a cube the implication to existence of an integer solution holds without any hypotheses on the family.

[Integral](Dec29SwitchIntegral.lean) proves the assertion. The excess exponent \(a/b\) can approach \(193/500\) from below. This is a finite version of [the eleven-direction argument](Dec29ICNCenter.md). Its entire proof is in Lean, including the choice of scales and the change of direction across consecutive prime powers. The slightly larger irrational cutoff in that note uses a limiting argument on paper.

Write \(P_n(a,b)\) for existence of such a centered family with the displayed growth bound, leaving the choice of \(a,b\) unrestricted. The [upper bound](Dec29RootBarrierTarget.lean) proves \(P_n(1,2)\) for exactly the admissible signed integers. [Target](Dec29SwitchTarget.lean) checks, against the upstream proposition, that the full conjecture is equivalent to
\[
 \forall n\in\mathbb Z,\quad
 P_n(1,2)\Longrightarrow
 \exists a,b\in\mathbb N,\quad 500a<193b\ \land\ P_n(a,b).
\]
The family and its center may change. The uniform existence of these smaller representatives remains open.

## The discrepancy

[The logarithmic window](Dec29SwitchGrowth.lean) and [the loss calculation](Dec29SwitchLoss.lean) give [the following vanishing](Dec29SwitchPinned.lean). For each fixed \(Z\ge0\), at every sufficiently large \(q\),
\[
 v\equiv tJ(T(q))\pmod q,\quad \|v\|^{500}\le Zq^{307}
 \quad\Longrightarrow\quad v\cdot(DT(q)-A)=0.
\]
Indeed, a nonzero discrepancy yields \(q^2\le18\|v\|\|T(qr)\|\) for some \(r=O(\log q)\) by [the multiple argument](Dec29SevenMultiple.lean). The displayed growth hypothesis makes that impossible eventually.

Suppose that a prime \(p\mid D\) misses some \(A_i\). Rotate that coordinate to position zero and replace \(E\) by \(Ep\). From here on \(p\mid E\). For each sufficiently large power \(B\) of \(p\), put \(W=T((1+EB)B)\). Taking \(v=BJ(A)\) gives
\[
 (A-DW)\cdot J(A)=0
\]
by [Plane](Dec29SwitchPlane.lean). Put \(C_0=F(A)(F(A)-A_1^3)(F(A)-A_2^3)\ne0\). This is nonzero since a rational cube root of an integer is integral. Write \(R_i=A_0^2W_i^2-W_0^2 A_i^2\).

[Projection](Dec29SwitchProject.lean) attaches to each pair \((m,j)\) in the lattice \(B\mid mR_2-jR_1\) a **mark** \(z\), meaning that for some \(t\)
\[
           (C_0m,C_0j,z)\equiv t(R_1,R_2,W_0^2)\pmod B.
\]
Indeed the annihilator of \(\alpha=A_0^2(A-DW)\cdot J(W)\) modulo \(B\) annihilates \(C_0\) by [elimination](Dec29RootBarrierSlope.lean). Thus \(C_0\) is a multiple of \(\alpha\) modulo \(B\). Use the lattice congruence and \(\alpha=(A_1-DW_1)R_1+(A_2-DW_2)R_2\). Marks add under integral linear combinations.

For \(X=(p^h)^E,\ B=X^{592510}\), fix a constant \(K\ge1\). [Avoid](Dec29SwitchAvoid.lean) proves that for all large \(h\) the following data are impossible for a nonzero marked pair.
\[
\begin{gathered}
 g,G>0,\quad g\mid G,\quad (g,E)=1,\quad g\ge X^d,\quad k\equiv Gz\bmod B,\\
 \max(G|m|,G|j|,|k|)\le KX^u,\qquad
 u<592510,\quad 500u\le307(d+592510),\qquad d,u\in\mathbb N .
\end{gathered}
\]
The test vector \(kJ(A)+G(0,C_0m,C_0j)\) is parallel to \(J(T(gB))\) modulo \(gB\), using [agreement at \(g\)](Dec29SwitchPrime.lean). The [power estimates](Dec29SwitchPrice.lean) force zero discrepancy. Yet zero discrepancy would imply \(B\mid Gt C_0\) by elimination, hence \(B\mid G C_0^2 m,G C_0^2 j\), impossible by [size](Dec29SwitchLift.lean). These assertions are uniform once \(K\) is fixed.

## Eleven slopes

Consider a nonzero marked pair of size at most \(C_1 X^{296255}\), where \(C_1\) is fixed. Choose \(K\) large enough in terms of \(C_1,E\). [Small](Dec29SwitchSmall.lean) proves that its mark always has a positive multiplier \(G\) with
\[
 G\le X^{121266},\qquad
 (g,E)=1,\ g\mid G\Longrightarrow g\le X^{87490},\qquad
 k\equiv Gz\bmod B,\quad |k|\le X^{417521}.
\]
The [Dirichlet split](Dec29RootBarrierSplit.lean) uses the cutoff \(X^{174990}\) and a second scale \(X^{121265}\). Its large alternative supplies \(G=g=1+Er\) with \(X^{174990}\le r\le2X^{174990}\). This violates the preceding test at \((u,d)=(471245,174990)\). The other alternative gives \(G\le EX^{121265}\) and \(|k|\le X^{417520}\). A large coprime divisor would violate the test at \((417520,87490)\).

If two short pairs have marks \(S,T\), apply this to their sums with coefficients \(1,i\) for all \(0\le i<J_0\), where
\[
 L_0=121266E,\qquad J_0=10(L_0+1)^{E+1}+1 .
\]
Independence would ensure all pairs are nonzero. The size constant absorbs \(J_0\). [Combine](Dec29SwitchCombine.lean) gives a nonzero coefficient pair \(v,w\) and \(k\) with
\[
 |v|,|w|\le X^{67546},\qquad k\equiv vS+wT\bmod B,\qquad |k|<X^{363801}.
\]
Here are the main steps of that finite argument.

* [Group the multipliers](Dec29SwitchBins.lean) using powers of \(Y=p^h\) at primes of \(E\) and the size interval for \(G\). Eleven distinct indices have \(G_i=D_0 g_i\) for one \(D_0\), with \(g_i\le X^{87491}\) and \(R\le G_i\le RY\) for a common \(R\).
* [The determinant](Dec29SwitchAffine.lean) is divisible by \(B\) and has absolute value at most \(6J_0 X^{2\cdot87491+417521}<B\). Therefore \(k_i/G_i\) is affine in the chosen index \(i\).
* [Primitive reduction](Dec29SwitchPrimitive.lean) writes this affine expression as \(S+Ti+B(a'+b'i)/D'\) with \(D'>0\). Its eleven values give \((D')^{10}\le (RY)^{11}(J_0!)^{10}\). For \(X\ge J_0!\), [the bounds](Dec29SwitchBounds.lean) give \(D'\le X^{133395}\) and \(|D'S+Ba'|,|D'T+Bb'|\le X^{429700}\).
* [A box count](Dec29SwitchExtract.lean) with modulus \(D'\) now yields \(v,w,k\).

The resulting pair violates the test at \((u,d)=(363801,0)\) with \(g=G=1\). Indeed \(296255+67546=363801\) and \(500\cdot363801<307\cdot592510\). Thus [all directions](Dec29SwitchExclude.lean) of size at most any fixed multiple of \(\sqrt B\) are parallel for large \(h\). Also [ordinary Dirichlet approximation](Dec29SwitchTiny.lean) rules out every nonzero pair of size at most \(X^{67546}\).

## A change of direction

[Grid](Dec29SwitchGrid.lean) produces a nonzero lattice point of size at most \(\sqrt B\) at each \(h\). The point for \(h+1\) reduces to a lattice point for \(h\) by compatibility. The ratio of the square-root scales is constant. Hence all sufficiently late points are parallel to one fixed nonzero integer pair \(P\).

For large \(h\), the point for \(2h\) belongs to the lattice at \(B^2\) and has norm at most \(B\). Multiplying the lattice expression for \(P\) by either coordinate of this point gives a multiple of \(B^2\). Choose a nonzero coordinate. Its gcd with \(B^2\) divides \(B\), since \(B\) is a prime power. [Cancellation](Dec29SwitchHalve.lean) and [compatibility](Dec29SwitchDrop.lean) imply that \(P\) belongs to the lattice for \(h\). This contradicts the exclusion of very small points by [Chain](Dec29SwitchChain.lean) and [Tower](Dec29SwitchTower.lean).

Consequently each prime of \(D\) divides every numerator coordinate. [Division](Dec29RootBarrierCommon.lean) preserves a progression after enlarging its step. Induction on \(|D|\) finishes the proof.
