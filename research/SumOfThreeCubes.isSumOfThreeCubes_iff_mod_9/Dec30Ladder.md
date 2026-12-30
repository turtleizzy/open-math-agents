# The exponent 7/5 for balanced slopes

Write \(F(U)=\sum_{i=0}^2 U_i^3\) and \(J(U)=(U_i^2)_i\).
A row of level \(n\) is an integer triple \(T(q)\) at each positive
modulus, with
\[
 q\mid r\Longrightarrow T(q)\equiv T(r)\pmod q,\qquad
 F(T(q))\equiv n\pmod {q^2}.
\]
A center \(A/D\), with \(D>0\), means that for some \(E>0\),
\(DT(q)\equiv A\bmod q\) on the progression \(q=1+Ej,\ j\ge0\).
This [forces](Dec29RootBarrierLevel.lean) \(F(A)=nD^3\).

**Theorem.** Let \(n\) be a noncube. Suppose \(a,b\) are natural
numbers, \(5a<2b\), and
\[
              \|T(q)\|_\infty^b\le C q^{a+b}
              \qquad(q\text{ sufficiently large}).
\]
If \(p\mid D\) and \(p\nmid A_0\), the balance condition below fails at
\(p\). We may cyclically rotate the coordinates first. Thus a reduced
center satisfying balance at each denominator prime has \(D=1\).

This is [proved in Lean](Dec30LadderMain.lean). The balance hypothesis
improves the [unconditional threshold](Dec29Switch.md) from \(1.386\)
to \(1.4\) in the stated class. The power savings can depend on the
row. The proof requires a strict inequality on the exponent.

## Balance

Fix \(t=10b,\ m=t^2,\ X=p^h,\ B=X^{4m}\). Put
\[
 R_i(W)=A_0^2 W_i^2-W_0^2 A_i^2,\qquad
 \Lambda_B=\{(x,y)\in\mathbb Z^2:
     xR_2(T(B))\equiv yR_1(T(B))\pmod B\}.
\]
[Balance](Dec30LadderBalanced.lean) means that for every sufficiently
large \(h\) two vectors \((x,y),(u,v)\in\Lambda_B\) satisfy
\[
        xv-yu=B,\qquad p\nmid x,\qquad
        \max(|x|,|y|,|u|,|v|)\le X^{2m+1}.
\]
This allows a factor \(B^{1/(4m)}\) over the square root scale.
The vectors need only span a sublattice of index \(B\) in \(\mathbb Z^2\).

[The target module](Dec30LadderTarget.lean) compares the result to
the exact upstream proposition with signed integer variables.
Every integer solution gives a constant row, \(D=1\), for which the
prime conditions are empty. Conversely a row satisfying the theorem
with a reduced balanced center gives an integer solution. Cubes are
handled directly. Thus the full conjecture is equivalent to replacing
each [known centered row at exponent \(3/2\)](Dec29RootBarrierTarget.lean)
by some balanced one below \(7/5\), with the row, center and exponent
all allowed to change. No such general construction is known here.

## Short lifts

Enlarge \(E\) to \(Ep\) if necessary. Use the lifted row at
\(W=T((1+EB)B)\) throughout one scale. By compatibility this leaves
\(\Lambda_B\) unchanged. Put
\[
       C_0=F(A)(F(A)-A_1^3)(F(A)-A_2^3)\ne0 .
\]
As in the earlier argument, at large \(B\) the
[tangent plane](Dec30LadderPin.lean) contains \(W\), and
[each pair](Dec29SwitchProject.lean) in \(\Lambda_B\) has a mark \(z\)
such that for some integer \(u_0\)
\[
             (C_0 x,C_0 y,z)\equiv
               u_0(R_1(W),R_2(W),W_0^2)\pmod B.
\]
The power comparison now uses \(5a<2b\). In particular a short
gradient multiple of size \(O(q^{(6b+1)/(10b)})\) has zero discrepancy.

Assume balance. Use the \(2t+1\) vectors
\((x,y)+p i(u,v)\), \(0\le i\le2t\), relabeling their coordinates
as \(x,y\). They are [primitive and distinct in direction](Dec30LadderFrame.lean).
The first coordinate of each is a unit at \(p\), and
\[
             X^{2m-2}\le H=\max(|x|,|y|)\ll X^{2m+1}
\]
for large \(X\), by the determinant against the second vector.
Let \(c=m-3t\). [Dirichlet approximation](Dec30LadderStamp.lean)
gives integers \(g>0,k\) at each of these vectors satisfying
\[
              k\equiv gz\pmod B,\quad g\le E X^c,\quad |k|\le X^{c+2m}.
\]
Indeed take the approximation length \(X^{m+3t}\). The competing
alternative would give a multiplier coprime to \(E\) of this order
and a lift with size \(O(X^{3m+3t+1})\). This violates the
[gradient test](Dec30LadderAvoid.lean) at the modulus enlarged by this
multiplier, by [the exponent inequalities](Dec30LadderScale.lean).

Choose \(v_0\) with \(v_0R_1(W)\equiv C_0\bmod B\) from any mark
with horizontal unit. Put \(r=v_0R_2(W)\), \(s=C_0v_0 W_0^2\).
The [two congruences](Dec30LadderTag.lean)
\[
               C_0y\equiv rx,\qquad C_0 k\equiv gsx\pmod B
\]
hold for every sample, including those taken at the next scale and
reduced to this modulus. This avoids canceling \(C_0\) modulo \(B\).

## Interpolation across powers

Write \(y'=C_0 y,\ k'=C_0 k\). For the combined samples at \(X,pX\),
use the two blocks of columns
\[
      g x^{t-i}(y')^i\quad(0\le i\le t),\qquad
      k'x^{t-1-i}(y')^i\quad(0\le i<t).
\]
[Translation](Dec30LadderRows.lean) from \(y'-rx,\ k'-gsx\)
back to \(y',k'\) is right multiplication by an integer matrix.
The translated columns have factors \(B^i\) and \(B^{i+1}\),
respectively. Thus [every maximal minor](Dec30LadderDiv.lean)
is divisible by \(B^{t(t+1)}\).
For large \(X\) the entries have absolute value at most
\(X^{2mt+m-t+3}\), using
\[
   |x|,|y'|\le X^{2m+2},\quad g\le X^{c+3},\quad
   |k'|\le X^{c+3+2m}
\]
at both scales. Since
\[
       (2t+1)(2mt+m-t+3)<4mt(t+1),
\]
the [determinant bound](Dec30LadderSize.lean) forces each minor to vanish.
Undo the fixed column factors involving \(C_0\) over the rationals.
[A common relation](Dec30LadderCurve.lean) for both scales has the form
\[
             gxP(y/x)+kQ(y/x)=0
\]
where \(P,Q\in\mathbb Q[T]\) have degree at most \(t\), and are not
both zero. Since \(gx\ne0\) at \(2t+1\) distinct directions, \(Q\ne0\).

The relation for the next two scales gives the same rational function
\(P/Q\). Indeed the [cross product](Dec30LadderMeet.lean) vanishes at all
\(2t+1\) shared directions and has degree at most \(2t\).
[By induction](Dec30LadderChain.lean) one fixed coprime pair \(P,Q\)
works for at least one sample at every sufficiently large scale.
We retain a sample where the unreduced local denominator is nonzero.

## Why the graph must be linear

For a coprime pair \(P,Q\), assume \(\deg P\ge2\) or \(\deg Q\ge1\).
We prove the [height bound](Dec30LadderHeight.lean)
\[
                  H^2\ll_{P,Q}\max(|k|,gH)
\]
at each primitive sample satisfying the relation. Choose polynomials
\(A,B_1,U,V\) such that
\[
 AP+B_1 Q=1,\qquad UP+VQ=T^{l+2},\qquad
 \deg A,\deg U\le l,\quad\deg B_1,\deg V\le l+1 .
\]
[Take](Dec30LadderBezout.lean) any Bézout identity for the first,
then divide \(T^{l+2}\) by whichever of \(P,Q\) satisfies its indicated
degree lower bound. Apply the first identity to the remainder. For large
\(l\) this gives the required degrees.

Put \(w=y/x\) and form the two rational numbers
\[
 x^l(gx B_1(w)-kA(w)),\qquad x^l(gx V(w)-kU(w)).
\]
After clearing a fixed denominator, both are
[integers of size](Dec30LadderValue.lean)
\(O(H^l\max(|k|,gH))\). Multiplication by \(Q(w)\) gives
\(x^l gx\) and \(x^l gx w^{l+2}\) before clearing denominators.
Thus the integers are a common nonzero integral multiple of
\((x^{l+2},y^{l+2})\) by [primitivity](Dec30LadderPrimitive.lean).
This proves the height bound.

But [the estimates on the samples](Dec30LadderSave.lean) give
\(\max(|k|,gH)=o(H^2)\). Consequently
\(\deg P\le1,\ \deg Q=0\). For some fixed integers \(L>0,U_0,V_0\)
we have [the linear law](Dec30LadderAffine.lean)
\[
                     Lk=g(U_0x+V_0y)
\]
at one sample at each sufficiently large scale.

## The final contradiction

Use the law at \(B^2\). Its \(g\) is positive and at most \(B\).
As \(B\) is a prime power, \(B^2\mid g(Lz-U_0x-V_0y)\)
gives \(B\mid Lz-U_0x-V_0y\).
Use the two congruences at \(B\) with multiplier one and scalar \(z\)
for that sample. Since \(x\) is a unit, we obtain
\[
                  Ls-C_0 U_0-V_0 r\equiv0\pmod B .
\]
Hence [at every lower sample](Dec30LadderPropagate.lean) we have
\(B\mid |C_0|(Lz-U_0x-V_0y)\). The new multiplier \(|C_0|L\)
is constant, and its lift \(|C_0|(U_0x+V_0y)\) has size
\(O(X^{2m+1})\). The [gradient test at \(B\)](Dec30LadderRefuse.lean)
excludes this.

The unresolved case for this method is a sequence of prime powers
without such short frames. The determinant for a single scale still
works when the input bounds hold there. The overlap argument needs
enough shared directions to continue across the gaps.
