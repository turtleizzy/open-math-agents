# One fixed size allowance with a different sequence of moduli

Put \(F(X)=\sum_{i=1}^3 X_i^3,\ [U,X]=\sum_i U_i X_i^2\) and use
the maximum norm. In [Stride](Dec29Stride.md) every prime received
a positive long-run share of the precision, with shares tending to
zero. There the recovery bound was \(Q_j 2^{o(j)}\).
Here we give individual primes long intervals in turn. This gives a
recovery theorem with **one fixed positive exponent**.

## Explicit statement

Set \(R_0=1\). For \(j\ge2\) put
\(t_j=1+v_2(\lfloor\log_2 j\rfloor)\), and take \(t_0=t_1=1\).
Define
\[
 R_{j+1}=\begin{cases}
       R_jt_j & R_jt_j\le 2^{j+1},\\
       R_j &\text{otherwise},
       \end{cases}
 \qquad q_j=2^j R_j.
\]
For every signed integer \(n\) the following are equivalent.

* \(n\) is the sum of three integer cubes.
* There exists one sequence \(T_j\in\mathbb Z^3\) with
  \(T_{j+1}\equiv T_j\bmod q_j\) for all \(j\), and eventually
  \[
   q_j^2\mid F(T_j)-n,\qquad
             \|T_j\|\le q_j 2^{\lfloor j/10^{13}\rfloor}.              \tag{1}
  \]

This is [criterion](Dec29BlockCriterion.lean) in the Lean namespace
ThreeCubesResearch.Block. A solution gives a constant sequence.
The new implication is the recovery of an integral solution.

The [construction for each fixed exponent](Dec29Splice.md) uses
different moduli. In particular, if its first denominator is \(D\)
and \(p\mid D\), the part of the new \(q_j\) supported on primes of
\(D\) is at least \(2^{j/4}\) for arbitrarily large \(j\), however
large \(p\) is. The two results do not prove the conjecture.

## A general sufficient condition

Consider integer steps \(v_j\) and nonzero integer moduli \(q_j\)
with \(T_{j+1}=T_j+q_j v_j\). Assume eventually
\[
 \begin{gathered}
  2^j\mid q_j,\quad q_j\mid q_{j+1},\quad q_j^2\mid F(T_j)-n,\qquad
  \|T_j\|\le2^{4j},\quad \|v_j\|\le2^{\lfloor j/10^{12}\rfloor}.
 \end{gathered}
\]
For each prime \(p\) suppose there are arbitrarily late \(j\) with
\[
                  p^h\mid q_j,\qquad p^h\ge2^{j/4}                   \tag{2}
\]
for some \(h\). Then \(n\) is a sum of three cubes.
[Accurate.recover](Dec29BlockRecover.lean)

For the explicit moduli, \(2^j\le q_j\le4^j\) and the ratios are
at most \(2(j+1)\). Thus (1) gives the step bound for large \(j\).
To check (2), choose arbitrarily large \(r=(2m+1)2^{p-1}\)
and write \(k=2^r\). On \([k,2k)\) we have \(t_i=p\).
During the first \(u\) steps of this interval,
\(R_{k+u}=R_k p^{h_u}\) with \(2^u\le p^{h_u+1}\).
Indeed when the multiplier is used, \(p\ge2\) gives the next bound.
When it is skipped, one has \(R_k p^{h_u+1}>2^{k+u+1}\)
and \(R_k\le2^k\). At \(u=k\) this yields (2) with \(j=2k\).
[Moduli](Dec29BlockModulus.lean) · [Prime powers](Dec29BlockPrime.lean) ·
[Size](Dec29BlockThin.lean)

## The dyadic center and a short interval

Suppose no integer solution exists. The dyadic part of the
[earlier argument](Dec29Stride.md) applies. It puts all sufficiently
late steps in a rational plane through zero and gives a rational
dyadic limit \(A/D\), with \(A\in\mathbb Z^3,\ 0\ne D\in\mathbb Z\).
Write \(W_j=A-DT_j\). For some fixed \(I\) and all \(j\ge I\),
\[
            F(A)=nD^3,\qquad [W_j,A]=0,\qquad 2^{j-I}\mid W_j .       \tag{3}
\]
The middle identity follows because every sufficiently late step
annihilates the squared coordinates of the dyadic limit.
[Rational coordinates](Dec29BlockRational.lean) · [Center](Dec29BlockCenter.lean)

Fix a sufficiently large \(j\) and use the interval \([j,32j)\).
At least one step is nonzero, by the inactive interval bound from
[Stride](Dec29StridePath.lean). Write \(M=p^h\) as in (2).
Taylor expansion at successive levels and reduction back to \(T_j\)
give, for every \(i\ge j\),
\[
                           M\mid3[v_i,T_j].                         \tag{4}
\]
Indeed \(q_i^2\) divides both errors at indices \(i,i+1\).
Divide their difference by \(q_i\), then use \(M\mid q_j\mid q_i\)
and \(T_i\equiv T_j\bmod M\). [Taylor calculation](Dec29BlockAccurate.lean)

The displacement \(W_j\) is in the rational span of the steps in
this interval. For any \(a,b\) of size at most \(2^j\) with
\(\det(a,b,v_i)=0\) throughout this interval, we have
\[
              \det(a,b,W_j)=\det(a,b,W_{32j}) .
\]
The right side is divisible by \(2^{24j}\) by (3), while the left
side has absolute value at most \(2^{18j+3}\), using
\(\|W_j\|\le2^{6j}\) for large \(j\). Thus it vanishes. Use two
independent steps if there are any, since the steps are coplanar.
Otherwise take a nonzero step and each coordinate vector in turn.

In dimension two choose a nonzero two by two minor of the two
steps, and in dimension one a nonzero coordinate of the step.
Multiplication by that integer puts \(W_j\) in the integer span
of the chosen steps. Multiplying also by three, (4) gives
\[
     M\mid l [W_j,T_j],\qquad 0<|l|\le2^{\lfloor j/100\rfloor} .     \tag{5}
\]
This uses the step bounds up to \(32j\).
[Local span](Dec29BlockWindow.lean) · [Contact](Dec29BlockContact.lean)

## Removing a prime from the denominator

For \(W=W_j\) one has
\[
 [A,W]=D^2[W,T_j]+D^3(F(T_j)-n),\qquad
 F(W)=3D^2[W,T_j]+2D^3(F(T_j)-n)
\]
by (3). Thus \(l[W,A],l[A,W],lF(W)\) all vanish modulo \(M\).
Write \(A=(a,b,c), W=(x,y,z), N=F(A)\), and put
\(g=[W,A], u=[A,W], f=F(W)\). The identities
\[
 \begin{aligned}
 Nxyz &=(ayz+bxz+cxy)g-(abz+acy+bcx)u+abc f,\\
 (b^3+c^3)yz &=(bz+cy)g-bc u+x(abc x-a^2(bz+cy))
 \end{aligned}
\]
imply successively
\[
 lNxyz\equiv0,\qquad lN(b^3+c^3)(yz)^2\equiv0 \pmod M .
\]
For the second congruence multiply the second identity by \(lNyz\).
Rotate the coordinates and use \(lf\equiv0\) to conclude
\[
             M\mid lN(c^3+a^3)(a^3+b^3)x^5.                         \tag{6}
\]
This argument uses no division in the residue ring.
[Moments](Dec29BlockMoments.lean) · [Elimination](Dec29BlockEliminate.lean)

The multiplier \(C=N(c^3+a^3)(a^3+b^3)\) is fixed and nonzero.
A vanishing pair sum of cubes would make \(n\) a rational cube
and hence an integer cube. Fix any \(p^s\mid D\). Take \(j\)
sufficiently large in (2) that \(|lC|p^{5s}<p^h\), possible by
(5). Equation (6) gives \(p^{5s}\mid x^5\), hence \(p^s\mid x\)
and \(p^s\mid a\). Rotation gives the other two coordinates.
This works for every prime power of \(D\), so \(D\mid A\)
coordinatewise, a contradiction.
[Nonvanishing](Dec29BlockCoefficient.lean) · [Cancellation](Dec29BlockCancel.lean) ·
[Conclusion](Dec29BlockRecover.lean)
