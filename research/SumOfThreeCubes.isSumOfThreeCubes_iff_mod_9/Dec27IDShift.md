# Integral motions on a cubic norm surface

Write $\theta^3=n$ for a noncube integer $n$, and $N$ for the norm on $\mathbb Z[\theta]$. The [cubic order definitions](Dec26GridCubic.lean) use coefficient order $A=r+s\theta+t\theta^2$. Consider integral rows
\[
              F(X)=x^3+y^3+z^3=nN(A).
\]
A rational source of denominator $d$ gives the row $A=d$ after clearing the denominator. Any row with $N(A)=1$ solves the desired equation, and $N(A)=-1$ works after negation.

## Infinitely many Pell directions

Suppose $x\ne0$ and $(y+z)F(X)>0$. For **any finite list of nonzero integers** $c$ and any threshold $H$ there exists an integral norm-one unit $V$ with the following properties. Write $B=A/V$ with coefficients $r',s',t'$. Then
\[
 D=(y+z)(nt'-x)>\max(0,H),\qquad D,\ cD\text{ are nonsquares for every listed }c.
\]
For every nonzero modulus $M$ one can find integers $h,u$ with $M\mid h,u$ and $|h|$ arbitrarily large such that
\[
 F(x+nh,y+u,z-u)=nN(A+h\theta^2 V).
\]
The same $V$ works for all $M$. Avoiding all products of previously chosen discriminants yields arbitrarily long lists independent in $\mathbb Q^\times/(\mathbb Q^\times)^2$. Here an integer which is a rational square is an integral square. For $3\parallel n$ and $N(A)\equiv1\bmod9$ a suitable cyclic order of $x,y,z$ always exists. The [Lean theorem](Dec27IDShiftMotion.lean) proves the finite-list assertion and this cyclic choice.

To see the Pell equation, divide $A$ by $V$ and temporarily drop primes from the coefficients. Set $S=y+z,\ Y=y-z,\ d=x-nt,\ D=-Sd,\ L=x^2-n^2t^2+nrs$. The move preserves the norm equation exactly when
\[
 S u(Y+u)=-nh(L+ndh).
\]
For $d\ne0$ this is
\[
 (L+2dnh)^2-D(Y+2u)^2=L^2-DY^2.
\]
When $D$ is positive nonsquare and $(L,Y)\ne(0,0)$, multiply $L+Y\sqrt D$ by Pell units congruent to one modulo $2dnM$ and choose the sign of the second coefficient to force large $|h|$. See [the step](Dec27IDShift.lean) and the [unbounded motion](Dec27IDShiftPell.lean), using the earlier large-solution theorem in CubicGapPell.

## Producing the discriminants

Take an integral unit $U$ of norm one with real embedding $\lambda=E(U)>1$ by [the cubic Pell construction](Dec27CubicPell.lean). For $V=U^{-k}$ put $B_k=AU^k$ and $D_k=S(n[B_k]_2-x)$. With $Q(B)$ the squared modulus of a complex embedding one has
\[
 (3[B]_2\theta^2-E(B))^2\le4Q(B),\qquad
 D_k-C\lambda^k\longrightarrow a,\quad C=S\theta E(A)/3>0,\quad a=-Sx\ne0.
\]
This follows from $Q(B_k)=Q(A)\lambda^{-k}$ and $SF>0$ in [the real-unit calculation](Dec27IDShiftUnit.lean) and [its limit](Dec27IDShiftRotate.lean).

For each fixed integer $j>0$ rationalizing the difference gives
\[
 \sqrt{D_kD_{k+2j}}-D_{k+j}\longrightarrow \frac{a(\lambda^j-1)^2}{2\lambda^j}.
\]
The limit cannot be an integer. Otherwise $\lambda^j$ satisfies a quadratic equation over $\mathbb Q$, impossible for a nontrivial norm-one unit of a cubic field with real value greater than one. The formal proof eliminates the coefficients of the quadratic directly. Thus $D_kD_{k+2j}$ is eventually a nonsquare. See [the general gap lemma](Dec27IDShiftGap.lean).

Write $L_k=x^2-n[B_k^\#]_1$, where $\#$ denotes the adjugate. For any stride $j>0$ four consecutive terms of $L_k$ in this progression cannot all vanish. In fact, with $W=U^{-j}$ the combination
\[
 L_{k+3j}-3W_0 L_{k+2j}+3(W^\#)_0 L_{k+j}-L_k
   =3((W^\#)_0-W_0)x^2
\]
has nonzero right side. The cancellation follows by the cubic characteristic equation of $W$. If the two traces were equal the characteristic equation would have the root one. See [the marker recurrence](Dec27IDShiftMarker.lean).

For $m$ forbidden squareclasses, including the trivial class, take a sufficiently late interval of $4(m+1)$ indices of one parity. All discriminants there exceed the threshold, and every pair has nonsquare product by the finitely many gap lemmas. Choose one index with nonzero marker in each consecutive block of four. At most $m$ selected indices can belong to the forbidden classes. This is [the finite avoidance argument](Dec27IDShiftClasses.lean).

## What still prevents descent

The [modular invariant](Dec27IDShift.lean) says that for $3\parallel n$ and $N(A)\equiv1\bmod9$, one integral step has $3\mid h,u$ and changes $N(A)$ by a multiple of $81$. There is also a [geometric obstruction](Dec27IDShiftLine.lean) to projective lines through rows with $3\nmid N(A)$ at such levels, by [a ternary descent](Dec27IDShiftFlat.lean).

A separate paper result bounds single-step success for scalar starts. For $dh\ne0$ and norm-one $V$,
\[
 |N(d+h\theta^2V)|\ \ge\ c_n\max\{|d|, |h|,e^{\mathrm h(\theta^2V)}\}^{\eta_n}
\]
with effectively computable positive constants depending only on $n$, where $\mathrm h$ denotes absolute logarithmic height. This is [Levesque and Waldschmidt, Theorem 2 and its norm version](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/HRIproceedingsLevesqueWaldschmidt2016.pdf#page=2), applied to $\alpha=\theta^2$. The field has just one real embedding and $\theta^2 V$ generates it since its norm $n^2$ is a noncube. The estimate is outside Lean.

There is no analogous obstruction from the additive span alone. For a nontrivial norm-one unit $\epsilon$ put $J=n(\epsilon_1^3-n\epsilon_2^3)$ and $\delta=3((\epsilon^\#)_0-\epsilon_0)$. With $M=J\delta\ne0$, whenever $d\equiv1\bmod M$ and $T\equiv0\bmod M$ there are four integral displacements $h_i$ with sum $T$ and
\[
 d+\theta^2(h_1+\epsilon h_2+\epsilon^\# h_3+\epsilon^2 h_4)=1.
\]
The [span theorem](Dec27IDShiftBasis.lean) establishes this norm-coordinate identity. Matching the $h_i$ with legal moves at their successive rows remains an open constraint. Neither the unbounded motions nor the span theorem proves that $N(A)=1$ is reached.

## The larger family of plane motions

Let $G(P)=F(X_P)-nN(A_P)$, $q_P(Q)=[s^2]G(P+sQ)/3$, and
$b_P(Q,R)=q_P(Q+R)-q_P(Q)-q_P(R)$. Suppose $3\parallel n$, $G(P)=0$ and $N(A_P)$ is a unit at three. If $Q,R$ are independent integral vectors on whose span $G$ vanishes identically, then
\[
 b_P(Q,R)^2-4q_P(Q)q_P(R)\ne 0.
\]
This rules out *all* parabolic sections obtained by making the cubic part vanish on the direction space. The earlier Pell motions are special cases of the residual conics. See [the formal statement and proof](Dec27IDShiftNoRadical.lean).

Here are details of the obstruction. Singularity would yield a primitive radical vector $Q$ in that plane with $q_P(Q)=b_P(Q,R)=0$. Each point of the plane has $3\mid [A]_0$ by [the line obstruction and plane change](Dec27IDShiftRadical.lean). Since the three coordinates of $X_P$ are congruent units mod three, reducing $G(Q)=0$ mod nine and $q_P(Q)=0$ mod three forces $X_Q=3(u,v,w)$. Then $[A_Q]_1$ is also a multiple of three and $[A_Q]_2$ is a unit. Dividing the equations by $27,9$ respectively now gives
\[
 u^3+v^3+w^3\ne0,\qquad u^2+v^2+w^2=0 \pmod3.
\]
Here and below inequalities between residues mean distinct residues. These divisions are proved [in the scaled-vector calculation](Dec27IDShiftScaled.lean).

Take a primitive second vector $R$ with $[A_R]_2=0$, and write $X_R=(a,b,c)$. The cube equation for $R$, the polar coefficient $q_Q(R)=0$ and the radical condition $b_P(Q,R)=0$ imply
\[
 a^3+b^3+c^3=ua^2+vb^2+wc^2=ua+vb+wc=0 \pmod3.
\]
Together the five conditions force $a=b=c=0\bmod3$, so $[A_R]_1$ is a multiple of three as well. This [contradicts primitivity](Dec27IDShiftClash.lean).
