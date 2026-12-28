# Exact norm points at every power of the direction modulus can miss the target

The [Pell criterion](Dec28GRCriterion.md) uses
$$
 u^2-3aRv^2=1,\qquad Rg^2-3ad^2=4M,\qquad 2\mid d-3ag,\qquad
 3av\mid g^2-1.
$$
In a fixed direction, replacing the last condition by arbitrarily
high powers of $3a$ can fail even when both equations hold over the
integers.

Set
$$
 m=734869997465554279103941405,\quad M=3m,\quad
 a=m,\quad Y=4m,\quad R=4Y^3-a^3=255m^3,\quad N=3m .
$$
Here $M\equiv3\bmod9$ and $3aR>4M^2$.
For every $k\ge0$ and every positive integer $q$ there are
$u>v>\max(1,k)$ and $g,d>k$ solving both equations and the parity
condition with
$$
                  qN^k\mid v,\qquad 243N^k\mid g-1.
$$
The first inequality $u>v$ also follows directly from the Pell equation.
Yet the full condition $3av\mid g^2-1$ never holds with $u,v>1$
and those equations and parity. Indeed reduction would give $g=1$
and $d^2=85m^2-4\equiv2\bmod11$, impossible.

This rules out the weakened criterion in this particular direction.
It gives no obstruction in other directions for $M$, and makes no
assertion that $g-1$ can be made divisible by $q$.

## Global lifting

Divide the second equation by $3m$, then put $d=9e$.
For $B=N^k$ write $C=81N^2 B^2$. Maintain positive integers
$u_0,b,g,e$, with $u_0,g>1$, satisfying
$$
\begin{aligned}
 u_0^2-85Cb^2 &=1,& C&\mid u_0-1,& \gcd(b,N)&=1,\\
 85m^2g^2-81e^2&=4,& 243B&\mid g-1,& \gcd(e,N)&=1.
\end{aligned}
$$
The auxiliary unit at this stage serves to lift the second equation.
For a positive power
$$
            U+V\sqrt{85C}=(u_0+b\sqrt{85C})^j
$$
one has $U\equiv1,\ V\equiv jb\bmod C$. Choose $j>0$ solving
$$
           (g-1)/(243B)+jbe\equiv0\bmod N.
$$
Use
$$
 G=Ug+243BVe,\qquad E=Ue+255m^2BVg.
$$
The norm holds exactly, $G>g$, $243NB\mid G-1$ and $E\equiv e\bmod N$.
Independently take the power $j=N$. This gives $V=Nb'$ with
$b'\equiv b\bmod N$, and $CN^2\mid U-1$ since $N$ is odd, $C\mid U-1$
and $(U-1)(U+1)=85CN^2(b')^2$. These two steps advance $B$ to $NB$.

The first equation with $qN^k\mid v$ now follows separately by Pell's
theorem since $3aR$ is nonsquare modulo eleven. The second equation
gives parity modulo two.

## Initial values

For orientation, let $\alpha=(9+\sqrt{85})/2$ and write
$\alpha^j=(D_j+H_j\sqrt{85})/2$. For odd $j$ the norm is $-1$.
The constants were obtained at
$$
 g=H_7=564733,\qquad m=H_{35}/H_7,\qquad
 e=D_{35}/9=425128907363831705456060745428279 .
$$
Take $B=1$ and $u_0+27mb\sqrt{85}=\alpha^{420}$.
These recipes explain the constants. Lean checks the actual initial
integers by kernel computation.

## Verification

[Dec28GRLift.lean](Dec28GRLift.lean) proves the induction with variable
$m$. [Dec28GRMiss.lean](Dec28GRMiss.lean) verifies the chosen initial
values, the directional hypotheses, GRMiss.lift_points and GRMiss.failure.
Their axiom checks use only propext, Classical.choice and Quot.sound.
