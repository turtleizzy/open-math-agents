# Integral matrix approximation at every modulus

Write $F(x,y,z)=x^3+y^3+z^3$. Call $n$ admissible if it avoids $4$ and $5$ modulo nine. Use the [matrix space](Dec26GCMatrix.lean)
$$
 M(x,y,z)=\begin{pmatrix}
 0 &y&x-y+z\\
 -x-y+z&-y+z&-y-z\\
 -z&-x&y-z
 \end{pmatrix}.
$$
For an integral $3\times3$ matrix $U$ put $T_i(U)=\operatorname{tr}(U M(e_i))$. Write $E(n,t,U)$ for the system
$$
 \det U=n,\quad \operatorname{tr} U=\operatorname{tr}(U^2)=0,
 \qquad (T_1,T_2,T_3)=(t,t,0).
$$
In particular, $E(n,0,U)$ holds exactly for the $U=M(x,y,z)$ with $F(x,y,z)=n$. Let $P(U)$ have rows $e_3^\top,e_3^\top U,e_3^\top U^2$. Use the sign convention $k=-\det P(U)$.

## Theorem

For every nonzero signed integer $n$ the following are equivalent.

1. $n$ is admissible.
2. For each integer $m>0$ there are integral solutions of $E(n,t,U)$ with $m^2\mid t$ and arbitrarily large $|t|$.
3. There is an integral solution of $E(n,t,U)$ with $9\mid t$.

[All moduli](Dec27MxUniversal.lean) · [Converse and sharpness](Dec27MxNine.lean)

For the implication from 3 to 1 write $U$ in the [conic coordinates](Dec26GUCone.md) $(H,G,z,a,b_*,t)$. The relation $Ht=a^2+aG+G^2$ forces $3\mid a,G$ when $9\mid t$. Expansion gives $\det U\equiv F(-H-b_*,b_*,z)\pmod9$. The threshold matters since $E(4,-3,U)$ holds for the coordinates $(-1,-2,-1,1,1,-3)$.

### A prescribed point and a prescribed part of the frame

Take $m>1$ divisible by three. Suppose $F(X,Y,Z)=D^3 n$ and $(D,m)=1$. Write
$$
 H_0=-(X+Y),\quad K=H_0(X^2-XZ+Z^2),\quad R=X+Y-Z,\quad W=X(X+Y),\quad
 Q=R^2+3RZ-3W .
$$
Assume $H_0 K Q\ne0$. There exists a fixed nonzero $b$ supported on the primes of $m$ such that for arbitrarily large signed primes $p$ in absolute value, $|p|\equiv2\bmod3$, $(m,p)=1$, one has the following. **For that fixed $k=bp$**, there are integral solutions of $E(n,t,U)$ with $|t|$ unbounded and
$$
 m^2\mid t,\qquad DU\equiv M(X,Y,Z)\pmod m,\qquad \det P(U)=-k.
$$
This is [Input.reach](Dec27MxUniversal.lean) with [Family](Dec27MxFamily.lean). A suitable input exists for each nonzero admissible $n$ by [denominator avoidance](FiniteDenominators.lean) followed by a [choice of ordering](Dec27MxInput.lean) or an explicit triple for a cube. Applying this to $3m$ proves 1 implies 2.

## Construction

Use $N(v,s)=v^2-vs+s^2$. The initial identities are
$$
 QR=Z^3+D^3 n+3K,\qquad
 3W=R^2+3RZ-Q,\qquad
 K H_0=N(W,(Z+R)Z).
$$
Write $H_0=A u,\ K=b U_0,\ Q=c V_0$, splitting each integer into a part supported on the primes of $m$ and a part coprime to $m$, in that order. Put $N_0=A m$, $L=3 c b N_0$. All factors introduced into $L$ are supported on $m$.
[Splitting lemma](Dec27MxSupport.lean)

Choose $p$ as above and another signed prime $p'$ with $|p'|\equiv2\bmod3$. Put $k=bp,\ q=cp'$. Require
$$
 D^3p\equiv U_0,\qquad D^2p'\equiv V_0,\qquad Dz\equiv Z\pmod L.
$$
Choose $p$ first, large and coprime to $6n$, and take $w^3\equiv n\bmod p$. Impose $q\equiv-2w^2\bmod p$ when choosing $p'$, with $p'$ also coprime to $p(n+3k)$. Each step uses Dirichlet on a unit class. The modulus is a multiple of three, so choosing the sign allows the absolute prime to be $2\bmod3$. This makes cubing bijective in either residue field.
[Signed primes](Dec27MxInert.lean) · [Successive choices](Dec27MxChoice.lean)

In addition to the condition modulo $L$, take $z\equiv w\bmod p$ and $z^3\equiv-n-3k\bmod p'$. Require $z$ to be a unit at every prime dividing $(n+3k)^2-q^3$ outside $L$. This integer is nonzero by reduction modulo $p'$. The conditions at $p,p'$ already give units, leaving only the Chinese remainder theorem. [Patching](Dec27MxPatch.lean)

Now solve in succession
$$
 qr=z^3+n+3k,\qquad 3v=r^2+3rz-q,\qquad kH=N(v,(z+r)z).
$$
The first numerator is divisible by $p'$ by construction and by $c$ by comparison with the initial row modulo $L$. Cancelling $c$ gives $Dr\equiv R\bmod 3bN_0$. Next $v$ is integral with $D^2v\equiv W\bmod bN_0$. At $p$ one has $r\equiv-w$ and $v\equiv0$, giving the factor $p$ in the norm. Comparison modulo $bN_0$ and cancellation of $b$ give integral $H$ and $DH\equiv H_0\bmod N_0$.
[Division](Dec27MxDivide.lean) · [Assembly](Dec27MxResolve.lean)

Take $g=z+r,\ G=H+g$. Then $N_0\mid G$, $A\mid v$, and $H=A J$ with $(J,N_0)=1$ since $DJ\equiv u\bmod m$. In particular $H\ne0$. If a prime divided $J,z$, it would divide $v$ and hence give $q\equiv r^2,\ n+3k\equiv r^3$ there. This contradicts the avoidance imposed on $z$. [Norm and coprimality](Dec27MxFlex.lean)

Choose arbitrarily large $a$ with $N_0\mid a$ and $az+v\equiv0\bmod J$. Set
$$
 i=(az+v)/H,\qquad t=(a^2+aG+G^2)/H,\qquad b_*=2G-H+a-t+i.
$$
Both quotients are integral. Indeed $J\mid a^2+aG+G^2$ by multiplying by $z^2$ and using the norm identity. The factor $A$ divides both numerators, and $A m^2$ divides the second one, giving $m^2\mid t$. Using these conic coordinates gives $E(n,t,U)$ and the required frame determinant. To recover the prescribed entries, cancel $A$ in the comparison for $Hi$ to get $Di\equiv-X\bmod m$. Thus $D b_*\equiv Y\bmod m$. The quadratic numerator of $t$ grows without bound.
[Lift](Dec27MxLift.lean) · [Entrywise comparison](Dec27MxEntries.lean) · [Growth](Dec27MxLarge.lean)

## The obstacle to taking an exact zero

For all sufficiently large $|p|$ in this construction there is **no** integral $U$ satisfying $E(n,0,U)$ at the same $k$. Indeed it would have to equal $M(x,y,z)$ with
$$
 k=-(x+y)(x^2-xz+z^2)=bp.
$$
Since $|p|$ is $2\bmod3$, divisibility of the quadratic factor by $p$ would imply divisibility by $p^2$, impossible since $p$ is coprime to $b$. Therefore $p\mid x+y$ and $x^2-xz+z^2\mid b$. Combining $3z^2\le 4|b|$ and $|x+y|^3\le4(|n|+|z|^3)$ yields
$$
 |p|^3\le 8|n|\qquad\text{or}\qquad 3p^2\le16|b|.
$$
[Lean bound](Dec27MxBound.lean)

The approximation theorem allows the frame to change with $m$. The conjecture still requires one genuine zero of $t$ for each admissible $n$.
