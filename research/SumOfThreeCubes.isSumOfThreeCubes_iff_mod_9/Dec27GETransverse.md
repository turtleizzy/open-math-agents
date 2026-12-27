# Small transverse norm for every admissible determinant

Use the [matrix](Dec26GCMatrix.md) $M(x,y,z)$, $T_i(U)=\operatorname{tr}(U M(e_i))$ and $Q(U)=\operatorname{tr}(U^2)/2$. We keep the determinant fixed. The desired triples are exactly the integral matrices satisfying
$$
 \det U=n,\qquad \operatorname{tr}U=0,\qquad T(U)=0,\qquad Q(U)=0.
$$
For every admissible $n$ there is an integral solution of the first three conditions with $Q(U)$ one of $1,3,9$. This is [small_matrix in Lean](Dec27GETransverse.lean). The norm is bounded independently of $n$. The remaining gap is to make it zero.

## Coordinates and seeds

The first trace tests admit the following integral coordinates:
$$
 U=M(x,y,z)+
 \begin{pmatrix} A&-B&0\\0&B&-A\\-A-B&0&-A-B\end{pmatrix},
 \qquad Q(U)=A^2+AB+B^2.
$$
Write $D(x,y,z,A,B)=\det U$. Put $l=(A,B,-A-B)$, $S=x+y+z$, $t_i=3x_i-S-2l_i$ where $(x_1,x_2,x_3)=(x,y,z)$. Then
$$
 \sum_i t_i=0,\qquad
 4D=12xyz+3\sum_i t_i x_i^2-t_1t_2t_3.                     \tag{1}
$$
The trace parametrization and expansion are checked in Lean. In the plane $z=B-x$ the equation is linear in $x$:
$$
 D=3(2A+B)(B-y)x+y^3-3A^2B+2A^2 y-6AB^2+5ABy-B^2y .
$$
The following rows, and negation of every entry, give all admissible levels.

| $A$ | $B$ | $y$ | $z$ | $D$ | $Q$ |
|---|---|---|---|---|---|
| $0$ | $1$ | $0$ | $1-x$ | $3x$ | $1$ |
| $1$ | $1$ | $2$ | $1-x$ | $11-9x$ | $3$ |
| $3$ | $-3$ | $-2$ | $-3-x$ | $-17-9x$ | $9$ |

There is a useful restriction on this entire affine chart. As soon as $A=B=0$, it forces $x+z=0$ and the determinant becomes a single cube. Also, whenever $3$ divides both $A,B$ the determinant here is congruent to $y^3\bmod9$ since $x+z=B$. For example a level congruent to $2$ modulo nine needs a different chart to reach zero norm.

## Two simultaneous Vieta moves

At fixed $t=t_1\ne0$, $y,z$, put $u=t_2,\ t_3=-t-u$. Equation (1) gives the two independent fixed-level moves
$$
 x'=-x-\frac{4yz}{t},\qquad
 u'=-t-u-\frac{3(y^2-z^2)}{t}.
$$
Their level identities are verified in Lean. To make both moves integrally one needs $t\mid4yz$ and $t\mid 3(y^2-z^2)$. In particular $t\mid12\gcd(y,z)^2$, by dividing out $\gcd(y,z)^2$ and using the coprimality of the reduced product and the reduced difference of squares. One also needs $3x_i-S-t_i$ even in the new coordinates for integral $l_i$. The formulas give rational moves more generally. They do not give a monotone decrease of $Q$.

## The norm equation on one conic

Let $\omega^2+\omega+1=0$ and $N$ be the Eisenstein norm. Put $h=x-A$, so $t=2h-y-z$. Set
$$
 p=h+\omega z,\quad l=A-\omega B,\quad
 s=(2+\omega)(h+\omega y)(h+\omega^2 z),\quad
 \gamma=h^2-h(y+z)+y^2+z^2-\omega yz .
$$
Then
$$
                         tD=N(s+t l)-N(\gamma).                         \tag{2}
$$
Indeed the determinant as a quadratic in $A,B$ in this chart is
$$
 D=h^3+y^3+z^3+t(A^2+AB+B^2)
      +3(h^2-hy+yz)A+3h(z-y)B.
$$
Completing the square is precisely (2), with $N(s)=3 N(h+\omega y) N(h+\omega z)$. Since
$$
 \frac p{\bar p}s-t(h+\omega(y+z))=\omega\bar\gamma ,
$$
one can rotate the first argument of the norm. For $p\ne0$, define
$$
 v=y+z,\quad d=y-z,\qquad
 H+\omega V=h+\omega v+\frac p{\bar p} l .
$$
After cancellation of $t$ one obtains
$$
 \begin{aligned}
 4D&=4t(H^2-HV+V^2)-H(t^2+3v^2)+V(2t^2+3v^2+3d^2),\\
 4Q&=(2H-V-t)^2+3(V-v)^2 .
 \end{aligned}                                                        \tag{3}
$$
Cancellation is an identity of rational functions and (3) remains valid when $t=0$ and $p\ne0$. For fixed $H,V$ the determinant in (3) is a ternary quadratic polynomial. For example, setting $H=2V$ gives $D=3V(tV-yz)$, with an arbitrary solution at $V=1$ to every level divisible by three. Such coordinates are generally rational in the original integral problem. An integral point on this ternary quadric need not have $t=2H-V$ and $v=V$, which are exactly the two missing tests.
