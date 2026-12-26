# Binary cubics without a rational-root restriction

Let $s=-(x+y)\ne0$ and $r=x-y$. Use the binary cubic
$$
 F(U,V)=A U^3+B U^2V+C UV^2+D V^3
$$
of ordinary discriminant $\Delta$. Write
$$
 H=(B^2-3AC)U^2+(BC-9AD)UV+(C^2-3BD)V^2,\qquad
 G=F_U H_V-F_V H_U.
$$
For every signed integer $n$ and every nonzero signed integer $s$, there are integers $x,y,z$ with
$$
 x^3+y^3+z^3=n,\qquad x+y=-s
$$
if and only if there exist an integral binary cubic $F$, integers $u,v$, and a nonzero integer $m$ satisfying
$$
 \Delta F(u,v)^2=m^6s^3(s^3+4n),\qquad
                 18 m^3s^2\mid G(u,v)+9m^3s^3.                 \tag{1}
$$
No irreducibility or primitivity condition is imposed. For sufficiency use the covariant identity
$$
                  4H^3-G^2=27\Delta F^2.
$$
Then $r=G(u,v)/(9m^3s^2)$ is an integer of the same parity as $s$, and $z=H(u,v)/(3m^2s)$ satisfies $4z^3=s^3+4n+3sr^2$. Its denominator cubed divides four, so $z$ is integral. Take $x=(-s+r)/2,\ y=(-s-r)/2$. For necessity use $F=3sU^3-3z UV^2+(x-y)V^3$ with $(u,v)=(1,0)$ and $m=3$. [Lean equivalence and identities](Dec26GUCovariant.lean)

If $3s$ is squarefree, keep the first equality in (1). Then the congruence in (1) can be replaced by just
$$
                              3m^2s\mid H(u,v).
$$
Indeed this makes $z$ integral, so $3sr^2$ is integral, hence $r$ is integral by squarefreeness. As $4\mid s(s^2+3r^2)$ and $s$ is squarefree, $s$ and $r$ have the same parity.

In particular, for $3s$ squarefree it suffices to have $F(u,v)=s$, $\Delta=s(s^3+4n)$, and $3s\mid H(u,v)$. The last condition is automatic if both first derivatives at $(u,v)$ are divisible by $3s$. To see this, let $g=F_U(u,v)/(3s)$ and $h=F_V(u,v)/(3s)$. Then $ug+vh=1$. The transformation with columns $(u,v),(-h,g)$ has determinant one, and the transformed cubic starts with $sU^3+0U^2V$. Its Hessian at $(1,0)$ is visibly divisible by $3s$. [Lean squarefree and gradient tests](Dec26GUHessian.lean)

The significance of allowing nonsplit forms is visible already in the necessity witness. Its rational roots are the parameters $t$ for which
$$
 s t^3-zt+(x-y)/3=0.
$$
The negatives of those roots are precisely the available parameters of the [split construction](Dec26GUSplit.md), since (1) there gives $B=z-3st^2$ and $x-y=-3t(z-st^2)$. The covariant criterion keeps the other cubic twists. It remains to construct a form satisfying (1) at each prescribed level.
