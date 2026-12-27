# Norm identities along a chord

For any commutative ring and any $n$, let
$$
 uvw=s^3-nd^3,\qquad W=s-d\theta,\quad\theta^3=n .
$$
The original surface embeds via $s=x+y+z$ and $(u,v,w)=(y+z,z+x,3(x+y))$. Its image has trace error $E=3u+3v+w-6s=0$.

For two points $P,Q$, let $L(P,Q)$ be the coefficient of $t$ in
$(s^3-nd^3-uvw)(P+tQ)$. Write $T=L(Q,P)P-L(P,Q)Q$. For each of $a=u,v,w$ let $H_a=a(Q)W(P)-a(P)W(Q)$. Then $T$ lies on the cubic and
$$
  \begin{aligned}
   E(T)&=L(Q,P)E(P)-L(P,Q)E(Q),\\
   N(H_a)&=a(P)a(Q)a(T),\\
   H_uH_vH_w&=W(P)W(Q)W(T).
  \end{aligned}
$$
The equations include degenerate inputs and zero divisors. They follow by coefficient comparison, using the cubic equations of the inputs. [Lean identities](Dec27TriChord.lean)

On the original surface, the polar used for the [usual chord](CubicPath.lean) has no factor of three. Thus $T$ is three times the image of that chord. In particular the right sides of both norm identities for the usual chord have an extra factor of three. [Lean comparison](Dec27TriSecant.lean)

Vanishing of the trace error only gives a candidate for a projective solution. Its last coordinate must still permit an integral affine point.
