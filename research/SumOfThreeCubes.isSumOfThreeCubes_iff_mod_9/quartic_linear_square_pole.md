# A linear target with a square pole and numerators of degree at most four

Suppose $P,Q,R\in\mathbb Q[s]$ have maximum degree at most four, at least one has nonzero constant term, and
$$P^3+Q^3+R^3=s^6(As+B),\qquad A\ne0.$$
Up to permuting the three coordinates, multiplying all three polynomials by a common nonzero rational, and replacing $s$ by a nonzero rational multiple of itself, there is exactly one identity. It has degree three:
$$
(P,Q,R)=(1-3s+2s^2-s^3/3,\;-1+3s-2s^2,\;s-2s^2+s^3/3),\qquad
As+B=(1-2s)/3.
$$

The possible integer levels with all three scaled coordinates integral at $3$ are **exactly $9\mathbb Z$**. Every such level has an explicit *exact square* common denominator prime to three. Write $n=9N$, pick $\varepsilon=\pm1$ with $K=1-8\varepsilon N$ prime to three, and take
$$
\frac{\varepsilon}{(2K)^2}
(24-36K+12K^2-K^3,\;-24+36K-12K^2,\;12K-12K^2+K^3).
$$
Their cubes sum to $9N$. Since $K$ is odd and prime to three, the first numerator is odd and prime to $K$, giving exactly the displayed denominator. This is the scale $\lambda=3\varepsilon/2$, $s=K/2$ in $(\lambda P,\lambda Q,\lambda R)/s^2$. The previously proved formula with $648n-1$ is the same family with $\lambda=1/6$. [Lean proof of the exact positive square-denominator statement](QuarticLinearSquarePole.lean) · [Earlier formula](universal_exact_square_denominator.md)

### Classification

Let $D$ be the maximum degree, necessarily three or four. At zero and infinity the nonzero leading vectors lie on the Fermat cubic, so Fermat's theorem for exponent three makes each a permutation of $(a,-a,0)$. At zero label the vanishing coordinate $R$. For $U=P+Q$, the identity $4(P^3+Q^3)=U(3(P-Q)^2+U^2)$ shows $P^3+Q^3$ and $U$ have equal vanishing orders. If $R$ vanished to order at least two, $U$ would be divisible by $s^6$ and hence zero; the target cannot be a cube. Thus $R$ vanishes simply and $U$ has order exactly three. The argument includes $B=0$.

At infinity reverse all three polynomials at degree $D$. The new target vanishes to order exactly $3D-7$. For $D=4$ this is five, so the same reasoning forces the reversed vanishing coordinate to have order one and the sum of the other two to have order three. For $D=3$ it is two, so the sum of the other two has order exactly two. In either case that sum originally has degree one. It cannot be $U$, which has order three at zero. After interchanging $P,Q$ it is $V=P+R$. Write $T=P+Q+R$, and normalize $V(0)=1$ and $T'(0)=1$ by the allowed changes; the derivative equals $R'(0)\ne0$. Then $U=s^3u,V=v,T=se$ and the equation becomes
$$
W=e^3-6suv e+3uv(s^3u+v)=s^3(As+B).
$$

For $D=4$, $u=-1/3+ds$, $v=1+bs$, $e=1+fs+gs^2$, where $d,b,g$ are nonzero. The constant coefficient of $W$ determines $u(0)=-1/3$. Its sixth coefficient gives $g^3+3d^2b=0$; put $h=g/d$. Its first coefficient determines $f=-2dh^3/9-d-2/3$. After substitution the second and fifth give
$$
d(h^3-9)^2-6h^3+81h-108=0,\qquad
(dh^2-1)(2h^3-6h^2+9)=0.
$$
The second factor has no rational root. Hence $dh^2=1$, and the first equation implies $h^6-6h^5+63h^3-108h^2+81=0$, again impossible. Both homogenized obstructions have no projective root over $\mathbb F_7$.

For $D=3$, $u=-1/3$, $v=1+bs$, $e=1+fs$ and $b\ne0$. The first two equations give $3f=2b-2$ and $b(b+2)=0$. Thus $b=f=-2$, and recovering $P=U+V-T,Q=T-V,R=T-U$ yields the stated identity.

### Local specialization

Every specialization is a permutation of $(\lambda P,\lambda Q,\lambda R)/s^2$, with $s=(1-3n/\lambda^3)/2$. If $n\ne0$ and $N=v_3(n)$ is zero or one, set $k=v_3(\lambda)$. Then $v_3(s)=\min(0,1+N-3k)$ since $1+N-3k\ne0$. In the third coordinate $\lambda(1/s-2+s/3)$ the last term has strictly smaller valuation than the other two. Its valuation is $k-1<0$ for $k\le0$ and $N-2k<0$ for $k\ge1$. Consequently this chart supplies no three-integral point at these levels. The kernel checks the normalized quartic exclusion, cubic coefficient classification, local valuation obstruction, explicit cube identity, and the positive existence theorem on multiples of nine. The reduction of arbitrary polynomial coordinates to these normalized charts is the preceding vanishing-order argument. [Lean source](QuarticLinearSquarePole.lean)
