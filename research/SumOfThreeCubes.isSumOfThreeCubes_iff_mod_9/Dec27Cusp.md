# A fixed error and the obstruction to removing it by common scaling

Fix a nonzero integer $n$. In the [pair sum problem](Dec27Dickson.md), a quadratic total gives a nonzero error independent of the height. Here the initial entries can be rational. We show that multiplying the two varying factors by the same rational number to remove the error leads to only finitely many integral returns for fixed $n$, with an exception when $n$ is twice a cube. The finiteness statement is a paper proof. The polynomial identities, recovery and integrality of the parameters are checked in Lean.

## Two cubic factors

Take nonzero rational $b$, rational $a$ with $a^3\ne n$, put $d=(a^3-n)/3$ and let $V$ vary. Define
$$
\begin{aligned}
 V^2&=9a^4-12d(2a+S), & T&=3a^2S-a^3-2n,\\
 6bx&=T+V(S-a), & 6by&=T-V(S-a), & dz&=b^2 .
\end{aligned}
$$
Then $T^2-V^2(S-a)^2=12d(S^3-n)$ gives $3xyz=S^3-n$ identically. For $b=a^2/2\ne0$ we have
$$
                  x+y+z-2S=\frac{(a^3-4n)^2}{12a^2(a^3-n)}.
$$
In particular a small relative gap comes here from a constant absolute gap. Allowing $b$ to vary multiplies $x,y$ by the same factor and $z$ by its inverse square. The sum is correct precisely when
$$
               T=3b(2S-z).                                      \tag{1}
$$
This suffices for $(S-x,S-y,S-z)$ to represent $n$ by three cubes. See [Chart.product, Chart.constant and Chart.decode](Dec27Cusp.lean).

## Integral parameters

Assume $S,z$ are integers and (1) holds. Then
$$
          (a^3-3Sa^2+2n)^2=3z(2S-z)^2(a^3-n).
$$
This monic sextic forces $a$ integral. The square of $3b$ is now an integer divisible by three, so $b$ is integral too. From (1), $d=a^2 S-n-b(2S-z)$ is integral, as is $V$ by its square. We have obtained
$$
 b^2=dz,\qquad M S=a^3-2d-bz,\qquad M=a^2-2b.
$$
See [Chart.intAux](Dec27CuspIntegral.lean). For instance $n=44$, $a=2$, $b=-12$, $V=12$ gives $S=-4$, $z=-12$, $\{x,y\}=\{1,3\}$ and $44=(-7)^3+(-5)^3+8^3$.

Fix $n$ with $4n$ not a rational cube. In the omitted case $n=2u^3$ with $u$ integral and $(u,u,0)$ already works. The [divisor identities](Dec27CuspDivisor.lean) give
$$
          (a^3-4n)^2=9M(a^4+2a^2b+4b^2-8dS).
$$
Hence $M\ne0$ and for each $a$ there are only finitely many $b$, each determining $S,z$ and at most two values for $V$. It remains to bound $a$.

## Finiteness at a given level

Suppose we have an unbounded sequence, with $a\to+\infty$ after taking a subsequence and reversing signs if necessary. Reversing signs changes $n,a,S,x,y,z$ to their negatives and keeps $b,V$ fixed. Write
$$
    d=u p^2,\quad b=u p q,\quad z=u q^2
$$
with $q>0$, $p,q$ coprime and $u$ integral. Indeed reduce $b/z=p/q$ and use $d=z p^2/q^2$. Here $u>0$ eventually. Put $r=M/a^2$, $h=1-r$ and $R=1-4n/a^3$. Elimination of $S$ gives
$$
        6r V^2/a^4=(R-6r)^2-9r(r^2+r+1).
$$
So $r>0$ and stays bounded. At $R=1$ the right side is $1-21r+27r^2-9r^3$, strictly negative for $r\ge1/10$. On $[1/10,1]$ check the endpoints and the single interior minimum. On $[1,\infty)$ put $r=1+t$ and maximize $-2+6t-9t^3$, obtaining $-2+4\sqrt{2}/3<0$. Thus eventually $9/10<h<1$.

Define
$$
 K=u q^3-2a q+2p,\quad k=K/M,\quad
 \ell=3a-4z,\quad \delta=q-2k\ell .
$$
Here $M(S-a)=-upK$, and $n=a M+(2a q-3p)up$. In particular $nk$ and $n\delta$ are integers.

From $z=b^2/d$ and $p/q=d/b$ we have
$$
 \frac z a=\frac{3h^2}{4(1-n/a^3)},\qquad
 \frac{K}{aq}=\frac z a-2+\frac{4(1-n/a^3)}{3h}.
$$
The latter expression is bounded above and bounded away from zero. In the limit with $h\in[9/10,1]$, the two positive terms have sum at least $3^{2/3}$ by AM-GM, splitting $4/(3h)$ equally. Thus $q=O(\sqrt a)$ and $k\ge1/|n|$, so $M=O_n(aq)=o(a^2)$. We get $h\to1$, $z\sim3a/4$ and $\ell=o(a)$.

Two useful exact expressions are
$$
 M=a^2\left(1-\sqrt{(1-\ell/(3a))(1-n/a^3)}\right),\qquad
 J:=K/q=\frac{(a+\ell)^2-16M}{4(3a-\ell)} .
$$
Since $M$ is a positive integer, the first equation forces $\ell\ge1$ eventually. For $\ell\le0$ the expression is bounded above by $O_n(1/a)$. Expanding gives
$$
 M=\frac{a\ell}{6}+\frac{\ell^2}{72}+O_n(\ell^3/a),
 \qquad J=\frac a{12}-\frac{\ell}{36}+O_n(\ell^2/a).
$$
Now $M-2J\ell\sim5\ell^2/72$, hence
$$
                   ku\delta=\frac{Jz(M-2J\ell)}{M^2}\longrightarrow\frac5{32}.
$$

The left side lies in $n^{-2}\mathbb Z$. It must eventually equal its limit, already impossible when $8\nmid n$. In any case $u,nk,n\delta$ would be nonzero integers with fixed product. Pass to a subsequence where $u,k,\delta$ are fixed. Then
$$
 a=\frac{4u q^2+(q-\delta)/(2k)}3,\qquad
 2(1+ku q)p=k a^2+2a q-u q^3.
$$
So $q$ must be unbounded and a root of
$$
             4(1+ku q)^2(a^3-n)-3u(k a^2+2a q-u q^3)^2
$$
with the indicated polynomial substitution for $a$. The coefficients of $q^6$ and $q^5$ are respectively $u^3(32k\delta u-5)/27$ and $u^2(16k\delta u-1)/(9k)$. They cannot both vanish. This proves finiteness.

Only the common scaling was used to deduce (1). There is no such constraint here on an arbitrary solution of the original equation. In particular, allowing independent multipliers on the two varying factors would change the sextic argument.
