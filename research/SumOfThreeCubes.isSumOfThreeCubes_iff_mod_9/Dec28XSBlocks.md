# Constructing balanced ternary rows with fixed surplus

All statements use the [balanced ternary conventions](Dec28XSTernary.md). The main theorem [absolute](Dec28XSTriAbsolute.lean) holds uniformly for every integer $n$. Admissibility modulo nine is equivalent to
$$
 \forall k,M\in\mathbb N,\quad M\ge k+11\ \Longrightarrow\
 \mathrm{Strong}\big(n,(4k+5)M+10k+20,3(k+1)M+1\big).
$$
At $M=k+11$ the start is $4k^2+59k+75$ and the surplus is $3k^2+36k+34$. Taking the first $k$ whose surplus suffices gives initial depth $(4/3)r+O(\sqrt r)$ for surplus $r+1$, with an absolute implied constant. The rows may change with $k,M$. The single row required by [eventual exactness](Dec28XSTriRigid.lean) has not been constructed.

## Short binary lifts

Suppose $a,b$ are units modulo three, $n\ne0$ and $ab^3+1\equiv n\bmod9$. The [short_binary theorem](Dec28XSTriSize.lean) gives integers $t,e$ such that for every $D\ge e+2$, $N\equiv n\bmod3^{e+2}$, writing $Q=3^D$, one finds units $x,y$ satisfying
$$
 ax^3+y^3\equiv N\bmod 3Q^3,\qquad
 v_3(ax^2-at^2y^2)=D,\qquad
 |x|,|y|\le (13+9|t|+|at^2|)Q^2.
$$
Take $e=v_3(n)$ and $t$ a fixed unit with $at^3+1\equiv n\bmod3^{e+2}$ by a ramified cube lift. The [coarse lift](Dec28XSTriSeed.lean) gives $N=(at^3+1)B^3+3QC$ with $B$ a unit, $|B|\le9Q$ and $C\equiv1\bmod3$. Put $\lambda=at^2$. The [two blocks](Dec28XSTriBlocks.lean) use centered roots in order. First solve
$$
          (Q^2/3)v^3+QBv^2+B^2v-C=3Qw,\qquad v\equiv1\bmod3 .
$$
Set $x=tB+Qu$ and $y=B+Q(v-\lambda u)$. Then $(ax^3+y^3-N)/(3Q^2)$ is
$$
 (Q/3)(a-\lambda^3)u^3+
 (atB+\lambda^2(B+Qv))u^2-
 \lambda v(2B+Qv)u+3w .
$$
Its derivative at zero is a unit, so solve modulo $Q$ with $u\equiv0\bmod3$. The centered bounds on $u,v$ give the size estimate. Factoring $a(x-ty)(x+ty)$ gives the exact derivative valuation.

For $n\equiv0,\pm2\bmod9$ and $3^5\nmid n$, use this with $a=1$, after negating the target if needed. Choosing $N=n-3^{3k}$, $D=k+1$ leaves $n=x^3+y^3+3^{3k}v$ with $v\equiv1\bmod9$. Take a cube root of $v$ in $\mathbb Z_3$ and scale it by $3^k$, gaining $2k+1$ extra digits after both integer entries fit. For targets divisible by $3^5$, induction on the surplus reduces $n$ by a factor of 27 and rescales the entire row by three. The classes $\pm1$ admit [two scalar lifts](Dec28XSTriScalar.lean). The combined [five_start theorem](Dec28XSTriAbsolute.lean) gives starting depth $r+29$ at surplus $r+1$ in these five classes.

## The classes $\pm3\bmod9$

Choose the sign giving $n\equiv3\bmod9$. The three seeds $t=1,-2,4$ with $a=2,e=1$ cover $n\equiv3,12,21\bmod27$, respectively. Take $D=2m$ and $R=3^{3m}$, so $R^2=Q^3$. Write
$$
 n=2x^3+y^3+3Q^3v,\qquad 2x^2-\lambda y^2=Qp,\qquad 3\nmid p.
$$
The [moving centers](Dec28XSTriRate.lean) are $X(h)=x+Q^2h$ and $Y(h)=y-\lambda Q^2h$. They retain the exact level after replacing $v$ by
$$
 V(h)=v-ph-Q(2x+\lambda^2 y)h^2-(Q^3/3)(2-\lambda^3)h^3.
$$
Choose $b\in\{0,1,2\}$ such that $V(b)\equiv2X(b)\bmod3$. For $h_i=b+3^s i$ solve $2X(h_i)t_i^2=V(h_i)$ on the branch $t_i\equiv1\bmod3$ in $\mathbb Z_3$. Then $X(h_i)\pm R t_i$ and $Y(h_i)$ lie on the level. A [centered margin](Dec28XSTriProtected.lean) at a single depth ensures all later prefixes of this pair retain their common sum. This lets the square equation supply surplus $3m+1$ from that depth on.

The [high-order estimate](Dec28XSTriHigh.lean) uses order $l=k+2$ and the integral polynomial approximation $P$ of $B\sqrt{1-X}$ through degree $l$ given by [taylor](Dec28XSTriTaylor.lean). Write $C$ for the constant $l$th forward difference of $P$ and $d=v_3(C)$. The [polynomial derivative recurrence](Dec28XSTriCoefficient.lean) gives $d<l$, using $2(i+1)c_{i+1}=(2i-1)c_i$ for the coefficients of $P$.

At $q=3^{ls+d+1}$ with $s>d$, $q\mid Q3^s$ and $q\mid Q^2$, write $u_i$ for the centered representative of $t_i$ modulo $q$. Then $2x(u_i^2-u_0^2)\equiv-3^s p i\bmod q$. The [finite difference estimate](Dec28XSTriRootDiff.lean) shows that any representatives of $2u_i\bmod q$ have $l$th difference at zero of absolute value at least $3^{ls+d}$. Taking representatives closest to the two endpoints of the centered interval gives some $i\le l$ with
$$
               2^l(q-2|u_i|)\ge3^{ls+d}.
$$
The [tail estimate](Dec28XSTriHighTail.lean) uses this margin to cover the displacement of the two integer centers. With $m=(k+1)M$, $s=M+9$ and $M\ge k+11$ the [loss estimate](Dec28XSTriSquareRate.lean) and the [three explicit seeds](Dec28XSTriAbsolute.lean) give the uniform formula at the start of this note.
