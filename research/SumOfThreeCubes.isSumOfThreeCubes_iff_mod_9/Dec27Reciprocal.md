# A primitive global binary equation and the exact remaining test

Let $n=z^3+d$ with $z,d\in\mathbb Z$ and $d$ a noncube. There is no condition on $n$ modulo nine in the following statement.

**Global binary theorem.** For every nonzero integer $m$ there are integers $a,c,u,v$ such that
$$
\gcd(a,c)=\gcd(u,v)=\gcd(v,nm)=1,\quad ac\ne0,\quad nm\mid a,
$$
$$
u^3+d v^3=nH,\qquad H=d a^3-c^3\ne0,\qquad H\mid au+cv.
$$
In particular the primitive slopes $a:c$ are infinite in number, by taking arbitrarily large $|m|$. A single rational slope has at most two primitive lifts.

The [Lean proof](Dec27ReciprocalGlobal.lean) includes the required cubic unit theorem. We can take $z$ arbitrarily large at any prescribed $n\ne0$, since the gap between consecutive cubes eventually exceeds $|n|$. The binary theorem alone also holds on the two forbidden residue classes. The extra arithmetic needed for three cubes is explicit below.

## Why the primitive equation is soluble

Use the order $\mathbb Z[\theta]$ with $\theta^3=d$ and
$$N(r,s,t)=r^3+ds^3+d^2t^3-3drst.$$

1. [Pigeonhole](Dec27CubicPellForm.lean) the fractional parts of $i\theta+j\theta^2$ for $0\le i,j\le B$ in $B^2$ equal bins, using the real root. Subtracting yields $r,s,t$ with $0<|r+s\theta+t\theta^2|\le B^{-2}$, $|s|,|t|\le B$, and $(s,t)\ne(0,0)$. Nonvanishing follows algebraically. Multiplication by $-s+t\theta$ kills the quadratic coefficient. A zero norm would give a zero binary norm and then $dt^3=s^3$.
2. The [bound](Dec27CubicPellBound.lean) on the other two conjugates gives $0<|N|\le6(1+|\theta|+\theta^2)^2$. Finitely many triples cannot give arbitrarily small positive absolute values. Some nonzero norm $k$ occurs infinitely often.
3. For any nonzero $M$, take distinct such elements $\gamma,\gamma'$ congruent coefficientwise modulo $kM$. The [quotient](Dec27CubicPell.lean) $\varepsilon=\gamma'/\gamma$ belongs to the order and is $1$ modulo $M$, by multiplying $\gamma'-\gamma$ by the adjugate of $\gamma$. It has norm one and differs from 1.
4. Take $M=2nm$. For some $j\in\{1,2\}$,
$$
 r+s\theta+t\theta^2=(z+\theta)\varepsilon^j,\qquad t\ne0.
$$
Indeed if $\varepsilon=i+b\theta+c'\theta^2$ and $b+zc'=0$, the quadratic coefficient at $j=2$ is $n(c')^2\ne0$.
5. Write $s=g c,\ t=g a$ with $a,c$ coprime. Multiplication by $-c+a\theta$ gives
$$ u=dg a^2-cr,\qquad v=ar-gc^2,\qquad au+cv=gH.$$
The [adjugate calculation](Dec27ReciprocalUnit.lean) shows that every common divisor of $u,v$ divides $n$. But $s\equiv1$ and $t\equiv0\bmod M$ imply $gv\equiv-1\bmod M$ and $a\equiv0\bmod M$. These also exclude $c=0$.

## The planes

Let $\alpha^3+\beta^3=d$ and $\gamma^3+\eta^3=d^2$. The [plane identity](Dec27ReciprocalPlane.lean) is
$$
 X^3+Y^3+Z^3=N(r,s,t)+3st(\alpha\gamma X+\beta\eta Y+d Z),
 \quad (X,Y,Z)=(\alpha s+\gamma t,\beta s+\eta t,r).
$$
There is a second basis of the plane. Put
$$
 P=(\alpha^2\eta,\beta^2\gamma,-\gamma\eta),\quad
 Q=(\beta\gamma^2,\alpha\eta^2,-\alpha\beta d),\quad
 h_0=d\alpha^3-\gamma^3 .
$$
Then $P\times Q=h_0(\alpha\gamma,\beta\eta,d)$, and the three entries of $Pu+Qv$ have sum of cubes $h_0^2(u^3+dv^3)$. If the data are integral and $h_0\ne0$, the [saturation lemma](Dec27ReciprocalLattice.lean) accounts for **every** integral point in that plane. Divide $Pu+Qv$ by $h_0$ times the gcd of the three plane coefficients and require integral entries. One can clear rational data by multiplying the first pair by $L$, the second by $L^2$, and $d$ by $L^3$.

For the particular binary equation above we want $\alpha:\gamma=a:c$. Write
$$ (\alpha,\beta,\gamma,\eta)=(Wa,B,Wc,E)/L,\qquad WL\ne0 . $$
Then the triple is
$$
 X=\frac{a^2Eu+Bc^2v}{LH},\quad
 Y=\frac{B^2cu+aE^2v}{WLH},\quad
 Z=\frac{-cEu-d a Bv}{WH}.
$$
Its sum of cubes is $n$. If $X,Z$ are integers, the rational cube $Y^3$ is integral and hence so is $Y$. This [matching lemma](Dec27ReciprocalMatch.lean) is independent of how we obtained $u,v$.

## A finite test for each order element

Start with any integers $d,r,s,t$, $d\ne0$, $N(r,s,t)=n$. Use $a=t,\ c=s$, allowing common content, and set
$$
 h=dt^3-s^3,\quad U=dt^2-sr,\quad V=tr-s^2,\quad J(x,y)=x^2+xy+y^2,\quad
 \Theta=J(tU,-sV).
$$
This scales $H,u,v$ by $g^3,g,g$ in the primitive calculation. Replacing $W$ by $W/g$ gives the same rational triple. Assume $h\ne0$. Then $\Theta>0$ because $tU+sV=h$.

Test the following **finite** list.

1. Choose signed divisors $p\mid d$, $q\mid\Theta$ with $\gcd(p,q)=1$.
2. Find all $f\in\mathbb Z$ with $pJ(f,f+ph)=dq^3$. Equivalently,
$$ 4dq^3=p\big((ph)^2+3(2f+ph)^2\big). $$
3. Require $w^3=d(sq)^3-f^3$ for some nonzero $w\in\mathbb Z$.
4. Require the two linear congruences in $r$
$$
 q\mid f+pdt^3-pstr,\qquad
 w\mid(f-ps^3)r+pds^2t^2 .
$$

The [polynomial proof](Dec27ReciprocalCompress.lean) produces integers
$$
 X=\frac{f+ptU}{q},\quad
 Y=\frac{f^2+psV(2f+ph)}{wq},\quad
 Z=-\frac{fr+ps^2 U}{w},
 \qquad X^3+Y^3+Z^3=n.
$$
The implication even works when $st=0$. When $st\ne0$, the [two-way proof](Dec27ReciprocalCapture.lean) captures precisely the requested matches for the displayed $U,V$. From $W,B,E,L$ use
$$ p=tE-Bs,\quad q=Lh,\quad f=sBh,\quad w=sWt h. $$
Indeed $(tE)^3-(Bs)^3=dL^3h$. Conversely take
$$ W=w,\quad B=tf,\quad E=s(f+ph),\quad L=stq.$$
Thus the two rational points need never be enumerated.

The [divisor restrictions](Dec27ReciprocalDivisors.lean) follow by putting $f=qX-ptU$ in step 2. The right side of the identity
$$
 dq^3=3pq^2X^2+3p^2q(sV-tU)X+p^3\Theta
$$
gives $q\mid\Theta$ after cancellation. The common content of $p,q$ divides $f$ by the first congruence, then divides $w$ by its cube. The [normalization and finiteness proof](Dec27ReciprocalEnumeration.lean) checks that removing it preserves all the conditions and proves finiteness in Lean.

For example take $(d,s,t)=(7,-11,3)$ and $(p,q,f,w)=(1,76,-1672,836)$. Every $r=15+76j$ works, with outputs
$$ (-13+33j,\;20+72j,\;-3+31j). $$
At $j=0$ these give $5776$. Here $U,V$ have content $76$ at $j=0$. Thus this example illustrates the test for arbitrary elements. It does not establish a hit among the primitive unit constructions.

The [local and rank argument](Dec27ReciprocalSupply.md) gives independent control of the two sides of the matching problem. **Remaining problem.** Force a successful test at some element of the prescribed norm for every admissible level. Finiteness for each element does not bound the choice of element.
