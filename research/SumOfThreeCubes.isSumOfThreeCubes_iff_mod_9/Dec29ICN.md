# A sharp near-cancellation exponent at one flex

Let \(Q(X,Y)=X^2-XY+Y^2\). Consider integral rows
\[
 n=z^3+dQ(X,Y),\qquad E=X+Y-d
\]
on the slice \(E=3(X+z)\). The following bounds hold with natural logarithms \(L(a)=\log|a|\) of nonzero integers.

* For each \(|n|\ge2\), there are rows with \(|X+z|\) arbitrarily large and
  \[
     (2+\sqrt5)L(X+z)\le L(z)+9,\qquad 4|Y|<|z|,\qquad 2|d+z|<|z|.
  \]
* If \(n\) is a noncube, every row on this slice with \(z\ne0\) has \(X+z\ne0\) and
  \[
     L(z)\le(2+\sqrt5)L(X+z)+3L(n)+4 .
  \]

Thus \(|E|\asymp_n |z|^{\sqrt5-2}\) along the constructed sequence for fixed noncube \(n\), with \(X/z\to-1,\ Y/z\to0,\ d/z\to-1\). This estimate concerns a single slice. The construction allows even levels obstructed modulo nine, and gives no control of \(E\) modulo arbitrary large moduli.

There is also a restriction on repairs preserving \(z\). For each fixed \(b\ge1\) and noncube \(n\) we can take the constructed rows so that every actual representation \(n=x^3+y^3+z^3\) at the same \(z\) would require
\[
   |x+y+z| > b|Y-X-z|.
\]
In particular one cannot preserve both \(z\) and \(d=x+y\) for \(b=2\).

See [Dec29ICNSlice.lean](Dec29ICNSlice.lean) for the logarithmic estimates and [Dec29ICNGap.lean](Dec29ICNGap.lean) for the restriction. These Lean files work in the namespace ThreeCubesResearch.ICN. The asymptotic corollaries below use ordinary real inequalities.

## The integer exchange

Put \(s=-X-z,\ t=Y-X-z\). Then \(X=-s-z,\ Y=t-s,\ d=t+s-z\), and direct expansion gives
\[
 n=t^3+s^3+3tsz. \tag{1}
\]
On this slice \(E=0\) would force \(n=t^3\). A noncube level has both \(t,s\ne0\).

For integers \(p,q,h\) with \(ph=q\) consider
\[
 h a^3+x^3+q=a x R. \tag{2}
\]
Set \(y=xR-ha^2,\ S=yR-hax^2\). Then
\[
 ay=x^3+q,\qquad (qh)x^3+y^3+q^2h=xyS. \tag{3}
\]
The new coefficients are \(p'=q,\ q'=q^2h,\ h'=qh\). These identities need no division and do not require \(a,x\) coprime. For the converse start with the conditions
\[
  (x,y)=1,\qquad y\mid x^3+q,\qquad x\mid y^3+q^2h,\qquad y\ne0.
\]
Setting \(a=(x^3+q)/y\) gives
\[
  (a,x)=1,\quad x\mid a^3+p,\quad a\mid x^3+q .
\]
Indeed \((x,q)=1\), and modulo \(x\) we have \(y^3(a^3+p)\equiv q^3-pq^2h=0\). These two divisibilities and coprimality give the integral trace \(R\) in (2). If \(a,x,y\) are nonzero,
\[
 qh a=xS-y^2,\qquad qR=aS-x^2y. \tag{4}
\]
The details are in [Dec29ICNTrace.lean](Dec29ICNTrace.lean).

## The universal slope bound

Write \(\rho=(3+\sqrt5)/2\), so \(3-\rho=1/\rho\). For noncubes \(p,q\) with \(ph=q\) the new \(p',q'\) are also noncubes. In fact \(p q'=q^3\), and if \(q'=w^3\), then \(w\mid q\) and \(p=(q/w)^3\). Define
\[
 P(p,q)=(\rho-1)L(q)-(\rho-2)L(p).
\]
We have \(P(p,q)\ge L(q)\), and \(P(p',q')=\rho P(p,q)\).

Equation (2) with \(p,q\) noncubes implies
\[
  L(a)\le\rho L(x)+P(p,q)+2. \tag{5}
\]
Use induction on \(|x|\), allowing all such coefficients. The integers \(a,x,y\) are nonzero. If \(|x|^3\le |q|\), then \(|a|\le2|q|\) by (3). If \(|a|\le2|x|^2\), then (5) follows immediately. In the remaining case \(|y|<|x|\) and \(L(a)+L(y)\le1+3L(x)\). Apply the induction hypothesis to \((x,y)\) to obtain \(L(x)\le\rho L(y)+\rho P(p,q)+2\). Eliminating \(L(y)\) and using \(1+2/\rho\le2\) proves (5).

Apply this with \(p=q=-n,\ h=1,\ R=-3z\). Then (1) gives \(L(t)\le\rho L(s)+L(n)+2\). If \(|s|\le|t|\), we have \(3|tsz|\le|n|+|t|^3+|s|^3\le3|n||t|^3\). Taking logarithms and using \(2\rho-1=2+\sqrt5\) yields the stated upper bound for \(L(z)\). For \(|t|\le |s|\) interchange \(s,t\) in this last triangle inequality to obtain \(L(z)\le L(n)+2L(s)\). See [Dec29ICNBound.lean](Dec29ICNBound.lean).

## Backwards construction and control at three

Let \(N=|n|\ge2,\ p_0=p_1=N,\ p_{i+2}=p_{i+1}^3/p_i\). Then \(p_i\mid p_{i+1}\) by induction and all \(p_i\) are positive powers of \(N\). At depth \(i\) take \(p=p_i,\ q=p_{i+1},\ h=q/p\). Begin at depth \(m\) with pair \((1,\epsilon)\), where \(\epsilon=1\) for \(3\nmid N\) and \(\epsilon=-1\) otherwise. Apply the backwards construction \(m\) times to reach \((t,s)\) at depth zero. The divisibilities in the previous section propagate, with no zero coordinate by the following growth bounds.

The first backwards step gives \(|a|=1+q\) with \(|x|=1\). Every pair \((a,x)\) obtained after at least one step satisfies
\[
 |a|>p,\qquad |a|>|x|^2,\qquad
 \rho L(x)\le L(a)+2. \tag{6}
\]
For the induction, the child pair satisfies \(|x|>q,\ |y|\le|x|-1\). From \(|x|^3\le|a||y|+q\) one obtains \(|a|>|x|^2\), and hence \(|x|^3\le2|a||y|\). Combining \(3L(x)\le1+L(a)+L(y)\) with the previous slope inequality gives (6). In particular \(|s|\ge m\). See [Dec29ICNGrowth.lean](Dec29ICNGrowth.lean) and [Dec29ICNRun.lean](Dec29ICNRun.lean).

For \(3\nmid N\) record the state \((pa,qx,pR)\) modulo three. The transition (4) sends a child state \((U,V,W)\) to
\[
 T(U,V,W)=(A,U,AW-U^2 V),\qquad A=UW-V^2 .
\]
Starting at depth \(m\), the seed state is \((p_m,p_{m+1},p_m+p_{m+1}+p_m p_{m+1})\). For each of the four choices \(p_0,p_1\in\{1,-1\}\) modulo three, applying \(T^{24}\) to the depth-24 seed returns the depth-zero seed. Thus adding 24 to the depth leaves the output state unchanged. For \(N\equiv1\pmod3\), depth \(24(l+1)\) gives \((1,1,0)\). For \(N\equiv-1\pmod3\), depth \(24l+12\) also gives \((1,1,0)\). This finite computation is kernel checked in [Dec29ICNSign.lean](Dec29ICNSign.lean).

For \(3\mid N\) the pair starts at \((1,-1)\) modulo three and the backwards transition is \((x,y)\mapsto(xy,x)\) on units. Depth \(3l+1\) gives \((-1,1)\), so the trace equation forces \(R\equiv0\pmod3\). In all cases \((t,s,z)\) with \(z=-R/3\) satisfies (1) at level \(-N\). Negate all three entries for level \(+N\). See [Dec29ICNHit.lean](Dec29ICNHit.lean).

For \(|s|>48+|n|\), (1) and (6) imply \(|t|^2\le6|s||z|\) and \(8|t|<|z|\). Taking logarithms gives
\[
  (2\rho-1)L(s)\le L(z)+4+\log 6\le L(z)+9 .
\]
This proves the lower estimate. Along the constructed sequence for fixed noncube \(n\), (5) and (6) give \(|t|\asymp_n |s|^\rho\), so \(|t|/|z|\to0\). This proves the asserted limits.

## Restriction on exact repair

For any actual \(n=x^3+y^3+z^3\) with total \(u=x+y+z\), the product
\[
 u^3-n=3(x+y)(y+z)(z+x)
\]
has three nonzero linear factors if \(n\) is a noncube. Then \(|x+y|\ge|z|-|u|\) and \(2|(y+z)(z+x)|\ge|y+z|+|z+x|\ge |z|-|u|\). For \(|u|\le |z|\) this gives
\[
  3(|z|-|u|)^2\le2(|n|+|u|^3).
\]
If \(|n|,|u|\le b|t|\) and \(2b|t|<|z|\), it implies \(3|z|^2\le16b^3|t|^3\). But (6) yields \(|t|>216 b^3 |s|^2\) as soon as \(L(s)>2(\log(216b^3)+2)\). Together with \(|s|>48+|n|\) and \(6|s||z|\ge |t|^2\), this forces \(2b|t|<|z|\) and \(3|z|^2>16b^3|t|^3\), a contradiction. Taking \(b=2\) excludes \(x+y=d\) because \(d+z=t+s\).
