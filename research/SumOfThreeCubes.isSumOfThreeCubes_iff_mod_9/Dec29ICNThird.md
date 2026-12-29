# A dense family of Hesse pairs with denominator three

Fix \(n\in\mathbb Z\setminus\{0\}\). Let \(M\) be any positive power of three. Given two integers \(t_0,s_0\) prime to three with \(3\mid t_0+s_0\), there exist integers \(T,S,U,D\) with
\[
  T+S=3U,\qquad n=U^3-DTS,\qquad (T,S)=1,
  \qquad (T,S)\equiv(t_0,s_0)\pmod M .
\]
Here \(|S|\) can be taken arbitrarily large, \(|T|>|S|^2\), and
\(\log|T|\ge\rho\log|S|-2\), with \(\rho=(3+\sqrt5)/2\).

This theorem uses one external sieve result on paper. All subsequent arithmetic from the prime supply hypothesis in the section below through the two consequences is checked in Lean. In particular no assumption about primes or generators has been added as a Lean axiom.

## Consequences

Set
\[
   z=U-3D,\qquad X=3D-S,\qquad Y=T-3D .
\]
Then
\[
 \left(\frac{T}{3}\right)^3+\left(\frac{S}{3}\right)^3
       +3z\left(\frac{T}{3}\right)\left(\frac{S}{3}\right)=n,\qquad
 n=z^3+D(X^2-XY+Y^2),\qquad Y-X=3(z+D).
\]

* For each integer \(z_0\), there are such rows with \(z\equiv z_0\bmod M\).
* If \(n\equiv\pm1,\pm2,\pm3\bmod9\), there are such rows with \(X+Y\equiv D\bmod M\).

Both conclusions allow \(|S|\) arbitrarily large. They are separate choices of the marks. The first replaces the wrong residue at \(3\parallel n\) in the integral Hesse construction. Indeed integral Hesse inputs \(t,s\) at that level are opposite units modulo three, hence \(n=t^3+s^3+3tsz\equiv-3z\bmod9\). An actual summand must instead satisfy \(n\equiv3z\bmod9\).

The two approximations in this paper occur in different orientations. For noncube \(n\) the [slope bound](Dec29ICN.md) applied at level \(27n\) gives \(|T|\asymp_n |S|^\rho\) and then \(|z|\asymp_n |S|^{2+\sqrt5}\). The rational norm row with \(X'=-S/3-z,\ Y'=(T-S)/3,\ d'=U-z\) has \(X'+Y'-d'=-S\). For the integral orientation above, \(X+Y=T-S=o(|z|)\) but \(D\sim-z/3\). In particular its coefficient congruences alone do not give equality as \(|S|\) tends to infinity. Equality would imply \(4X+2Y+3z=0\).

The starting point for the denominator condition is [the circulant incidence](Dec26MACirculant.md). The earlier [degree-six exchanges](Dec26MACluster.md) supply unbounded Hesse denominators, with a prescribed class for \(z\) modulo three. Here the denominator is exactly three in both coordinates and the two unit inputs can be specified independently modulo \(M\) subject to their sum being divisible by three.

## Prime supply on paper

Fix \(p=27|n|\), \(M=3^{k+1}\) and two residues \(a,b\bmod M\) with \(3\nmid a,\ b\equiv-1\bmod3\). We prove the hypothesis called PrimeInput in [Back](Dec29ICNBack.lean), with Ample defined in [Level](Dec29ICNLevel.lean).

Select four distinct primes \(r_i>p^2+1\), all \(2\bmod3\). Take \(r_1\equiv a\) or \(-a\bmod M\) with the sign giving this class, and \(r_2,r_3,r_4\equiv-1\bmod M\). This is possible by Dirichlet's theorem on progressions. Write \(\mathcal R=\{r_i\}\). For **any** choice of exponents \(A_r\ge0\) we claim there is a prime \(\ell>p\) with
\[
 \ell\equiv b\pmod M,\qquad
 \ell^3\equiv-p^2\pmod{r^{A_r}}\quad (r\in\mathcal R)
\]
and an integer \(K\) such that for every \(v\) prime to \(\ell\) there is a signed integer \(x\) with
\[
 x\mid\prod_{r\in\mathcal R}r^K,\qquad
 x\equiv a\bmod M,\qquad \ell\mid x^3+v.
 \tag{P}
\]

First strengthen the congruences at \(r\) to exponent \(\max(1,A_r)\). The cube map on units is bijective since \(3\nmid r(r-1)\). The required root is different from one modulo \(r\) by \(r>p^2+1\). Adjoin \(\ell\equiv3\bmod16\) and combine by CRT to a single progression \(u\bmod V\), with \(16\mid V\), \((u,V)=((u-1)/2,V)=1\). For any prime \(\ell\) in this progression and any \(r\in\mathcal R\), quadratic reciprocity gives
\[
 \left(\frac{r}{\ell}\right)
 =\left(\frac{-1}{r}\right)\left(\frac{\ell}{r}\right)
 =\left(\frac{-1}{r}\right)\left(\frac{-p^2}{r}\right)=1 .
\]

By [Heath-Brown's Lemma 3, as restated by Murty and Sivaraman, Lemma 7](https://arxiv.org/pdf/2209.04809#page=4), for all sufficiently large \(H\) there are \(\gg_{u,V}H/\log^2 H\) such primes between \(H^{7/8}\) and \(H\) for which every prime divisor of \(J=(\ell-1)/2\) exceeds \(H^{1/4}\). In the two-factor alternative of that lemma the smaller specified exponent is strictly greater than \(1/4\), and the complementary factor is \(\gg H^{7/8-1/2}\).

For one of these primes the four \(r_i\) generate all the squares modulo \(\ell\). Otherwise the subgroup they generate would have order at most \(H^{3/4}\) for each prime in the count. Put \(W=\lceil H^{3/16}\rceil\). Two distinct exponent vectors in \(\{0,\ldots,W\}^4\) would give the same product of the \(r_i\) modulo \(\ell\). Subtract the exponent vectors and cancel common factors. The prime then divides one of \(O(W^4)\) nonzero differences of coprime products, each with logarithmic size \(O_{\mathcal R}(W)\). These integers together have \(O_{\mathcal R}(W^5)=O_{\mathcal R}(H^{15/16})\) distinct prime divisors, too few.

Choose this \(\ell\). Since \(\ell\equiv-1\bmod3\), take a cube root \(c\) of \(-v\bmod\ell\). As \(\ell\equiv3\bmod4\), write \(c=\epsilon\prod r_i^{j_i}\bmod\ell\) with \(\epsilon=\pm1\). The exponents can each be varied by \(J\). The integer \(J\) is coprime to \(\varphi(M)=2\cdot3^k\). Hence prescribe \(j_1\equiv1,\ j_3\equiv j_4\equiv0\bmod\varphi(M)\) and \(j_2\equiv0\) or \(1\bmod\varphi(M)\), choosing the last sign to obtain \(x=\epsilon\prod r_i^{j_i}\equiv a\bmod M\). The exponents can all be taken between zero and \(K=J\varphi(M)\), proving (P). This uniform bound in \(v\) permits choosing the depth before the actual seed.

## Coefficients at variable depth

Let \(\tau=1+\phi,\ \phi^2=1+\phi\), and write \(\tau^i=E_i+H_i\phi\). Then \(E_0=1,H_0=0\), and
\[
 E_{i+1}=E_i+H_i,\qquad H_{i+1}=E_i+2H_i.
\]
Set \(p_i=p^{E_i},\ h_i=p^{H_i}\). Then \(p_{i+1}=p_i h_i,\ h_{i+1}=p_{i+1}h_i,\ p_{i+2}=p_{i+1}^2h_i\).

The desired terminal seed at depth \(m=1+Lt\) is \((x,\ell)\) with
\[
  \ell\mid x^3+p_m,\qquad x\mid \ell^3+p_{m+1}.
\]
The first divisibility is provided by (P) after the depth is chosen. To handle the second we will prescribe the coefficient \(p_{m+1}\) to arbitrary prime-power precision in a fixed neighborhood of \(p^2\).

Take \(L\) a positive multiple of any specified integer, and also a multiple of the order of \(\tau\) modulo both \(r^2\) and \(r-1\) for all \(r\in\mathcal R\). The order exists since the norm of \(\tau\) is one. Write
\[
  \tau^L=1+r^{a+1}W,\qquad
  p^{r(r-1)}=1+r^c P,\qquad
  a\ge1,\quad c\ge2 ,
\]
with \(r\nmid W\) in the quadratic ring and \(r\nmid P\). These orders are finite by the growth of \(\tau^L\) and \(p>1\), and the second exponent is at least two by Fermat's theorem and binomial expansion. Let \(g\) denote the constant coordinate of \(\tau^2W\). If \(W=w_0+w_1\phi\), expansion of the norm gives \(2w_0+w_1\equiv0\bmod r\). Hence \(g=2w_0+3w_1\equiv-4w_0\ne0\bmod r\).

Put \(f(t)=p^{E_{2+Lt}}\) and \(A_r=a+c\). For any nonnegative integers \(t,i,u\),
\[
  f(t+r^i u)-f(t)
     \equiv -r^{A_r+i}u f(t)P g \pmod{r^{A_r+i+1}} .\tag{L}
\]
Indeed for \(b\ge2\) the binomial theorem and induction in \(j\) give
\[
 (1+r^bX)^{r^j u}\equiv 1+r^{b+j}uX\bmod r^{b+j+1}
\]
in either ring. Apply this first to \(\tau^L\), multiplying by \(\tau^{2+Lt}\). The difference of the two \(E\)-exponents is \(r^{a+1+i}J'\) with \(J'\equiv ug\bmod r\). The difference is also divisible by \(r-1\) by the chosen period. Thus \(J'=(r-1)j\) where \(j\ge0,\ j\equiv-ug\bmod r\). Apply the binomial congruence to \(p^{r(r-1)}\) with exponent \(r^{a+i}j\) to prove (L).

Now take \(\ell,K\) given by (P) for these \(A_r\). At every \(r\), \(r^{A_r}\mid f(0)+\ell^3\), so the same holds at every \(t\) by (L). The slope in (L) is a unit. This permits one more digit at a time, even if each increment is required to be divisible by the product of the already treated prime powers. Thus there are arbitrarily large \(t\) with
\[
 \prod r^K\mid f(t)+\ell^3 .
\]
The precise lifting calculation is in [Linear](Dec29ICNLinear.lean), [Fib](Dec29ICNFib.lean), [Rise](Dec29ICNRise.lean), [Period](Dec29ICNPeriod.lean) and [Joint](Dec29ICNJoint.lean). For \(m=1+Lt\), take \(x\) from (P) with \(v=p_m\). Both terminal divisibilities now hold and \((x,\ell)=1\). Furthermore the bound on \(|x|\) is independent of \(t\). Taking \(t\) sufficiently large ensures \(m-1>(\ell+1)(|x|^3+1)\).

## Prescribing the initial pair

First construct the level \(-|n|\). Starting with \((t_0,s_0)\) modulo \(M\), move the residue state \((u,v)\) at depth \(i\) to
\[
  \left(v,\frac{v^3+p_{i+1}}u\right).
\]
Both entries stay units at three. Together with \(p_i,h_i\) modulo \(M\), the state follows a deterministic map on a finite set. At depths \(3j+1\) its second entry is \(-1\bmod3\), since the transition modulo three is \((u,v)\mapsto(v,uv)\) on units. Eventual periodicity therefore gives some \(D_0>0\) divisible by three and a fixed pair \(a,b\bmod M\) at every sufficiently large depth \(1+D_0j\), with \(b\equiv-1\bmod3\).

Use these marks for (P) and require \(D_0\mid L\) above. Starting at the resulting seed \((x,\ell)\) at depth \(m\), move backwards from depth \(i+1\) to \(i\) by
\[
    (X,Y)\longmapsto\left((X^3+p_{i+1})/Y,\ X\right).
\]
The [integer exchange](Dec29ICN.md) preserves the adjacent divisibilities and coprimality, and backwards reduction recovers the prescribed residues. The first new coordinate has absolute value greater than \(p_{m-1}(|x|^3+1)\) by the size condition on \(m-1\). Thereafter the same growth inequalities as in the earlier construction give the claimed bounds at depth zero, with \(|S|\ge m-1\).

The final pair satisfies \(T^3+S^3+p=TSR\) for an integer \(R\). Write \(T+S=3U\). We have \(TS(R+9U)=27(U^3+|n|)\), so \(R+9U=27D\) for some integer \(D\) because \(T,S\) are units at three. This gives the required row. For \(n>0\) prescribe the negatives of the two input residues and negate the four outputs. See [Level](Dec29ICNLevel.lean), [Mark](Dec29ICNMark.lean), [Back](Dec29ICNBack.lean) and [Third](Dec29ICNThird.lean).

## Two choices of marks

For any \(s,u,d\) with \(3\nmid s\) and \(n\equiv u^3-d(3u-s)s\bmod M\), prescribe \(T,S\) modulo \(3M\) as \(3u-s,s\). Then \(U\equiv u\bmod M\) and \(D\equiv d\bmod M\) by cancelling \(TS\).

For a prescribed \(z_0\), set \(s=1,\ u=z_0+3d\). The congruence for \(d\) is of the form
\[
   a+d+3P(d)\equiv0\bmod M
\]
with integral polynomial \(P\), so iteration of \(d\mapsto-a-3P(d)\) gains a digit each time.

For the coefficient match choose \(r=\pm1,\ u=0,\pm1\) such that \(n\equiv u^3-2r^3\bmod9\). This is possible precisely in the six nonzero admissible residue classes. Put \(s=r+3v,\ d=3u-2s\). The difference \(u^3-d(3u-s)s-n\) divided by nine is an integer polynomial of the form \(a+v+3P(v)\), giving the congruence by the same argument. Then \(X+Y=T-S=3U-2S\equiv D\bmod M\).

See [Local](Dec29ICNLocal.lean), including the Lean statements prescribed, any_z and norm_mark, conditional on PrimeInput as proved on paper above.
