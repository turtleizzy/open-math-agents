# Three sextic factors at a prescribed integer level

Write $n$ for a nonzero signed integer outside $4,5\bmod 9$. Given a nonzero modulus $m$, consider the system
$$
  3xyz=S^3-n,\qquad x+y+z\equiv2S\pmod m,\qquad
  E=x+y+z-2S .                                                   \tag{1}
$$
We also require the plane of total $S$ on the original level to have integral points over $\mathbb Z_p$ at every prime. The variables $x,y,z$ in (1) are candidate **pair sums**.

**Approximation theorem (Lean).** Let $3XYZ=1$ with real $X,Y,Z$, and let $\mathcal D$ be any open neighborhood of $(X,Y,Z)$. For every $m$ there are solutions of (1) with the local plane condition, arbitrarily large $|S|$, and
$$
                         (x/S,y/S,z/S)\in\mathcal D.
$$
In particular $E/S$ can be put in any nonempty open interval. For each integer $D>0$ one can attain
$$
                     0< D|E| < |S|,\qquad m\mid E .
$$
The existence of these last approximations for all $m,D$ at unbounded heights is **equivalent to admissibility** of $n\ne0$.

**A quantitative result on paper.** Suppose also $X+Y+Z=2$. Fix either sign, any $\epsilon>0$, and all the data above. For **every** sufficiently large $H$, at least
$$
                       \gg H^{1/12}/\log H
$$
distinct integer totals satisfy $H\le |S|\le2H$ and have solutions as above with the chosen sign of $E/S$ and
$$
                       0<|E|\ll H^{1-5/108+\epsilon}.
$$
Constants can depend on all the fixed data including the modulus.

**What is missing.** The condition $|E|<|m|$ in (1) would give $E=0$. Then the three integers $S-x,S-y,S-z$ have sum $S$ and cube sum $n$. Every actual solution gives $E=0$ by taking the complementary pair sums. The results above allow errors larger than $|m|$.

The Lean namespace is `ThreeCubesResearch.Dickson`. See [approximate](Dec27DicksonDirection.lean), [defect_window and relative](Dec27DicksonGap.lean) and [the two equivalences with the original predicates](Dec27DicksonExact.lean). In the last file the equivalence about relative errors is proved. The separate equivalence about absolute errors is a criterion. Neither asserts the absence of a nonzero gap in general.

## A degree-six total and its three factors

Choose an integer $l\ge2$. With $t$ an indeterminate put
$$
 \begin{aligned}
 \rho&=n^2 l^3,& P&=1+8\rho,& L&=4l(\rho-1),& h&=n^2L,\\
 R&=n^2 L^2 t^2-P,& P S(t)&=n(t^2R^2-L).
 \end{aligned}
$$

Use the free cubic order with $\theta^3=n$ and norm $N$. This includes reducible orders. Set
$$
 u=-n+2n^2l^2\theta+2nl\theta^2,\quad
 A(t)=N(R-L\theta^2),\qquad B(t)=N(ht^2+ut+\theta^2).
$$
The design condition is $u^2=n^2P+h\theta^2$. Thus the two side factors before taking norms multiply to $n\theta+n^2 t^2(R+L\theta^2)$. Multiplying by $R-L\theta^2$ now gives $nP(S(t)-\theta)$. Taking norms proves
$$
                    A(t)B(t)B(-t)=(nP)^3(S(t)^3-n).                \tag{2}
$$
Here is what makes (2) useful. If $j$ is any nonzero integer prime to $nh$ and $v^3\equiv n\bmod j$, then we can force $j\mid A(t)$ by prescribing $ht\equiv u(v)\bmod j$. In fact $n^2 R\equiv h v^2$ gives $R\equiv L v^2$. Also, as $t\to+\infty$,
$$
       A(t)/S(t)\to nP L^2,\qquad B(\pm t)/S(t)\to nP/L .
$$
All three factors thus have the scale of a pair sum. [Order identities](Dec27Dickson.lean) · [Growth](Dec27DicksonLimits.lean)

## Integrality

There is one choice of $l$ and one progression of $t$ modulo $1890P$ that give integral $S(t)$ and everywhere locally soluble planes for all $t$ in the progression. Here are details of the construction.

* At 3 take a good total $s\bmod 27$ as in the [local plane theorem](total_sum_local_progression.md), choosing zero for $9\mid n$. One has $s\equiv n\bmod3$. The finite check in [prepare27](Dec27DicksonLocal.lean) chooses $l\bmod27$ so that $P\equiv1\bmod3$ and $Ps\equiv n(R(1)^2-L)\bmod27$.
* Lift $l$ to a positive multiple of 70 at least two. Then $P\equiv1\bmod70$. Take $t\equiv1\bmod1890$. At 2, 5, 7 this gives $S\equiv n$, always locally soluble by a smooth point. The known total-plane result covers every prime at least eleven.
* Impose $3t\equiv8nl^2\bmod P$. This is compatible with the preceding condition. Modulo $P$ we have $2L\equiv-9l$, $9t^2\equiv-8l$, $4R\equiv9$, and hence $16t^2R^2\equiv16L$. Since $P$ is odd we get an integer total.

See [chart](Dec27DicksonIntegral.lean). Enlarge $m$ to a multiple of three if needed. Fix $w$ in this progression with $S_0=S(w)$ so large in absolute value that $K=S_0^3-n\ne0$. Write $A_0=A(w), B_0=B(w), C_0=B(-w)$. These are nonzero by (2).

We can choose nonzero integers $a,b,c,d,e,f$ satisfying
$$
         3abc=K,\qquad da+eb+fc=2S_0,\qquad def\equiv1\bmod m.
$$
Indeed approximate the three local coordinates modulo $3mK$, with the last coordinate given by the exact total. The three complementary pair sums now add to $2S_0$ and three times their product is $K(1+3mj)$ for some integer $j$. Split $1+3mj$, coprime to three, across the three pair sums, as $d,e,f$. The remaining factors are $a,b,c$. [Local.seed](Dec27DicksonSeed.lean) · [Base](Dec27DicksonBase.lean)

## Transferring two pairs of divisors

Put $G=(nh)(1890P)(mA_0)(mB_0)(mC_0)$. Given any open real interval we can find nonzero $r,p$ with $r/p$ in that interval, coprime to each other and to $G$, and
$$
       r\equiv ep\bmod m,\qquad n\text{ a cube modulo } r,\qquad
       p\text{ a prime dividing a value of }B.                       \tag{3}
$$
The same assertion holds with $G$ multiplied by any fixed nonzero integer.

To see this, choose a smaller interval avoiding integers and zero. By changing signs it suffices to handle a positive interval and an arbitrary invertible target class for $r$ modulo $m$. For each such class, lift it to a unit modulo $|mG|$, and write $M=|mG|$.
Choose $z_0$ with $z_0^3-n$ a unit modulo $M$, possible prime by prime. Dirichlet's theorem gives a signed prime $\pi$ with $|\pi|\equiv2\bmod3$, such that $\pi(z_0^3-n)$ has the lifted class. Prescribe $z\equiv z_0\bmod M$ and avoid $z^3\equiv n\bmod\pi$, using bijectivity of cubing. Then $r=\pi(z^3-n)$ works arithmetically. One can take $z$ in a progression tending to infinity with the sign of $\pi$, so the positive values of $r$ have successive ratios tending to one. Thus for all sufficiently large $p$ we can hit the desired interval for $r/p$, uniformly over the finitely many classes. Choose such a prime divisor of $B$ by Schur's theorem and take the class $ep\bmod m$. Avoiding integer ratios ensures $p\nmid r$. The Lean proof of Schur's theorem includes the source credit from the Left to Solve wiki.

[Prime supply](Dec27DicksonSchur.lean) · [Progression estimates](Dec27DicksonLead.lean) · [Unit classes](Dec27DicksonWindow.lean) · [Ratio choice](Dec27DicksonSwap.lean)

Choose a second pair $s,q$ in the same way, using $f$ in place of $e$, avoiding the first two factors. We can then impose
$$
 t\equiv w\bmod G,\qquad rs\mid A(t),\qquad p\mid B(t),\qquad q\mid B(-t)
$$
on a progression modulo $|G r s p q|$. Take
$$
 x=a\,\frac{A(t)}{A_0}\frac{pq}{rs},\qquad
 y=b\,\frac{B(t)}{B_0}\frac r p,\qquad
 z=c\,\frac{B(-t)}{C_0}\frac s q .                               \tag{4}
$$
These are integers. For instance $A(t)/A_0$ is integral and congruent to one modulo $m$ since $mA_0\mid G$, and coprimality ensures the quotient is still divisible by $rs$. Hence $x,y,z$ reduce to $da,eb,fc$ modulo $m$. We have $S(t)\equiv S_0\bmod m$ since $mP\mid G$. Equation (2) supplies the exact product in (1).

Write
$$
 (X_0,Y_0,Z_0)=
 \left(\frac{anP L^2}{A_0},\frac{bnP}{L B_0},\frac{cnP}{L C_0}\right).
$$
Then $3X_0Y_0Z_0=1$. With $u_1=r/p,\ u_2=s/q$ the normalized factors tend to
$$
             \left(X_0/(u_1u_2),Y_0 u_1,Z_0 u_2\right).
$$
Choosing $u_1,u_2$ in sufficiently small open intervals proves the approximation theorem. For $E/S$ near a specified value $\delta$, take $X=-1$, and $Y,Z$ of product $-1/3$ and sum $3+\delta$.

[Transfer lemma](Dec27DicksonPatch.lean) · [Simultaneous congruences](Dec27DicksonPair.lean) · [Product and recovery](Dec27DicksonRow.lean) · [Real parameters](Dec27DicksonShape.lean)

## Quantitative version

The rest of this note is a paper proof. Permute the factors so that $Z<0$ and $X,Y$ have opposite signs. This is possible since three positive factors would have sum at least $3^{2/3}>2$ by the arithmetic-geometric mean inequality. Apply the corresponding permutation to the open set.

Fix the second pair $s,q$ first, with $u_2=s/q$ sufficiently close to $Z/Z_0$. Put $Z'=Z_0u_2$. The two real roots of
$$
                    T^2-(2-Z')T+1/(3Z')=0
$$
are distinct, nonzero and of opposite signs. Take the one close to $Y$ and denote it by $\lambda Y_0$. By continuity the limiting triple at $(\lambda,u_2)$ is still in the prescribed open set, has sum two, and $\lambda\ne0$. The derivative of the normalized limiting error
$$
             g(v)=X_0/(v u_2)+Y_0v+Z'-2
$$
at $\lambda$ is nonzero since the first and second factors have opposite signs.

We show that for either chosen side of $\lambda$, each sufficiently large prime $p$ dividing a value of $B$ permits a choice in (3), avoiding $sq$ as well, with
$$
              p^{-1}\ll |r/p-\lambda|\ll p^{-5/9+\eta}             \tag{5}
$$
for any fixed, arbitrarily small $\eta>0$. Take $M=|mGsq|$. Choose a signed prime $\pi$ as above in a unit class modulo $M$ lifting $ep\bmod m$. Thus $\pi$ is from a fixed finite list. Put $D=M|\pi|$. Choose $U\equiv1\bmod D$ within $D$ of the real cube root of $\lambda p/\pi$. Then
$$
          |U|\asymp p^{1/3},\qquad
          V_0=\sqrt[3]{(U^3-\lambda p/\pi)/n}=O(p^{2/9}).
$$
Choose $V$ a multiple of $D$ coprime to $U$ on the desired side of $V_0$ at distance between $1$ and $p^\eta$, and set $r=\pi(U^3-nV^3)$. Here the side for $V$ accounts for the sign of $-\pi n$.

Indeed inclusion-exclusion on $V/D$ over an interval of length $J\asymp p^\eta$ gives
$J\prod_{\ell\mid U}(1-1/\ell)+O(2^{\omega(|U|)})$ candidates, with $\ell$ running through primes and $\omega$ counting distinct prime factors. The product is at least $2^{-\omega(|U|)}$ and $2^{\omega(|U|)}=p^{o(1)}$ by bounding the product of the distinct primes below by $\omega(|U|)!$. This proves existence. Since $V$ is invertible modulo $U^3-nV^3$ and this modulus is prime to $\pi$, we get a cube root of $n$ modulo $r$. The class of $r$ is that of $\pi$ modulo $M$. The lower estimate in (5) follows from $|V^3-V_0^3|\ge |V-V_0|^3/4$, the upper from $|V_0|\ll p^{2/9}$ with $\eta<2/9$. For large $p$, $r/p$ cannot be an integer, including when $\lambda$ is an integer, by the strict one-sided approximation. Thus all coprimalities hold.

Take $R_*=c_*H^{1/12}$ with $c_*>0$ sufficiently small and fixed. There are $\gg R_*/\log R_*$ primes in $[R_*,2R_*]$ dividing some value of $B$. Indeed take primes splitting completely in its splitting field, dropping finitely many primes dividing leading coefficients and denominators. Here we use the [Chebotarev density theorem for a fixed number field](https://www.college-de-france.fr/media/jean-pierre-serre/UPL9140953003901187132_14___Lectures_on_N_X.pdf#page=24).

For each such prime take the progression for (4). Its step is $O(R_*^2)$. Since $S(t)$ has degree six with nonzero leading coefficient, there is an interval of positive $t\asymp H^{1/6}$ of length $\gg H^{1/6}$ throughout which $H\le|S(t)|\le 2H$. Taking $c_*$ small enough, each progression meets this interval. The three normalized factors in (4) differ from their limits at $(r/p,u_2)$ by $O(1/t)=O(p^{-2})$ uniformly, by polynomial division and boundedness of the two ratios and their inverses. Therefore the sign of $E/S$ is the sign of $g'(\lambda)(r/p-\lambda)$ by the lower bound in (5), and
$$
                 |E|\ll H R_*^{-5/9+\eta}.
$$
This gives the claimed exponent by taking $0<\eta<\min(2/9,12\epsilon)$. To check multiplicity, each chosen $t$ can account for only boundedly many distinct $p\ge R_*$, since all divide the same nonzero $B(t)$ of size $O(H)$. There are at most six such $t$ per total. This proves the count.
