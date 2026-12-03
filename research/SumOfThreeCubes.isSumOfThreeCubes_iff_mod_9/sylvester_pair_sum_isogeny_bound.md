# Transferring a prime-fiber rank to a pair-sum plane

Fix a nonzero integer $n$. Let $p>3$ be prime. If a smooth integer pair-sum fiber at $n$ is rationally isogenous to the two-cube curve of $p$ or $p^2$, then
$$ p\le |n|+1. $$
Thus none of the large prime fibers supplied by the [almost-all theorem](sylvester_integral_coordinate.md) can transfer rank to any integer pair-sum fiber by a rational isogeny. The statement concerns all nonzero integer pair sums $d$. Curves of positive rank can also arise independently of an isogeny.

Put $x+y=d$ and $v=x-y$. The equation $3dv^2=4n-d^3-4z^3$ transforms under $X=-12dz$, $Y=36d^2v$ into
$$Y^2=X^3+432d^3(4n-d^3).$$
Smoothness here is equivalent to $d(d^3-4n)\ne0$. Write $E_b$ for $Y^2=X^3+b$. The curve of the prime power $p^j$ has the model $E_{-432p^{2j}}$, where $j=1,2$.

Here is the isogeny criterion used in the deduction. For rational nonzero $b,c$, $E_b$ and $E_c$ are rationally isogenous precisely when $c/b$ belongs to $\mathbb Q^{\times6}$ or $-27\mathbb Q^{\times6}$. To see necessity, let $K=\mathbb Q(\sqrt{-3})$ and take $u^6=c/b$. The isomorphism $\iota:(x,y)\mapsto(u^2x,u^3y)$ is defined over $\overline{\mathbb Q}$. Every geometric endomorphism of $E_b$ is defined over $K$, since the geometric endomorphism ring is $\mathbb Z[\zeta_3]$ and its generator acts by $(x,y)\mapsto(\zeta_3 x,y)$. If $\phi:E_b\to E_c$ is a rational isogeny, then $\iota^{-1}\phi$ is invariant under $G_K$. Composing with the surjective isogeny $\phi$ gives $\sigma(\iota)=\iota$ for every $\sigma\in G_K$. Both $u^2$ and $u^3$ belong to $K$, hence $u\in K$. Write $u=a+b'\sqrt{-3}$. The coefficient of $\sqrt{-3}$ in $u^6$ is $6ab'(a-3b')(a-b')(a+b')(a+3b')$. Its vanishing gives $u^6\in\mathbb Q^{\times6}\cup-27\mathbb Q^{\times6}$ by substitution. Conversely the first case gives the displayed isomorphism, and in the second an explicit rational three-isogeny takes $E_b$ to $E_{-27b}$. [Cremona and Freitas on sextic twists and the three-isogeny](https://ems.press/content/serial-article-files/38965#page=7)

Applying the criterion gives
$$ d^3(d^3-4n)=c\,p^{2j}u^6,\qquad c\in\{1,-27\},\quad u\in\mathbb Q^\times. $$
In the case $j=1$ the $p$-adic valuation of $d^3-4n$ is $2\bmod3$, so $p^2\mid d^3-4n$. For $j=2$ one can assume $p\nmid n$, since otherwise the desired bound already holds. Then $p\mid d$ is impossible: the left valuation would be $3v_p(d)$, whereas the right is $4\bmod6$. Consequently $v_p(d^3-4n)\equiv4\pmod6$, giving $p^4\mid d^3-4n$.

If $c=1$, set $v=p^j u^3$. Its square is integral, hence $v$ is an integer. With $a=d^3$ we have $(a-2n)^2-v^2=4n^2$. The absolute values $|a-2n|$ and $|v|$ have the same parity. Their half-sum and half-difference are positive integers of product $n^2$, so their sum is at most $n^2+1$. Thus $|a-4n|\le (|n|+1)^2$. If $c=-27$, then $a(a-4n)<0$ places $a$ between zero and $4n$, in either order, giving $|a-4n|\le4|n|\le(|n|+1)^2$. The nonzero integer $a-4n$ is divisible by $p^2$ and the bound follows. For $j=2$ and $p\nmid n$ the estimate even gives $p^2\le|n|+1$.

The pinned Lean kernel checks the complete arithmetic implication from either rational sextic ratio for $j=1$, including prime-square divisibility, rational-square descent, and the size bound. The geometric CM implication and the $j=2$ valuation argument are on paper. [SylvesterPairSumIsogenyBound.lean](SylvesterPairSumIsogenyBound.lean)
