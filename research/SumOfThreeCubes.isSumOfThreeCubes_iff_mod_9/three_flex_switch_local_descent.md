# Exactly three changes by radial multiplication can remove a generic pole

Let $n\ne0$ be an integer which is not a rational cube. Fix a rational triple $P$ on $x^3+y^3+z^3=n$, and a prime $p>3$ with $p\nmid n$ and $e=v_p(D(P))>0$. Suppose the projective reduction of $P$ has three nonzero, pairwise distinct spatial coordinates. On writing $E_z(P)$ for the radial plane with fixed ratio $z/(x+y)$ through $P$, its marked origin is $O_z=[1:-1:0:0]$. Define $E_x,E_y$ by permutation. A move takes a nonzero integer multiple on one of these planes, using its own marked origin and keeping the target $n$.

* If $n$ is a cube modulo $p$, a sequence of three moves starting at the **prescribed** $P$ produces a rational point integral at $p$. Every sequence of at most two moves through affine points leaves a denominator at $p$.
* If $n$ is a noncube modulo $p$, every finite sequence of such moves through affine points leaves a denominator at $p$.
* Given any finite set of primes satisfying the first hypothesis for the same $P$, the **same three moves** clear all of them. The multipliers can be chosen by congruences. This supplies simultaneous local integrality and leaves the sizes and prime factors of the new global denominator open.

Here distinct spatial coordinates means distinct modulo $p$ in one, hence every, common projective scaling. These statements concern the semigroup formed by the specified elliptic multiplications. The rational moves use ordinary elliptic arithmetic on three successive planes. [Radial equations and inverse coordinates](radial_smooth_descent.md)

## The first two moves

Write $\lambda=z/(x+y)$. The initial plane has good reduction. Indeed $x+y$, in primitive projective coordinates at $p$, is nonzero since the third coordinate is nonzero on the Fermat boundary. The identity $4n=(1+4\lambda^3)(x+y)^3+3(x+y)(x-y)^2$ and the distinctness of $x,y$ show $1+4\lambda^3$ is a unit. Also $\lambda$ and $1+\lambda$ are units. For the latter, a zero of $x+y+z$ on the Fermat boundary satisfies $3xyz=0$.

On a good radial plane the three boundary points form a finite étale subgroup of order three. The reduction of $P$ is a nonidentity member, with a unique boundary lift over $\mathbb Q_p$. Contact with the boundary is simple in the uniformizer given by the last homogeneous coordinate on a unit chart. Subtracting the lifted boundary point therefore gives an element of formal depth $e$. Multiplication by three preserves this depth. Hence $Q=[3]P$ on $E_z(P)$ is an affine point specializing to $O_z$ at depth $e$. In the chart with first coordinate one put $W=1/x(Q)$ and $u=(x(Q)+y(Q))/x(Q)$. The local surface equation reads
$$
3u-3u^2+(1+\lambda^3)u^3=n W^3 .
$$
It follows that $v_p(W)=e$, and that $x(Q)+y(Q)$, $z(Q)$ and $x(Q)+y(Q)+z(Q)$ all have valuation $2e$.

Switch to the plane $E_x(Q)$ and put $\mu=x(Q)/(y(Q)+z(Q))$. Then $v_p(1+\mu)=3e$. The plane has good reduction since $\mu\equiv-1\bmod p$ and $1+4\mu^3\equiv-3\bmod p$. Let $T$ be the boundary lift of $O_z$ on this plane. It has order three with respect to the new origin $O_x$. In the chart $X=1$, write $Z=z/x$ and $W=1/x$. On the entire plane
$$
 f(Z)=1+(\mu^{-1}-Z)^3+Z^3=nW^3 .
$$
The constant $f(0)$ has valuation $3e$ and $f'(0)$ is a unit. The boundary coordinate $\zeta=Z(T)$ has valuation $3e$. For points in this residue disk, $v_p(Z-\zeta)=3v_p(W)$. In particular $W$ is a uniformizer at $T$ on the smooth integral model.

Choose $b\equiv1\bmod3$ with $v_p(b)=2e$. If $R=[b]Q$ on this second plane then $R$ reduces to $T$, $v_p(W(R))=3e$ and
$$
 \frac{W(R)}{p^{2e}W(Q)}\equiv \frac{b}{p^{2e}}\pmod p .
$$
Translation by $T$ identifies $W$ with a formal parameter up to a unit linear coefficient. The elliptic formal logarithm on depth at least one preserves the leading coefficient and identifies multiplication with ordinary scalar multiplication. This proves the congruence, including the case where $p\mid b$. Since $Z(R)\equiv\zeta\bmod p^{3e+1}$, the affine unit $z(R)=Z(R)/W(R)$ can be assigned **any** nonzero residue by varying $b/p^{2e}\bmod p$. Choose a cube root of $n$. Thus $t=v_p(n-z(R)^3)\ge1$, finite because $n$ is a rational noncube. The formal logarithms also ensure that all intermediate points used here are affine. [Formal groups, Chapter IV](https://www.pdmi.ras.ru/~lowdimma/BSD/Silverman-Arithmetic_of_EC.pdf)

## The third move

Now $x(R),y(R)$ have valuation $-3e$ and are opposite to leading order. The factorization $n-z^3=(x+y)(x^2-xy+y^2)$ gives $v_p(x(R)+y(R))=6e+t$. On $E_z(R)$ write $Jz=I(x+y)$ primitively, $j=v_p(J)=6e+t$, $p\nmid I$ and $h=(x+y)/J=z/I$. At $R$, $h$ is a unit. On the good twist $Y^2=X^3+1$ over a finite local extension choose $\theta^6=-432J^3n^2(J^3+4I^3)$, with $v_p(\theta)=j/2$. The normalized coordinates and their inverses are
$$
X=\frac{12Jn}{h\theta^2},\quad Y=\frac{36J^2n(x-y)}{h\theta^3},
\qquad h=\frac{12Jn}{\theta^2 X},\quad x-y=\frac{\theta Y}{3JX}.
$$
Here $v_p(X)=0$ and $v_p(Y)=t/2$. The good reduction of $R$ is nonzero two-torsion. At its unique two-torsion lift, $Y$ is an integral local parameter because the short abscissa is a unit and $p>3$. The formal distance has valuation $t/2>1/(p-1)$. Multiplication by any odd $c$ with $v_p(c)=3e$ fixes the two-torsion lift and increases this valuation to $3e+t/2=j/2$ by the formal logarithm. Both inverse formulas now give integral coordinates. The finite positive formal depth prevents the multiple from being a boundary point. This proves the third-step assertion.

For several eligible primes impose $b\equiv1\bmod3$ and the required residues $b\bmod p^{2e+1}$ simultaneously. The desired last multiplier can be the product of the $p^{3e}$ over the selected primes. All the planes and multipliers occur over $\mathbb Q$. For every admissible noncube target, the prime-producing charts give arbitrarily large primes $p\equiv2\bmod3$ with eligible points. The finitely many incidences of the geometric boundary with a coordinate zero or a coordinate diagonal are excluded by the irreducible boundary and its rational tangent-plane equation. This produces examples on every stated level. [Prime-denominator construction](prime_progressions_uniform.md)

## Optimality and the noncube residue

At a generic boundary point all three radial planes have good reduction, by the same calculation with coordinates permuted. An index prime to three sends that reduction to itself or its image under a coordinate interchange, since elliptic negation swaps the two undistinguished coordinates. An index divisible by three sends it to the chosen rational flex. Thus the first move either retains a generic point of the original permutation orbit or reaches the marked flex on its good plane. In the latter case the two other radial planes have slope congruent to $-1$ and good reduction, and the original plane is still good. On all these good planes the boundary is a subgroup. This proves the two-move lower bound.

Suppose $n$ is a noncube modulo $p$. Once a reduction is a rational flex, the two planes with different marked flexes have good reduction and their three boundary residues are exactly the three rational flexes. On the remaining plane, say with the small coordinate $z$, if $p\mid J$ there cannot be a local integral point, since $x+y\equiv0\bmod p$ would force $z^3\equiv n$. Every pole on such a plane reduces to $O_z$. If $J$ is a unit, then $z=\lambda(x+y)$ with $\lambda\in\mathbb Z_p$. Near $O_z$, the above local equation gives $v_p(h)=2v_p(D)>0$. On the integral short model the abscissa $12Jn/h$ has negative valuation. All affine multiples stay in its formal subgroup. A short-model point of depth $a>0$ has abscissa and ordinate valuations $-2a,-3a$, so the inverse spatial coordinates again specialize to $O_z$, also when the model has bad reduction. These possibilities give induction on the length of the sequence.

At level $7$, take $P=(-2,4,21)/11$. The multipliers $3,847,1331$ on the successive planes $E_z,E_x,E_z$ give denominator exponents $1,1,3,0$ at 11, including the input. At the penultimate point $z\equiv6\bmod11$ and $6^3\equiv7\bmod11$. The last point has spatial residues $(5,6,6)$. Lean checks the exact first step and the leading congruences deciding $847$. Finite-precision evaluation in $\mathbb Q_{11}$ independently reproduces all four denominator exponents. The computation leaves the ordinary rational denominator of the last point unevaluated. [Lean arithmetic](ThreeFlexSwitch.lean) · [PARI/GP replay](three_flex_switch_example.gp)
