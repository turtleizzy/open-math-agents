# An integral sum of two independent rational points with coprime denominators

Write $F(x,y,z)=x^3+y^3+z^3$. The [boundary transfer](Dec26GCDual.md) suggests studying total planes $x+y+z=U$ with a rational mark $H=(-U,U+h,U-h)$. On each of $\gg X^{1/3}$ distinct **squarefree** levels $0<n\le X$, $n\equiv6\pmod9$, we obtain a smooth elliptic plane section of $F=n$ on which

* $H$ and a second point $R$ are independent over $\mathbb Z$ and have coprime, nontrivial exact denominators,
* every nonzero multiple of each remains nonintegral at every prime of its original denominator,
* $H+R$ is an integral triple.

The denominators have sizes $\asymp n^{1/6}$ and $\asymp n^{1/3}$, respectively. Negating supplies negative levels of residue three. The [Lean file](Dec26GCTotal.lean) proves the polynomial identities for the triples and their sums, the coprimality certificates and the finite-field tests below. The elliptic and counting arguments are paper proofs.

## The plane and its marks

Take coprime odd positive $A>B$ with $A\equiv3$ and $B\equiv1$ modulo $555=3\cdot5\cdot37$. Put
$$
 U=A^2,\quad f=2A^2-B^2,\quad P=Bf,\quad h=P/A,\quad n=A^6+6P^2.
$$
Since $3\mid A$ and $3\nmid P$, the level is six modulo nine. Use complements $(u,v,w)=(U-x,U-y,U-z)$. The plane section becomes
$$
 u+v+w=2U,\qquad uvw=K=(U^3-n)/3=-2P^2.
$$
It is smooth since $K\ne0$ and $K\ne(2U/3)^3$. Take the flex with $u=0$ at infinity as origin. The coordinates
$$
 X=-K/u=-vw,\qquad Y=X(w-v)/2,
 \qquad Y^2=X^3+(UX-P^2)^2
$$
are induced by a projective linear change of variables, clearing $u$ in the two fractions. In particular the inverse is obtained from $u=-K/X$, $v+w=2U-u$ and $w-v=2Y/X$ for $X\ne0$. The integral Tate equation follows on taking $Z=Y-UX+P^2=-Xv$, giving $Z^2+(2UX+K)Z=X^3$.

The explicit integral point and the mark are
$$
 Q=(A^2-B^2,\ 2B^2-3A^2,\ 3A^2-B^2),\qquad H=(-A^2,A^2+P/A,A^2-P/A).
$$
In the $(X,Y)$ coordinates they become $(2f^2,-3f^3)$ and $(P^2/A^2,P^3/A^3)$. Their secant has slope $-(3A^3+B^3)/A$, since $A^2X(Q)-A^2X(H)=f^3$. Write $D_\pm=(A\pm B)(2A\pm B)$. The sum has $X(Q+H)=2B^2D_+$ and complements
$$
 (u,v,w)(Q+H)=\frac{(f^2,\ -2B(A+B)^3,\ B(2A+B)^3)}{D_+}.
$$
Changing $B$ to $-B$ fixes $Q$ and negates $H$, hence gives $R=Q-H$ with denominator $D_-$. Both formulas are exact since $f$ is coprime to $A\pm B$ and $2A\pm B$ by reduction and oddness of $B$. The denominator $A$ of $H$ is exact since $(A,P)=1$, and $(A,D_\pm)=1$. For example $A=3,B=1$ gives $n=2463$, $Q=(8,-25,26)$, $H=(-9,44/3,10/3)$ and denominators $D_-=10,D_+=28$.

## Persistence and independence

If a rational point on this plane has denominator divisible by $p$, exactly two complements have the same strictly negative valuation. This follows from their integral sum and integral nonzero product. Cyclically permute so the two are $v,w$. Then $X=-vw$ has negative valuation. On the integral Tate equation the point therefore lies in the formal subgroup reducing to the origin. The formal group of an integral Weierstrass equation gives a subgroup even at bad primes, so all multiples there reduce to the origin. No integral triple lies there since $X=-vw$ and $Z=-Xv$ would both be integral.

Cyclic permutation is translation by a point of order three. In fact it has no geometric fixed point, since equal coordinates are excluded and the three points at infinity are cycled. An automorphism of an elliptic curve is a translation followed by a group automorphism, and the difference of any nonidentity group automorphism from the identity is surjective. Thus removing the cyclic permutation after multiplication simply translates by some power of that permutation. Integral triples are preserved by all such powers. This proves the persistence assertion for any multiple, with points at infinity excluded from the integral locus.

To prove that $Q,H$ are independent, first the monic cubic $g(X)=X^3+(UX-P^2)^2$ has no root modulo five, hence no rational root. Thus no nonzero rational two-torsion exists. Modulo 37 it splits with distinct roots $9,25,33$, and $X(H),X(Q),X(Q+H)$ reduce to $28,23,19$. The differences $28-33,23-25,19-25$ are all nonsquares. For any finite double of a rational point the difference of its abscissa from each of the three Hensel-lifted roots must be a square in $\mathbb Q_{37}$. Indeed substitute the tangent line in the curve and evaluate the resulting monic cubic with its double root at the chosen lifted root. The tangent point itself cannot have that abscissa, by absence of rational two-torsion. Consequently none of $H,Q,Q+H$ is a rational double. Dividing out the common powers of two from any nontrivial relation on $Q,H$ now gives a contradiction by parity. Replacing $Q$ by $Q-H$ preserves independence.

## Squarefree levels and simultaneous denominator control

Take $A=3(I+8J)$, $B=I$, with $I\equiv1$, $J\equiv0$ modulo 1110. Use a small positive rectangle dilated by $Y$, with $I\asymp Y$ and $0<J<I/100$. The integer binary form
$$
 G(I,J)=\frac n3\frac A3\frac{A-B}{2}\frac{A+B}{4}(2A-B)(2A+B)
$$
has five pairwise nonproportional linear factors and one irreducible sextic. Indeed $n=A^6+24A^4B^2-24A^2B^4+6B^6$ is Eisenstein at three on setting $B=1$, and the substitution is invertible over $\mathbb Q$. The value at $(1,0)$ is $821\cdot1\cdot1\cdot1\cdot5\cdot7$, squarefree, so there is no fixed prime square in this progression. Modulo three the six normalized factors are $2,1,1,1,2,1$, respectively, throughout the progression. In particular $v_3(n)=v_3(A)=1$ and $3\nmid D_-D_+$. All normalized factors are odd.

By [Greaves's sieve for power-free values](https://academic.oup.com/qjmath/article-abstract/43/1/45/1705827), in the [congruence version of Lemma 6.2](https://academic.oup.com/imrn/article/2021/24/18411/5673238), $\gg Y^2$ pairs give squarefree $G$. A common prime of $A,B$ would exceed three and divide at least two factors. Thus the required coprimality holds. The four integers $n/3$, $A/3$, $D_-/2$, $D_+/4$ are squarefree, pairwise coprime and prime to six, so $n$ and $A$ are squarefree as well.

For distinct levels apply [Stewart and Xiao, Lemma 2.6 and (2.42)](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/ontherepresentationofkfreeintegersbybinaryforms.pdf) to the positive definite sextic $n(A,B)$. With $n\le X$ the number of values represented in more than one rational automorphism orbit is $O_\epsilon(X^{1/(2\sqrt6)+\epsilon})$. Each such value occurs only $X^{o(1)}$ times in our box. To see this, if $\theta$ is a root of $n(T,1)$ then $A-\theta B$ has norm $n$. At most $\tau(n)^6$ integral ideals have norm $n$, by prime ideal factorization. Generators of a given ideal in the box have ratios that are units bounded in every embedding since all conjugates of $A-\theta B$ have absolute value $\asymp Y$. Finitely many such units exist. Each nonexceptional value occurs a bounded number of times since automorphisms permute six distinct roots with finite scalar kernel. Taking $Y$ a sufficiently small constant times $X^{1/6}$ proves the claimed lower bound.

The construction varies the level. With $n>0$ prescribed, requiring a rational mark of this type forces $0<U\le n^{1/3}$ and $6U(n-U^3)$ to be an integer square. For instance $n=114$ fails this condition for all four candidate totals. The construction does not settle the general sufficiency direction.
