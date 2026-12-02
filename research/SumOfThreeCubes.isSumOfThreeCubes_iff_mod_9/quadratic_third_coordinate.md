# Rational families with a third coordinate of degree two

Let $n$ be a rational noncube. There exist rational functions $x(t),y(t),H(t)$ over the rationals with

$$
x(t)^3+y(t)^3+H(t)^3=n,\qquad \deg H=2
$$

if and only if $2u^3+w^3=n$ has a rational solution. Here the degree of a reduced rational function is the larger degree of its numerator and denominator. For $n=114$ the symmetric equation has no rational or quadratic point. Consequently every rational parametrization of a curve on this surface whose third coordinate varies has third-coordinate degree at least three. The same holds for each coordinate by symmetry. A degree-one parametrization would give a degree-two example by substitution. This result concerns identities in a free parameter and imposes no restriction on an isolated integer triple.

The construction below, the symmetric obstruction at 114 and selected arithmetic checks are verified in Lean. The divisor and elliptic-curve arguments establishing the converse are mathematical arguments outside those Lean files. [Tangent construction](QuadraticThirdTangent.lean) · [Symmetric obstruction](SymmetricPellObstruction.lean)

## Constructing the family

Start from $2u^3+w^3=n$, set $l=w^2/u^2$, and put

$$
h=\frac{6ut^2+12w+6ul^2}{3lt^2+l^3-4},\quad H=w+h,\quad
x=\frac{2u-lh+ht}{2},\quad y=\frac{2u-lh-ht}{2}.
$$

The line $x+y=2u-lh$ in these coordinates comes from the tangent plane at $(u,u,w)$. Direct expansion gives the required cube sum. Its third coordinate has degree exactly two. The determinant of the two linear polynomials in $t^2$, after multiplication by $u^5$, is $-12(u^3+w^3)(2u^3+w^3)$. The first factor can vanish only if $n=u^3$, and the second is the nonzero target. The formula works at $w=0$ as well.

## Obstruction to a quadratic base change

Write $k=\mathbb Q(z)$ and $d=n-z^3$. The generic Fermat curve with sum $d$ has short model $E:Y^2=X^3-432d^2$. A degree-two rational function $z=H(t)$ gives a quadratic extension $\mathbb Q(t)=k(\sqrt q)$ with $q\in\mathbb Q[z]$ squarefree of degree one or two, including a constant multiplier. This follows from the two geometric branch points of a degree-two map between projective lines. We prove that $E$ and its quadratic twist

$$
E^q:Y^2=X^3-432d^2q^3
$$

have rank zero over $k$ if the smooth plane cubic $S:2u^3+z^3=n$ has no rational point. Taking $q=1$ in the same calculation treats $E$.

A quadratic point of $S$ would give a rational point by intersecting $S$ with the line through the two conjugates. Its point or points over infinity have slope satisfying $(u/z)^3=-1/2$. The function field $L=k(u)$, $2u^3=d$, is cubic. Put $\theta=12qu^2$. Then $L=k(\theta)$, since $u^3=d/2$, and $\theta^3=432d^2q^3$. For a finite point $(X,Y)$ on $E^q$, the complete 2-descent homomorphism is represented by $X-\theta$ modulo squares in $L$. Its norm equals $Y^2$. The kernel of this homomorphism is $2E^q(k)$. [Function-field descent for these short equations](https://arxiv.org/abs/2306.11353)

The divisor of $X-\theta$ on $S$ is even at every closed point.

- At a zero of $d$ the cubic extension is totally ramified with one place of residue degree one, since $d$ has a simple zero.
- At a zero of $q$ the residue field has degree at most two over the rationals. The cubic $2u^3=d$ is irreducible there, since otherwise $S$ would acquire a point of degree at most two. The unique place has residue degree three.
- At infinity the equation for $u/z$ likewise gives one place of residue degree three.
- At all other places $q,d$ are units. The cubic defining $\theta$ has separable reduction. If $X$ has a pole, $Y^2=X^3-432d^2q^3$ forces the pole order of $X$ to be even. If $X$ is integral, every positive valuation of $X-\theta$ lies above the unique simple linear factor $\theta\equiv X$. Its residue degree is one, and all other factors have valuation zero.

In every case the norm-square identity gives the asserted parity. The divisor divided by two is rational of degree zero and defines a rational two-torsion class on the Jacobian of $S$. This Jacobian has short coefficient $-432(2n)^2=-12^3n^2$. A rational point of order two would make $n^2$, hence $n$, a rational cube. For 114 one can also check that $S$ has good reduction with 27 points over $\mathbb F_{37}$. [Fisher, Lemma 3.1 on diagonal cubics](https://www.dpmms.cam.ac.uk/~taf1000/papers/ceselmer.pdf#page=3)

The half-divisor is therefore principal over the rationals, by descent of rational functions or Hilbert 90. Thus $X-\theta=bv^2$ with $b\in\mathbb Q^\times$. Its norm forces $b^3$ to be a square in $\mathbb Q(z)$, hence $b$ is a rational square. This proves $E^q(k)=2E^q(k)$. Finite generation over the finitely generated field $k$ now gives rank zero. The rational rank over $k(\sqrt q)$ is the sum of the ranks of $E$ and $E^q$ over $k$, by the two eigenspaces for conjugation.

Finally a rational-function triple with $H$ nonconstant would give an infinite-order point. On the cover $s^3=n-H(t)^3$ it gives the map $(x/s,y/s)$ to the constant Fermat curve with sum one. The cover is geometrically connected, since an identity $n-H^3=bV^3$ would give a nonconstant map from a projective line to a smooth genus-one curve. The map to the constant Fermat curve is nonconstant as well, since $s\mapsto\zeta_3s$ fixes $x,y$ and at least one is nonzero. A torsion point would map into a finite set of constant points. This proves the obstruction.

## A separate check for quadratic polynomials at 114

For a polynomial $H=at^2+c$, after translation, take $C:2v^3=114-(at^2+c)^3$. A solution would give a nonconstant map to $E_2:U^3+V^3=2$ by $(U,V)=(x/v,y/v)$. Over $\mathbb F_{37}$, $E_2$ has trace $-10$, and $B:2v^3+z^3=114$ has trace 11.

If $c$ is 37-integral and $a$ is a unit, $C$ has good reduction because 114 is a noncube there. One can absorb any even valuation of $a$ by scaling $t$. For odd valuation, adjoining $\sqrt{37}$ allows the same scaling and preserves the residue field. Put $f(U)=(114-(U+c)^3)/2$ and $h_{m,i}=[U^i]f(U)^m$. On $dt/v$ and $t^i dt/v^2$ for $i=0,1,2$, the Cartier matrix has blocks of sizes one, one and two. At $\lambda=-10$ its characteristic polynomial is

$$
(\lambda-sh_{12,18})(\lambda-h_{24,36})
\big[\lambda^2-s(h_{24,18}+h_{24,54})\lambda
+h_{24,18}h_{24,54}-h_{24,17}h_{24,55}\big],
$$

where $s=a^{18}=\pm1$ in the residue field. Lean verifies that this expression is nonzero at all 37 choices of $c$ and both signs. The mod-37 characteristic polynomial of Frobenius is $T^4$ times that of the Cartier matrix. Thus the good-reduction Jacobian has no $E_2$ quotient. [Kernel-checked coefficient calculation](QuadraticThird37.lean) · [Sutherland on the Cartier–Manin matrix](https://arxiv.org/abs/2004.10189)

If $c$ has negative valuation, adjoin $\sqrt{-c/a}$, a field extension of degree at most two. Over this field $C$ is the double cover $T^2=1-z/c$ of $B$. Away from the simple poles of $z$, the special fiber splits into two copies of $B$. At each geometric pole use $u=1/z$, $V=uT$. The local equation $V^2=u(u-1/c)$ is a node, since $(2u-1/c+2V)(2u-1/c-2V)=1/c^2$. The two components are individually defined over the residue field. The abelian quotient of the connected special fiber of the Jacobian is $B\times B$. Resolving the nodes only inserts rational curves. The traces 11 and $-10$ distinguish $B$ and $E_2$ over $\mathbb F_{37}$, and the traces 47 and 26 distinguish them over its quadratic extension. A map of degree $e$ would have pullback and pushforward composing to $[e]$ on $E_2$, including after specialization, while every map from this semiabelian fiber to $E_2$ factors through $B\times B$. This gives an independent contradiction. [Bosch, Lütkebohmert and Raynaud on semistable Jacobians](https://www.math.stonybrook.edu/~kamenova/homepage_files/Bosch_Raynaud_Neron_Model_tc.pdf#page=253)
