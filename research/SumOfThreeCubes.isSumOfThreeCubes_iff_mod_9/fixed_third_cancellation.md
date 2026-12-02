# Canceling a denominator with the third coordinate fixed

Suppose $x^3+y^3+(pw)^3=p^3 n$ and $x+y=p^3d$, with $p d\ne0$. To obtain $A+B=d$ and $A^3+B^3+w^3=n$, it is necessary and sufficient to have an integer $r\equiv d\pmod2$ with

$$
3\bigl(r^2-(x-y)^2\bigr)=(p^6-1)d^2.
$$

Then $A=(d+r)/2$ and $B=(d-r)/2$. This criterion leaves $w$ free. For $n\equiv\pm3\pmod9$ and $3\nmid p$, both pairs have equal coordinates modulo 3 and their pair sums are units at 3. Therefore $27\mid p^6-1$, which requires $p\equiv\pm1\pmod9$. In particular this operation cannot cancel 2 for target 114. [Kernel-checked criterion](FixedThirdCancellation.lean)

At $p=19$, this rule also excludes every primitive input with odd $d$ at target 114. Write $T=(x-y)/3$ and $R=(A-B)/3$. Then $R^2-T^2=1742440d^2$. Reduction modulo 3 gives $3\mid T$, so $9\mid x-y$. On the other hand the cubic character at $k=114\cdot19^3$ must be zero or one. In its denominator $k/3=2\cdot19^4$, the two prime factors over 19 contribute opposite exponents when $x+y\equiv0\pmod {19}$ and $19\nmid x$. At 2 the odd sum makes the character a nontrivial cube root of unity. Its corrective factor at 3 is one when $9\mid x-y$, a contradiction. The reciprocity calculation giving the character condition uses $k\equiv-3\pmod9$ and $k\equiv z^3$ modulo the Eisenstein integer $\zeta x+\zeta^2y$ and applies here with the displayed exponent four. The Lean file verifies the conic divisibility and the finite character calculation with the reciprocity condition supplied explicitly. [Lean statement](FixedThirdReciprocity19.lean) · [Booker and Sutherland, proof of Lemma 3.2](https://arxiv.org/pdf/2007.01209#page=8)

Take $12ef=p^6-1$ and set $d=ab$, $r=ea^2+fb^2$, $t=fb^2-ea^2$. These solve the quadratic identity. With the appropriate parity conditions, take $A=(d+r)/2$, $B=(d-r)/2$, $X=(p^3d+t)/2$, $Y=(p^3d-t)/2$. The identity $X^3+Y^3=p^3(A^3+B^3)$ still holds after simultaneous scaling of all four entries, so the scale and $w$ are independent integer parameters. [Parametrization](FixedThirdFamily.lean)

## A fixed cancellation at 37

The pairs $(24260,-24259)$ and $(44684,5969)$ satisfy

$$
24260^3-24259^3=1765570021,\qquad 44684^3+5969^3=37^3\cdot1765570021.
$$

Taking a common scale $k=37v+3$ keeps the first scaled input coordinate indivisible by 37. For every positive modulus $M$ there are integers $w,v$ such that $w^3+1765570021k^3\equiv114\pmod M$. Write $n=w^3+1765570021k^3$. The two exact triples for this $n$ are $(24260k,-24259k,w)$ and $(44684k/37,5969k/37,w)$.

Lean proves the modular assertion from an integral local solution at every prime followed by the Chinese remainder theorem. At 3 a cube root is lifted starting at 8 modulo 27, with $k=1$ locally. At 37 a simple root is lifted starting at 6, with $k=3$. At the two prime divisors 1069 and 1651609 of the coefficient, start the cube-root lift of 114 at 194 and 865349. Good primes at least 11 use finite-field binary cubic surjectivity. [Local solutions](FixedThirdLocal37.lean) · [Every positive modulus](FixedThirdApproximation37.lean)

The exact equation $w^3+1765570021k^3=114$ has no integer solution, even with unrestricted $k$. Here is the integral descent. In $K=\mathbb Q(\theta)$ with $\theta^3=114$ one has $N(w-\theta)=-1765570021k^3$. The two primes in $1765570021=1069\cdot1651609$ each offer three choices of degree-one prime ideal dividing $w-\theta$. For each principal residual ideal there are three choices from the ideal class group of $K$ and three unit exponents modulo cubes. The certified field computation gives 81 classes. Requiring $(w-\theta)/\beta$ to be a cube at the other prime ideals over 1069 and 1651609 leaves exactly one. Its chosen roots are 194 and 865349, and its representative is

$$
\beta=854131525-561108386\theta+79391784\theta^2.
$$

An integer solution would satisfy $w-\theta=\beta U^3$, where $U$ is integral away from 5. The integral basis is $1,\theta,\theta^2$. Reducing at 9 gives $\beta=(7,7,3)$ in that basis. A cube modulo 9 depends only on the three coefficients of $U$ modulo 3. In none of the 27 cases do the last two coefficients of $\beta U^3$ equal $(-1,0)$. The Lean kernel checks the multiplication formula and this last obstruction. The completeness of the class enumeration uses PARI's unconditional certification of the class group and fundamental unit. [Norm descent and choice of generators](cube_fiber_114/README.md) · [Exact field computation](residual_cofactors_114/fixed_field.gp) · [Lean obstruction](FixedThirdResidual37.lean)

From the research directory, enter the following three lines into PARI/GP to reproduce the class counts and positive controls.

```gp
read("cube_fiber_114/covers.gp")
read("residual_cofactors_114/fixed_field.gp")
fixed37()
```

## The rational-function question

One can ask for $w(t),k(t)\in\mathbb Q(t)$ satisfying $w^3+F(t)k^3=n$ with the ratio parameter $t=a/b$ free, where

$$
4F(t)=t^3+3t(et^2+f)^2.
$$

Assume $p>1$ is an integer, $12ef=p^6-1$, and $n$ is a noncube rational number. The following geometric argument rules out a rational-function section. The displayed algebraic identities and the final nonintegrality check are separately verified in Lean. The Jacobian decomposition and the complex-multiplication argument here are mathematical arguments outside that Lean file. [Verified identities](FixedThirdElliptic.lean)

Put $s^3=F(t)$. The smooth completion $C$ has genus four by Riemann–Hurwitz. The zeros at $0$ and the four roots of the even quartic quotient, together with infinity, are six distinct branch points. The involutions $(t,s)\mapsto(-t,-s)$ and $(t,s)\mapsto(f/(et),fs/(et^2))$ generate a Klein four group over $\mathbb Q$. For the second involution the invariant coordinates $V=s/t$ and $R=et+f/t$ satisfy $4V^3=1+3R^2$. For its product with the first involution take $V=s/t$ and $T=et-f/t$, giving $4V^3=p^6+3T^2$. Each is a degree-two quotient, and both are isomorphic over $\mathbb Q$ to the Fermat elliptic curve $E_1\colon u^3+v^3=1$. The full Klein quotient has rational parameter $V$. The first involution gives the remaining quotient

$$
H\colon Y^2=(4V^3-1)(4V^3-p^6),\qquad
Y=3(e^2t^2-f^2/t^2).
$$

Indeed $t^2$ is recovered from $Y$ and $V$, and $s=tV$. Pullback from the three quotients gives independent character spaces of dimensions 1, 1 and 2 on differentials. In characteristic zero this proves a $\mathbb Q$-isogeny $J(C)\sim E_1^2\times J(H)$.

Over $\overline{\mathbb Q}$ rescale $V=pX/\sqrt[3]{4}$ and $Y=p^3Y_0$. The genus-two curve becomes $Y_0^2=X^6-cX^3+1$ with $c=p^3+p^{-3}$. The involutions $(X,Y_0)\mapsto(X^{-1},\pm Y_0/X^3)$ give two elliptic quotients and their product is the hyperelliptic involution. Thus their Jacobians together give $J(H)$ up to isogeny. For the plus sign the invariant functions $v=X+X^{-1}$, $W=Y_0(X+1)/X^2$ satisfy $W^2=(v+2)(v^3-3v-c)$. The substitution $z=1/(v+2)$, $T=W/(v+2)^2$ gives $T^2=1-6z+9z^2-(c+2)z^3$. The minus quotient has parameter $-c$ up to an algebraic change of coordinates.

The two $j$-invariants are obtained by putting $u=p^3$ and $u=-p^3$ respectively in

$$
j(u)=\frac{6912u(u-2)^3(2u-1)^3}{(u-1)^2(u+1)^6}.
$$

Some prime $q>3$ divides $p^2+p+1$, since this integer is odd, greater than 3, and indivisible by 9. At $q$ both denominators vanish and both numerators are units. Neither $j$-invariant is integral. Thus neither factor has complex multiplication, while $E_n\colon u^3+v^3=n$ has complex multiplication. [Integrality of CM invariants, Corollary 12.9](https://websites.umich.edu/lagarias/678books/Milne-MF.pdf#page=129)

Finally $\operatorname{Hom}_{\mathbb Q}(E_1,E_n)=0$. Indeed $E_n$ becomes $E_1$ after adjoining $\sqrt[3]n$ to $\mathbb Q(\zeta_3)$. The nontrivial cubic Galois action induces a nonidentity order-three automorphism fixing the flex origin, whereas every endomorphism of $E_1$ is already defined over $\mathbb Q(\zeta_3)$. Therefore $J(C)$ has no nonzero homomorphism over $\mathbb Q$ to $E_n$. A rational-function section would give a nonconstant map $C\to E_n$ by $(w(t),sk(t))$, since $k=0$ would make $n$ a rational cube. Such a map would induce the excluded homomorphism. This leaves individual rational slope parameters and nontrivial base changes available.
