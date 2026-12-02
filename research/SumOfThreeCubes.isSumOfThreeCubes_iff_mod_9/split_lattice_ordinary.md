# Canceling an ordinary split prime on a lattice line

Let $F(X)=X_0³+X_1³+X_2³$ and $B(X,Y)=ΣX_i²Y_i$. Suppose a primitive numerator satisfies $F(X)=np³$ for a prime $p$. Choose an integer vector $V$ with $F(V)=p$ and a nonzero residue $r$ such that $X≡rV$ modulo $p$. Then a sufficient condition for $n$ to be a sum of three integer cubes is that an integer $s$ satisfy

$$9B(V,X)²-12pB(X,V)=p⁴s².$$

All quantities in this test use the given numerator and the proposed direction. For a fixed such direction, this square condition is equivalent to the existence of an integral lattice parameter on that line, as formalized in `SplitLatticeQuadratic.monic_line_iff`. The conclusion also applies when all three numerators are units modulo $p$. See `SplitLatticeQuadratic.cancel_from_residues`.

To recover the integral coordinates, set $U=(X-rV)/p$. The cubic polynomial $F(U+tV)-n$ has root $r/p$. Since its leading coefficient is $p$, it factors as $(pt-r)(t²+bt+c)$ with integer coefficients

$$b=(3B(V,U)+r)/p,\qquad c=(3B(U,V)+rb)/p.$$

The displayed square is $p⁴(b²-4c)$. The two integral intersection parameters are $(-b+s)/2$ and $(-b-s)/2$. Adding either of these multiples of $V$ to $U$ yields an integral representation of $n$.

More generally, if $F(V)=pL$, the remaining quadratic has leading coefficient $L$. At a rational double root $a/d$ in lowest terms, its equation and derivative give $La²=cd²$, so $d²$ divides $L$. A vanishing discriminant suffices when $L$ is square-free. This includes directions with cubic sum larger than the prime denominator. See `SplitLatticeQuadratic.polar_tangent_descent`.

## A prime leading cofactor

If $F(V)=pℓ$ with $ℓ$ prime, a square discriminant still yields an integer intersection on the lattice line. For a reduced rational root $a/d$ of the residual quadratic, its integral factorization has the form $(dt-a)(Mt+e)$ with $dM=ℓ$. Either $d$ or $M$ is a unit. Conversely an integer root $k$ makes the discriminant $(2ℓk+b)²$. This exact test is `SplitLatticePrimeCofactor.line_iff`.

The extra leading prime covers examples where $p$ itself is 4 modulo 9. For $p=31$, take the direction $(-1,-1,4)$ of cubic sum 62 and the lattice anchor $(-29,36,20)$. The line polynomial factors as $(31t+537)(2t²-3t)$, with one strictly half-integral root and one integer root. Thus

$$(-362)³+1653³+(-1528)³=31³·27·1121,\qquad (-29)³+36³+20³=27·1121.$$

The source numerator is primitive, all three coordinates have denominator 31, and $1121≡5$ modulo 9. Theorem `SplitLatticeThirtyOne.prime_cancellation` proves an unbounded family with all these properties, including the strictly half-integral companion point.

## Candidate directions for every ordinary input

Let $p>3$ be prime with each coordinate of $X$ a unit modulo $p$ and $F(X)=np³$. For any multiple $h$ of $p$ set $Y_h=(h,-h,1)$, so $F(Y_h)=1$. Take

$$V=tX+p(t+s)Y_h.$$

Then $F(V)/p$ is an integral homogeneous binary cubic $H_h(t,s)$. Its values at $(0,1)$ and $(1,0)$ are $p²$ and an integer congruent to $3X_2²$ modulo $p$. They are coprime, which rules out a fixed prime divisor. Write $T=X_0+X_1+X_2$. The form is irreducible except possibly when $hT+X_1=0$ or $hT-X_0=0$. Indeed, any rational zero of the ternary Fermat form is proportional to a permutation of $(1,-1,0)$ by Fermat’s theorem for exponent three. The plane spanned by $X,Y_h$ avoids all three such directions under the stated conditions. The third potential exception $X_0+X_1=0$ is impossible, since it would make $p$ divide $X_2$. Only finitely many multiples of $p$ are excluded, even if $T=0$.

The Heath–Brown–Moroz theorem gives infinitely many prime values $q=H_h(t,s)$ on each good plane. For $q>p$, one has $p∤t$, and the direction satisfies $X≡t^{-1}V$ modulo $p$. The two-parameter construction therefore supplies the alignment and leading-prime conditions in the cancellation theorem. The irreducibility, arbitrarily large acceptable plane parameters, and the implication from the explicit prime-values input are proved in `SplitLatticePrimeDirections.lean`. The prime-values theorem itself is an external analytic result. [Heath-Brown and Moroz, Theorem 1.1](https://ora.ox.ac.uk/objects/uuid%3Ae1fc87e1-42f5-4827-9b1e-acbc13c8bc99/files/m55653d0698350e03b318cdbb5ef1eccc#page=1)

These directions are Zariski dense in the projective direction plane. Distinct good values $h,k$ give distinct projective lines because the determinant of $X,Y_h,Y_k$ is $(k-h)(X_0+X_1)≠0$. Within any one line, two directions of cubic sums $pq$ and $pq'$ for distinct primes $q,q'>p$ cannot be rational multiples of one another: their ratio of cubic sums $q/q'$ is not a rational cube. A plane polynomial of finite degree that vanishes on infinitely many points of each such line would have all of those distinct lines as factors. This last Zariski-density deduction is on paper. The square condition remains independent of this density argument.

## Square roots at the two prime divisors

Write $b=t+s$, $a=B(X,Y_h)$ and $c=B(Y_h,X)$. The normalized discriminant $N=(9B(V,X)^2-12F(V)B(X,V))/p^4$ equals

$$
(9c^2-12a)b^4-12abnt^3-18cb^2npt^2-12b^3np^2t-3n^2p^2t^4.
$$

Modulo $p$ this is $-3X_2^2b(b^3+4nt^3)$. For an ordinary split prime $p>3$, necessarily $p\ge11$, and $-3$ is a square unit in the residue field. Take $b=1$. There are units $t,w$ modulo $p$ satisfying $w^2=1+4nt^3$. For $n\ne0$ modulo $p$, the finite-field representation $n=xy(x+y)$ gives $t=1/x$ and $w=1+2y/x$. If this $w$ vanishes, then $x=-2y$, so interchange $x$ and $y$ to make $w=-3$. The case $n=0$ allows $t=w=1$. Thus $N$ is a nonzero square modulo $p$, and $H_h(t,s)$ is a unit since its residue is $3X_2^2t^2b$. Hensel lifting produces a square root of $N$ in $\mathbb Z_p$. The translated binary-cubic prime theorem yields arbitrarily large prime values $q$ in exactly the prescribed parameter classes. [Heath-Brown and Moroz, Theorem 1](https://doi.org/10.1112/S0024611503014497)

For all sufficiently large such primes, $q$ does not divide $B(V,X)$. Indeed the binary cubics $H_h(t,s)$ and $sB(V,X)$ are coprime over $\mathbb Q$. The former is irreducible and nonzero at $(1,0)$, while the latter vanishes there and has nonzero value $p^2 B(Y_h,X)$ at $(0,1)$. The nonvanishing follows from $B(Y_h,X)\equiv X_2\pmod p$. Every prime value $H_h(t,s)=q$ forces $(t,s)$ to be primitive. The common prime divisors of both values must therefore divide a fixed nonzero integer obtained by clearing denominators in the projective Bézout identities. Since $p^4N\equiv9B(V,X)^2\pmod q$, Hensel lifting gives a square root in $\mathbb Z_q$ as well. Theorem `SplitLatticeBothPrimes.both` proves this simultaneous statement in Lean with the translated prime-values theorem as an explicit hypothesis.

An additional real condition can be imposed using the box asymptotic in Theorem 2 of the same paper. At any real zero direction $V_0$ of the binary cubic, $B(V_0,X)$ is nonzero. Indeed the root is simple and $X$ is independent of $V_0$, since $F(X)\ne0$ by Fermat’s theorem for exponent three and the ordinary input hypothesis. There is a real sector with $F(V)>0$ and $N>0$ next to this root. Choose a primitive integer ray inside this sector. A unimodular change of parameter coordinates sends $(1,1)$ to that ray and preserves both irreducibility and the prescribed lattice congruences. The positive asymptotic for the transformed small boxes supplies infinitely many primes there. This real-sector argument uses the paper theorem beyond the unrestricted prime-values hypothesis used in Lean. [Heath-Brown and Moroz, Theorem 2](https://ora.ox.ac.uk/objects/uuid%3Af9bbed32-c170-427e-b683-8fd72a426827/files/m98f5c889f0f41496bdbd5f3cfca2b711#page=2)

## Size of a successful direction

Let $H=\max_i |V_i|$. With $X=pU+rV$, $F(V)=pq$, $q\ne p$ prime and $p\nmid r$, the polar $A=B(X,V)$ is nonzero. In fact the coefficients of the residual quadratic give $3A=p(qr^2+b'rp+c'p^2)$, so its vanishing would give $p\mid qr^2$.

If $N$ is an integer square, the prime leading cofactor guarantees an integer output $Q=U+kV$ on this same line. Thus $pQ=X+mV$ with $m=pk-r\ne0$. Expanding $F(X+mV)=F(X)$ and dividing by $m$ gives

$$m^2 F(V)=-3m B(V,X)-3B(X,V).$$

Taking absolute values and using $|m|\ge1$ yields

$$
|F(V)|\le3|B(V,X)|+3|B(X,V)|
 \le3\left(\sum_i|X_i|\right)H^2+3\left(\sum_iX_i^2\right)H.
$$

The first inequality applies to every nonzero integer step preserving the cubic level. The prime-cofactor hypothesis converts the square test into such a step. Theorems `SplitLatticeHeight.parameter_bound`, `total_bound` and `height_bound` formalize the bounds.

For fixed input, successful directions therefore satisfy $|F(V/H)|=O_X(1/H)$. In any closed real sector separated from $F=0$ the cubic grows like $H^3$, so every sufficiently large prime-cofactor direction in that sector fails the integer-square condition. The real sector with $N>0$ above can be chosen small enough to have this separation. Thus one obtains real squares and simultaneous squares in $\mathbb Z_p$ and $\mathbb Z_q$ even for an infinite family of failed directions.

Every fixed good plane contains only finitely many successful rays through a fixed ordinary input. In a basis of its saturated lattice, $F$ restricts to an irreducible homogeneous binary cubic: the good-plane condition excludes all rational zeros. The equation $F(Q)=n$ for an integral output in that plane is therefore a Thue equation with fixed nonzero right-hand side. It has finitely many integral solutions. Each such solution determines a single ray from $X/p$, since $X/p$ is nonintegral. This finiteness deduction uses Thue’s theorem on paper. It imposes no finite bound on the union of all good planes. [Thue’s original proof, pp. 284–305](https://doi.org/10.1515/crll.1909.135.284)

## Two distinct integral outputs

Use $p=1063$ and $V=(-1,4,10)$, for which $F(V)=1063$. For an integer $s$ put

$$U=(44646s²+14, 9567s²-3, 4-12756s²),\qquad r=3233646s²-1098.$$

On this line $F(U+tV)-n=(1063t-r)(t²-(84s)²)$, where $n=F(U+84sV)$. Thus $X=1063U+rV$ is the source numerator, and $U±84sV$ give two distinct outputs when $s≠0$. Their coordinate sums differ by $2184s$, so these are different even up to permutation. The three source residues are always 35, 923, and 713 modulo 1063, so each of the three source coordinates has reduced denominator 1063. At $s=0$, the two roots coincide and give

$$15980³+(-7581)³+(-6728)³=1063³·27·103,\qquad 14³+(-3)³+4³=27·103.$$

Taking $s=1988175672t$ ensures that the first two numerators are coprime and that $n=27m$ with $m≡4$ modulo 9. The resulting $m$ are unbounded as $|t|$ grows. This is the conclusion of `SplitLatticeOrdinary.prime_cancellation`.

## What prevents automatic cancellation in the rational pencils

Let $P/p$ be an output of a tangent pencil with nonintegral center $C/d$ and with $p$ coprime to $d$. Bézout supplies an integer lattice anchor on their common line. If $W$ is the primitive integer direction and an endpoint coordinate at each point has the indicated reduced denominator, then $p d²$ divides $F(W)$. Consequently the original line has a square factor $d²$ in $F(W)/p$ whenever $d>1$. The original pencil therefore cannot supply the square-free hypothesis by selecting a different parameter on the same tangent line. A different direction may have two distinct residual roots, as in the exhibited family. There is no construction here that finds such a direction at every target. See `SplitLatticeCenters.reduced_center`.

For a split prime $p≡4$ modulo 9, the local obstruction to three cubes already excludes directions with $F(V)=p$. The square-free criterion allows a leading coefficient $pL$.

For a fixed rational input $P$ and noncube target, setting the polar discriminant to zero gives a smooth plane quartic in the projective direction $[V]$. The coordinate increment in `SplitLatticeQuartic.increment` computes its three partial derivatives. The theorem `SplitLatticeQuartic.rational_target` shows they have no common zero on this curve, even after extension to an algebraic closure. A smooth projective plane quartic has genus three. Faltings’s theorem therefore gives only finitely many rational directions with discriminant zero for that particular input. Inputs can vary, and the case of a nonzero square discriminant continues to give the two-output family above. The smoothness proof is in Lean. The genus and rational-point finiteness deductions use the standard projective plane genus formula and Faltings’s theorem. [Projection geometry, section 2.1](https://arxiv.org/pdf/2002.09861#page=8) · [Faltings, 1983](https://doi.org/10.1007/BF01388432)

The Lean modules formalize the polar identities, the primitive cancellation families, the two nonarchimedean square conditions, and the height bound. The unrestricted split-prime cancellation implication remains open.
