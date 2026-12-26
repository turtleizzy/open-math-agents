# A lower degree bound at every level of valuation one at three

Let $v=v_3$ with $v(3)=1$. Here an integral point means integral at three. The following bounds concern attempts to obtain even a **single** ordinary integral point.

1. Suppose $A^3+B^3+C^3=T$ with polynomials over $\mathbb Q_3$, and some $t_0\in\mathbb Q_3$ of valuation one gives an integral triple. Then $\max(\deg A,\deg B,\deg C)\ge18$. An affine linear target with nonzero slope is equivalent by changing the parameter.
2. The same bound holds for a nonconstant polynomial triple over $\mathbb Q_3$ with constant cube sum $n$, $v(n)=1$, taking an integral value at some $t_0\in\mathbb Q_3$.
3. If the triple in the second assertion is rational with at most two geometric poles, the degree of the map $[A:B:C:1]$ is at least 18. For a parametrization over $\mathbb Q$ the two poles may for instance be the conjugate poles of a Pell parametrization.

These are written proofs. They strengthen the [first radius condition](polynomial_boundary_reduction.md). The linear assertion imposes the stated specialization hypothesis throughout. It gives no unconditional exclusion of a polynomial solution over $\mathbb Q$. Nor does a lower bound on parametrizations exclude any particular integer triple.

## The first radius

Start with Taylor expansions in $h=T-t_0$ of the three polynomials. More generally use three convergent series on a disc, and assume that as the weight $v(h)=r$ decreases from large positive values there is a first tie of a nonconstant term with a unit constant term, inside the disc of convergence. The constant target version also works over a finite extension $K/\mathbb Q_3$ of ramification index $e$ prime to three, with a constant term vector of three units with the same residue $\epsilon=\pm1$. In the original cases the latter property follows from the cubes modulo nine. We allow the radius parameter $r$ to be negative. At this tie all coefficients, including the weights of their powers of $h$, have valuation at least zero.

Write $r=a/(eb)$ with $\gcd(a,b)=1$, using $e=1$ over the ground field. Take a uniformizer $\varpi$ of $K$ with $\varpi^e=\eta\,3$ for a unit $\eta$ in its maximal unramified subfield, choosing $\eta=1$ when $e=1$. Indeed the residue of the $e$-th power of any uniformizer divided by three has a unit lift there, and the remaining principal unit has an $e$-th root by Hensel. Introduce $\pi$ with $\pi^b=\varpi$, put $q=eb$ and substitute $h=\pi^a u$. In the coefficient ring modulo 3 we can work in
$$
                   k[\pi]/(\pi^q),
$$
where $k$ is the residue field. Indeed the unramified coefficient ring reduces to $k$, and the indicated powers of $\pi$ give all residues uniquely, by their distinct valuations. At every fixed $\pi$-order only finitely many terms remain. A term of weight zero has exponent divisible by $b$.

Write $S=A+B+C$. For the linear target the tie must have $r>1$. If $r<1$, the identity
$$
 S^3= T+3(A+B)(B+C)(C+A)
$$
would make the leading polynomial of a cube a scalar multiple of $u$, impossible. At $r=1$ the weights are integral and $v(S)\ge1$, where the valuation of a series after substitution is its Gauss valuation. Reducing after division by three gives a product of three polynomials equal to a polynomial of degree one. Their sum is zero in the residue field, so two constant factors would force the third constant as well.

For either target $v(S)\ge1/3$. All three initial coordinate polynomials are nonzero since they have unit constant terms. If $v(S)>1/3$ their product is a nonzero constant by the same identity, impossible at a tie. Hence $v(S)=1/3$, $3\mid b$. Set $m=q/3$ and $H=S/\pi^m$.

Two of the initial coordinate polynomials have the same maximal degree $d>0$ and opposite leading coefficients, and the remaining one has smaller degree. To see this, take a slightly smaller weight so that only degree $d$ among all three series attains the new minimum $w<0$. If all three attained it, their sum would have weight greater than $w$, so each pair sum would have weight $w$. The identity for $S^3$ would give $v(S)=w+1/3$ on an open interval of weights. The two piecewise linear weights would have equal integer slopes there but intercepts differing by $1/3$, impossible since the intercepts are in $e^{-1}\mathbb Z$. At least two must attain the minimum by the original cubic equation. This argument works for convergent series by restricting to a closed subdisc strictly inside their common disc of convergence.

## Two coefficient comparisons

Permute so that $A$ has smaller initial degree and set
$$
 X=-(B+C)/2,\qquad Y=(B-C)/2.
$$
Subscript $i$ means the coefficient of $\pi^i$ in reduction modulo 3. In particular $\deg Y_0=d$, $\deg X_0<d$, $X_0(0)\ne0$, $Y_0(0)=0$. With $k_0=n/3$ or $t_0/3$ the exact equation is
$$
 2X^3-2XY^2+4\pi^m X^2H+2\pi^{2m}XH^2+\eta H^3
       = k_0+L,                                                    \tag{1}
$$
where $L=0$ for the constant target and $L=\eta\pi^{a-q}u$ for the linear target. Its coefficient of order zero gives
$$
             2X_0^3-2X_0Y_0^2+\eta H_0^3=\bar k_0.                \tag{2}
$$
Thus $\deg H_0<d$, $\operatorname{ord}_0 H_0\ge2b/3$, and $\operatorname{ord}_0 Y_0\ge b$. The order assertion for $H_0$ follows by subtracting the constant term and using that $X_0,Y_0$ are polynomials in $u^b$.

The polynomials $X_0$ and $Y_0$ are coprime. In the variable $w=u^b$, $H_0^3$ is a nonzero scalar times $w^j$ times a cube of a polynomial in $w$, with $j=1$ or $2$. Indeed all exponents of $H_0$ satisfy $ai\equiv m\pmod b$. At a common root of $X_0,Y_0$, necessarily away from zero, (2) would give $H_0^3$ nonzero with vanishing derivative with respect to $w$, impossible.

At any root of $Y_0$ work with coefficients in the completed local ring over an algebraic closure of $k$. As $X_0$ is a unit here we can form $Z=Y\sqrt X$ modulo $\pi^q$ by the simple-root lifting rule. Thus $Z_0$ has precisely the same vanishing order as $Y_0$ there. In (1) replace $XY^2$ by $Z^2$. At every order $0<i<m$ not divisible by three, the cubes contribute nothing. Induction gives $Z_i=0$ for these indices, until any linear target term appears. Indeed every cross term of $Z^2$ apart from $2Z_0Z_i$ has an earlier index not divisible by three. If $0<a-q<m$ the index $a-q$ is prime to three and the same comparison at that index forces $Z_0\mid u$ at zero, impossible.

If $9\nmid b$, then $3\nmid m$. At index $m$ we get
$$
                 Z_0\mid 4 X_0^2 H_0-L_m.
$$
The linear correction at that index would contradict the order at zero. Otherwise these local divisibilities say $Y_0\mid H_0$, impossible by degree. This proves $9\mid b$.

## The first possible degree over an unramified field

Take $e=1$ and first suppose $b=9$, $m=3$. We have $Z_1=Z_2=0$. At order three the term $H^3$ contributes $H_1^3$, whereas the cube $X^3$ contributes $X_1^3$. Both terms must be taken into account. To remove the latter, observe that $2X_1^3+H_1^3=(H_1-X_1)^3$ in characteristic three. The two comparisons at orders three and four give
$$
 \begin{split}
 Z_0&\mid (H_1-X_1)^3+4X_0^2 H_0,\\
 Z_0&\mid 4 X_0^2H_1+8X_0X_1H_0-L_4 .
 \end{split}                                                       \tag{3}
$$

Suppose $d<18$. Then $b=d=9$, $X_0$ is a unit constant, $Y_0=c u^9$, and $H_0=c' u^6$ by (2), with $cc'\ne0$. At zero the first divisibility in (3) forces $\operatorname{ord}_0(H_1-X_1)=2$. The exponents in $H_1$ and $X_1$ are in the disjoint classes $ai\equiv4$ and $ai\equiv1$ modulo nine. Thus each has order at least two. By the second divisibility $L_4=0$ and $H_1$ has order at least eight. It follows that $X_1$ has order two and
$$
                         a\equiv5\pmod9.                           \tag{4}
$$
The order-one coefficient of (1) gives $2X_0Y_1=-X_1Y_0$, so $Y_1$ has order eleven with a nonzero coefficient there.

## A half-integral outer weight

Suppose the three polynomials all have degree below 18. Replace the weight $r=a/9$ by
$$
                      r'=r-1/18\in \mathbb Z+1/2.
$$
In the linear case $r'>1$ by (4). Use $h=(\sqrt3)^{2r'}u$ and write bars for reduction of integral series in this variable. Each weight is greater than $-1$, by the original nonnegative weights and the degree bound. Thus each coordinate has weight at least $-1/2$, and $Y$ has exactly weight $-1/2$. In fact
$$
              W=\overline{\sqrt3\, Y}
$$
has nonzero terms of degrees nine and eleven and no term below nine. This follows from the weights at $r$ of those two coefficients, zero and $1/9$ respectively. These conclusions only require the two specified coefficients, regardless of whether the original polynomials have additional terms.

At weight $r'$ the identity for $S^3$ yields $v(S)\ge-1/6$, so $v(S)\ge0$. Also $v(X)\ge0$. Otherwise at weight $-1/2$ the two reduced polynomials for $\sqrt3\,X$ and $\sqrt3\,Y$ would be equal up to sign by cancellation of the lowest-weight terms in $6X^3-6XY^2$. This is impossible since only the second has a term of degree nine.

In the original equation
$$
 F=6X^3-6XY^2+12X^2S+6XS^2+S^3
$$
reduction gives $\bar S^3=2\bar X W^2$. The constant term of $\bar X$ is a unit. Some nonzero root of $W$ has multiplicity prime to three, because $W$ has a term of degree eleven. At such a root both $\bar X$ and $\bar S$ vanish, by the preceding identity and the root multiplicities. Lift this residue to a unit in an unramified extension of the field containing $\sqrt3$. Then $v(Y)\ge0$ and $v(X),v(S)\ge1/2$ at that input. Thus $v(F)\ge3/2$, contrary to the target valuation one. This proves both polynomial assertions.

## One or two poles

A single geometric pole is rational, and moving it to infinity gives the polynomial case. Otherwise split the two poles over $K$ and use a coordinate $u$ with the poles at zero and infinity and the integral point at one. The three functions are Laurent polynomials with exponents between $-l$ and $j$ where $l,j\ge1$ and $l+j=D$ is the indicated map degree. In the conjugate case $l=j$.

We first record $3\mid D$. On the smooth projective cubic surface the plane $x+y=0$ cuts out three lines given by $z=\alpha w$ with $\alpha^3=n$. The lines are conjugate since $v(n)=1$ and the cubic is irreducible. They are Cartier divisors on the smooth surface, including at their common point. The rational curve cannot be contained in one of the lines, by conjugacy. Pull them back to the parameter line. The three divisors have the same degree by conjugacy and their sum has degree $D$. Thus $3\mid j$ for conjugate poles.

First suppose all coefficients are integral. Since $e\le2$, the weight of the sum is greater than $1/3$ at the unit circle. As before the reductions sum to zero and have nonzero constant product. They are Laurent monomials, so their exponents coincide by the sum-zero relation and are zero by the product. These constant terms have the prescribed common unit residue. Moving to a larger circle gives a first tie whose initial forms are ordinary polynomials, since all negative exponents have strictly positive weights there. For the negative exponents the weights exceed $1/2$ because the coefficients were nonunits at weight zero. They do not enter the first comparison, even in $H^3$, where only terms of $S$ of weight at most $4/9$ can enter up to index $m$. Equations (1) and (2) and the first comparison therefore apply unchanged, so $j\ge9$. Moving toward zero gives $l\ge9$ too.

Otherwise use a rational coordinate $h$ over $\mathbb Q_3$ placing the integral point at zero and the poles at $\pm\gamma$. This is possible by subtracting the mean of the two pole reciprocals in the reciprocal coordinate. Thus $\gamma^2\in\mathbb Q_3^\times$ and we can take $u=(\gamma-h)/(\gamma+h)$ in the preceding Laurent analysis. Put $\rho=v(\gamma)\in\frac12\mathbb Z$. At weight $\rho$ the coordinate minimum is negative. Indeed the transformation from $h/\gamma$ to $u$ preserves the Gauss valuation, since it induces an invertible fractional linear change over the residue field. The common denominator
$$
               J=(1-h/\gamma)^l (1+h/\gamma)^j
$$
has weight zero there, and at weights strictly larger than $\rho$ it has initial form one. All three numerators have degree at most $D$, and $J$ and the numerators are rational over $\mathbb Q_3$.

There is a first tie for the power series at $h=0$ at $r>\rho$. Indeed the minimum weight of the three numerators is continuous and negative at $\rho$. This tie has $d\le D$. If $D<18$, the two comparisons and (4) apply. At $r$, the first positive weight in $J$ is at least $r-\rho\ge1/18$ and belongs to $\frac19\mathbb Z$. In passing from the Taylor series to the numerator of $Y$, the only possible change to its weight-$1/9$ coefficient is the product of the corresponding coefficient of $J$ with $Y_0$. In fact there is no such change. For rational poles $\rho$ is integral and $r-\rho\ge5/9$. For conjugate poles $J=(1-h^2/\gamma^2)^j$ and the coefficient of degree two has an extra factor of three since $3\mid j$. All higher terms have weight at least $4/18>1/9$.

When $r'>\rho$, the half-integral outer-weight proof applies to the numerators. Their cube sum is $nJ^3$ and $J$ has constant initial form one throughout the interval. At the lifted root the target therefore still has valuation one. This excludes $D<18$ in this case.

## A collision with the pole radius

It remains to treat $r'=\rho$. The poles are ramified conjugates, $l=j=D/2$. Use $h=\gamma v$ and work over $K=\mathbb Q_3(\gamma)$ with denominator $J=(1-v^2)^j$. Write $X^*,Y^*,S^*$ for the numerators of $X,Y,S$. As in the outer-weight proof,
$$
             v(Y^*)=-1/2,\qquad v(X^*),v(S^*)\ge0
$$
at this Gauss point. Here and below the letter $v$ in $v(\cdot)$ denotes the valuation. The same argument uses the degree-nine term alone, which cannot change on multiplying by $J$. Put $W=\overline{\sqrt3\,Y^*}$ and $\bar J=(1-v^2)^j$. The polynomial $W$ starts in degree nine and has degree at most $D$. It still has the nonzero coefficient of degree eleven since $3\mid j$, so some nonzero root has multiplicity prime to three. Use $\sqrt3$ in the unramified quadratic extension of $K$ if necessary, without changing the value group.

If any nonzero root of $W$ away from the two poles has multiplicity prime to three, the outer-weight argument applies there without change, using
$$
              (\bar S^*)^3=2\bar X^* W^2
$$
and the fact that $J$ is a unit at the lift. Suppose there is no such root. A pole at which $W$ has a root of multiplicity $b_0$ prime to three is also impossible, as follows.

The two pole residues have equal multiplicities in $W$. Only odd degrees survive in $W$ because $v(\gamma)$ is half-integral but not integral and the coefficients of $Y^*$ in $h$ are rational. Hence $2b_0\le D-9$, so $b_0\le3$ and $b_0<j$. Above the selected residue, say one, choose a zero $\beta$ of $Y^*$ whose field over $K$ has ramification index prime to three. Such a root exists because exactly $b_0$ roots counted with multiplicity reduce to one. This follows by factoring the primitive polynomial over the algebraic closure with its Gauss norm, retaining all unit and integral roots in the reduction. The orbits over $K$ of these roots have total multiplicity prime to three, so some orbit size is prime to three. The zero cannot be the pole itself. There the projective coordinates of the three numerators give a nonzero vector on the Fermat cubic. If $B=C$ there, this would require a cube root of two in a quadratic extension of $\mathbb Q_3$, excluded by the Eisenstein polynomial $(T-1)^3-2$.

At $\beta$ we have an integral triple over $K(\beta)$. Indeed if its minimum valuation $w$ were negative, the three initial coefficients would sum to zero and, since $B=C$, all three would be equal and nonzero. The sum identity would force $v(S)=w+1/3$ in a field of ramification prime to three. At an integral point with $B=C$ all reductions again agree, and are the same nonzero unit by $v(n)=1$ and the sum identity.

Apply the first-radius argument once more at this new integral center. Write $\delta=v(\beta-1)>0$. At the weight $\delta$ in $v-\beta$, the numerator $Y^*$ has weight at most $-1/2+b_0\delta$, since the coefficient of degree $b_0$ in $\sqrt3\,Y^*$ about this center is a unit. The denominator has weight $j\delta$. Hence $Y$ has negative weight there. The first tie occurs strictly before reaching this disc, at some weight greater than $\delta$. Its initial degree is at least nine by the first comparison over this tame field. Every coordinate difference has that initial degree, because the highest vector is a permutation of $(a,-a,0)$ in characteristic three with $a\ne0$. But $Y^*$ at all positive weights about $\beta$ attains its minimum only in degrees $\le b_0$: the coefficient of degree $b_0$ has the lowest possible coefficient valuation. The denominator at the tie has constant initial form. This contradiction excludes such a pole root.

This excludes all roots of the required multiplicity and finishes the proof.
