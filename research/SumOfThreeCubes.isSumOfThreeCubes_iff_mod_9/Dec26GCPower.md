# A norm bound of 54 for one or two poles

Write $v=v_3$ and normalize by $v(3)=1$. Let $n\in\mathbb Q_3$ have valuation one. Suppose a nonconstant triple $A,B,C\in\mathbb Q_3(t)$ satisfies
$$
                     A^3+B^3+C^3=n
$$
and takes values in $\mathbb Z_3^3$ at some $\mathbb Q_3$-rational parameter. If the triple has at most two distinct geometric poles, then the degree $D$ of its map $[A:B:C:1]$ satisfies
$$
                             D\ge54.
$$
For polynomials $D$ is the largest of the three degrees. This strengthens the [bound of 18](Dec26GeoSuffBoundary.md) on the constant surface. In particular it applies to any proposed Pell construction using one such specialization. A linear *varying* target gives a different problem. Substituting $T=nt^3$ and dividing the coordinates by $t$ gives degree at most three times the original degree and recovers the previous bound of 18 for that problem.

The proof is local and written out here. The new ingredient is that the projective numerators on a constant surface have all exponents outside $3\mathbb Z$ suppressed by a full unit of valuation at every Gauss weight. The ramified two-pole case uses an integral value at the opposite rational parameter.

## Norms at arbitrary weights

Allow a finite extension $K/\mathbb Q_3$ of ramification index $e$ prime to three. Write $a,b,c,J\in K[t]$ for primitive projective coordinates, with $a^3+b^3+c^3=nJ^3$. For every real $r$ let $v_r(P)=\min_i(v(P_i)+ri)$ on Laurent polynomials $P=\sum P_i t^i$. A zero coefficient has infinite valuation.

First consider $U=a+b$. It is nonzero since $n$ is not a cube in $K$. Over the residue field of any finite closed point where $U$ vanishes either $n$ is a cube or the multiplicity is divisible by three. Indeed $c^3=nJ^3$ there. If $n$ is a noncube then $c,J$ vanish and $a,b$ are nonzero by primitivity. Thus $a^2-ab+b^2$ is a unit for the closed-point valuation. In the identity
$$
                U(a^2-ab+b^2)=nJ^3-c^3
$$
the order of the right side is a multiple of three since even in case of equal orders the leading coefficients cannot cancel.

Put $L=K(\theta)$ with $\theta^3=n$. Consequently $U$ is a scalar times the polynomial norm of some $f\in L[t]$. Indeed each monic irreducible factor over $K$ with a cube root of $n$ in its residue field is the norm of a monic polynomial over $L$. Take a root $\alpha$, choose the embedding of $L$ in $K(\alpha)$ sending $\theta$ to that cube root, and use the minimal polynomial of $\alpha$ over the embedded $L$. For all other factors use their multiplicities divisible by three. The same argument at infinity in homogeneous coordinates implies $3\mid D$ by counting the zeros of $U$ including infinity.

Write $f=f_0+\theta f_1+\theta^2 f_2$. Its norm is
$$
             f_0^3+n f_1^3+n^2 f_2^3-3n f_0f_1f_2 .
$$
For $w=\min_i(v_r(f_i)+i/3)$ the norm has valuation $3w$. Indeed the three summands of $f$ cannot cancel coefficientwise since $3\nmid e$, and the same is true for each conjugate. Multiplicativity of the Gauss valuation gives the assertion. In the displayed norm, every mixed term of an ordinary cube and every term of the final product has weight at least $3w+1$. Therefore
$$
           v(U_i)+ri\ \ge\ v_r(U)+1\qquad(3\nmid i).
$$
The argument applies to all three pair sums. Taking their half-sums and differences, if $m$ is the minimum of the three numerator weights then every term of $a,b,c$ of exponent prime to three has weight at least $m+1$. This also holds for their integral linear combinations. The result holds in any parameter over $K$, including after translation or inversion with rehomogenization.

## A first tie over the ground field

Put an integral point at $h=0$, normalize $J(0)=1$, and suppose there is a first tie $r$ of a nonconstant coordinate term with the unit constants, strictly inside the disc before the poles. Here a tie means that the minimum numerator weight is zero and a nonconstant term attains it. Suppose either $J=1$ or
$$
      J=(1-h/\gamma)^l(1+h/\gamma)^j,\qquad
      \gamma^2\in\mathbb Q_3^\times,\quad r>\rho=v(\gamma).
$$
In the nonsplit case $l=j$ and $3\mid j$ since $D=2j$. In this section the ground field is $\mathbb Q_3$.

Write $r=a_*/b_*$ in lowest terms, $\pi^{b_*}=3$, and $h=\pi^{a_*}u$. Subscripts on polynomials below denote coefficients of $\pi$ in the reduction modulo three, over $\mathbb F_3[\pi]/(\pi^{b_*})$. Thus at index $i$ only exponents $k$ with $a_*k\equiv i\pmod{b_*}$ can occur. Put $S=a+b+c$. All three constants reduce to the same unit by the cubes modulo nine. The identity $S^3=nJ^3+3(a+b)(b+c)(c+a)$ forces $v_r(S)\ge1/3$. Strict inequality would make the product of the three initial pair sums constant nonzero, since $J_0=1$. This contradicts the tie. Hence $3\mid b_*$. Put $m=b_*/3$ and $H=S/\pi^m$.

Two initial coordinates have the same highest degree $d>0$ with opposite leading coefficients and the remaining one has lower degree. Indeed at a slightly smaller weight only terms of degree $d$ minimize. At least two are needed for the cubic equation. If all three occur, each pair sum has the same weight as the minimum, and the sum identity gives the weight of $S$ as that minimum plus $1/3$ on an open interval. This is impossible for two piecewise linear functions with integral intercepts.

Permute to take $a$ of lower initial degree. Write $X=-(b+c)/2$, $Y=(b-c)/2$, $k=n/3$. The exact equation is
$$
  2X^3-2XY^2+4\pi^m X^2 H+2\pi^{2m}XH^2+H^3=kJ^3.            \tag{1}
$$
Then $\deg Y_0=d$, $\deg X_0<d$, $\deg H_0<d$, and at zero the orders of $Y_0,H_0$ are respectively at least $b_*,2b_*/3$. Indeed $X_0,Y_0$ are polynomials in $w=u^{b_*}$ and $Y_0(0)=0$. Use the index-zero identity in (1) for the claims on $H_0$. Moreover $X_0,Y_0$ are coprime. Otherwise at a common root, necessarily away from zero, $H_0^3$ is nonzero with vanishing derivative with respect to $w$. But $H_0^3$ is $w^j$ times a cube in $w$, with $j=1$ or $2$ modulo three since $a_*i\equiv m\pmod{b_*}$ on its underlying exponents $i$ in $H_0$.

By the norm bound $X,Y,S$ have only indices divisible by three below $b_*$. At index $m$ of (1) this forces $3\mid m$ since otherwise the only contribution is $4X_0^2H_0\ne0$. Thus $9\mid b_*$, and $H$ also has only indices divisible by three through $m$.

To deal with $J$ note that for $0<i\le m/3$ not divisible by three, if $J_i\ne0$ then $\deg J_i\le i$. In fact for rational poles $r-\rho\ge1/b_*$. For conjugate poles all exponents of $J$ in reduction are divisible by three by $3\mid j$, so $J_i=0$ for these indices. Suppose $i$ is the first such index with $J_i\ne0$. At any root of $Y_0$ use the completed local ring over $\overline{\mathbb F}_3$ to take a square root of $X$ modulo three, possible since $X_0$ is a unit. Put $Z=Y\sqrt X$. At all indices $0<s<3i$ not divisible by nine, (1) forces $Z_s=0$ by induction. The cube terms have no such indices and $2 Z_0 Z_s$ is the only remaining possible contribution in $Z^2$. At $3i$ it follows that $Z_0$ divides
$$
                  kJ_i^3-\mathbf 1_{3i=m}\,4X_0^2H_0 .
$$
This is impossible at zero since $\deg J_i^3\le m$, $\operatorname{ord}_0 H_0\ge2m$ and $\operatorname{ord}_0 Z_0\ge3m$. Thus no such $i$ occurs. If $9\nmid m$, the same induction through index $m$ now gives $Z_0\mid X_0^2H_0$ at every root of $Y_0$, forcing $Y_0\mid H_0$ by coprimality. This contradicts the degrees. We have proved
$$
                              27\mid b_*,\qquad 27\mid d.       \tag{2}
$$

## From 27 to 54

Assume $D<54$. Then $b_*=d=27$, $m=9$, $X_0$ is a unit constant, $Y_0=y u^{27}$, $H_0=z u^{18}$ with $yz\ne0$. In particular $18a_*\equiv9\pmod{27}$, so $a_*\equiv2\pmod3$. Set
$$
                         r'=r-1/54 .
$$
For the stated denominators $r'\ge\rho$ whenever the poles are present. First consider $r'>\rho$ or $J=1$. Then $J_3=0$. For rational poles an exponent at index three must be at most three. None of $1,2,3$ satisfies $a_*i\equiv3\pmod{27}$ when $a_*\equiv2\pmod3$. For conjugate poles the smallest possible positive exponent is six and $6(r-\rho)>1/9$.

Use (1) in the local ring at zero. The coefficients $Z_3,Z_6$ are zero by the same comparisons as above. At orders nine and twelve the resulting divisibilities are
$$
  Z_0\mid (H_3-X_3)^3+4 X_0^2H_0,\qquad
  Z_0\mid 4 X_0^2H_3+8 X_0X_3 H_0.                               \tag{3}
$$
Here $J_4=0$ by the norm-index argument for $J$ when the poles are conjugate. For rational poles $r-\rho\ge2/27$, so a contribution to $J_4$ needs exponent at most two. Exponent one would require $a_*\equiv4\pmod{27}$, impossible. Exponent two requires $a_*\equiv2\pmod{27}$ and $r-\rho=2/27$. In that case $J_2=0$ from the earlier comparison. The rational denominator has $l\equiv j\pmod3$ by its linear coefficient, and $l+j=D\equiv0\pmod3$, hence $3\mid l,j$. Again $J_4=0$.

The first divisibility gives $\operatorname{ord}_0(H_3-X_3)=6$. The supports of $X_3,H_3$ are disjoint since their exponents have distinct classes after multiplication by $a_*$, respectively $3$ and $12$ modulo $27$. Thus both have order at least six. The second divisibility gives $\operatorname{ord}_0 H_3\ge24$. Therefore $X_3$ has order six and $a_*\equiv5\pmod9$. The equation $Z_3=0$ implies $2X_0Y_3=-X_3Y_0$, so $Y_3$ has order 33.

Now $3r'\in\mathbb Z+1/2$. At weight $r'$ the minimum of the numerator weights is greater than $-1$ by the degree bound. Its attaining exponents are divisible by three by the norm bound, so this minimum is at least $-1/2$. It is exactly $-1/2$ because $Y$ has terms of degrees 27 and 33 of that weight. All numerator terms with exponent not divisible by three now have weight at least $1/2$.

Substitute $h=3^{r'}v$ in a field with the required root of three. Use bars for reduction in this variable and put $W=\overline{\sqrt3\,Y}$. The sum identity gives $v_{r'}(S)\ge-1/6$, hence $v_{r'}(S)\ge0$ by the half-integral weights. Also $v_{r'}(X)\ge0$. Otherwise in
$$
             6X^3-6XY^2+12X^2S+6XS^2+S^3=nJ^3
$$
the first two terms at weight $-1/2$ would give $\overline{\sqrt3\,X}=\pm W$, impossible since only $W$ has a term of degree 27. Reduction now gives
$$
                          \bar S^3=2\bar X W^2 .
$$
All three polynomials here use only exponents divisible by three. In particular $\bar S^3$ is a ninth power over the algebraic closure. But $W$ has a term of degree 33. It has a nonzero root of multiplicity not divisible by nine since its order at zero is 27. At this root $\bar X$ must vanish too, and then $\bar S$ vanishes. Lift the root to a unit. The surviving coefficients of $X,S$ at weight zero and those of $\sqrt3\,Y$ at weight zero belong to the field obtained by adjoining $\sqrt3$, since their exponents are divisible by three. Choose the lift in an unramified extension of this field. All higher weights are at least $1/2$. Consequently $v(X),v(S)\ge1/2$ and $v(Y)\ge0$ there. This forces the displayed cube sum to have valuation at least $3/2$ even though $nJ^3$ has valuation one, a contradiction.

## Placing the poles and the remaining case

A single pole is rational and moving it to infinity proves the polynomial case. Otherwise choose a parameter $h$ over $\mathbb Q_3$ putting the integral point at zero and the poles at $\pm\gamma$. This is done by subtracting the mean of the two pole reciprocals in the reciprocal coordinate. Thus $\gamma^2\in\mathbb Q_3^\times$. The coordinate $u=(\gamma-h)/(\gamma+h)$ gives Laurent polynomials with exponents in $[-l,j]$ after interchanging the multiplicities if needed. The Gauss weight zero in $u$ is the weight $\rho=v(\gamma)$ in $h$ since the fractional linear change from $h/\gamma$ is invertible on reduction.

Suppose the coordinate minimum at this Gauss point is negative. At weight $\rho$ the denominator $J$ has weight zero, so the numerator minimum is negative there too. By continuity a first tie occurs at $r>\rho$ and the argument above applies unless $r'=\rho$. Equality requires $b_*=27$ and $2a_*-1\equiv0\pmod{27}$, so $a_*\equiv14\pmod{27}$. These are ramified conjugate poles and $D=2j$. At this weight the numerator minimum is $-1/2$ by the degree-27 initial term, the norm bound and the same degree estimate. All terms attaining this minimum have odd degree. In particular the degree-$D$ coefficients, weighted by $D\rho$, are integral. The denominator has top term of weight zero, so the opposite rational parameter $h=\infty$ is also integral. In the reciprocal coordinate there is a second first tie before reaching the same pole radius. By (2) each tie has initial degree at least 27. In the original coordinate, every numerator term attaining the negative minimum at $\rho$ must have degree at least 27, since a term of degree 27 or higher was tied at weight zero at the first tie. The reciprocal argument makes its degree at most $D-27$. Hence $D\ge54$ in this case as well.

Finally suppose all Laurent coefficients are integral in $K=\mathbb Q_3(\gamma)$. The valuation group lies in $\frac12\mathbb Z$, so the weight of the sum is strictly larger than $1/3$ at the unit circle. The three reductions sum to zero and have nonzero constant product, by the sum identity. They are Laurent monomials, necessarily constants since their sum is zero and their product constant. Their values at $u=1$ give the prescribed unit residues. Multiplying by $u^l$ gives polynomial projective coordinates. Applying the norm bound at weight zero shows $3\mid l$ and hence $3\mid j$. Thus the full norm bound at every weight applies to the Laurent coordinates themselves.

Move towards infinity to the first tie of a nonconstant term with the constants. For clarity, write $e\le2$ for the ramification index of $K$, $r=a_*/(eb_*)$ for this negative weight in lowest terms relative to $1/e$, and choose $\pi^{eb_*}=3\eta$ with $\pi^{b_*}$ a uniformizer of $K$ and $\eta$ an unramified unit. For a ramified quadratic one may take the square root of three times a rational unit. For an unramified field take $\eta=1$. Reduction modulo three uses $k_K[\pi]/(\pi^{eb_*})$ with $k_K$ the residue field. Negative exponents have weights strictly greater than $1/2$, since the corresponding coefficients were nonunits at weight zero. Thus the first-tie calculation through (2) applies with $m=eb_*/3$, $J=1$, and $\eta H^3$ in place of $H^3$. Indeed only terms of $X,Y$ of weights at most $1/3$ and terms of $S$ of weights at most $4/9$ contribute to the two comparisons through index $m$. The degree argument uses the same unequal intercepts since $3\nmid e$, and the congruence on exponents of $H_0$ remains $a_*i\equiv m\pmod{b_*}$. This gives $27\mid b_*$ and $j\ge27$. Interchanging $u$ and $1/u$ gives $l\ge27$, completing the proof.

The result bounds degrees of curves. It does not rule out integer triples, and it does not provide the required global construction.
