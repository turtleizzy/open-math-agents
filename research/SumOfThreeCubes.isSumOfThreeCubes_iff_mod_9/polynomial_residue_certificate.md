# A finite certificate for polynomial representations

A positive integer $m$ is cubefree if no prime cube divides it. For each such $m$, put $j=1$ if $m\not\equiv4,5\pmod9$, and $j=3$ otherwise. It suffices for the full conjecture to represent **one integer $j^3m$ for each cubefree $m$**. Indeed every nonzero integer is $mu^3$ with $u$ a signed integer. If $m$ is admissible an integer triple for $m$ scales by $u$. If $m$ is forbidden and $mu^3$ is admissible, then $3\mid u$, so a triple for $27m$ scales by $u/3$. [Verified reduction](PolynomialSectionCover.lean)

For polynomial formulas, it suffices to exhibit a positive multiple $M$ of nine and finitely many polynomial identities. For each residue $0\le r<M$ that is not forced divisible by a prime cube dividing $M$, determine $j$ from $r$ modulo nine. Give three polynomials $A_r,B_r,C_r\in\mathbf Z[T]$ with
$$
 A_r^3+B_r^3+C_r^3=j^3(MT+r).
$$
Their values at $(m-r)/M$ represent $j^3m$ exactly. Lean verifies the implication from this finite list to the full converse, including negative targets and zero. Finding such a list is an open step. [Certificate theorem](PolynomialSectionCover.lean)

For a fixed polynomial identity $\sum f_i(T)^3=T$ over $\mathbf Q$, rational rescaling offers only finitely many choices on these reduced targets. The maximum degree $d$ of the $f_i$ must be at least two. In degree one, the leading coefficients obey the exponent-three Fermat equation, so two are opposite and the third vanishes. The vanishing quadratic coefficient then forces the constant terms of the two linear coordinates to be opposite too, making the cube sum constant.

To see the scaling bound, use the common-denominator homogeneous coordinates and fixed integer ideal certificate $L\ne0$ from [the projective argument](rescaled_section_targets.md). For constant denominator $D$ we have $Q(a,b)=Db^{d-1}$. Writing $t=a/b$ in lowest terms, let $s$ be the rational rescaling of the values $f_i(t)$ and put $h=Ls/(Db^d)$. Then $h$ is an integer and
$$
 (Lj)^3m=h^3ab^2(Db^{d-1})^3 .
$$
If $w^3\mid (Lj)^3m$ and $m$ is cubefree, then $w\mid Lj$. This gives $w=hDb^{d-1}\mid Lj$, and $b\mid w$ since $d\ge2$. In particular $Ls=bw$ is an integer divisor of $(Lj)^2$. The list of candidate scalars therefore depends only on the section and $j$. [Scaling bound in Lean](PolynomialSectionScalars.lean)

For each nonzero candidate scalar $s$, the three coordinates at the target $j^3m$ are the rational polynomials $s f_i(j^3m/s^3)$ in $m$. Their integrality is periodic modulo any common positive multiple of their coefficient denominators. Thus a finite menu of polynomial identities, with independently chosen rational rescalings, reduces to a finite collection of congruence tests on both types of cubefree target. An integral specialization in a given residue class makes the polynomials integral on the entire class. After substituting $m=MT+r$ with coefficient denominators dividing $M$, all nonconstant coefficients are integral as well, giving the displayed integer polynomial identities on the covered classes.
