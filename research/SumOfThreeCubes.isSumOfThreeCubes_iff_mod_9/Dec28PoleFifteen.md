# Excluding common pole order fifteen

Under the hypotheses of [the slope argument](Dec28PoleSlope.md), the common pole order is at least **18**, so the degree is at least **36**. It remains to exclude $m=15$. We use the notation and the proof of that note. Keep $e\in\{1,2\}$ and the choice $N=\kappa T^e$.

Consider any break $\lambda=r/s$ with largest exponent $M$ positive and divisible by three, smallest exponent $j$, and width $M-j\le30$. We want to prove $9\mid s$. This is immediate if $a=e/3$ or $b=e/3$ as before. Suppose henceforth that
\[
              a<b<e/3,\qquad 9\nmid s .
\]
The case $c=0$ in (2) of the earlier note is still impossible, since $0<p'\le M/3\le5$ would have to be divisible by nine. Thus $d=b-a$ is the order of the nonzero factor $h$ in the cross product. This order is independent of the choice of slope. Indeed changing the scale $u=T^\lambda v$ adds a multiple of $DP$ to $\partial P$ at a fixed argument, preserving the cross product. The scalar $h$ does not depend on the Laurent variable.

## A second divisibility test

We have $0<\alpha=d/q<1$ and its reduced numerator is a multiple of three. Write $S=x+y,\ W=x-y,\ Z=z$. We have
\[
      S^3+3SW^2+4Z^3=4N,\qquad
      W\mid (4N-S^3)DZ+ZS^2 DS .                                   \tag{6}
\]
The second statement follows from differentiation of the first. The quotient is $3SW\,DZ-ZW\,DS-2ZS\,DW$. It holds even with a common factor between $W$ and $Z$. [Lean identities](Dec28PoleDerivative.lean)

If $f=B/A$ has a pole of order $p$ at a nonzero root of $A$ of multiplicity $l$, then $p=\alpha l$ and $3p\le l$. Since $\alpha$ cannot equal $1/3$, we have $3p<l$. The leading polynomial of $S$ is $C=-Af^3/3$ at order $a+3d$, with $3(a+3d)<e$. Consequently the leading polynomial of the right side of (6) is
\[
               C^2(B\,DC-C\,DB)=-2A^4f^9 Df/27 .
\]
It is nonzero since $f$ has a pole. By (6), $A$ divides this polynomial in the Laurent ring. At the nonzero root the order of $Df$ is $-p-1$, so
\[
                      l\le4l-10p-1,\qquad 10p<3l.                    \tag{7}
\]
If $3\nmid s$ then $3\mid l$ by the lifting argument in the earlier note and $9\mid p$. This gives $l>30$. If $3\mid s$ then $3\mid p$ gives $l>10$. In either case $sl>30$, impossible. [Lean integer exclusions](Dec28PoleFifteen.lean)

## The next break

As in (3) of the earlier note, $f$ can have no pole at infinity. A constant $f$ would make $A$ a monomial. Thus $f$ has a pole at zero, say of order $p=\alpha j>0$. We have $3\mid j$ since $3\mid M$ and either $3\mid s$ or all nonzero root multiplicities of $A$ are multiples of three. In particular $0<j<M$.

Because the final slope is $-15$, a next break exists. Denote it by $\lambda'=\lambda+\delta$, with $\delta>0$. At this break
\[
       a'=a+j\delta,\qquad \mathrm{ord}_{\lambda'} z\le b+(j-p)\delta.
\]
The second inequality uses the coefficient of lowest exponent in $B=Af$. If $a'<e/3$ the common leading flex is unchanged on the interval and at its two ends. So $b'-a'\le d-p\delta<d$. This would force $c'=0$ at the new break, since $h$ has order $d$. At a strict break with $b'<e/3$ this is impossible by the same flat-case calculation using largest exponent $j$. With $b'=e/3$ it would give $DB'=0$ for a nonconstant $B'$. Thus $a'=e/3$.

The next break has rational series coefficients by the local discussion of the earlier note. Its largest exponent $j$ is a multiple of three, hence the new denominator $s'$ is divisible by nine. Write $j'$ for the smallest exponent. The exponents lie in the class $j\bmod s'$ and this class is nonzero since $e/3$ is nonintegral. Their leading cubic sum is the nonzero constant $\kappa$. In particular $j'<0<j$. Extracting $v^{j'}$ and putting $w=v^{s'}$ gives
\[
              P^3+Q^3+R^3=\kappa w^r,\qquad
              r=-3j'/s',\qquad k=(j-j')/s'\le3 .
\]
Here the polynomials have maximum degree $k$, their constant vector is nonzero, $0<r<3k$, and $3\nmid r$. Both endpoint vectors are rational Fermat vectors.

## A monomial of low degree

Permute the coordinates so that the leading vector is $(b,-b,0)$. The same coordinate must vanish at zero. Indeed, for each of the three pair norms $H$, for instance $P^2-PQ+Q^2$, we have
\[
        \kappa^{2k}\left(H(0)/\mathrm{lc}(H)\right)^r
                      \ \text{a cube in }\mathbb Q.
\]
This follows by taking the norm in $\mathbb Q[w]/(H)$, where $\kappa w^r$ is the cube of the remaining coordinate. The degree of each $H$ is $2k$ and each constant term is nonzero. If the endpoints differed, two such ratios would have quotient nine, forcing $9^r$ to be a rational cube. This contradicts $3\nmid r$. [Scaled norm](Dec28PoleMonomial.lean) · [Endpoint alignment](Dec28PoleAlign.lean)

Now $P+Q\ne0$ and $1\le\deg(P+Q)<k$. The degree of $(P+Q)H$ is at least $2k+1$, whereas $\deg R^3\le3(k-1)<2k+1$. Hence $r\ge3$. At zero we have $w\mid R$, so $w^3\mid (P+Q)H$. Since $H(0)\ne0$ this forces $w^3\mid P+Q$, a contradiction. [Lean short monomial proof](Dec28PoleShort.lean)

This excludes the next break and proves that each original break under consideration had $9\mid s$. The same argument applies after inversion of the Laurent variable. Following the slopes from the two ends as before gives $9\mid 2m$, impossible at $m=15$.

The series and geometric steps remain on paper. This bound concerns one rational formula over the variable level, and leaves open any single-level construction and the general three-cubes conjecture.
