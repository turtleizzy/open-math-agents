# A height obstruction on the exact level

In the real cone $a<0$, $b,c>|a|$, the set of ordered parallel pairs on the level $F=n\ne0$ is bounded in endpoint coordinates. On any closed set of normalized directions contained in this cone the bound is uniform. For a primitive integer direction $V$ there and two different integer endpoints, this gives
$$
 \max_i\{|R_i|,|R_i+hV_i|\}\le C |n|^{1/3},
 \qquad \|V\|_\infty\le 2C|n|^{1/3}.
$$
Consequently, for **each** admissible nonzero $n$ there are infinitely many prime directions for which the ordered equation has integral points over every $\mathbb Z_p$ and real points, and has **no such pair over $\mathbb Z$**. This concerns the demand for a second representation on the same prescribed line. An integer representation of $n$ by itself need not satisfy it. [Local direction construction](finite_midpoint_directions.md) · [Checked real polar and ordered-root obstruction](MidpointCompactChamber.lean)

For a point $X=(x,y,z)$ on the real Fermat cone,
$$
 (y^2+z^2)^3-(y^3+z^3)^2=y^2z^2\{(y-z)^2+2y^2+2z^2\}\ge0.
$$
Thus $x^2\le y^2+z^2$. Away from the origin this implies
$$
 A(X,V)=ax^2+by^2+cz^2\ge(a+b)y^2+(a+c)z^2>0.
$$
The midpoint quadric $Q=0$ therefore has no nonzero real point with $F(R)=0$. Indeed, if $h=0$ then $A(R,V)=0$. If $h\ne0$, let $s=-h-3A(V,R)/F(V)$ be the third root. A line through the origin has at most one distinct zero of $F$ since $F(V)>0$, so all three endpoints here are nonzero. At the three roots its derivatives are the positive number $F(V)$ times $hs,h(h-s),s(s-h)$. Their product is $-h^2s^2(h-s)^2\le0$, contradicting their strict positivity. This also treats repeated roots. Lean verifies this entire sign obstruction for the displayed chord equations. [Lean proof](MidpointCompactChamber.lean)

Normalize $V$ by $\|V\|_\infty=1$ and the pair coordinates $(R,h)$ by $\|(R,h)\|_\infty=1$. On such a closed direction set the simultaneous quadric locus is compact, and $|F(R)|$ has a positive minimum there. Cubic homogeneity bounds $(R,h)$ for any level $n$ and bounds both endpoints as stated. With an unnormalized primitive integer direction, Bézout shows that any difference of integer endpoints is an *integer* multiple of $V$. For any chosen level use a fixed closed box of normalized directions strictly inside the cone, containing the real data of the local prime construction in its interior. That construction gives unbounded $q$ with $F(V)=gq$, $g\mid6$, locally integral pairs everywhere, and $\|V\|_\infty\to\infty$. Beyond the height bound an integer pair is impossible. On each such surface the set of integer pairs is empty and the set with any fixed bounded denominator is finite.

There is also an obstruction to the finitely many directions working at *some* index for every admissible $n$. For a single fixed integer $V$ in this chamber, at most $O_{V,\epsilon}(X^{2/3+\epsilon})$ levels $0<|n|\le X$ have an integer pair. To count them, set $U=2R+hV$ and use
$$
 3bU_2^2+3cU_3^2=3|a|U_1^2-F(V)h^2 .
$$
All four coordinates have size $O_V(X^{1/3})$. For each $U_1,h$, the definite binary quadratic form has $O_{V,\epsilon}(X^\epsilon)$ representations of the given nonzero integer by the imaginary quadratic norm and divisor bound; zero contributes only one. A finite union therefore contains a density-zero set of integer targets, while the seven admissible residue classes have density $7/9$. The same finite list can supply the locally soluble exact equations and the many nearby squarefree multiples proved earlier. [Finite list and set of represented multiples](finite_midpoint_directions.md)
