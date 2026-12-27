# Laurent curves and reduction of their directions at infinity

Set $F(x,y,z)=x^3+y^3+z^3$, $E=\{F=0\}$ in the projective plane.
A Laurent polynomial triple of constant level $n\ne0$ can be used in a
two-pole construction, for example by choosing a suitable Pell unit as the argument.
The following results give necessary conditions at primes away from 3.
They give no obstruction to a single integral point on $F=n$.

## Sextics (Lean)

Let $R$ be a domain, $\rho:R\to k$ a homomorphism to a field of
characteristic different from three and $0\ne\pi\in\ker\rho$.
Suppose
$$
 F\left(\sum_{i\in s}\pi^{b_i}v_i X^i\right)=\pi^e r X^9,
 \qquad \{0,6\}\subseteq s\subseteq\{0,\ldots,6\}.
$$
Here $b_i,e$ are natural numbers, $3\nmid e$, $\rho r\ne0$,
$v_i\in R^3$ and $u_i=\rho v_i\ne0$ on $s$.
Then $[u_0]=[u_6]$ or exactly one of
$\sum_j u_{0j}^2 u_{6j}$, $\sum_j u_{6j}^2 u_{0j}$ is zero.

In particular if $[u_6]=[y:x:z]$ for $u_0=(x,y,z)$, these
two projective endpoints must coincide. If also $z=t(x+y)$, then
$$
                         x+y=0\quad\text{or}\quad 1+4t^3=0.
$$

See [Dec27CRModel.lean](Dec27CRModel.lean), namespace
`ThreeCubesResearch.CubicReturn`. The first assertion follows by applying
`Graded.transport` to `Model.grade`. The next two are
`Model.collapse` and `Model.slope`.
The ten modules from [Dec27CREdge.lean](Dec27CREdge.lean) through
[Dec27CRModel.lean](Dec27CRModel.lean) use convolution, a lower supporting
line, polynomial Fermat and the polar forms of $F$. No elliptic curve
theory is required for the Lean result.

**Application over number fields.** Take a Laurent triple supported in
$[-3,3]$, with both endpoints present and interchanged projectively by
swapping the first two coordinates. Write $z=t(x+y)$ at one endpoint,
where $x+y\ne0$. Assume $F=n$ and work at a place over a prime $p\ge5$
such that $3\nmid v(n)$. Then
$$
                  v(t)<0 \quad\text{or}\quad v(1+4t^3)>0.
$$
Indeed if $t$ is integral at the place then the endpoint scaled to
$x+y=1$ has $(x-y)^2=-(1+4t^3)/3$. All its coordinates are integral,
so $x+y$ stays nonzero on reduction. Multiplying the triple by
$\pi^d X^3$ for sufficiently large $d$ and extracting the common
uniformizer power of each coefficient gives the hypotheses above with
$e=3d+v(n)$. This also applies when $n\in\mathbb Q^\times$,
$3\nmid v_p(n)$ and the coefficients are defined over a quadratic field,
since the ramification index is one or two. This application, and the
extension below, are written arguments.

## Arbitrary pole orders

Let $K$ be a discretely valued field with normalized valuation $v$,
uniformizer $\pi$ and residue field $k$ of characteristic different from
three. Give $E$ its group law with flex origin $O=[1:-1:0]$. Suppose
$$
 V(U)=\sum_{j=-m_1}^{m_2} c_j U^j,\qquad
 F(V(U))=n\ne0,\qquad 3\nmid v(n),
$$
where $m_1,m_2>0$, $c_j\in K^3$ and both endpoint vectors are nonzero.
Let $P,Q\in E(k)$ be the reductions of the two projective endpoints,
beginning at $-m_1$.

**Claim.** If $P\ne Q$ there are positive integers $a\le m_1$,
$b\le m_2$ and an integer $r\ge0$ such that
$$
 v_3(a)=v_3(b)=r,\quad 3^{r+1}\mid a+b,\qquad
                 [a/3^r]P+[b/3^r]Q=O.
$$

**Proof.** Omit the zero coefficients and put $w_j=\min_i v(c_{ji})$,
$u_j=\overline{\pi^{-w_j}c_j}$, $e=v(n)$. For real $\alpha$ consider
$$
                   \lambda(\alpha)=\min_j(3w_j-e+\alpha j).
$$
The constant coefficient of the cubic identity implies $\lambda\le0$.
For any face, meaning the set of indices attaining this minimum at some
$\alpha$, set $W=\sum_{\rm face}u_j U^j$. Then
$$
 F(W)=
 \begin{cases}
  0 & \lambda(\alpha)<0,\\
  \overline{\pi^{-e}n}&\lambda(\alpha)=0.
 \end{cases}
$$
Indeed the terms contributing to a fixed exponent $\ell$ from triples
of indices on the face have total coefficient weight
$e+\lambda(\alpha)-\alpha\ell/3$, with strictly higher weights for
other triples. Divide by the corresponding power of $\pi$ and reduce.
For $\ell=0$ if there is no such triple on the face then
$\lambda(\alpha)=0$ is impossible by the same weight comparison.

On any negative face the coefficient vectors in $W$ have a common
projective direction. One can use polynomial Fermat, as in
[Dec27CRFermat.lean](Dec27CRFermat.lean), or the absence of nonconstant
maps from the projective line to a smooth plane cubic. Consecutive
faces share a vertex. Thus if $P\ne Q$ some face has height zero.
There is a unique such value of $\alpha$ by concavity and the absence
of a constant line of height zero. The leftmost and rightmost indices
on that face are $-a<0$ and $b>0$ since the adjacent heights are
strictly negative. Their directions are $P$ and $Q$, by transport along
the negative faces on either side.

On the zero face $\alpha j=e-3w_j$ is integral and prime to three.
Write the reduced denominator of $\alpha$ as $3^r h$, $3\nmid h$.
Then $v_3(j)=r$ for all these indices, and $j/3^r$ occupies a single
nonzero class modulo three. Consequently
$$
 W(U)=U^{-a}g(U^{3^{r+1}}),\qquad
 d=\deg g=(a+b)/3^{r+1},\qquad
 F(g(T))=\overline{\pi^{-e}n}\,T^{a/3^r}.
$$
The homogenized components of $g$ of degree $d$ have no common zero
by this identity and their nonzero endpoint vectors. They give a map
$\phi:\mathbb P^1\to\mathbb P^2$ with $\phi(0)=P$ and
$\phi(\infty)=Q$. The pullback of $E$ is
$(a/3^r)(0)+(b/3^r)(\infty)$.
The plane cycle $\phi_*[\mathbb P^1]$ has degree $d$, counting the
degree of the map onto its image. By the
[projection formula for intersection with a divisor](https://stacks.math.columbia.edu/tag/0ER0)
its intersection with $E$ is $(a/3^r)(P)+(b/3^r)(Q)$ on $E$.
Every such degree-$d$ plane section is linearly equivalent on $E$ to
$3d(O)$, by the flex line at $O$. This proves the group relation.

### Swapped endpoints

The swap of $x,y$ induces negation on $E$ since a point, its swap
and $O$ are collinear. For $Q=-P\ne P$ the relation above requires
$P$ to have order dividing $|a-b|/3^r$, a nonzero integer prime to
three and at most $\max(m_1,m_2)-1$.

As an example, take $n$ as an indeterminate, the coefficient field
$\mathbb Q(n)$ or a quadratic extension, and swapped endpoints of slope
$t(n)\in\mathbb Q(n)$ with $x+y\ne0$. Then $t$ has poles at both zero
and infinity. Indeed, at either place the valuation of $n$ in the
coefficient field is $\pm1$ or $\pm2$. If $t$ is finite there, write
$t_0\in\mathbb Q$ for its value. On reduction $P$ has $x+y=1$ after
normalization and $\delta=x-y$ satisfies
$\delta^2=-(1+4t_0^3)/3\ne0$. Hence $Q=-P\ne P$. The Weierstrass
coordinates $X=-12t_0,\ Y=36\delta$ give $Y^2=X^3-432$, with
$X\in\mathbb Q$ and the point defined over a field of degree at most two.
Such a point cannot have order prime to three. In fact prime-to-$p$
torsion injects under good reduction at $p=5,11$
([Silverman, VII.3.1](https://www.pdmi.ras.ru/~lowdimma/BSD/Silverman-Arithmetic_of_EC.pdf#page=208)).
The orders over $\mathbb F_{25},\mathbb F_{121}$ are $36,144$
respectively, by the trace formula, since cubing permutes each prime
field. This leaves only powers of two for order prime to three. Repeated
doubling would yield a point of order two with rational $X$ because
doubling preserves rationality of $X$. But $432$ is not a rational
cube. This proves the assertion.
