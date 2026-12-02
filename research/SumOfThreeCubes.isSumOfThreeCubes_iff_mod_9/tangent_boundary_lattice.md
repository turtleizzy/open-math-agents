# The integral boundary lattice of a tangent plane

Let $F(u,v,w)=u^3+v^3+w^3$. Fix a primitive integral point $P=(a,b,c,d)$ with $d>0$, $F(a,b,c)=nd^3$, and write $A=(a,b,c)$. Define the rank-two lattice

$$
 T=\{w\in\mathbb Z^3:\ \sum a_i^2w_i=0,\ w\equiv-eA\bmod d\text{ for some }e\}.
$$

The finite descent question concerns nonzero binary cubic values in this lattice and their common factors with the other three output coordinates. The prime-denominator version and its resultant were recorded in [the earlier scalar tangent test](prime_tangent_cancellation.md).

## Integral twists and equivalence of all full charts

Given $w=dy-eA$ in $T$, put $V=(y,e)$. This is an integral tangent lift. With $f(V)=\sum y_i^3-ne^3$ and $H(V)=\sum a_i y_i^2-nde^2$, its third intersection has projective coordinates

$$
 Q=f(V)P-3H(V)V,\qquad F(w)=d^2 Q_4 .
$$

Thus $n(F(w)/d^2)^3$ has an integral three-cube representation. The map from tangent lifts to $T$ has kernel $\mathbb ZP$ by primitivity. In particular choosing a primitive vector of $T$ gives two columns $P,V$ spanning a saturated rank-two lattice in $\mathbb Z^4$. They are independent modulo every prime. The identity and the actual integral representation are proved in [TangentBoundaryLattice.lean](TangentBoundaryLattice.lean).

Write $M=a^3+b^3$. If $M\ne0$ and $\gcd(M,b^2d)=1$, choose $K,L$ with $KM+Lb^2d=1$. Put $k=Lac^2$, $i=-Kac^2$, and $j=-c^2(Ld+Kb)$. A basis of $T$ is

$$
 (db^2,-da^2,0),\qquad (i,j,1).
$$

Indeed, the second column lies in $T$, with $Mi=db^2k-ac^2$, $Mj=-da^2k-bc^2$. Subtracting its multiple $w_3$ from any vector of $T$ leaves last coordinate zero. The remaining first two entries are divisible by $d$ since $\gcd(c,d)=1$, and their quotients are a multiple of $(b^2,-a^2)$ since $\gcd(a,b)=1$. Conversely both columns belong to $T$. In the paired chart of [QuarticTangentIndexForm](QuarticTangentIndexForm.lean), the substitution $s=Mx+ky,t=y$, followed by division by $M^2$, gives precisely $F(x(db^2,-da^2,0)+y(i,j,1))/d^2$. Every full pairing satisfying its unit assumption therefore gives the same values under an integral unimodular parameter change. The two basis assertions and the cubic identity are Lean theorems **full_pair_basis** and **chart_identity**.

For the discriminant, put $g=\gcd(a,b,c)$ and $A'=A/g$. Then $g$ is a unit mod $d$, $g^3\mid n$, and the lattice is the same one for $A'$ at target $n/g^3$. The primitive normal $R=((a/g)^2,(b/g)^2,(c/g)^2)$ has a Bézout vector $B$ with $R\cdot B=1$. The kernel $\Lambda$ of $R$ reduces modulo $d$ to the full kernel, since this Bézout identity splits the map over $\mathbb Z$. The residue of $A'$ lies in this kernel and generates a subgroup of order $d$ by primitivity. Thus $T$ has index $d$ in $\Lambda$ and its basis vectors have cross product $\pm dR$. Lifting a basis of $T$ to tangent directions also proves the denominator cubic has integral coefficients. **boundary_discriminant** expresses the discriminant of the restricted Fermat cubic as a sextic in the three coordinates of the cross product. Substitution gives the universal saturated discriminant

$$
 \Delta_T=27nd\,\prod_{i=1}^3(nd^3-2a_i^3)/g^{12}.
$$

This includes centers at which none of the three paired charts has its required unit condition. The lattice index argument and this general specialization are given here on paper. The dual and factorization identities are checked in Lean.

## Content at the primes of smooth reduction

Assume $p\nmid3n$, set $R_e=\mathbb Z/p^e$, and take a primitive $w\in T$. Some minor of $P,V$ is a unit in $R_e$. Consequently $Q=0$ in $R_e^4$ exactly when $f(V)=H(V)=0$ there. The $P^3$ and $P^2V$ coefficients already vanish by incidence and tangency. These are precisely the four coefficients for the line spanned by $P,V$ to lie on the reduced surface as a polynomial identity over $R_e$.

Here every such line is diagonal. Over the residue field, take any two independent coordinate rows for parameters $y,t$ and write the two remaining coordinates as $A_0y+B_0t,C_0y+D_0t$. The two mixed coefficients, omitting the unit factor $3$, are $hA_0^2B_0+kC_0^2D_0$ and $hA_0B_0^2+kC_0D_0^2$ for unit diagonal weights $h,k$. If all four entries are nonzero, division of these equations gives $A_0D_0=B_0C_0$. The two remaining linear forms would be proportional and their total cubic contribution zero by either mixed equation, contradicting the nonzero pure coefficient of either pivot coordinate. A zero entry forces an opposite diagonal or anti-diagonal shape by the same equations and the two pure coefficients. Thus the four coordinates pair. Choose $y$ from the pair of numerator coordinates and $t$ as the fourth coordinate. After relabeling the other coordinates, the diagonal entries $A_0,D_0$ and the determinant $A_0D_0-B_0C_0$ are units. This pivot choice lifts to $R_e$. The mixed equations now say

$$
 \begin{pmatrix} A_0^2&C_0D_0\\A_0B_0&D_0^2\end{pmatrix}
 \binom{B_0}{C_0}=0.
$$

The determinant $A_0D_0(A_0D_0-B_0C_0)$ is a unit, hence $B_0=C_0=0$ in $R_e$ itself. The pure equations give $A_0^3=-1$ and $D_0^3=n$. Accordingly the tangent content reaches $p^e$ exactly when the reductions of both $P$ and $V$ belong to a line

$$
 X_j=-\zeta X_k,\qquad X_i=\beta X_4,\qquad
 \zeta^3=1,\quad\beta^3=n\pmod {p^e}.
$$

The linear independence test and the invertible mixed-coefficient calculation are Lean theorems **common_zero** and **diagonal_chart**. The residue-field pivot classification is **reduced_line_shape**. The valuation deductions in this note are paper arguments. [TangentLineContent.lean](TangentLineContent.lean)

At $p\nmid3nabcd$, an equivalent exact formula for each individual primitive direction is

$$
 v_p(\gcd Q)=\sum_{i=1}^3 \min\{v_p(w_i),v_p(nd^3-a_i^3)\}.
$$

At most one summand is positive. Here $w$ is primitive mod $p$ since $p\nmid d$. To see this directly, put $A_i=a_i^3,\ t_i=w_i/a_i$ and $S_j=\sum A_i t_i^j$. Tangency is $S_1=0$. The two vanishing conditions are $S_2=S_3=0$ since $P$ and the boundary direction are independent and $d$ is a unit. Modulo $p$, group the nonzero $t_i$ by their values. The Vandermonde matrix for the first, second and third moments implies that each nonzero group's weights sum to zero. Since all $A_i$ and their total $nd^3$ are units and $w$ is primitive, exactly one $t_i$ is zero and the others have one common nonzero residue. Over $R_e$, the identity
$S_3-(t_j+t_k)S_2+t_jt_kS_1=A_i t_i(t_i-t_j)(t_i-t_k)$ then forces $t_i=0$. The equation $S_2-t_kS_1=0$ forces $t_j=t_k$. Finally $S_1$ forces $A_j+A_k=0$. The reverse implication uses $S_1$ to deduce $t_j=t_k$ from $t_i=0$ and $A_j+A_k=0$. This higher-power step is checked in **unit_moments**.

### The maximal good part at a fixed center

Suppose $M_i=nd^3-a_i^3\ne0$ for each $i$. Otherwise $n$ is already a cube. Define positive integers

$$
 K_i=\frac{|M_i|}{\gcd(a_j,a_k)^2\,\gcd(a_i,d)^2},\quad \{i,j,k\}=\{1,2,3\}.
$$

Both gcds have their cubes dividing $M_i$ and are coprime to each other by primitivity. At $p\nmid3n$ with $n$ a cubic nonresidue, the content exponent is always zero. If $n$ is a cube modulo $p$, the largest **attainable** exponent is $\max_i v_p(K_i)$.

For pairing $i$ the maximal depth at which $a_j+\zeta a_k$ vanishes is $v_p(M_i)-2\min(v_p(a_j),v_p(a_k))$. Divide both inputs by their common power of $p$. If neither reduced ratio matches a root, the remaining sum of cubes is a unit. If it vanishes modulo $p$, the matching root is simple, lifts to $\mathbb Z_p$, and the other factors are units over the unramified splitting field. This also works when one of the two inputs is zero, with valuation $+\infty$ at zero. The same argument gives $v_p(M_i)-2\min(v_p(a_i),v_p(d))$ for the best $\beta$ in the second pair since $n$ is a unit cube locally. At most one of the two minima is positive. Thus $v_p(K_i)$ is exactly the depth available at the center itself.

For attainment, the corresponding diagonal line through $P$ modulo $p^e$ is contained in its tangent plane, and picks a primitive residue direction in the quotient by $P$. The kernels of the gradient equation reduce surjectively here, since the gradient has a unit coordinate at $p\nmid 3n$. Thus this direction is available in $T/p^e T$. For every chosen prime we may prescribe that direction by a single projective parameter congruence. Chinese remaindering leaves an index-$L$ sublattice, where $L$ is the part of $\operatorname{lcm}(K_1,K_2,K_3)$ supported on primes $p\nmid3n$ at which $n$ is a cube. It contains a primitive vector that attains all prescribed valuations: in a basis, choose a primitive residue pair modulo $L$, lift its first coordinate to a nonzero integer, and avoid the finitely many additional prime divisors of that integer when lifting the second coordinate. Hence $L$ is the exact maximal good part of the content, simultaneously over all primes. The narrower, constructive line cancellation without restrictions on the other two numerator coordinates appears in **extra_line_content**.

## Square factors of the target

If $m^2\mid n$ and $\gcd(m,d)=1$, impose $w_i\equiv r a_i\bmod m$ on $T$ for some $r$. In the boundary variables, with $w_i=r a_i+m v_i$ and $H_\infty=\sum a_iw_i^2$, tangency gives

$$
 H_\infty=-r^2nd^3+m^2\sum a_i v_i^2,\qquad
 F(w)=-2r^3nd^3+3r m^2\sum a_i v_i^2+m^3F(v).
$$

The corresponding lift $V$ has its first three coordinates congruent to one multiple of $A$ mod $m$, since $d$ is invertible. The same expansion for $V$ gives $m^2\mid f(V),H(V)$; it even gives divisibility by $\gcd(n,m^2)$ without assuming $m^2\mid n$. Therefore the **actual represented twist** is $n(F(w)/(d^2m^2))^3$. The existential output witnesses, with only the specified congruences, are kernel-checked in **target_square_twist**. When $\gcd(a,b,c)=1$, this is an index-$m$ condition: modulo $m$, the primitive plane kernel has rank two, $A$ is a primitive vector in it, and specifying its span gives index $m$. The extra scalar $m^2$ lowers the form discriminant by $m^2$, after the parameter index contributes $m^6$.

More precisely at an odd or even prime $p\nmid3abcd$ dividing $n$, let $k=v_p(n)$, $h=\min_{i<j}v_p(t_i-t_j)$, $t_i=w_i/a_i$, for a primitive direction. The common content exponent is exactly $\min(k,2h)$. When $h=0$, grouping nonzero residues by Vandermonde as above shows simultaneous vanishing is impossible: a proper lump of at least two nonzero weights would leave a single nonzero weight, whereas the total weight vanishes mod $p$. For $h>0$, write $t_i=t+u_i$ with $u_3=0$ and $t$ a unit. Then $S_2=-t^2nd^3+\sum A_i u_i^2$ and $S_3-3tS_2=t^3nd^3+\sum A_i u_i^3$. If $2h<k$, both $u_1/p^h,u_2/p^h$ are nonzero mod $p$, with weighted sum zero. Their weighted quadratic sum is a unit since $A_1+A_2=-A_3$ mod $p$ is a unit. Thus $v_p(S_2)=2h$. If $2h>k$, the first displayed identity gives valuation $k$; if $2h=k$, the second gives valuation $k$, and both moments are divisible by $p^k$.

There is an additional cube normalization at a flex. Suppose $m^3\\mid n$, $m\\mid c$, and $b$ is a unit mod $m$. Take any tangent lift with numerator $rA+mU$. Its tangent equation gives $\\sum a_i^2 U_i=0\\bmod m$. Moreover $a^3+b^3=0\\bmod m$, so after substituting $b^2U_2=-a^2U_1$, the identity $b^4\\sum a_iU_i^2=ab(a^3+b^3)U_1^2=0\\bmod m$ gives another factor of $m$ in the quadratic moment. The complete tangent output now has content divisible by $m^3$. More generally $m\\mid3\\sum a_iU_i^2$ suffices and is automatic for $m=3$. Thus at a target divisible by $27$ one projective mod-$3$ congruence removes a full $27$ from the tangent numerators and denominator. The corresponding identities are **target_flex_cube** and **triple_lift_content**. Translating this statement from target $q^3 n$ to target $n$ multiplies the resulting denominator by $q$.

## The fixed numerical factor and the descent gap

Assume $\gcd(a,b,c)=1$. The common numerical content of the tangent parametrization over all primitive directions is the product of a factor $2$ exactly when $n,a,b,c,d$ are all odd and a factor $3$ exactly when $3\nmid abc$.

At a smooth prime the geometric point lies on at most three diagonal lines. This follows by pairing: at a point with all coordinates nonzero each pairing can give at most one line, and if two coordinates vanish only their pairing can work, giving at most three lines. Thus some one of the $p+1$ directions avoids them if $p\ge5$. In characteristic two, for unit $n$, each of the three directions is a line exactly when the reduced point is $(1:1:1:1)$. With exactly two odd coordinates there is only one such line. No $4$ is fixed, since there are six directions modulo $4$ and each of the at most three reduced lines has one possible lift by the diagonal calculation. At $p\ne3$ dividing $n$, the cubic is a cone over a smooth plane Fermat cubic; the point is smooth because the primitive numerator is not its vertex. The only line through the point on this cone is its generator. Projection to the base plane sends every other possible line to a line in the cubic, which is impossible.

Modulo $3$, every tangent output is $(\sum V_i-nV_4)P$ with the sum over the three numerator entries. This linear functional vanishes identically on the reduced tangent plane exactly when $3\nmid abc$ and, for $3\nmid n$, also $3\nmid d$. If $3\nmid abc$, reduction modulo $9$ already precludes $3\mid d$, since three unit cubes cannot sum to $0\bmod 9$. If the factor $3$ is fixed, no $9$ is fixed. The bilinear matrix for the second polar is diagonal with entries $a,b,c,-nd$ and rank $4$ or $3$ over $\mathbb F_3$. Its restriction to the orthogonal hyperplane to $P$ has positive rank: the plane has dimension $3$, and its radical has dimension at most $2$. Since $2$ is invertible there, the quadratic form has a nonzero value. Choose such a tangent direction $V$. Its lift is independent of $P$ and $3H(V)$ has exact valuation one.

The finite factors do not themselves force a smaller denominator. Even the discriminant-only small-value bound has the wrong scale at general large centers. Write $B_i=nd^3-2a_i^3$ and suppose the $a_i$ are distinct and all $B_i$ nonzero. Since $\sum B_i=nd^3$, the largest absolute factor is at least $|n|d^3/3$. The second largest is at least a constant multiple of $d^2$ for fixed $n\ne0$: two smaller factors would put two distinct integers within a sufficiently short interval around $(n/2)^{1/3}d$. The smallest is at least one. Thus $|\Delta_T|\gg_n d^6$, using $g^3\mid n$. A bound of order $|\Delta_T|^{1/4}$ alone does not establish a vector with denominator below $d$. The unresolved condition is a primitive $w$ whose value $|F(w)|/d^2$ is simultaneously small relative to $d$ and to its **attained** tangent content. The maximum attainable content fixes a direction lattice, and no uniform small-value proof on those lattices is supplied here.

The [independent modular check](tangent_line_content_check.py) exhausts 89,872 projective direction classes at 274 primitive centers, over moduli $16,27,25,49,169$. It compares the actual polar values with the good-prime maximum, the direction-specific ordinary formula, the target-prime moment formula where applicable, and the fixed factors at $2$ and $3$.
