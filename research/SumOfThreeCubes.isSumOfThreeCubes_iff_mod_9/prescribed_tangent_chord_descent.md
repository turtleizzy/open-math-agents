# A decreasing prime chord into the tangent plane of any prescribed point

Fix a nonzero admissible noncube integer $n$, a rational affine point $C$ of $X_n:x^3+y^3+z^3=n$, and an invertible prime progression. Write $D(P)$ for the reduced positive affine denominator of a point. There are three distinct fixed rational tangent planes such that for every $\Lambda>1$ infinitely many ordinary rational chords meet them at three collinear points $A_t,B_t,C_t$ with

$$
D(A_t)=q,\qquad q\ \text{prime in the progression},\qquad
D(C)<D(C_t)<q/\Lambda,\qquad D(B_t)\ll q .
$$

The last plane is the tangent plane at the prescribed $C$. The line $C_tC$ has intersection divisor $C_t+2C$ with the surface. Thus an ordinary residual on three different tangent curves followed by inverse tangency gives two strict decreases ending at the prescribed point. One may prescribe any least-denominator point for $C$. The prime inputs are selected after $C$, and the argument supplies no decreasing step that starts from the least point. In contrast, factoring a nodal parameter by quadratic ideals gives two smaller ordinary outputs and trees of any fixed depth on one chosen chart, whose leaves grow. [Nodal factorization and its quantifiers](nodal_torus_prime_source_factorization.md)

## Transport between three tangent planes

Choose two rational points $A,C$ such that their base line has three distinct affine intersections $A,B,C$. They lie on no geometric surface lines since $n$ is a noncube. In the pencil of planes $\Pi_t$ containing the base line, the tangent line at $A$ is $\Pi_t\cap T_AX_n$. Let $A_t$ be its third intersection, and use the same definition at $B,C$. For each mark the map from the plane pencil to its pencil of tangent lines is a rational projectivity. This follows because the common base line is transverse at the mark. The new point parametrizes its entire tangent-plane cubic birationally, except at the usual preimages of the singular point. The coordinates are four homogeneous binary cubics with no common geometric zero. Indeed a simultaneous zero of the tangent formula would make a line through the mark lie on $X_n$. The tangent-plane cubic at an affine rational mark here is geometrically integral, including when it is cuspidal. No two of these tangent planes coincide, since an integral plane cubic has at most one singular point.

The generic plane section $\Pi_t\cap X_n$ is smooth. The pencil has just three simple basepoints and is smooth there, so this also follows from Bertini. In its Picard group the new points have classes $\mathcal H-2[A],\mathcal H-2[B],\mathcal H-2[C]$, where $\mathcal H$ is the hyperplane class. Their sum is $\mathcal H$ because $A+B+C$ is a line section. They are generically pairwise distinct because their images are different cubics. Hence they lie on an ordinary line on every fiber outside finitely many. In particular the ordinary residual of two moving cubic parametrizations has a third cubic parametrization on a different plane.

There is also an elementary certificate. Normalize the base line to $z=0$ and the three marked points to $(1:0:0),(0:1:0),(1:1:0)$. The plane cubic has equation

$$
xy(x-y)+z(ax^2+bxy+cy^2)+z^2(dx+ey)+fz^3=0.
$$

The tangent lines are $y=-az$, $x=cz$ and $y=x+(a+b+c)z$. After removing the double root in each restriction, the three residual coordinates have determinant zero identically. Lean checks the three factorizations and the determinant over arbitrary commutative rings. The geometry of the surface, the selection of the prime centers and the infinite prime conclusion are paper deductions. [CollinearTangentTransport.lean](CollinearTangentTransport.lean)

## Separating a real pole from the prime-input poles

Let $E$ be the Fermat cubic at infinity. Choose any real point $Z$ where the boundary line of the tangent plane at $C$ meets $E$. It exists because the restriction is a real binary cubic. The affine rational point $C$ has no surface line through it, so $CZ$ meets the surface in precisely $2C+Z$. Write $M(U,V)=\sum U_i^2V_i$ on the three numerator coordinates. Then $M(C,Z)=0$ and $M(Z,C)\ne0$.

For a prospective center $A$, the plane $\Omega=\langle C,Z,A\rangle$ is the parameter at which $C_t=Z$, provided $A\notin CZ$ and $AC$ is ordinary. We choose $A$ so that $A_t$ at this same parameter is affine. This is a nonempty Zariski-open condition. To see that it is nonempty, first choose a general plane $\Omega$ through $CZ$. The section $X_n\cap\Omega$ is smooth: the base cycle is $2C+Z$, at its two supports the tangent planes at $C,Z$ can be excluded, and Bertini applies elsewhere. Its line at infinity meets $E$ in three distinct points, since the projection of the smooth cubic from $Z$ is separable and only finitely many lines in this pencil are exceptional. Apart from $Z$ these points can be chosen nonflexes.

For $A$ varying on this smooth plane cubic, an infinity tangent residual requires $M(A,Y)=0$ for some $Y\in\Omega\cap E$. For a nonflex $Y$ the polar quadric has rank three, so contains no plane. If $Y=Z$ is a flex, its polar cannot contain the line $CZ$, because the coefficient of the mixed term on this line is $2M(Z,C)\ne0$. Thus each of the at most three polars excludes only finitely many points on this plane cubic. This proves properness of the bad condition as $A$ varies on the surface. It is algebraic by elimination or projective properness of the finite boundary incidence. If the selected real $Z$ is algebraic irrational, exclude the conjugate bad sets too. The rational center can therefore be chosen after fixing the real pole.

The ordinary base-line conditions also exclude only proper loci. For fixed $C$, exclude its tangent plane, the centers whose tangent contains $C$, and the points for which the third intersection sits at infinity. In the last case the tangent-and-secant involution centered at $C$ takes the point to the boundary, a proper curve. Intersect these requirements with the preceding nonempty open. The existing all-target prime tangent construction allows its rational center $A$ to be selected in any such open, retaining its fixed local requirements and the specified reduced prime progression. This supplies the three fixed tangent planes before choosing $\Lambda$. [Center variation and prime denominators](prescribed_boundary_prime_companions.md) · [Prime progression construction](prime_progressions_uniform.md)

On a fixed prime-producing parameter lattice the input denominator is a fixed positive scalar times the absolute value of its homogeneous binary denominator cubic $F_A(t)$. The companion denominators are bounded above by the corresponding absolute cubic values after fixed rational coordinate changes and clearing fixed scalars. For primitive input pairs they are bounded below up to fixed factors as well: each tuple of four cubics has no common geometric zero, hence bounded common evaluation content by homogeneous Bézout. The fixed parameter change preserves bounded primitivity. At the selected real direction $t_0$, $F_C(t_0)=0$ and $F_A(t_0)\ne0$. Choose a compact sector close to $t_0$ missing $t_0$ and all real roots of the two forms. Make the upper ratio of the two cubic values smaller than the required fixed constant times $1/\Lambda$. On this sector their absolute sizes are both comparable to the cube of the parameter height; the comparison constants may depend on $\Lambda$.

The translated binary cubic prime theorem produces arbitrarily large prime values in this sector on the fixed lattice, preserving the progression and exact denominator. A fixed rational projective reparametrization, or a unimodular change followed by the fixed congruence, accommodates the chosen sector. Remove the finitely many nonordinary fibers. Then $D(C_t)$ tends to infinity along the selected inputs, $D(B_t)\ll q$ by its cubic parametrization, and the two strict inequalities follow. The tangent centers reachable from any fixed intermediate $C_t$ lie on its genus-three contact quartic; the present construction guarantees that the fixed $C$ is among them. Uniform enumeration or forward descent from an arbitrary intermediate is a separate question. [Binary cubic prime theorem in translated regions](https://ora.ox.ac.uk/objects/uuid:f9bbed32-c170-427e-b683-8fd72a426827) · [Fixed-source contact quartic](tangent_contact_descent.md)

## Power saving when the source denominator may be composite

The same three curves also give $D(C)<D(C_t)\ll D(A_t)^{2/3}$ for infinitely many distinct rational inputs, without a prime-value theorem. The exponent improves to $1/3$ when the chosen real pole is irrational. Take primitive continued-fraction approximants $u/v$ at projective distance $O(v^{-2})$ from that pole, after a fixed rational coordinate change. The source cubic is nonzero there, so $D(A_t)\asymp v^3$. Taylor expansion gives $|F_C(u,v)|\ll v$. An irrational pole of a rational binary cubic is simple. If its minimal polynomial is a quadratic, the other rational linear factor has size comparable to $v$, and the nonzero integral value of the quadratic gives a lower bound of that order. If the cubic is irreducible, any fixed bound on $|F_C|$ gives only finitely many primitive inputs by Thue's theorem. The bounded common evaluation content proves $D(C_t)>D(C)$ eventually in both cases.

For a rational pole, change coordinates unimodularly to make it $u=0$. If its multiplicity is $e=1$ or $2$, primitive inputs $(1,v)$ give $D(A_t)\asymp v^3$, $D(C_t)\asymp v^{3-e}$. If it is triple, $F_C=\gamma u^3$. Choose a fixed nonzero integer $u$ sufficiently large relative to $D(C)$ and the common-content bound, and take $v\to\infty$ coprime to it. Then $D(C)<D(C_t)\ll_C 1$ and the source denominators grow cubically. Generic rational centers, their cubic formulas and this approximation proof require no primality assumption. One may obtain such centers for the unmarked version just by the Zariski density of the rational surface points. [Unirationality of a smooth cubic surface with a rational point](prescribed_boundary_prime_companions.md)

## A checked example with a nonintegral terminal point

At level 36 an ordinary chord sends

$$
 (20361,-44165,47156)/9103,\qquad
 (1801190908,-7549036815,7633965263)/829231964
$$

to $(3047,4528,-3531)/1289$. The line from this point to $(11,-32,33)/5$ is tangent at the latter point. Thus the consecutive reduced denominators are $9103,1289,5$. These data arise from the original centers $(3,1,2)$, $(7786,3273,4703)/2570$, $(11,-32,33)/5$, and the plane they span with $(2:7:0:0)$. The group-free kernel certificate checks all four levels and primitivities, primality of 9103, both chord equations and both strict decreases. The third affine mark in the first chord has the larger denominator 829231964. [Checked example](CollinearTangentTransport.lean)
