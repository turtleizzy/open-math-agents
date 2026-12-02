# Affine congruence lattices and convex regions for exact cube sums

Write $F(x)=x_1^3+x_2^3+x_3^3$. One sufficient condition for $n$ to be represented is an integer point with $F(x)\equiv n\bmod M$ and $|F(x)-n|<M$. The moduli and real region may depend on the target. The following bounds quantify the limitation of placing an entire affine congruence lattice on this level and seeking a point by a comparison of its determinant with the volume of one convex region.

## The local index

Let $p\nmid 6n$ be prime and $e\ge1$. If a coset $a+\Lambda$ of a full lattice of $\mathbb Z^3$ consists entirely of solutions modulo $p^e$, its index has valuation at least
$$
 e+\lceil 2e/3\rceil .
$$
This bound is sharp whenever $n$ is a cube in $\mathbb Z_p^\times$. At a center with all three coordinates nonzero modulo $p$ the lower bound is $2e$. With exactly two nonzero the lower bound is $e+\lceil e/2\rceil+\lceil e/3\rceil$.

Pass to $\mathbb Z_p$ and use $B(a,b)=\sum a_i^2b_i$. The coefficients of $F(a+tv)-F(a)$ are $3B(a,v)$, $3B(v,a)$ and $F(v)$. Every coefficient vanishes modulo $p^e$ for $v\in\Lambda$, by evaluation at $1,-1,2$ and invertibility of $6$. Since $\sum a_i^3$ is a unit, so is one coefficient of the linear form $\ell(v)=B(a,v)$. Split $\mathbb Z_p^3=T\oplus\mathbb Z_p w$, with $T=\ker\ell$ and $\ell(w)=1$. The lattice is contained in $T\oplus p^e\mathbb Z_p w$. Let $J$ be its projection into $T$ in this splitting. Any $v\in J$ differs from a lattice element by a multiple of $p^e w$. Consequently the binary quadratic $B(v,a)$ and binary cubic $F(v)$ on $T$ vanish modulo $p^e$ on $J$. The index valuation is at least $e+v_p([T:J])$.

Write $J=\langle p^\alpha u,p^\beta v\rangle$ in Smith normal form, where $(u,v)$ is an integral basis of $T$ and $\alpha\le\beta$. If $3\alpha\ge e$, then $\alpha+\beta\ge 2e/3$. Otherwise both $F(u)$ and $B(u,a)$ vanish modulo $p$. The reduction of $u$ is a **simple** projective root of $F|_T$. Indeed, a multiple root would make the boundary normal $(u_i^2)$ proportional to $(a_i^2)$; the boundary cubic is smooth, so that proportionality is by a unit $c$. It would give $B(u,a)=c\sum a_i^3\ne0$. At a simple root the mixed coefficient $3\sum u_i^2v_i$ is a unit. Applied to the lattice polynomial $F(p^\alpha u\,s+p^\beta v\,t)$, coefficient separation therefore gives $2\alpha+\beta\ge e$. In this case $\alpha+\beta\ge e-\alpha>2e/3$. Coefficient separation here can equally use the values at $s=1$, $t=0,\pm1,2$. This proves the general lower bound.

For the all-unit refinement use the binary polar matrix of $B(-,a)$ on $T$. With $a=(x,y,z)$, $z$ a unit, choose tangent basis $(z^2,0,-x^2),(0,z^2,-y^2)$. Its determinant is $xy z^5(x^3+y^3+z^3)$, a unit. The scaled matrix in a basis of $J$ has every entry divisible by $p^e$ (polarize the diagonal values), hence determinant divisible by $p^{2e}$. The basis change multiplies the determinant by $p^{2(\alpha+\beta)}$, proving $\alpha+\beta\ge e$. For exactly two unit coordinates permute to $z\equiv0\bmod p$ with $x,y$ units. The reduced quadratic has rank one, since on $(y^2,-x^2,0)$ it has value $xy(x^3+y^3)\ne0$ and its radical is the third-coordinate direction. If $u$ is outside that radical then $2\alpha\ge e$, and the assertion follows. Otherwise $F(u)$ is a unit, so $3\alpha\ge e$, and $v$ is outside the radical, giving $2\beta\ge e$.

For sharpness at a cube, center at $(0,0,a)$ with $a^3\equiv n\bmod p^e$. Write $e=3k+r$, $0\le r<3$. A lattice attaining the general bound has generators
$$
 p^k(1,-1,0),\quad p^{k+r}(0,1,0),\quad p^e(0,0,1).
$$
Expanding the cubic shows every point is a solution, and the index exponent is $e+2k+r=e+\lceil2e/3\rceil$. For a center of type $(x,y,0)$ with precisely two units and $F(a)\equiv n\bmod p^e$, scaling the two tangent basis directions above by $p^{\lceil e/2\rceil}$ and $p^{\lceil e/3\rceil}$, with a full $p^e$ normal displacement, attains its stronger bound. For an all-unit center and even $e$, the next construction attains $2e$.

## An optimal family of moving tangent cosets

For $e=2h$, each solution class $b\bmod p^h$ lifts by smoothness to a representative $a$ with $F(a)\equiv n\bmod p^{2h}$. The whole inverse image of that class in the solution set modulo $p^{2h}$ is **exactly one** affine lattice coset
$$
 a+p^h\{v\in\mathbb Z^3:B(a,v)\equiv0\bmod p^h\}.
$$
This follows from the linear Taylor term, and the coset has index $p^{4h}=p^{2e}$. Distinct $b$ give disjoint cosets. For all sufficiently large good $p$, there are $\gg p^{2h}$ all-unit solutions already modulo $p^h$. Indeed the smooth affine cubic surface modulo $p$ has $p^2+O(p^{3/2})$ points by Lang–Weil with absolute bounded-degree constants; restricting to the coordinate planes removes $O(p)$ points. Each lifts $p^{2h-2}$ ways. Any congruent coset meeting an all-unit class obeys the stronger bound above, so it covers at most $p^e$ solutions modulo $p^e$ (add $p^e\mathbb Z^3$ first if necessary). There are $\gg p^{2e}$ all-unit solutions in total modulo $p^e$. Thus $\gg p^e$ moving cosets are necessary and $O(p^e)$ sufficient to cover them.

For a squarefree modulus coprime to $6n$, every local index is at least $p^2$, so the global index is at least $M^2$. In fact a nonzero direction modulo $p$ gives an affine line on the Fermat surface modulo $p$. All its projective lines pair coordinates with opposite cubes, so a rational line forces $n$ to be a cube modulo $p$. At a noncube prime the index is at least $p^3$ in the squarefree case. For general good $M$ the lower bounds multiply and give index at least $M^{5/3}$.

## The real volume

Independently of $n$, every convex subset of $\{|F(x)-n|\le M\}$ has volume $O(M)$. For a convex subset lying in an outer box $H\le\|x\|_\infty\le 2H$, one has the stronger estimates
$$
 \operatorname{vol}\ll\min(H^3,M^{4/3}/H),\qquad
 \operatorname{vol}\ll_\delta\min(H^3,M^{3/2}/H^{3/2})
 \quad\text{if all } |x_i|\ge\delta H.
$$

Use an ellipsoid $a+T B_2$ inside a full-dimensional compact convex subset, with volume comparable to the volume of that subset (John's theorem); write the singular values $s_1\ge s_2\ge s_3>0$. For every $w$ in the ellipsoid's centered unit image $TB_2$, interpolation of the cubic $F(a+t w)-n$ at four fixed points of $[-1,1]$ bounds all its coefficients by $O(M)$. In particular $|F(w)|$, $|\sum a_iw_i^2|$ and $|\sum a_i^2 w_i|$ are all $O(M)$. The disc of radius $s_2$ in the plane of the first two singular axes is in $TB_2$. The Fermat cubic is nonzero on every real two-dimensional vector subspace: otherwise its smooth plane projective curve would have a line component. By compactness of the Grassmannian, the supremum of $|F|$ on any such unit disc is bounded below absolutely. This gives $s_2\ll M^{1/3}$. In the outer zone $s_1\ll H$. Since $TB_2$ contains the ball of radius $s_3$ and the linear functional $(a_i^2)$ has norm $\gg H^2$, one has $s_3\ll M/H^2$. If all $|a_i|\ge\delta H$, the quadratic form $\sum(a_i/H)w_i^2$ is nondegenerate of dimension three and cannot vanish on a whole plane. Compactness for $\delta\le |a_i/H|\le2$ yields $s_2\ll_\delta (M/H)^{1/2}$. Multiplication of the three singular values proves the outer bounds. For the global $O(M)$ estimate, split at $H=M^{1/3}$ and cover each dyadic annulus by six convex boxes, with one signed coordinate between $H$ and $2H$. The outer bounds give a convergent geometric series. Open and unbounded sets follow by exhaustion.

The outer estimates are attained in order when $H\gg M^{1/3}$ and $|n|\le M/4$. Near a flex ray use a sufficiently small rectangular box in coordinates $x,z,x+y$ of lengths $cH,cM^{1/3},cM/H^2$ about $(x,y,z)=(3H/2,-3H/2,0)$. Near a nonflex real ray $b$ on $F=0$ with three nonzero coordinates, use widths $cH$ in its radial direction, $c(M/H)^{1/2}$ in an independent tangent direction, and $cM/H^2$ normally. The tangent linear term vanishes for the radial and transverse displacements and the radial cross term also vanishes. The remaining quadratic and cubic terms are $O(cM)$ by a Taylor expansion uniform for radial distances $O(cH)$.

Thus one convex region controlled entirely by this congruence/archimedean test never has volume of the order of the determinant of one affine solution lattice at unbounded good moduli. This is a limitation on volume-comparison methods and leaves the existence of individual points untouched. The exact Taylor coefficients, their separation over general rings with 6 invertible, the repeated-root polar identity, the tangent polar determinant, the exact even-exponent lift equivalence, and the sharp-axis construction are kernel checked. The Smith normal form, counting, geometric estimates and their assembly are on paper. [AffineCongruenceLattice.lean](AffineCongruenceLattice.lean)
