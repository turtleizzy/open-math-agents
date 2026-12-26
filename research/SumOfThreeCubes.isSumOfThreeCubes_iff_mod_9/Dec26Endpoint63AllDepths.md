# All prescribed positive depths at odd local cube primes

In the [fixed-level forward deletion theorem](Dec26Endpoint63LocalCube.md), **every** choice \(h_p\ge1\) works at **every** odd prime \(p\in S\), including the finitely many exceptional primes of the first path construction. All other conclusions, including the prime progression and count, are unchanged. The [sharp growth refinement](Dec26Endpoint63Growth.md) remains available.

The [Lean certificate](Dec26Endpoint63AllDepths.lean) checks the arc derivative, linear coefficient and slope. This paper argument replaces the single path through the rational flex in that proof by a chord of two points near the flex. It is enough to require
\[
       v_p(x)=-h_p,\qquad b_p=v_p(z/\alpha-1)\ge4,\qquad
       -y/x=1\bmod p,\qquad z^3\ne n.
\]
Here \(\alpha^3=n\) locally and the integer \(b_p\) may depend on the center. Indeed the same calculation gives \(\nu(s')=2e+b_p\) and initial doubled formal depth \(b_p/2\) for \(p\ge5\), or \(b_p/2-1/4\) at three. Both are strictly greater than \(1/(p-1)\). The pole after any odd multiplication by \(m\) is still \(\max(0,h_p-v_p(m))\). For the tangent step the same square test works.

## Local chord

Let \(\Psi\) be the rational map in the [first path construction](Dec26Endpoint63LocalCube.md), on a product of two projective parameter spaces. It has a rational marked point of surjective differential over \(O=(1:-1:0:0)\). By the local inverse function theorem, over every \(\mathbb Q_p\) its image contains a neighborhood of \(O\). Its second rational marked value is a clean affine point \(Q'\) with no opposite pair of coordinates.

Fix \(p\in S\) and set \(t=p^{-h_p}\). Choose distinct \(a,b\in\mathbb Q_p\) of sufficiently large absolute value that \((a,-a,\alpha)\) and \((b,-b,\alpha)\) lie inside the neighborhood, and \(a,b\) are different from \(\pm t\). We use the fact that the entire local line \((r,-r,\alpha)\) is on the cubic. For \(u\) close to zero there are analytic arcs
\[
       (a,-a+u,Z_a(u)),\qquad
       (b,-b+k u,Z_b(k u)),\qquad k=(t+a)/(t+b),
\]
on the cubic with \(Z_d(0)=\alpha,\ Z'_d(0)=-d^2/\alpha^2\), by the implicit function theorem. They remain in the image of \(\Psi\).

Take the affine combination with coefficients \(1-v,v\), and put \(r=(1-v)a+vb\). The cube sum minus \(n\) vanishes identically at \(u=0\). Its coefficient of \(u\) is
\[
   3\{r^2(1-v+vk)-(1-v)a^2-vkb^2\}
      =3v(1-v)(b-a)\{(r+a)-k(r+b)\}.
\]
For each \(u\) the polynomial has roots zero and one in \(v\). After dividing by \(u v(1-v)\), the residual linear polynomial has analytic coefficients and a nonzero slope at zero since \(k\ne1\). Its root tends to \((t-a)/(b-a)\), distinct from zero and one. Thus the third point of a proper secant approaches \((t,-t,\alpha)\). Taking small nonzero \(u\), we obtain points fulfilling the required open inequalities, initially allowing \(z=\alpha\).

## Global choice of a center

Use the map
\[
                  \Theta(U,V)=\operatorname{chord}(\Psi(U),\Psi(V)).
\]
It is dominant because \(\Psi\) is dominant and reflection in a general point is birational. The preceding local calculation supplies nonempty open parameter conditions at every prime of \(S\). We can avoid \(z^3=n\) there since a proper closed subset has empty interior in the smooth parameter space. Use ordinary simultaneous approximation of the parameters to get a rational parameter tuple at which the output meets all these conditions. It can also avoid the finitely many closed exclusions on the tangent center in the two earlier proofs. At another rational tuple, use the marked values \(O,Q'\) of \(\Psi\). Their chord is a permutation of \(Q'\), again clean.

Interpolate these two parameter tuples at zero and one by a curve from \(\mathbb P^1\) into the parameter space of \(\Theta\). The codimension-two argument from the first path construction applies to \(\Psi\times\Psi\) as well. It requires only dominance, a domain of definition with complement of codimension at least two, and the stated classification of bad pairs of inputs on the cubic. Consequently the path can be chosen to avoid indeterminacy and every geometric flex image **at all parameters**, since both designated values are now affine. To see this directly one may use homogeneous polynomial tuples of degree two in each projective factor. Fix their nonzero values at zero and one. The remaining coefficient of \(T(T-1)\) in each entry gives free evaluation at every other parameter, including infinity. Incidence with a codimension-two bad locus still has nondense projection after allowing the one varying parameter.

The resulting curve of centers has homogeneous integral coordinates whose last coordinate has no common geometric zero with **any** spatial coordinate. Hence only finitely many primes can witness simultaneous divisibility on primitive inputs. At each such prime outside \(S\) take the curve parameter sufficiently close to one. At \(S\) take it sufficiently close to zero. CRT supplies infinitely many choices avoiding the finitely many forbidden values. This yields a center with every prescribed initial depth, whose remaining denominator primes are all nonflex. The final tangent and prime-value steps of the [first proof](Dec26Endpoint63LocalCube.md) now apply without any depth threshold.
