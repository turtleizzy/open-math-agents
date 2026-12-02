# Smooth cubic third-coordinate charts at 5

Let \(H\in\mathbf Q[t]\) be cubic and suppose \(x^3+y^3+H^3=114\) in \(\mathbf Q(t)\). After grouping the result by the factorization of \(H^3-114\), one obtains the following restrictions at 5.

* If the degree-nine polynomial has an irreducible cubic factor and an irreducible sextic factor over \(\mathbf Q(\zeta_3)\), no rational affine change of parameter can give a 5-integral cubic model with unit cubic coefficient and squarefree residual branch polynomial.
* For any global factorization, no such smooth model can have a nonzero linear coefficient after depressing the residual cubic. The only remaining smooth residual shape, up to affine reparametrization over \(\mathbf F_5\), is \(t^3+3\). Its nine branch points lie in \(\mathbf F_{25}\). Globally that shape requires every branch point to belong to \(\mathbf Q(\sqrt[3]{114},\zeta_3)\).
* The restrictions concern rational-function sections. They require no integer value of \(H\).

## Two elliptic factors

The smooth projective completion of \(C:w^3=114-H^3\) has genus 7. It maps to the Fermat cubic \(E_{114}\) by \((t,w)\mapsto(H,w)\). A section gives another nonconstant map to \(E_1\) by \((t,w)\mapsto(x/w,y/w)\). The traces of \(E_{114}\) and \(E_1\) at 7 are respectively \(-4\) and \(-1\), so the curves are nonisogenous over \(\mathbf Q\). Consequently their product is an isogeny factor of the Jacobian. At good reduction this yields the product of both reductions as an isogeny factor, even when those reductions become isomorphic. At 5 both Fermat curves have six points, hence Frobenius polynomial \(X^2+5\). Its square must divide the genus-seven Frobenius polynomial. [Counts at 7](../OddCubicSeven.lean)

Write the residual cubic after translation as \(at^3+bt+c\). If \(b\ne0\), scaling the argument normalizes \(b=1\). If \(b=0\) its cubic coefficient can be normalized to 1, since all nonzero elements of \(\mathbf F_5\) are cubes. We use \(a\in\{1,2,3,4\}\) in each case.

## Branch fields and the two cofactor tests

Write \(L=\mathbf Q(\theta)\), \(\theta^3=114\), and \(K=\mathbf Q(\zeta_3)\). If \(H^3-114\) is irreducible, the isogeny descent puts each real root in \(L\mathbf Q(\zeta_9)^+\) and gives the whole degree-nine field. Its Galois closure is the compositum of \(LK\) and the real cyclotomic cubic. These Galois fields are linearly disjoint since \(S_3\) has no quotient of order 3. At 5 the actions on the three pure cubic embeddings and on the three cyclotomic embeddings have types \((1,2)\) and \((3)\). Thus the nine points have cycles of lengths 3 and 6. In particular there are no branch points over \(\mathbf F_{25}\). Unramifiedness follows directly from the two defining fields at 5. [Field descent](../cubic_coordinate_descent.md)

If the composition is reducible, \(H(t)-\theta\) has a root in \(L\), with monic cubic polynomial \(M\). If the sextic cofactor splits over \(K\), all the roots belong to \(LK\). Indeed the remaining quadratic over \(L\) either splits over \(L\), or its root has degree six over \(\mathbf Q\). In the latter case reducibility of that minimal polynomial over the quadratic field \(K\) puts \(K\) inside the sextic field, which already contains \(L\). At 5 the field \(LK\) has local degree two and is unramified. Thus all nine smooth branch points must be defined over \(\mathbf F_{25}\).

For an irreducible sextic \(Q=(H^3-114)/M\), both \(Q(\beta)\) in \(L\) and \(M(\gamma)\) in \(K(\gamma)\) are cubes, where \(\beta,\gamma\) are roots of the respective factors \(M,Q\). At smooth integral unit-leading reduction the monic factors are integral and relatively prime. The three distinct roots of \(M\) reduce to a root \(l\in\mathbf F_5\) and conjugate roots \(u,u^5\in\mathbf F_{25}\). The latter map under \(H\) to nonrational cube roots of 114. If \(P=at^3+bt+c\) is the reduced cubic, the first cube test is
\[
  \left(3P(u)^2P'(u)\right)^8 =
    \big((u-l)(u-u^5)\big)^8 .
\]
At each of the remaining branch roots \(r\) lying in \(\mathbf F_{25}\), the reciprocal test gives \(M(r)^8=1\). Smoothness ensures that such an \(r\) lifts to a point in the unramified quadratic local field where the global cube identity can be reduced. [Cofactor descent](../pure_cubic_cofactor.md)

Enumerating the branch points over \(\mathbf F_{25}\) gives just three mixed candidates, \((a,c)=(2,0),(2,3),(4,4)\). The first two have no \(\mathbf F_{25}\)-points above the branch locus, as required by the cyclotomic case. The last passes the necessary cofactor tests. For a smooth pure monomial reduction, there is always a branch point over \(\mathbf F_{25}\), there is never a compatible cofactor cube, and the nine branch points all lie in \(\mathbf F_{25}\) only for \(c=3\). The enumeration tests smoothness at all derivative roots, which already lie in \(\mathbf F_{25}\). [Kernel-checked enumeration](../CubicFiveFactors.lean)

## Point counts for the three mixed candidates

| \((a,c)\) | \(\# C(\mathbf F_{25})\) | \(\# C(\mathbf F_{625})\) | \(\# C(\mathbf F_{15625})\) | \(G'(-5)\) |
|---|---:|---:|---:|---:|
| \((2,0)\) | 36 | 576 | 16566 | 16875 |
| \((2,3)\) | 42 | 618 | 16350 | 16875 |
| \((4,4)\) | 44 | 756 | 15782 | 50625 |

The three points at infinity are included. At odd extension degrees \(d\), cubing on \(\mathbf F_{5^d}\) is bijective and exactly one point lies at infinity, so \(\#C(\mathbf F_{5^d})=5^d+1\). The characteristic polynomial thus has shape \(G(X^2)\) with \(G\) monic of degree 7. If \(c_0=1,c_1,c_2,c_3\) are its first coefficients, the functional equation gives \(c_{7-k}=5^{7-2k}c_k\). Newton's identities use the power sums \((5^{2k}+1-\# C(\mathbf F_{5^{2k}}))/2\) for \(1\le k\le3\). The first four coefficients in the three rows are \((1,5,0,115),(1,8,30,190),(1,9,73,440)\). A second elliptic factor would require \(G'(-5)=0\), contradicting every row. [Point counts and the Frobenius polynomial of a Jacobian](https://www.jmilne.org/math/articles/1986c.pdf#page=34)

The Lean kernel checked each count using the primitive multiplicative orbit of the extension field. The cube-residue and point-weight tables are checked at every nonzero input. The computation is split across short successive blocks to bound memory and uses only propositional extensionality. The PARI script independently counts points using a separately generated field. [Primitive orbit orders](../CubicFiveOrbit.lean) · [Lean computation](../CubicFiveCountsCore.lean) · [Final degree-six count](../CubicFiveCounts.lean) · [Generate the tables](generate_counts.py) · [PARI enumeration](counts.gp)
