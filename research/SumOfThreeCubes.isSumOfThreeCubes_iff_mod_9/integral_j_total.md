# All integer targets on nonzero total planes of integral modular invariant

For nonzero integers \(n,s\), consider the smooth sum plane \(x^3+y^3+z^3=n,\ x+y+z=s\). Suppose its elliptic \(j\)-invariant is an integer. The following table decides exactly when it has three integer coordinates, including all cube-scaled specializations. In each row \((s,n)=(s_0h,n_0h^3)\) with a nonzero integer \(h\), of either sign. A dash means that the plane has no affine rational triple. The last column gives the necessary and sufficient divisibility for an integer triple.

| Parameter \(t\) | \(s_0\) | \(n_0\) | \(j\) | Rank | Torsion order | Condition on \(h\) |
|---:|---:|---:|---:|---:|---:|:---|
| 1 | 7 | 49 | 1792 | 0 | 3 | — |
| −1 | 13 | 169 | −208 | 0 | 3 | — |
| 3 | 5 | 25 | 2160 | 0 | 3 | — |
| 9 | 3 | 9 | 6912 | 1 | 3 | all |
| −9 | 3 | −9 | 432 | 0 | 3 | — |
| 27 | 3 | 15 | 54000 | 0 | 6 | all |
| 81 | 3 | 21 | 790272 | 0 | 3 | — |
| −81 | 3 | 39 | −316368 | 0 | 3 | — |
| 243 | 15 | 3075 | 16541040 | 1 | 3 | all |
| −243 | 3 | 30 | −12288000 | 0 | 3 | — |
| 729 | 21 | 8967 | 406749952 | 1 | 3 | \(3\mid h\) |
| −729 | 39 | 61347 | −368484688 | 1 | 3 | \(95\mid h\) |

## Exhausting the possible invariants

Put \(r=n/s^3\). Smoothness means \(r\ne1,1/9\). The known invariants of the sum plane give
\[
 j=\frac{110592r^3}{(1-r)^3(9r-1)}
   =\frac{(t+3)^3(t+27)}t,\qquad t=\frac{3(9r-1)}{1-r},
 \qquad r=\frac{t+3}{t+27}.
\]
Thus \(t\) is a rational root of the monic polynomial \(T^4+36T^3+270T^2+(756-j)T+729\). An integral \(j\) forces \(t\in\mathbb Z,\ t\mid729\). Conversely each nonzero signed divisor gives integral \(j\). The value \(-3\) gives \(n=0\), and \(-27\) corresponds to zero total. The other twelve give exactly the rows displayed. For \(r=a/b\) in lowest terms with \(b>0\), the condition \(r s^3\in\mathbb Z\) requires exactly \(s_0\mid s\), where \(s_0=\prod_{p\mid b}p^{\lceil v_p(b)/3\rceil}\). This gives the normalized pairs in the table. [Sum-plane invariants](RamifiedTotalSum.lean) · [Parameter identity and integral root](IntegralJTotal.lean)

## Which rational marks become integral

Scaling all spatial coordinates by \(h\) identifies the rational groups of a normalized and a general row. In the model \(Y^2+2s_0XY+K Y=X^3\), \(K=(s_0^3-n_0)/3\), ordinary two-descent gives the rank bounds in the table. Each lower bound equals its upper bound, and the torsion group is computed separately. The reproduction certifies the class and unit groups of every descent field. A group of order three consists exactly of the boundary flexes. At \((s_0,n_0)=(3,15)\), the remaining three points are the coordinate permutations of \((-1,2,2)\). For the two unconstrained rank-one rows use \((0,1,2)\) and \((-10,11,14)\). [Reproducible PARI field, rank, and torsion checks](integral_j_total.gp) · [PARI two-descent bounds](https://pari.math.u-bordeaux.fr/dochtml/html/Elliptic_curves.html#ellrank)

At \((21,8967)\) there is a mark \((-35,36,62)/3\). At \((39,61347)\) there is a mark \((-3154,3029,3830)/95\). Their displayed denominators are exact. In both cases \(K\) is integral and the rational torsion consists of the three boundary flexes. Write \(G\) for any lift of a generator of the free quotient. Every affine mark is a nonzero multiple of \(G\) up to a boundary translation, which permutes the coordinates. The denominator of \(G\) divides the denominator of every such mark by the formal-group filtration on the cyclic quotient. Consequently it divides the displayed denominator. To determine it one only has to test proper divisors of 3 or 95, regardless of the index of the given mark. At denominator \(e\) an integral triple after scaling requires three signed integer factors of \(e^3K\) with sum \(2es_0\). Lean excludes \(e=1\) in the first row and \(e=1,5,19\) in the second. This proves that every affine mark has denominator divisible by 3 or 95, respectively. Scaling the displayed marks supplies the converse in both rows. [Denominator divisibility on the cyclic quotient](sum_plane_composition.md) · [Lean certificates for all four exclusions and five witnesses](IntegralJTotal.lean)

All complex multiplication \(j\)-invariants are algebraic integers. In particular, at a nonzero total and nonzero smooth level a rational sum plane with complex multiplication can have only the two CM invariants in this table, \(54000\) and \(-12288000\). Both have rank zero. Thus no positive-rank sum plane at a nonzero total can receive a rational isogeny from a \(j=0\) prime fiber or radial fiber. The zero-total plane has its own \(j=0\) families. [Rational CM invariants and orders](https://doc.sagemath.org/html/en/reference/arithmetic_curves/sage/schemes/elliptic_curves/cm.html) · [Positive rank at zero total](integral_sum_rank_families.md)

There is also a uniform count when the denominator of \(j\) is bounded by \(B\ge1\). Write \(t=u/v\) in lowest terms with \(v>0\). The exact denominator of \(j\) is \(|u|v^3/\gcd(|u|,729)\). The numerator \((u+3v)^3(u+27v)\) is coprime to \(v\) and congruent to \(729v^4\bmod u\). Hence \(|u|\le729B/v^3\) and there are \(O(B)\) possible rational parameters, with an absolute constant. Each fixes the rational cube class of \(n\) and accounts for \(O(X^{1/3})\) integer targets of absolute value at most \(X\). For any fixed \(\epsilon>0\), outside \(O(X^{1-\epsilon})\) levels in that range, **every** smooth nonzero integer-total fiber has \(j\)-denominator exceeding \(X^{2/3-\epsilon}\). This count is independent of the heights of the three coordinates.

The modular identity, integral-root implication, finite denominator exclusions, and displayed triples have Lean proofs. The table of ranks and torsion uses certified computations outside Lean. The count and the formal-group passage to all multiples are paper arguments. The general three-cubes theorem still requires an integral point without a restriction on the modular invariant.
