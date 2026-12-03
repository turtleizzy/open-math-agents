# Cyclic isogenies of degree divisible by five or seven between total planes

Fix a nonzero rational target \(n\). Among the smooth curves cut out by \(x+y+z=S\) and \(x^3+y^3+z^3=n\), at most one **rational** total \(S\) has elliptic invariant on the combined rational lists for \(X_0(15)\) and \(X_0(21)\). Consequently two different totals at this target cannot be connected by a cyclic isogeny defined over \(\mathbb Q\) of degree divisible by five or seven. [Checked arithmetic theorem, **equal_totals_of_invariants**](TotalCyclicIsogenyRows.lean)

Each smooth total curve has three rational boundary flexes. Choosing one as origin, the three flexes form a rational subgroup of order three since they lie on the line at infinity. If a rational cyclic isogeny has degree divisible by \(p=5\) or \(7\), its cyclic kernel has a unique subgroup of order \(p\), stable under Galois. The dual isogeny has the same property on the target. At each endpoint the product with its three-element subgroup is cyclic and Galois-stable of order \(3p\). Both elliptic invariants therefore occur in the published table. At \(S=0\) the invariant is zero, which occurs in neither list. Smoothness here means \(S^3\ne n,9n\). [Lozano-Robledo, *On the field of definition of p-torsion points on elliptic curves over the rationals*, Table 4](https://alozano.clas.uconn.edu/wp-content/uploads/sites/490/2014/01/lozano-robledo_torsion_bounds_v11.pdf#page=20) · [Total-plane boundary and model](ramified_total_sum.md)

| Degree | \(j\) | Unique rational \(t\) | \(n/S^3\) | \(S_0\) | \(n_0\) |
|---:|---:|---:|---:|---:|---:|
| 15 | −25/2 | −2 | 1/25 | 5 | 5 |
| 15 | −349938025/8 | −729/2 | 241/225 | 15 | 3615 |
| 15 | −121945/32 | −32 | 29/5 | 5 | 725 |
| 15 | 46969655/32768 | −729/32 | −211/45 | 15 | −15825 |
| 21 | −189613868625/128 | −1152 | 383/375 | 15 | 3447 |
| 21 | 3375/2 | −18 | −5/3 | 3 | −45 |
| 21 | −140625/8 | −81/2 | 25/9 | 3 | 75 |
| 21 | −1159088625/2097152 | −81/128 | 101/1125 | 15 | 303 |

Writing \(t=3(9n-S^3)/(S^3-n)\), the invariant satisfies \(jt=(t+3)^3(t+27)\), and \(n(t+27)=S^3(t+3)\). For each listed \(j\), removing the displayed linear factor from the modular quartic leaves a cubic irreducible modulo seven. Its leading coefficient is a power of two. Explicitly, if the cofactor is \(aT^3+bT^2+cT+d\), a rational root would make \(aT\) an integer root of \(Y^3+bY^2+acY+a^2d\). All seven possible residues fail in every row. Each resulting ratio \(r=n/S^3\) yields the displayed normalization. If \(r=A/B\) in lowest terms and \(B>0\), then \(S_0=\prod_{p\mid B}p^{\lceil v_p(B)/3\rceil}\), \(n_0=rS_0^3\). The integer pairs in the row are exactly \((S,n)=(S_0h,n_0h^3)\) for integers \(h\), with \(h\ne0\) at nonzero targets. [Parameter, normalization and cube-class proof](TotalCyclicIsogenyRows.lean) · [Independent PARI/GP 2.15.4 check](total_cyclic_isogeny_rows.gp)

The eight ratios give distinct classes in \(\mathbb Q^\times/\mathbb Q^{\times3}\). Five classes have valuation one at a prime unique to their row, respectively 241, 29, 211, 383 and 101. The other three ratios are \(1/25,-5/3,25/9\), whose valuations at three are \(0,-1,-2\). At a common target the quotient of two ratios must instead equal \((S'/S)^3\). The rows coincide, and equality of \(S^3\) and \(S'^3\) forces the same total. Lean checks the separation by taking exact integer cube roots of the reduced numerator and denominator in every quotient. Its result includes both signs of the totals.

In fact even an endomorphism on this sole plane cannot be cyclic of degree divisible by five or seven. All eight invariants are nonintegral rational numbers, and all eight rows are expressly classified as non-CM in the published table. The geometric endomorphism ring is therefore \(\mathbb Z\). Multiplication by an integer of absolute value greater than one has a noncyclic geometric kernel. This last endomorphism argument, the published modular classification and its interpretation via isogeny kernels are external to the Lean certificate. [Lozano-Robledo, Table 4](https://alozano.clas.uconn.edu/wp-content/uploads/sites/490/2014/01/lozano-robledo_torsion_bounds_v11.pdf#page=20)
