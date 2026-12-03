# Positive prime-denominator triples arbitrarily close to an axis

Fix an integer $n>0$ with $n\not\equiv\pm4\pmod9$, a reduced prime progression $r\pmod M$, $\eta>0$, and a nonempty open interval $I\subset(0,\infty)$. Infinitely many primes $q\equiv r\pmod M$ are the exact individual denominators of three positive rational numbers $x,y,z$ with

$$
x^3+y^3+z^3=n,\qquad x+y<\eta,\qquad x/y\in I,\qquad 0<n^{1/3}-z<\eta .
$$

For fixed data there are $\gg_{n,M,r,I,\eta,\epsilon} B^{2/3-\epsilon}$ such distinct primes below $B$ for all sufficiently large $B$. The proof uses the published translated, shrinking-square theorem on prime values of binary cubics. There is no uniform small upper bound in $n$ for the first prime obtained here. In contrast, the [rounded construction](rounded_richmond_common_denominator.md) bounds an unrestricted positive common denominator by $O(n^{5/3})$ for each $n$.

## Retaining a chosen real limit in the arithmetic splice

Use the constructions and local checks of [Prime denominators in prescribed progressions](prime_progressions_uniform.md). Its path $W$ is a chord of two curves $A(z),B(y)$, with two prescribed parameter pairs $P_0=(z_0,y_0)$, $P_1=(z_1,y_1)$ and $z_1\ne z_0$. The chord at $P_0$ is the signed coordinate permutation of an affine Richmond point $B_s$ with a fixed nonzero projective scale; at $P_1$ it is the other prescribed affine endpoint. Here $s$ ranges in an integer progression that can be taken arbitrarily large positive. We need a polynomial tuple realizing the original endpoint tuples exactly and returning projectively to $W(P_0)$ at real infinity.

Homogenize each input curve to its actual degree on $\mathbb P^1$. Its four polynomials have no common zero, including at infinity, since at least one attains that degree. The locus in $\mathbb P^1\times\mathbb P^1$ where the raw chord has a common zero or specializes to a flex at infinity is finite. On the finite chart this is the original pair of projection certificates. On $z=\infty$, fix $P=A(\infty)$ and vary $B$. The same [vertical-fiber argument](ChordFibers.lean) applies to every fixed nonzero vector $P$. In detail, $m(P,B)$ is nonzero as a polynomial by linear independence of the homogeneous Richmond coordinates. If $P_D=0$, the denominator $-m(P,B)B_D$ is nonzero as a polynomial. Otherwise simultaneous identical vanishing of $W_D,W_i$ would give $m(P,B)(P_i B_D-P_D B_i)=0$, contradicting independence. On $y=\infty$, the Richmond path ends at its initial rational infinity flex $O_j$, because its two degree-nine numerator coefficients are opposite and its other two entries have smaller degree. At the other curve's finite endpoint $E$, the chord with $O_j$ is a nonzero multiple of the affine swap of $E$, since $S_j(E)\ne0$ in the endpoint construction. Thus no entire horizontal boundary fiber is bad, and the corner adds at most a single point.

Write $h=t(t-1)$. Set
$$
 z(t)=z_0+\frac{(z_1-z_0)t}{1+h},\qquad
 y(t)=y_0+\frac{(y_1-y_0)t+Lh}{1+kh^2}.
$$
The preimage under $z(t)$ of every forbidden first coordinate is finite since $z$ is nonconstant. Choose a positive integer $k$ for which $1+kh^2$ is nonzero at all finite points of that preimage. For each of these points outside $0,1$, the numerator of $y$ depends nontrivially on the integer $L$. Excluding finitely many $L$ avoids the forbidden second coordinates. Exclude also the finitely many $L$ for which a numerator and denominator of $y(t)$ have a common root. The numerator and denominator of $z$ are already coprime. The points $0,1,\infty$ go to the good endpoint pairs $P_0,P_1,P_0$. Substitute these two pairs of homogeneous integer polynomials into the bihomogeneous raw chord. This produces an integer polynomial tuple agreeing **exactly** with the two old endpoint tuples at $0,1$, since both denominators equal one there. It has no geometric base point or flex at infinity over any finite characteristic-zero parameter. Its real projective limit is $W(P_0)$.

The original finite Bézout-prime and CRT argument now applies to this tuple because its endpoint values and the properties used to bound bad primes are preserved. Take $t$ tending to positive infinity in the resulting integer progression. Its primitive centers projectively converge to the chosen signed $B_s$ up to a permutation. Their primitive denominator grows: the top coefficient of the raw denominator is nonzero, from the affine limit, while the content stays fixed by the CRT argument. Thus the auxiliary denominator prime in the construction is still available. All local direction choices and signed residue conditions on the final binary cubic remain in force.

## The positive tangent section

In affine coordinates, after permuting the indices, the starting Richmond point satisfies
$$
 B_{s,1}\sim s/d,\qquad B_{s,2}\sim-s/d,\qquad B_{s,3}=O_n(s^{-2}),
$$
where $d=1$ or $3$ is the Richmond scale. For large $s$ the first two squared coordinates are large and the third is small. These properties persist for the chosen real-nearby signed center $P=(P_1,P_2,P_3)$. The affine tangent condition is $\sum P_i^2 X_i=n$. For $\lambda\in I$, consider the closed arc of the nonnegative real surface $\sum X_i^3=n$ running from $(0,0,n^{1/3})$ to the $X_3=0$ point with $X_1/X_2=\lambda$, keeping this ratio on the open arc. The linear form takes a value below $n$ at the first endpoint and above $n$ at the second. By continuity the tangent plane contains a strictly positive point with the desired ratio. At every positive point of the plane,
$$
 X_1+X_2\le n/\min(P_1^2,P_2^2).
$$
Choose $s$ large enough to force $X_1+X_2$ as small as needed. Then $X_3=(n-X_1^3-X_2^3)^{1/3}$ is arbitrarily close to $n^{1/3}$ from below. In particular, we can keep $X_1,X_2$ strictly below $1$ and $X_3$ strictly between the largest integer below $n^{1/3}$ and $n^{1/3}$ itself.

The tangent section is an irreducible nodal or cuspidal plane cubic in the existing construction. The real residual-point parametrization by the pencil of lines through the center gives the constructed positive point as a smooth parameter: it differs from the signed center, and a line through that center has intersection multiplicity at least two there. An irreducible plane cubic singular at the center cannot have another singular point. Thus an open cone of real input directions satisfies all the strict inequalities. Choose a primitive integral direction inside the cone and the sign making the homogeneous denominator cubic positive. Make a unimodular change of variables taking $(1,1)$ to that direction; the modulus lattice and absence of fixed prime divisors are preserved. The translated prime-values theorem in shrinking squares supplies infinitely many distinct prime values on this cone in the chosen progression, with the stated count by taking the square scale proportional to $B^{1/3}$. The original resultant argument makes each sufficiently large prime the exact common denominator. The strict real intervals exclude integrality in every coordinate, so each **individual** reduced denominator equals the same prime. [Heath-Brown and Moroz, Theorem 2](https://ora.ox.ac.uk/objects/uuid%3Af9bbed32-c170-427e-b683-8fd72a426827/files/m98f5c889f0f41496bdbd5f3cfca2b711#page=2) [Angular specialization and the unimodular box change](tangent_forward_secants.md)

The fixed-ratio real intersection and the near-axis bound are checked in [PositiveTangentRatio.lean](PositiveTangentRatio.lean) using the intermediate value theorem on a straight line in the tangent plane. The proper-parameter avoidance and its assembly with the arithmetic construction in this note are paper arguments. The underlying projective identities, finite exceptional loci on the affine charts, local constructions and arithmetic splice use the Lean modules listed in [the uniform theorem](prime_progressions_uniform.md). The analytic prime-values theorem remains an external input.
