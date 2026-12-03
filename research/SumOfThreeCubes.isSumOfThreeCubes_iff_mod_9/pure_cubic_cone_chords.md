# A restriction on all ordinary chords from the pure cubic tangent

Let \(n=3k,\ 3\nmid k\), \(\theta^3=2\), and \(M=\mathbf Q_3(\theta,\zeta_3)\). On \(x^3+y^3+z^3=3k w^3\), begin with any collection of the following points, in arbitrary combination:

* all \(M\)-rational points at infinity and all affine \(M\)-points with a coordinate having a pole at three;
* the integral cubic-field points \((a+b,a-b,-\theta a)\), \(2ab^2=k\), their conjugates, and their coordinate permutations;
* more generally, all integral affine points obtained as ordinary third intersections of lines tangent at an \(M\)-rational point at infinity.

Taking ordinary third intersections on secants and on arbitrary tangent lines, through any finite number of steps and with freely changing planes, **cannot produce a rational point integral at three**. An ordinary intersection here requires that the line is not contained in the cubic surface; points are counted with intersection multiplicities. The statement holds over every unramified extension of \(M\) as well. A rational point with denominator prime to three is already integral at three and lies outside this prescribed starting set.

## The cubic cone

Put \(\pi=\theta+1\), \(e_0=\pi^3/3=1-\pi+\pi^2\), and give \(M\) its integer-normalized valuation. The polynomial \((T-1)^3-2\) is Eisenstein at three and \(\mathbf Q_3(\zeta_3)\) is ramified quadratic. Hence \(M\) is totally ramified of degree six, \(v_M(\pi)=2\), and \(\rho=(\zeta_3-1)/\pi\) is a uniformizer. In particular \(q=\pi/\rho^2\) is a unit (in fact \(q=-e_0/\zeta_3\equiv-1\)). Write \(\epsilon=\pm1\) for \(k\bmod3\).

Use projective coordinates \([x:y:U:w]\), with \(z=\pi U-x-y\). Dividing the equation by three gives an integral cubic model
\[
 e_0 U^3-\pi U(xy+yz+zx)+xyz-k w^3=0.
\]
Its residue equation in characteristic three is
\[
 (U-\epsilon w)^3=xy(x+y).
\]
The cubic \(Z^3-xy(x+y)\) is geometrically irreducible because \(xy(x+y)\) is not a cube even over the rational function field with algebraically closed constant field. The special surface is the cone over this cuspidal cubic. Its singular locus is the ruling
\(y=x,\ U=\epsilon w-x\), and the vertex is \([0:0:\epsilon:1]\).

**The vertex has no lift.** A lift has \(w=1,\ x,y,z\in(\rho)\) and \(U\equiv\epsilon\bmod\rho\). The equation then gives \(e_0 U^3\equiv k\bmod\rho^3\). But \(U^3\equiv\epsilon^3\bmod\rho^3\), \(k\equiv\epsilon^3\bmod\rho^6\) and \(e_0\equiv1-\pi\bmod\rho^3\), while \(v_M(\pi)=2\). This remains valid when the residue field is enlarged, since the cube map in a field of characteristic three is injective.

Every singular reduction thus has \(x\ne0\) and a well-defined value \(t=w/x\). Let \(\mathcal A\) consist of all points with smooth reduction together with all points with singular reduction \(t=0\).

## Closedness under secants in any plane

On the special fiber, take a singular point \(S\) with first coordinate \(x\ne0\), and a smooth point \(P\) with first two coordinates \(a,b\). Smoothness is equivalent to \(a\ne b\). On their projective line the cone form evaluates exactly to
\[
 -x(a-b)^2\lambda\mu^2\qquad\text{at }\lambda S+\mu P.
\]
The intersection divisor is \(2S+P\). Thus two smooth-reduction inputs cannot produce singular reduction, and inputs reducing to \(S\) and \(P\) can only have residual reduction \(S\). For this specialization argument, choose an integral basis of the line lattice. If the restricted form is nonzero modulo the maximal ideal, its factorization into the three primitive linear factors of the input and residual parameters specializes with multiplicities, by Gauss's lemma. This also handles tangencies and two different inputs with coincident reductions.

For two inputs both reducing to the same nonvertex singular point \(S\) with \(t=0\), a residual specializing to a *different* singular point forces the reduction of the line to be the singular ruling: two different points on it span it. It remains to check the restriction on lines reducing to this ruling, where the first residue cubic vanishes identically.

Using \(x,w\) as line parameters gives \(y=x+\rho A,\ U=\epsilon w-x+\rho B\) for integral binary linear forms \(A,B\). This is allowed because projection to \([x:w]\) is already an isomorphism on the reduced line. The original cubic is also
\[
 e_0 U^3+\pi U(x+y)^2-\pi^2 U^2(x+y)-xy(x+y)-k w^3.
\]
After substitution it is divisible by \(\rho^2\). Its quotient has the following nonzero reduction:
\[
 g(x,w)=-x\,\bar A(x,w)^2+\bar q\,\epsilon w(x^2-w^2).
\]
The value at \(x=0,w=1\) is nonzero. If \(t_0=0,1,-1\) is a root of \(g(1,t)\), then \(\bar A(1,t_0)=0\) and the derivative is \(\bar q\,\epsilon\ne0\). There cannot be two intersections both specializing to \(t=0\), since that would make zero a repeated root. This proves that \(\mathcal A\) is closed under ordinary secants and tangents. The same proof works with any one distinguished singular value \(t_0\in\{0,1,-1\}\) in place of zero.

Conversely two points with **different** singular values in \(\{0,1,-1\}\) determine a line reducing to that ruling. Then \(\bar A(1,t)\) vanishes at both values and is identically zero. Thus the third point specializes to the remaining one of the three values. In particular a mark with singular value \(-\epsilon\) and a singular point at infinity produce an \(M\)-point with singular value \(\epsilon\). Rationality of that third point is an additional condition.

## Which inputs and outputs this separates

At infinity \(w=0\) throughout. An affine pole reduces at infinity also in the transformed projective model, since the largest norm of \(x,y,U,1\) is at least the largest norm of \(x,y,z,1\). Hence both classes of points belong to \(\mathcal A\).

For an integral pure cubic tangent source, \(a,b\) are units above three by \(2ab^2=k\). They are integral locally since \(a=(x+y)/2,\ b=(x-y)/2\). At every conjugate \(U=(2-\theta')a'/\pi\) is integral, since \(v_M(2-\theta')=2\). The reductions of \(x,y\) differ by the unit \(2b'\), so the source reduces smoothly. In fact its original coordinates are the three distinct residues \(0,\epsilon,-\epsilon\), with the last entry \(-\epsilon\). Permuting the coordinates preserves smoothness; more generally in this model the reduced sum of the original three coordinates is zero and equality of any two is equivalent to equality of all three. Separate multiplications by cube roots of unity preserve the reduction, since \(v_M(\zeta_3-1)>v_M(\pi)\). Every third point of an ordinary line tangent at infinity belongs to \(\mathcal A\) by closedness.

For a rational integral hard triple, \(x\equiv y\equiv z\equiv\epsilon\bmod3\) by the cube table modulo nine. Then \(U\equiv0\bmod\rho\) and \(w=1\). It specializes to the nonvertex point of singular value \(\epsilon\), outside \(\mathcal A\). This proves the moving-plane restriction. It also excludes a plane elliptic trace expressed using chords from these marks and a rational point at infinity as origin.

The particular nonrational boundary points \((1,1,-\zeta_3^j\theta)\) all reduce to the singular value zero. Reflecting a pure source in a *different* conjugate boundary direction really gives an affine pole of valuation \(-1/2\) in the normalization \(v_3(3)=1\): the denominator of the reflection quotient is \(2a(1-\zeta_3^{2j})\) and the numerator \(2b^2+2a^2(1-\zeta_3^j)\) is a unit. The point therefore remains in \(\mathcal A\), including after arbitrary subsequent ordinary chord operations using the starting collection.

[PureCubicConeChord.lean](PureCubicConeChord.lean) validates the model change, residue cone, exact smooth–singular line polynomial, vertex contradiction over an arbitrary integral domain under the stated ramification data, ruling expansion modulo \(\rho^3\), simple roots, and source formulas. The valuation and projective specialization arguments above are written proofs. The original integral representations in the cubic field are [kernel-checked separately](FixedPureCubicSections.lean). The earlier obstruction for secants rational over \(\mathbf Q_3\) is in [SecantsAtThree.lean](SecantsAtThree.lean).
