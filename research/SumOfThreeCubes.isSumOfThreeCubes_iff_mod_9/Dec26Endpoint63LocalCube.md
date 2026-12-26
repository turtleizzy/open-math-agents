# Prescribing the old prime powers deleted by forward multiplication

Fix a nonzero admissible integer \(n\), and a finite nonempty set \(S\) of **odd** primes such that \(n\) is a cube in every \(\mathbb Q_p,\ p\in S\). For each \(p\in S\) choose any sufficiently large exponent \(h_p\), with thresholds depending only on \(n\) and the individual prime. Outside a single finite set depending only on \(n\), **every exponent \(h_p\ge1\)** is allowed. Put \(L=\prod_{p\in S}p^{h_p}\).

Fix any reduced class \(r\bmod M_0\) where each prime divisor of \(M_0\) is \(2\bmod3\) or is three to exponent at most one. There are \(\gg_{n,S,L,M_0} X^{2/3}/(\log X)^C\) distinct primes \(q\le X,\ q\equiv r\bmod M_0\) outside \(S\) for which the fixed level \(n\) has a rational triple \(P\) of exact common denominator **\(Lq\)** and infinite order on its smooth pair-sum plane \(x+y=s\), satisfying
\[
             D([m]P)=(L/m)q\,B_m
       \quad(m\mid L),\qquad (B_m,Lq)=1,\qquad B_1=1 .
\]
The integers \(B_m\) satisfy \(\gcd(B_i,B_j)=B_{\gcd(i,j)}\). In particular multiplying by \(p\) at any stage with \(pm\mid L\) removes precisely one old \(p\)-factor, preserves the depth at every other old prime including \(q\), and retains every previously introduced factor outside \(Lq\). All orders of deletion down to \(m=L\) are possible. When compatible with the prescribed progression, that is, \(3\nmid M_0\) or \(r\equiv2\bmod3\), we can require \(q\equiv2\bmod3\) so that \(n\) is also a local cube at this last old prime, after discarding \(q\mid n\). The new factors \(B_m\) may be large. There is no bound here forcing a decrease of the entire denominator or giving an integral endpoint. The [local obstruction](Dec26Endpoint63PairSum.md) shows the cube condition is necessary for these deletions even if we allow arbitrary changes of pair-sum plane.

This is an unconditional paper argument. Lean checks [the tangent determinant and polar identities, the coordinate formulas, and the last valuation subtraction](Dec26Endpoint63Models.lean). It uses the [existing construction of prime denominators](prime_progressions_uniform.md) and the [translated prime-value theorem of Heath-Brown and Moroz](https://doi.org/10.1112/S0024611503014497). The mark is chosen along with the prime. No divisibility claim is made about arbitrary given marks at the indicated denominators.

## Local prescriptions at the chosen odd primes

Write \(\nu=v_p\) and choose \(\alpha^3=n\) in \(\mathbb Q_p\), with \(t=\nu(\alpha)\ge0\). We require
\[
        \nu(x)=-h_p,\qquad \nu(z/\alpha-1)=4,\qquad -y/x\equiv1\bmod p .
\]
For large \(h_p\) the third condition holds near the rational flex \(O=(1:-1:0:0)\). Divide the three coordinates by \(\alpha\) locally, using primes on letters for these new coordinates. The level becomes one. Put \(e=h_p+t\). We have
\[
  \nu(1-z'^3)=4+\nu(3),\qquad
  \nu(x'^2-x'y'+y'^2)=-2e+\nu(3).
\]
For the latter, write \(u=-y'/x'\) and use \(1+u+u^2\), which at three is \(3\bmod9\) for \(u=1\bmod3\). Thus \(\nu(s')=2e+4,\ \nu(w')=-e\), where \(s'=x'+y',\ w'=x'-y'\). In the [good coordinates of the local theorem](Dec26Endpoint63PairSum.md) we have \(g=0\) and
\[
       \theta=e+c_p,\qquad \nu(V)=c_p,\qquad
       c_p=2\ \ (p\ge5),\quad c_3=7/4 .
\]
The point reduces to nonzero two-torsion, and its double has finite formal depth \(c_p>1/(p-1)\). The formal logarithm is an isometry there. This ensures infinite order. For any odd \(m\), the reduction of \([m]P\) is again that two-torsion point. Applying the duplication calculation to it gives \(\nu(V([m]P))=c_p+\nu(m)\). The third coordinate is integral. Scaling back, we obtain the exact formula
\[
                       v_p(D([m]P))=\max(0,h_p-v_p(m)).
\]
All local requirements above are open.

## A rational chart through the flex and a point with no flex reductions

On the projective cubic \(X:X_1^3+X_2^3+X_3^3=nW^3\) let \(O_i\) be the flex with \(W=X_i=0\) and let \(\tau_i\) interchange the other two spatial coordinates. The chord with \(O_i\) sends a general point to \(\tau_i\) of that point. Call a rational point clean if its primitive integral tuple at no prime reduces to a point with \(W=X_i=0\) for any \(i\). The latter condition includes geometric flexes with nonrational coordinate ratios in characteristic zero.

We first need a dominant rational map \(f:\mathbb P^d\dashrightarrow X\) defined at two rational parameter values, giving a rational flex \(O_i\) and a clean finite point \(Q\) with no opposite pair of coordinates. Here is an explicit way to get this from the earlier prime construction.

* Use its two-parameter chord \(W(z,y)\) of the seed path and the Richmond path, retaining both parameters before interpolation. At zero the two inputs are distinct nonzero scaled flexes, so the raw chord is defined and gives a rational flex. For \(9\mid n\) one can also just use the Richmond path if the center is taken on that path. In each case the family contains the rational center used for the prime-denominator tangent construction. [Paths and center](prime_progressions_uniform.md)
* At the moving point \(C\) take its tangent cubic with freely varying tangent direction at infinity \(v=(C_1^2,C_2^2,C_3^2)\times u\). The map uses the homogeneous vector
  \[
       F(v) C-3\Big(\sum C_i v_i^2\Big)(v,0),
       \qquad F(v)=v_1^3+v_2^3+v_3^3 .
  \]
  At the flex choose \(v\) to be the missing coordinate vector, recovering the flex itself. At the finite center the tangent parametrization contains the prime witnesses from that construction. One can take a witness with all three individual denominators equal to its prime, hence a clean point. Indeed the three roots of the irreducible denominator correspond to nonflex boundary points, since a geometric flex on the tangent boundary line would make the rational coefficients of that line satisfy a coordinate equality or a nonreal root-of-unity ratio. The numerator resultants then exclude only finitely many primes. No pair can be opposite, as the remaining coordinate would have rational cube equal to the integer \(n\), contradicting its prime denominator.
* The tangent family dominates \(X\). The center varies nontrivially and its general point lies on none of the 27 lines. At the selected center the tangent section is irreducible, since its three boundary points are conjugate and no line on the diagonal cubic meets infinity outside the geometric flexes. Equivalently one can use the usual diagonal lines given by pairing coordinates with prescribed cube-root ratios. Irreducibility therefore holds generically. The tangent planes vary since their projective coefficients are coordinate squares with the fixed last factor \(-n\), a finite map. Infinitely many distinct irreducible tangent cubics are dense in the surface. Compactify the parameter affine space and use homogeneous coordinates for \(f\) with common polynomial factors removed. Its indeterminacy locus has codimension at least two. The two indicated finite marked parameters remain in its domain.

This use of a prime witness supplies only an auxiliary endpoint for interpolation.

## A path with five prescribed coefficients

Write \(\tau=\tau_3\). On \(\mathbb P^d\times\mathbb P^d\) take the third point map
\[
                    \Psi(u,v)=\operatorname{chord}(f(u),\tau f(v)).
\]
At a rational general parameter \(u_*\), \(\Psi(u_*,u_*)=O\) and this map has surjective differential. Indeed \(f\) is dominant in characteristic zero, and reflection in the fixed point \(f(u_*)\) is an involution regular at both \(\tau f(u_*)\) and \(O\), with the three intersections distinct. At a second rational parameter pair take \(f(u)=Q,\ f(v)=O_i\). Here \(\Psi\) gives a permutation of \(Q\).

The locus of possible indeterminacy or a geometric flex image has codimension at least two in the product of parameter spaces. To see this, first work in \(X\times X\), absorbing the permutation. Indeterminacy of the raw chord requires equal inputs or a line contained in \(X\). The latter occurs within products of two copies of one of finitely many lines. For a fixed geometric flex, the pairs giving this flex on a proper secant lie on the graph of reflection in the flex, apart from pairs where one input equals the flex. Over each fixed first input other than this flex the proper secant with the flex determines at most one second point. The same statement holds interchanging the inputs. Under \(f\times f\), an equal-input locus or such a graph has codimension at least two. Indeed there is a dense open in the target over which the fibers have dimension at most \(d-2\). If just one input has this bound we may project to the other parameter. If both are exceptional, their two preimages each have dimension at most \(d-1\).

Finally, if one input equals the fixed flex and the output equals it as well, the line must be tangent there. The other input is in the flex tangent plane. Each condition has preimage of codimension at least one in its own parameter space. This also gives codimension at least two. Taking the union over the nine geometric flexes finishes the avoidance check.

Choose an integer \(z_*\) such that \(v_p(z_*/\alpha-1)=4\) at every \(p\in S\). In the affine chart \(X_1=1\) near \(O\), the functions \(W/X_1,\ X_3/X_1\) are coordinates by the nonzero derivative in \(X_2\). Choose a rational path of parameter pairs, with parameter \(T\in\mathbb P^1\), passing through \((u_*,u_*)\) at zero and the second pair at one. By the surjectivity just proved, we can prescribe its first five Taylor coefficients so that the resulting rational curve \(C(T)=\Psi(u(T),v(T))\) satisfies
\[
       W/X_1=T+O(T^6),\qquad X_3/X_1=z_*T+O(T^6).
\]
Indeed at each order the new coefficients enter by the same surjective linear map, after subtracting known terms in the lower coefficients. A fixed rational right inverse makes these coefficients polynomials in \(z_*\) with fixed rational coefficients.

Choose the path to avoid all the preceding bad loci outside zero, including at infinity. Here are details of this generic choice. In each factor take independent tuples of homogeneous polynomials of a common degree at least seven, with values and first five Taylor coefficients in coordinates prescribed at zero and values prescribed at one, using fixed nonzero lifts. At any other parameter each tuple evaluates freely in the full vector space by interpolation, also at infinity. The zero tuple itself gives codimension at least two. Incidence with the cones over the bad loci therefore has codimension at least two for a fixed parameter. Allowing one varying parameter still leaves a proper closed exceptional set after taking the closure. We can take a degree-five initial jet, use the term in \(T^6\) to correct the value at one, then add arbitrary integer vectors times \(T^6(T-1)\) at degree seven. Such integral choices are Zariski dense in the free coefficients. In particular all coefficient denominators can be bounded by one fixed integer independently of \(S,z_*\). At one further parameter we may impose that the output is in any fixed dense open of \(X\), by dominance of \(\Psi\). In particular arrange that the curve is not contained in any of the finitely many exclusions specified next.

Exclude points on the 27 lines, zero coordinates, and equality of any two squared spatial coordinates. Here we only need the ordinary nodal case of a tangent section, with nonzero determinant of its tangent quadratic. Also exclude the points \(C\) whose boundary line \(\sum C_i^2 X_i=0\) contains a point of the Fermat curve \(F=0\) which is torsion of algebraic degree at most three, using \(O\) as origin. There are finitely many such torsion points by the canonical height bound and Northcott's theorem. Each imposes a proper condition on \(C\). We refer to the [usual elliptic height theory](https://www.math.brown.edu/johsilve/AECHome.html).

Use fixed homogeneous polynomials for the map, removing common factors in the map before substitution. If necessary, choose the complementary open above to avoid all their common zeros, possible by the same codimension estimate. The value at zero is fixed and nonzero. Thus the coefficients after substitution have uniformly bounded denominators, and we can write the resulting curve as four homogeneous integral polynomials in two variables of the same degree without any common geometric zero. In characteristic zero their only parameter with \(W=X_i=0\) for any \(i\) is zero. Outside finitely many primes the same holds for geometric reductions, by removing powers of the parameter vanishing at zero from the relevant binary polynomials and using projective resultants. Enlarge this finite set so that the derivative of \(W/X_1\) at zero stays a unit and \(X_1\) there stays nonzero.

For \(p\in S\) choose \(v_p(T)=h_p\) large enough to give the required local conditions on \(x=X_1/W,\ y=X_2/W,\ z=X_3/W\). Here the uniform bounds on the exponent thresholds are important. Clear coefficients by one fixed common multiple, keeping the value at zero fixed. Outside the primes of this multiple, of \(n\), and of the nonzero first coordinate at zero, the errors in \(W/X_1\) and \(X_3/X_1\) have valuation at least \(6h_p\), since the denominator is a unit. Then \(z-z_*\) has valuation at least \(5h_p\), enough already for \(h_p=1\). At each excluded prime the loss in these error estimates is bounded by a constant independent of the path, since \(X_1(0)\) is fixed and nonzero and all the polynomials have integral coefficients. Increasing the threshold there also accounts for \(v_p(\alpha)\). For all other exceptional primes take \(T\) sufficiently close to one that \(C(T)\) has the same primitive reduction as the clean point at one. Elsewhere require \(v_p(T)\le0\). These prescriptions are simultaneous: take \(T=L/B\), with \(B\) prime to \(L\) and sufficiently close to \(L\) at the other exceptional primes. This leaves infinitely many positive \(B\), so the finitely many forbidden parameters can also be avoided. We now have a rational center \(C=C(T)\) with the target local data at \(S\), whose other denominator primes have all spatial numerators nonzero modulo the prime.

## Prime values on the final tangent

Parametrize the tangent cubic at this center by directions \(v\) at infinity with \(\sum C_i^2 v_i=0\), taking a linear basis over \(\mathbb Q\). Use affine coordinates \(C=(x,y,z)\) in this paragraph. The formula above has homogeneous denominator proportional to \(F(v)\), irreducible since it has no rational root by Fermat's theorem in exponent three and the exclusions on \(C\). Choose the denominator as a primitive integral binary cubic \(G\), retaining fixed rational coefficients in the three numerator polynomials. At a geometric root the direction cannot annihilate the quadratic polar as well, since that would give a line on \(X\) through \(C\). The corresponding spatial numerator vector is proportional to \(v\), a nonflex point. Thus every spatial numerator and every pair sum has nonzero resultant with \(G\).

At each \(p\in S\) the tangent cubic has local directions giving all the required open conditions on its output. Indeed the quadratic \(\sum C_i v_i^2\) restricted to the tangent directions has determinant \(nxy/z^3\) in the basis eliminating \(v_3\). Its negative is a square since
\[
               -nxyz=\alpha^4 x^2\,(-y/x)(z/\alpha)
\]
is a square at the odd prime. An isotropic direction has \(F(v)\ne0\) as above and maps to the center itself. Take a small neighborhood of that direction.

At each prime outside \(S\) there is a local direction giving an integral output. When \(C\) is integral at \(p\), divide out any common spatial valuation to describe the tangent condition. For \(p\ge5\), the Fermat cubic contains no line modulo \(p\), so some direction in the tangent kernel has \(F(v)\) a unit, by counting at most three projective roots. At two and three a missing unit among the normalized coordinates lets us use the corresponding coordinate direction modulo the prime. All these directions lift by solving the linear tangent equation in a unit coordinate. When every normalized coordinate is a unit, take \(v_1=v_2=1\) and solve for \(v_3\). At three \(v_3=1\bmod3\), hence \(F(v)=3\bmod9\), canceled by the factor three in the numerator. At two \(v_3\) is even and \(F(v)=2\bmod4\), while the polar \(\sum C_i v_i^2\) is even.

If \(C\) has a pole outside \(S\), then \(p\ge5\) since its three primitive numerators are units there. In primitive projective coordinates \(C=(a,b,c,d)\) choose an integral tangent vector \(U\) with \(U_4=1\) and spatial components \((b^2,-a^2,0)\bmod p\). The tangent equation lifts by solving in a unit coordinate. The polar \(aU_1^2+bU_2^2+cU_3^2-ndU_4^2\) reduces to \(-abc^3\), a unit. Thus the denominator of the homogeneous tangent output is a unit. This tangent line is equivalently parametrized by its direction at infinity.

Choose a finite set \(J\) of primes including \(S\), the prime divisors of \(M_0\), two, three and all primes of the fixed coefficients, lattice indices and resultants needed above. Include also those needed to preserve the following boundary condition. A geometric boundary direction \(v\) with \(G=0\) has \(v_1+v_2\ne0\). Normalize this sum to one. On the level zero plane of pair sum one, the Weierstrass coordinates
\[
       X=-12v_3,\qquad Y=36(v_1-v_2),\qquad Y^2=X^3-432
\]
give the same Fermat boundary curve with origin \(O\). None of these degree-at-most-three points is killed by \(L\), by the choice of \(C\). The finitely many inequalities persist away from a finite set of primes by good reduction and clearing denominators over their fields of definition. Include these primes in \(J\).

At primes in \(J\) use the local directions just constructed, lifted to nonzero integral binary parameter vectors. Choose an integral vector \(a\) simultaneously sufficiently close to them. We may take \(a\) primitive by first choosing its nonzero first coordinate and then imposing a unit second coordinate at every new prime of that first coordinate by CRT. At primes of \(J\) start with locally primitive vectors, possible by homogeneity. Then complete \(a\) to a unimodular basis \(a,b\). Put
\[
 B_0=\prod_{p\in J}p^{v_p(G(a))},\qquad
          G_1(i,j)=G(ia+Mjb)/B_0,
\]
where \(M\) is supported on \(J\), divisible by \(B_0\), and sufficiently divisible at each of its primes. This is an integral irreducible cubic. Its first coefficient is a unit at all primes in \(J\), and away from them the substitution is invertible. Choose the sign of \(G_1\) so its leading value at \((1,1)\) is positive. Use a scalar lattice imposing \(i=u,\ j=0\bmod M\), where \(M\) is sufficiently divisible for the selected output conditions and is a multiple of \(M_0\). Choose \(u\) a unit modulo \(M\) with \(u^3 G_1(1,0)=r\bmod M_0\), possible since cubing permutes the units of this latter modulus. Scaling by \(u\) preserves the local projective directions. No prime divides every value there. Outside \(J\) this follows from primitivity and degree three over a field of at least five elements.

[Heath-Brown and Moroz, Theorem 2](https://doi.org/10.1112/S0024611503014497) in the positive shrinking square as in the [prime denominator proof](prime_progressions_uniform.md) supplies the asserted count of distinct fresh primes \(q\). For such a prime the local conditions in \(J\) hold, and the only possible new pole is at \(q\). Primitivity of the parameters at \(q\) follows from the prime value. The numerator resultants give an exact single pole there, including in the pair sum. Therefore \(D(P)=Lq\).

At \(q\) scale the mark by \(1/s\), giving pair sum one and level \(n/s^3\equiv0\bmod q\). It reduces to the normalized boundary point just discussed. The good model \(Y^2=X^3+432(4n/s^3-1)\) has every \(m\)-multiple with \(m\mid L\) off the origin by the boundary choice. The scaled triples are therefore integral, and have unit pair sum. Undoing the scaling gives denominator exponent one for every such multiple. At \(S\) the local formula gives precisely \(L/m\), and everywhere else the initial mark was integral. The [local minimum theorem](Dec26Endpoint63PairSum.md) now gives the claimed gcd law for the remaining \(B_m\).
