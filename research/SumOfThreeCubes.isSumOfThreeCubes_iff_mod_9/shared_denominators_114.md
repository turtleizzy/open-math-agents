# Two rational triples for 114 with a common reduced denominator

For every integer $k\ge0$ there are two triples, inequivalent under permutation, with cube sum 114 and the same positive reduced denominator $D$, where $2^{k+2}\mid D$. The assertion and the primitivity of both quadruples are kernel-checked in [SharedDenominators114.lean](SharedDenominators114.lean), with only `propext`, `Classical.choice` and `Quot.sound`.

Put $N=-645875=(-83)^3+(-42)^3=205^3+(-210)^3$. The cubic $Nu^3+v^3=114d^3$ contains $(-10883,603167,209748)$. From any point on this cubic its tangent gives another point
$$
(u(v^3+114d^3),\;v(-114d^3-Nu^3),\;d(Nu^3-v^3)).
$$
Starting at the displayed point, both $u,v$ remain odd and both $v,d$ remain units at 5. Each iteration increases the 2-adic order of $d$ by one, since $Nu^3-v^3=114d^3-2v^3$ has order exactly one. Divide all coordinates by their common gcd and choose the sign so $D>0$, obtaining $(U,V,D)$. The triples $(-83U,-42U,V)/D$ and $(205U,-210U,V)/D$ are both reduced because $\gcd(83,42)=1$, $\gcd(205,210)=5$ and $5\nmid D$. Their coordinate products differ since $UV\ne0$. Every $D$ on the primitive chart is divisible by 3, as $N\equiv1\pmod9$ and two signed cubes cannot sum to $114D^3\equiv\pm3\pmod9$ for a 3-unit $D$.

One prime actually occurring twice is 337. The numerator triples $(-3457,1106,3539)$ and $(-6202,-4345,6875)$ have cube sum $4363093842=114\cdot337^3$, distinct signed products, and are both primitive with the denominator. These points occur in the [enumerated rational points](radial_planes_114/points.json). The infinitude of such primes is open in this investigation.

## A bound for a fixed secant from a fixed tangent section

Let $P=(P_0:P_1:P_2:P_3)$ and $Q=(Q_0:Q_1:Q_2:Q_3)$ be fixed rational points of $X\colon X_0^3+X_1^3+X_2^3=114X_3^3$, written in primitive integer coordinates, with $3\nmid P_3$ and $Q_3\ne0$. For every rational $R=(x:y:z:d)$ on the tangent plane section at $P$, fix primitive integer coordinates with $d>0$. For the residual point $S$ of the chord $QR$, let $e>0$ be its reduced denominator when it is defined and finite. There exists an effectively computable nonzero integer $K(P,Q)$ such that $\gcd(d,e)\mid K(P,Q)$ for all such $R$.

Write $A=P_0^2,B=P_1^2,C=P_2^2$. All three are nonzero because each numerator at a center integral at 3 for 114 is a 3-unit, by reduction modulo 9. They are pairwise distinct. If two coordinates of $P$ are opposites, the third affine coordinate has cube 114, impossible at 19. If they agree, then $2u^3+w^3=114v^3$ has a primitive rational projective point. Modulo 19, $-2$ is a noncube, so $19\mid u,w$. Comparing valuations then gives $19\mid v$, contrary to primitivity. The nonzero cubes modulo 19 are $1,7,8,11,12,18$.

Set $L=Ax+By+Cz$, $F=x^3+y^3+z^3$, $G=Q_0x^2+Q_1y^2+Q_2z^2$. The line $L=0$ cuts an irreducible cubic over $\mathbb Q$ on $F=0$. Indeed Fermat's theorem in exponent 3 gives exactly the permutations of $(1:-1:0)$ as rational boundary points, and none lie on $L=0$. The conic $G=0$ cannot contain this line. Substituting $z=-(Ax+By)/C$ gives a mixed coefficient $2Q_2AB/C^2$, which would force $Q_2=0$, and then $Q_0=Q_1=0$, contradicting the equation for the finite point $Q$. Irreducibility and the degree bound therefore imply that $F,L,Q_3G$ have no common point in the projective plane over $\overline{\mathbb Q}$.

For points $U,V$ write $M(U,V)=\sum_{i<3}U_i^2V_i-114U_3^2V_3$. The raw secant representative is $M(R,Q)Q-M(Q,R)R$, with last coordinate $e_{\rm raw}=M(R,Q)Q_3-M(Q,R)d$. Primitive reduction gives $e\mid e_{\rm raw}$. For $h=\gcd(d,e)$ we consequently have
$$
 h\mid F(x,y,z),\qquad h\mid L(x,y,z),\qquad h\mid Q_3G(x,y,z).
$$
Here $F=114d^3$, $L=114P_3^2d$ and $Q_3G\equiv e_{\rm raw}\pmod d$. The homogeneous Nullstellensatz and denominator clearing give a positive integer $K$ and exponent $m\ge1$ such that each $KX_i^m$ belongs to the integer polynomial ideal $(F,L,Q_3G)$ for $0\le i<3$. One can compute these identities by linear algebra over $\mathbb Q$ in successively increasing degrees. Thus $h$ divides $Kx^m,Ky^m,Kz^m$. For each prime dividing $h$, some numerator is a unit since $h\mid d$ and $R$ is primitive. Hence $h\mid K$. This proof of the general gcd bound is external to Lean. The rational points at infinity that one might use for $Q$ give coordinate permutations, as follows from the checked [chord formulas](CubicPath.lean).

Two parallel tangent planes that each contain a point integral at 3 also have the same affine center. Indeed each center itself must be integral at 3 by the [unit-polar theorem](SecantsAtThree.lean). All three numerator coordinates of either center are equal and nonzero modulo 3. Thus proportional square-gradient normals have a common rational proportionality factor already on the unsquared coordinates, because all relative signs agree modulo 3. Equality of the cube sums forces the factor to be one. [Kernel-checked parallel-plane theorem](ParallelTangentCenters.lean)
