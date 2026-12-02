# Nine tangent families for 114

For each unit class modulo 9 up to sign, and each cubic unit class modulo 7, the certificate gives an integral homogeneous binary cubic form $F$ for which $114F(x,y)^3$ is a sum of three integer cubes. At every prime $p$ other than 3 and 7, the values of $F$ attain every nonzero class modulo cubes in the residue field.

Each family starts with a primitive point $P$ on $C(X)=X_0^3+X_1^3+X_2^3-114X_3^3=0$. The vectors $U,V$ satisfy the tangent equation at $P$. Set $W=xU+6yV$ and $M=\sum_{i<3}P_i W_i^2-114P_3 W_3^2$. The four cubics
\[
H_i=C(W)P_i/3-MW_i
\]
have integer coefficients and satisfy $C(H)=0$. The certificate records $F=H_3$ in descending powers of $x$. Its nine rows use the lexicographic order on $\{1,2,4\}^2$. For unit values, the first class label is the smaller residue of $F$ and $-F$ modulo 9. The second label equals $F^2\bmod 7$.

Running **python3 verify.py** in this directory expands all four coordinate polynomials and checks the identity exactly. The verifier recomputes the discriminants by a Sylvester determinant, checks primitivity and irreducibility, and proves the primality of the factors with recursive Lucas certificates. The file contains 96 finite-prime witness rows outside 3 and 7. At the 35 rows with $p\equiv1\bmod3$, the three values give distinct $(p-1)/3$-th powers modulo $p$. Homogeneity then gives every unit. For $p\equiv2\bmod3$, a single nonzero value suffices.

At a prime $p>7$ away from the discriminant each twist $F(x,y)=a z^3$ for $a\ne0$ is a smooth plane cubic. The Hasse bound gives more than three rational points over the residue field. At most three lie on $z=0$, so an affine point exists. At 5, the cube map is bijective and a primitive binary cubic cannot vanish at all six projective directions. The verifier checks 2, 3 and 7 separately.

The existence of an integer solution to $x^3+y^3+z^3=114$ remains open.

## Secants through the denominator-two point

Fix $P=(55956937,-14232281,-55648340,2)$ and write $D=\mathrm{diag}(55956937,-14232281,-55648340,-228)$, $A(Q)=P^\mathsf{T}DQ$ and $B(Q)=Q^\mathsf{T}DQ$. The third intersection of the line through $P,Q$ has projective coordinates $B(Q)P-A(Q)Q$. Applying this formula to each of the nine tangent families gives four binary sextics. Running **python3 secants.py** verifies the cubic identity and proves each denominator sextic irreducible by reduction modulo a small prime. One of its three coordinate numerators is coprime to it over the same field. Thus a nonzero integer resultant bounds their common divisor at any primitive parameter pair. Every integral point arising this way solves one of finitely many sextic Thue equations. A lattice and continued-fraction search excludes integral endpoints on all nine curves through coordinate height $10^{413}$. Integral endpoints at larger heights remain undetermined. [Derivation and exact replay](secant_window/README.md)

For each tangent-plane equation $\ell(Q)=0$ used to construct a family, one can instead try the polar ratio $B(Q)/A(Q)=2\ell(Q)/\ell(P)$. This choice makes the associated quadric singular. Put $Q=Y+\lambda P$ with $\ell(Y)=0$. The quadric equation becomes $B(Y)=0$, and the surface then requires $C(Y)+3\lambda^2 A(Y)=0$. The conic $B(Y)=\ell(Y)=0$ has a local obstruction for eight of the nine planes. Seven are obstructed at 3 and one at 929. The script verifies rational diagonalization and the relevant nonsquare in each residue field. The remaining conic, for the tangent center with denominator 353, has a rational point. Parametrizing it gives the square condition $w^2=-3A(Y)C(Y)$, a binary octic squarefree modulo 13. Its smooth projective model has genus three. Its rational points remain undetermined.

## Partial descent on the genus-three member

Write the octic as $A_2 B_6$, where $A_2=A(Y)/54$ is primitive and positive definite, and $B_6=-162C(Y)$. At a rational point, the two values have a common positive square class $\delta$. A prime dividing the squarefree representative of $\delta$ divides the resultant of the two primitive forms or the content of $B_6$. The exact resultant factorization and recursive primality certificates appear in [genus_three.json](genus_three.json).

Splitting the two projective parameter charts into $p$-adic residue classes bounds the possible local square classes. Combining those constraints by linear algebra over $\mathbf F_2$ leaves eight values of $\delta$, the least being $11442099700414117589655$. Every one of the eight coverings $\delta u^2=A_2,\ \delta v^2=B_6$ has a local point at every place, with one sign of $uv$ giving an integral point on the original affine cubic at each finite prime. This local statement allows the point and sign to vary with the prime.

For $p>400$ outside the explicitly checked primes, none of $A_2$, $B_6$, $A_2B_6$ becomes a scalar times a square. The script bounds the exceptional primes by completing the polynomial square in several translated charts. The quadratic-character sum bound then gives at least $(p-13\sqrt p)/4$ before discarding the at most ten roots of $A_2 B_6 Y_3$. A nonroot in the two prescribed square classes lifts to a point on the covering over $\mathbf Q_p$. Its projective $Y_3$ is a unit. Since $P_3=2$ is also a unit and the residue characteristic is odd, at least one of the two points $3 A(Y)Y\pm\sqrt{-3 A(Y) C(Y)}P$ is integral. At the explicitly checked odd primes, the same conclusion holds when $v_p(3A(Y))+2\min_i v_p(Y_i)\ge v_p(C(Y))$. In this case the square-root term has lowest coordinate valuation and one can choose its sign so the denominator has that valuation. At 2, the parameters $(7,1)$ work for both signs. A real point exists at $(0,1)$.

Running **python3 genus_three.py** with SymPy verifies the finite upper and lower certificates. Rational points on the eight coverings remain undetermined. The separate [quartic calculation](ratio_pencil.md) excludes genus zero for every rational plane in the fixed-center pencil.
