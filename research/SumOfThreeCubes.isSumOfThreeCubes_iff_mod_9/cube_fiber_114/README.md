# Pullbacks from cube-target lines at 114

Consider the planes

$$
 (a^3+b^3)x+(b^3-a^3)y+2a^2b z=0,\qquad (a,b)=1 .
$$

For $\max(|a|,|b|)\le1000$, none of these planes contains an integer point with $x^3+y^3+z^3=114$. This exclusion allows the three coordinates to be arbitrarily large. Integer points elsewhere on the surface remain possible.

## Origin of the planes

Write $d=x+y$. Then $4n-d^3=3d(x-y)^2+4z^3$. Replacing the difference $x-y$ by $t^3(x-y)$ and the last coordinate by $t^2z$ multiplies the right side by $t^6$. If the resulting point lies on the line $(d-C,C,C-d)$ of the cube-target surface with target $C^3$, eliminating $C$ gives $t^3(x-y)+2t^2z+d=0$. Set $t=a/b$ to obtain the displayed planes. The polynomial change of variables and its rational inverse on each fiber were checked in [PairSumTwist.lean](../PairSumTwist.lean).

The signs of $a,b$ can be handled by interchanging $x,y$ and multiplying the whole plane equation by $-1$. With $a=0$ the target would be a cube. With $b=0$ two coordinates would coincide, which is impossible for 114 by reduction at 19. It suffices to consider $a,b>0$. [RepeatedCoordinates.lean](../RepeatedCoordinates.lean)

## Exact reduction to a binomial Thue equation

Integer points produce integers $k,c,m$ satisfying

$$
 x+y=a^2k,\quad z=c-b^2k,\quad x-y=bm,\quad am=b^2k-2c,\qquad
 4c^3+(a^6-b^6)k^3=456 .
$$

The converse holds when $a^2k+bm$ is even. In particular $a^2\mid 114-z^3$. Checking the plane equation modulo 7 and 9 gives $21\mid b$. Both implications and this divisibility were checked in [CubeFiberPencil.lean](../CubeFiberPencil.lean).

The Python program enumerates the positive coprime pairs subject to these necessary conditions. It also checks the plane modulo 8 and omits $19\mid b$, since then $x=y\bmod19$ would force $x=y=z=0\bmod19$ in a representation of the squarefree integer 114. A prime factor of $a$ must admit a cube root of 114 and cannot divide 114. At an odd prime factor of $a^6-b^6$, the Thue equation likewise requires a cube root of 114. Additional direct Thue congruences leave 31 pairs up to height 1000. [Finite enumeration](verify.py)

## Descent in a single cubic field

Let $K=\mathbb Q(\theta)$ with $\theta^3=114$. PARI verifies that $1,\theta,\theta^2$ is an integral basis, the class group is cyclic of order 3, and a generator $G$ has ideal norm 5. The verifier calls the full unconditional `bnfcertify` on the number-field object used throughout. Write $G^3=(\eta)$ and choose the fundamental unit $\epsilon$ from the same certified object. The only roots of unity in this real cubic field are $\pm1$. [PARI number-field documentation](https://pari.math.u-bordeaux.fr/dochtml/html-stable/General_number_fields.html)

Put $D=2(b^6-a^6)$. The norm equation is

$$
 N_{K/\mathbb Q}(c-\theta)=c^3-114=D(k/2)^3 .
$$

For every prime $q$ dividing this norm, exactly one prime ideal over $q$ divides $c-\theta$, and it has residue degree one. Indeed $\mathcal O_K=\mathbb Z[\theta]$, and in the residue field $\theta=c$. Such a prime is the kernel of the corresponding evaluation map $\theta\mapsto c\bmod q$. The residue of its ideal valuation modulo 3 is $v_q(|D|)\bmod3$, including at 2. Enumerate the ideal $I$ with exponents in $\{1,2\}$ obtained by choosing one degree-one prime for each nonzero residue. Then $(c-\theta)=IJ^3$ for an integral ideal $J$. Since the class group has exponent 3, $I$ must be principal. For each $I=(\alpha)$ and some $j,u\in\{0,1,2\}$ there is an element $U\in K$ such that

$$
 c-\theta=\alpha\eta^j\epsilon^u U^3.
$$

This follows by writing $J=(U_0)G^j$ and absorbing unit cubes. The element $U$ is integral outside 5, including at 5 when $j=0$.

At each selected prime $q\nmid 114$, the residue $r$ of $c$ is known from its degree-one ideal. Reduce $r-\theta$ and $\beta=\alpha\eta^j\epsilon^u$ at every prime of $K$ over $q$. If both are nonzero their ratio must be a cube in that residue field. If only $\beta$ vanishes, integrality of $U$ gives a contradiction at every place outside its possible denominator. This test eliminates all 6,561 classes for the 31 pairs. The calculation also tests ten known norms $c^3-114$. In every case a class with the actual residues of $c$ survives. [PARI descent](covers.gp)

Run `python3 verify.py` with SymPy and PARI/GP installed. An alternative GP binary can be selected with `--gp`. The number-field computation and the finite enumeration are external to the Lean kernel.

## Two fixed pair sums and infinitely many targets

On the surface of target 114, each of $d=1$ and $d=10$ gives an affine curve soluble over every ring $\mathbb Z_p$ and over $\mathbb R$. Both affine curves have no rational point. For $d=1$, an affine point would give $Y^2=X^3+196560$ with $X=-12z$, $Y=36(2x-1)$. For $d=10$, it would give $Y^2=X^3-57375$ with $X=-15z/2$, $Y=225(x-5)/2$. The local assertions and the transformations are in [PairSumTwist.lean](../PairSumTwist.lean). The elliptic curves both have rank zero and trivial torsion. PARI verifies the class and unit data used by the two-descents unconditionally, with cubic discriminants $-2484300$ and $-867$. The second curve is Cremona 260100ee2. [Rank certificate](fixed_pair_rank.gp) · [Cremona curve data](https://raw.githubusercontent.com/JohnCremona/ecdata/master/allgens/allgens.260000-269999)

For any odd nonzero integer $t$, set $n_t=(d^3+(456-d^3)t^6)/4$. Integral local points on the original fiber give integral local points on the fiber of $n_t$ by sending $x$ to $t^3x+(1-t^3)d/2$ and $z$ to $t^2z$. The transformation is invertible over the rationals. Each of these infinite target families therefore has everywhere integral local points under the prescribed pair sum and no rational affine point under that pair sum. At $t=1$ both families return 114.
