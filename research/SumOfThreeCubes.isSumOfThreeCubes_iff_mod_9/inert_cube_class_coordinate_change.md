# Changing the integer coordinate at a fixed target

Suppose $m>1$ is odd and cube-free, the Fermat curve $x^3+y^3=m$ has rank one, and $(A,B)/D$ is a rational pair of exact denominator $D=q^e$, where $q>3$ is inert in the Eisenstein integers and $e\ge1$. This pair is a generator, by the all-index indivisibility argument. Every affine rational pair on this curve has denominator divisible by $D$. [Inert prime-power theorem](dyadic_double_support.md) · [Strong divisibility, Proposition 3.3](https://arxiv.org/pdf/1003.2131#page=7)

Fix an integer target $n$. Among **all** its integral third coordinates $w$ with $n-w^3$ in the rational cube class of $m$, an integral triple exists if and only if

$$w^3+mD^3t^3=n$$

has an integer solution $(w,t)$ with $t\ne0$. Indeed $n-w^3=mu^3$ forces $u\in\mathbb Z$ since $m$ is cube-free. An integer pair on this fiber, divided by $u$, has denominator dividing $|u|$ on the $m$-curve. Thus $D\mid u$. In the other direction the exact companions are $(At,Bt)$. The displayed binary cubic is irreducible since $m$ is a noncube, so for $n\ne0$ a single finite computation with the Thue algorithm checks *every* integer third coordinate in this class. For nonzero $n$ that is itself a cube the separate $u=0$ fiber already gives an integral triple. Each different cubefree residual requires its own test. [Unconditional Thue solver](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Polynomials_and_power_series.html#thueinit)

At $m=36043\equiv7\pmod9$, $(-41,166)/5$ is a rational pair. Both the ordinary class group of $\mathbb Q(\sqrt[3]{4m})$ and the ray group of the radical of $3$ are $C_3^3$. This implies rank one by the strict Selmer and 2-converse criteria. For $n=6,612,949,176\equiv6\pmod9$, the choice $z=1877$ gives $n-z^3=36043$. Every rational pair on this slice has denominator divisible by five. An unconditional Thue calculation gives exactly $(w,u)=(1877,1),(851,55)$ on $w^3+36043u^3=n$. The choice $w=851$ gives $n-w^3=36043\cdot55^3$ and provides the integer triple $(-451,1826,851)$. [Checked groups](inert_cube_class_coordinate_change.gp) · [Lean identities](InertCubeClassCoordinateChange.lean) · [Rank criterion](ramified_cube_shift_odd_class.md)

## Infinitely many targets where the switch succeeds

Choose $h\ne0$, put $T=mh^3$, and define

$$\begin{aligned}
z&=3b^2+1-T^2+6Tb, & w&=3b^2+1-T^2-6Tb,\\
v&=h(1-T^2-3b^2-6b), &u&=h(1-T^2-3b^2+6b).
\end{aligned}$$

Then $z^3+mv^3=w^3+mu^3$. These formulas come from setting $z-w=mh^2(u-v)$ and factoring the resulting difference of squares. For $q\nmid m$, choose $h$ with $mh^3\equiv-1\pmod{D}$, possible because the cube map on the unit group is bijective. At $b\equiv2\pmod D$, $u\equiv0$ and $v\equiv-24h$ is a unit. Thus the $z$-slice cannot have an integral pair, while the $w$-slice has the integral pair $(Au/D,Bu/D)$. Exclude the finitely many roots of $u,v$.

The hard residues can be kept throughout. Take $m=36043$, $D=5$, $h=2$ and $b=15j-3$. Divide $z,w,v,u$ by three. For every $j\in\mathbb Z$ the rescaled $v$ is $4\pmod5$, $5\mid u$, and the common rescaled target is $6\pmod9$. Negating all three coordinates gives $3\pmod9$. Another certified choice is $m=13147$ with rank-one generator $(7,118)/5$, $h=8$ and the same $b$. [Kernel-checked family at 36043](InertCubeClassCoordinateChange.lean) · [Certified class groups](inert_cube_class_coordinate_change.gp)

The target sextic has infinitely many distinct nonzero rational cube classes, even restricted to this progression. Before the progression and division by three its discriminant in $b$ is

$$-2^{30}3^{21}T^4(T-1)^{16}(T+1)^{16}.$$

Thus the normalized sextic $G(j)$ for $m=36043$ has nonzero discriminant. For any finite collection of already obtained classes, omit the primes occurring in their representatives, the discriminant and the leading coefficient. Some additional prime $p$ divides a nonzero value of $G$. The elementary proof of this fact (Schur's theorem) takes $G(a)\ne0$ and varies $G(a+kG(a)L)/G(a)$ for $L$ the product of all primes to be avoided. These integers are congruent to one modulo $L$ and are unbounded. At the resulting simple root modulo $p$, all but one of the $p$ lifts modulo $p^2$ have valuation one. Hence the new value gives a different rational cube class, as claimed. The family identities and modular conditions at 36043 are verified in Lean. PARI checks the parameter-dependent discriminant and class groups. The elliptic-curve rank and indivisibility results use the external sources cited above. These constructions vary the target. For a separately prescribed target the binary cubic test still needs an integer solution. [Discriminant calculation](inert_cube_class_coordinate_change.gp)
