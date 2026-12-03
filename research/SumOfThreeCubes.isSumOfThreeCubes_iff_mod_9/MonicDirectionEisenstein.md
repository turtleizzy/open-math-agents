# Positive integral roots of the monic pencil with fixed splitting field

For every reduced prime progression $a\bmod M$ and every $\epsilon>0$, at least $\gg_{M,\epsilon} X^{2/3-\epsilon}$ distinct positive primes $p\le X$ in that progression have the following property. There are **pairwise coprime positive integers** $X_1,X_2,X_3$ with $X_1^3+X_2^3+X_3^3=3p$. In the original monic pencil, put $r=X_2+X_3$, $v=X_1+X_3$ and $T_0=X_1+X_2+X_3$. The actual polynomial
$$
 h(T)=T^3-6rvT+3rv(r+v)-3p
$$
has the simple integer root $T_0$ and an irreducible quadratic factor with splitting field **exactly** $\mathbb Q(\sqrt{-3})$. This uses the fixed direction $(1,1,-1)$ with every coordinate moving. The same quadratic field, of field discriminant $-3$, works for every output. The polynomial discriminants may have additional square factors. The triples are all odd, and each coordinate can be kept comparable to $p^{1/3}$ with positive absolute comparison constants. Negating gives the corresponding negative targets. The quantifier on primes concerns the displayed subfamily in each progression.

Two examples in the two hard residue classes, giving the coordinate order of the monic pencil, are
$$
 29^3+4109^3+71^3=3\cdot23125416443,\qquad
 37^3+4273^3+67^3=3\cdot26006348611 .
$$

## The fixed quadratic field and the integer root

For derivation use the coordinate order $(x,y,z)$, which will become $(X_1,X_3,X_2)$. Write $F(w)=\sum w_i^3$ and take $V=(1,-1,1)$, so $F(V)=1$. For an integral vector $U$ define $A=\sum U_i^2V_i$ and $b=\sum U_iV_i^2$. If $A=c^2$, consider the two conjugate points $U/2\pm c\sqrt{-3}\,V/2$. The odd part of the cube sum about the midpoint is $s^3+3As/4$, which vanishes at the two indicated parameters. Their common level is $[F(U)-9c^2 b]/8$. The third point of the monic line is therefore
$$
 R=(U-3bV)/2.
$$
An odd $b$ allows the midpoint to be strictly half-integral while $R$ is integral. This matters for odd targets in the original direction: if the midpoint is integral, then the residual integral root has even coordinate sum and its level is even.

A rational ruling on $U_1^2-U_2^2+U_3^2=c^2$ comes from factoring $(U_3-c)(U_3+c)=(U_2-U_1)(U_2+U_1)$. A single ruling line with an integral parameter basis gives
$$
 U=(-122a-123d,\ 124a+123d,\ -44a-3d),\qquad c=3d-38a,\qquad b=-42a-3d .
$$
Its integral root coordinates are simply
$$
 x=2a-57d,\qquad y=57d-a,\qquad z=41a+3d .
$$
The parameter plane has equation $19z=780x+781y$. Writing $R=(x,y,z)$ gives $F(R)=3P(a,d)$ for the primitive cubic
$$
 P(a,d)=22976a^3+4872a^2d+3618ad^2+9d^3.
$$
In coordinates $(X_1,X_2,X_3)=(x,z,y)$, the original monic polynomial satisfies
$$
 h(T_0+s)=s(s^2-3bs+q),\qquad
 q=5052a^2+396ad+27d^2,\qquad
 (3b)^2-4q=-3c^2 .
$$
Whenever $c\ne0$ the residual factor is positive on the real line and has splitting field $\mathbb Q(\sqrt{-3})$. At $(a,d)=(29,1)$ the coordinates $(x,y,z)$ are $(1,28,1192)$ and $c=-1099$. The entire cone $a>0$, $a/57<d<2a/57$ gives positive triples and $c\ne0$; on any closed subcone in its interior each coordinate has size comparable to $P^{1/3}$. The two prime examples use $(a,d)=(100,3)$ and $(104,3)$.

## Local unit classes and pairwise coprimality

There is no rational root of $P(t,1)$. Its reduction modulo 13 has no projective root. This gives irreducibility since the polynomial has degree three and its leading coefficient is nonzero; the full homogeneous cubic is consequently irreducible over $\mathbb Q$. For $P=A t^3+B t^2u+Ctu^2+D u^3$ the three Hessian coefficients $B^2-3AC,BC-9AD,C^2-3BD$ have a fixed integer linear combination equal to $180$. Hence at primes $l>5$ the cubic reduction is nonzero and cannot have a triple projective root. A triple root over an algebraic closure would make the cubic a scalar times a cube of a linear form and would annul all three Hessian coefficients.

For $l\ge11$ and a unit $s\bmod l$, suppose first the three geometric roots are distinct. The projective plane cubic $P(t,u)=s w^3$ is smooth: away from $w=0$ the derivative in $w$ is a unit, and the binary cubic has only simple roots at infinity. The genus-one Weil bound gives at least $l+1-2\sqrt l>3$ rational projective points, of which at most three are at infinity. This supplies a parameter with $P=s$. In the singular case there are exactly a double and a simple root, both rational because each multiplicity occurs once. A projective linear change over $\mathbb F_l$ puts the form into $K V_1^2 V_2$ for some $K\ne0$, again attaining every unit. At any nonzero value and $l\ne3$ Euler's identity supplies a unit partial derivative, so either construction lifts to every prime power. [Weil’s theorem for smooth projective curves over finite fields](https://excerpts.numilog.com/books/9782402625296.pdf)

The determinants of the three pairs of coordinate linear forms are respectively $57=3\cdot19$, $2343=3\cdot11\cdot71$, and $-2340=-2^2 3^2\cdot5\cdot13$. Any common prime divisor of two coordinates on a primitive parameter pair must divide the corresponding determinant. At these primes and at seven use the following finite lists. The cube multiples of their values cover every unit, and no listed direction has two vanishing output coordinates. At two, all three outputs are odd.

| Prime | Parameter pairs $(a,d)$ before scaling |
|---:|:---|
| 2 | $(0,1)$ |
| 3 | $(1,0)$ |
| 5, 11, 71 | $(0,1)$ |
| 7 | $(0,1),(1,1),(1,6)$ |
| 13 | $(0,1),(1,0),(1,1)$ |
| 19 | $(1,0),(1,1),(1,7)$ |

At three fix $a=1$ or $-1$. The polynomial
$$
 (P(a,d)-22976a^3)/3=1624a^2d+1206ad^2+3d^3
$$
reduces to $a^2d$ and has a unit derivative in $d$. Choose $a$ giving the required unit modulo three, then solve for $d$ through the higher digits by Hensel. All three coordinates reduce to $2a\pmod3$ for every $d$, so these lifts preserve pairwise coprimality at three.

## Prime specialization

Use CRT on the parameter pair to impose the indicated good coordinate residues at every determinant prime and to attain the prescribed $P\equiv a\pmod M$. No prime divides all values on this translated parameter lattice. A prime dividing the modulus sees a fixed nonzero value, and at any other prime all pairs are available and the preceding argument supplies a unit. A prime value of the homogeneous cubic forces the parameter pair primitive. Consequently the determinant-prime checks imply pairwise coprimality of all three coordinates.

A unimodular change of the parameters sends the diagonal ray of a Heath-Brown–Moroz box to $(29,1)$, since that vector is primitive. The transformed shrinking box lies inside the positivity cone for large scale. With the fixed residue lattice, the translated prime-values theorem then gives $\gg_{M,\epsilon}X^{2/3-\epsilon}$ distinct primes up to $X$. The binary form and coordinate permutation are the same for all progressions. The argument produces a sufficient condition for an individual input: if its positive quotient $n/3$ is one of these binary values in the cone, the displayed linear formulas recover its integer triple. It does not decide whether a prescribed admissible integer has a suitable parameter. [Heath-Brown and Moroz, Theorem 2](https://ora.ox.ac.uk/objects/uuid%3Af9bbed32-c170-427e-b683-8fd72a426827/files/m98f5c889f0f41496bdbd5f3cfca2b711#page=2)

The exact polynomial identities, negative residual discriminant and real positivity, positivity seed, characteristic-zero no-root proof, Hessian Bézout identity, three-adic reduced polynomial, coordinate determinants, finite residue table, two example levels and their prime cofactors have pinned Lean certificates. The finite-field genus-one bound, Hensel application and translated prime-values theorem enter the infinite claim as external mathematical results. [Lean module](MonicDirectionEisenstein.lean)

## An elementary family with an arbitrary prescribed first coordinate

For **every** positive integer $C$ with $3\nmid C$ there is a fixed arithmetic progression of triples $(C,y_k,z_k)$ with $y_k,z_k$ positive and tending to infinity, the coordinates pairwise coprime, level $n_k\equiv3C^3\pmod9$, and the same original monic pencil splitting field $\mathbb Q(\sqrt{-3})$ after the order $(C,z_k,y_k)$. These levels need not be prime multiples. This statement does not use a prime-values theorem. The restriction on $C$ is necessary for the hard residue classes $n=\pm3\pmod9$ by the list of cubes modulo nine.

The fixed plane alone gives a simpler explicit formula if only positivity is required. Put $a=29C+57k$, $d=C+2k$. The resulting triple is
$$
  (C,\ 28C+57k,\ 1192C+2343k)
$$
for every $k\ge0$. The coefficient determining the residual discriminant is $c=-1099C-2160k\ne0$, and the cube sum is $3C^3$ modulo nine. The following variable ruling also guarantees pairwise coprimality.

Choose an integer $l<-3$ with $l\equiv7\pmod{12}$ and $l\equiv0$ at each prime $q\ge5$ dividing $C$. This is a finite CRT problem. Use the ruling
$$
 U=(u,\ u+6lt,\ lu+3(l^2+1)t),\qquad c=lu+3(l^2-1)t .
$$
The identities $U_1^2-U_2^2+U_3^2=c^2$ and $R=(U-3bV)/2$ yield integral rows $x=X_t t+X_u u$, $y=Y_t t+Y_u u$, $z=Z_t t+Z_u u$ with
$$
\begin{pmatrix}X_t&X_u\\Y_t&Y_u\\Z_t&Z_u\end{pmatrix}=
\begin{pmatrix}
 -9(l+1)^2/2&-(3l+5)/2\\
 3(3l^2+8l+3)/2&(3l+7)/2\\
 -3(l^2+3l+1)&-l-3
\end{pmatrix}.
$$
The row determinants, in the order $xy,xz,yz$, equal
$$
 -3(l+3)/2,\qquad 3(l^2+3l+4)/2,\qquad -3(l+1)(l+2)/2.
$$
Write $j=(l-7)/12$ and $D=18j+13$. Then $X_u=-D$, $X_t=-2(D-1)^2$ and $D$ is odd. The explicit Bézout identity
$$
 \tfrac{D-1}{2}X_t+(-D^2+3D-3)X_u=1
$$
gives one solution $t_0,u_0$ of $x=C$ on multiplication by $C$. All points $(t,u)=(t_0,u_0)+k(-X_u,X_t)$ still have $x=C$. Along this line the increments in $y,z$ are the first and second determinants, both positive since $l<-3$.

At $q\ge5$ dividing $C$, the two determinants involving $x$ are units by $l\equiv0$. The line $x=C\equiv0$ is a line through zero over $\mathbb F_q$, and avoiding its origin gives $y,z$ units. The parameter $k$ covers this line since the first row is primitive. At $q\nmid C$, a common prime of $y,z$ must divide their row determinant: otherwise both vanishing would force $t=u=0$ and hence $C=0$ modulo $q$. For $q\ge5$ dividing this determinant, the two rows for $y,z$ cannot both be zero modulo $q$. Indeed vanishing of both would also annul the two minors involving $x$, and $l=-3$ from the first of those makes $l^2+3l+4=4$ nonzero modulo $q$. A nonzero homogeneous linear form cannot vanish identically on the affine line $x=C\ne0$. Hence at most one class of $k$ must be avoided. At two the rows reduce to $x=u$, $y=z=t$, so take $t$ odd; this is possible since $-X_u$ is odd. At three all rows are $2u$, which is a unit since $x=C$ is. Apply CRT to these finitely many choices of $k$. The coordinates have common nonzero residue $C$ modulo three, giving $n_k\equiv3C^3\pmod9$.

Finally $c=lu+3(l^2-1)t$ is a nonzero homogeneous linear form and cannot vanish identically on $x=C\ne0$ over $\mathbb Q$. Remove its at most one zero. The quadratic factor has discriminant $-3c^2$ by the midpoint construction. Its coefficients are integral because it is the residual factor of a monic integral polynomial at the known integer root. The three row determinants, integral Bézout solution and squared midpoint identity for this variable ruling are also Lean-checked. [General ruling identities](MonicDirectionEisenstein.lean)
