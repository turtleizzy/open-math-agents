# Three disjoint representations from a split cubic

The [Lean certificate](Dec26GCRotate.lean) verifies the integral transfer, the simultaneous identities and the ordering of nine coordinates. The local and counting arguments below are paper proofs.

## Main conclusions

* For every $n\equiv\pm3\pmod9$ there are infinitely many **positive prime** parameters $t$ such that the binary cubic equation
  $$
                 d^3-9dc^2t^2+4c^3=4n,\qquad d\equiv ct\pmod2       \tag{1}
  $$
  has a solution at all places, integral at every finite prime. Parity is required at two. The splitting fields of $T^3-9t^2T+4$ can be taken linearly disjoint as a family, each with group $S_3$. An integral solution for just one parameter, prime or otherwise, suffices to represent the given $n$ by three cubes.
* Let $n$ be odd, $n\equiv3\pmod9$, $n-1\not\equiv\pm3\pmod7$. For any prescribed modulus $M\ge1$ there are
  $$
                    \gg_{n,M} X^{2/3}
  $$
  distinct **positive squarefree** integers $q\le X$, coprime to $n$ and congruent to one modulo $M$, such that $nq$ has three representations by signed integer cubes with **all nine coordinates distinct**. Negating gives the corresponding result for $n\equiv-3\pmod9$ with $-n-1\not\equiv\pm3\pmod7$. In particular taking $n=3$ gives the stated order of magnitude of distinct squarefree levels in those progressions.
* The second construction with the positive sign has precisely the stated restrictions for approximation to a fixed $n$ modulo every integer. It requires a moving multiplier and does not establish $q=1$ for an arbitrary prescribed target.

## The transfer

Write $d=a+b$ and $a-b=3ct$. Then
$$
 \begin{aligned}
 x&=b+3dt^3,& y&=a-3dt^3,&z&=c-3dt^2,\\
 x^3+y^3+z^3&=c^3+ab(a+b)=\tfrac14(d^3-9dc^2t^2+4c^3).
 \end{aligned}
$$
Indeed the difference between the cube sum and $c^3+ab(a+b)$ without the condition factors as
$$
            d(a-b-3ct)(a-b+3ct-9dt^3).
$$
For (1) simply use $a=(d+3ct)/2$, $b=(d-3ct)/2$. The construction uses an integral preimage under a degree-three map on the plane with pair sum $d$. The arithmetic of the preimage can be more restrictive than that of the final triple.

To obtain three representations put $c=1$ and $a=1+3u$, $b=1+3v$. Rotate the entries of $(a,b,-a-b)$, using the first two entries as the new $a,b$ each time. The parameter $t$ takes the three values
$$
                        u-v,\quad 1+u+2v,\quad -1-2u-v .
$$
Each pair gives the same level $f(a,b)=1+ab(a+b)$, which is odd and congruent to three modulo nine. For instance $a=1,b=4$ give the representations $(-11,16,-14)$, $(-101,97,49)$ and $(-86,85,28)$ of 21. Number the rotations by $0,1,2$. For
$$
              u=100+p+100r,\qquad v=2u+r,\qquad p,r\in\mathbb Z_{\ge0},
$$
the ordering certified in Lean is
$$
             y_2<x_1<x_0<z_0<z_1<z_2<y_0<y_1<x_2 .
$$
For negative levels one may negate all nine coordinates. To obtain the positive multiplier for a negative $n\equiv3\pmod9$, it is useful also to have parameters giving **negative** $f$ with the original residue $3\bmod9$. Take $u$ large negative and $v/u$ in a sufficiently short interval about $2$. All nine coordinates again differ. Indeed the top homogeneous pieces of $x_i,y_i$ have degree four and are opposite pairs $\pm3d_i t_i^3$ using the homogeneous parts of $d_i,t_i$. The three top pieces of $z_i$ have degree three and equal $-3d_i t_i^2$. At $a:b=1:2$ the three values $d_i(3t_i)^3$ before scaling are $-3,-125,128$, and the three $d_i(3t_i)^2$ are $3,-25,-32$. These nonzero strict separations persist on a sufficiently small cone of either sign.

## Simultaneous local solubility of (1)

Write $F_t(d,c)=d^3-9dc^2 t^2+4c^3$. Its discriminant is $108(27t^6-4)$. For integral $t$ it is irreducible over $\mathbb Q$. A rational root of $T^3-9t^2T+4$ would be $h=\pm1,\pm2,\pm4$, but $h^2+4/h$ is never nine times an integral square.

At three, write $n=3k$, $3\nmid k$, and take $c=\pm1$ congruent to $k$ modulo three and $d=-c+3s$. The polynomial $(F_t(d,c)-4n)/9$ in $s$ is integral and reduces to an affine linear polynomial of unit slope. Hensel gives an integral solution for every $t$.

At two take $t$ odd. For odd $n$ take $d$ initially equal to $ct$ modulo two. One direct choice uses $d=c$ for odd $t$: the coefficient $(5-9t^2)/4$ is a two-adic unit, so solve $c^3=4n/(5-9t^2)$. For $n\equiv2\pmod4$ take $c=0,d=2a$, $a^3=n/2$. For $4\mid n$ take $c=2,d=2a$. The equation becomes $a^3-9at^2+4=n/2$, with a simple root at zero modulo two.

At seven take $t\equiv1\pmod7$. The pairs $(d,c)=(0,0)$ aside, the values of $d^3-2dc^2+4c^3$ cover every residue. For the zero residue use $(5,1)$ with nonzero $d$ derivative, and for nonzero residues the gradient is nonzero by homogeneity. For example the pairs with $c=1$ give $0,1,3,4,5$, and $c=0$ gives $\pm1$. Negation gives the missing values.

At a prime $p\ge5$, $p\ne7$, prime to $n$, every $t$ works. For $p\equiv2\pmod3$ take $c=0$. Otherwise $p\ge13$ and if $p$ misses the discriminant, the smooth cubic $F_t(d,c)=4nW^3$ over $\mathbb F_p$ has at least $p+1-2\sqrt p>3$ points by Hasse's bound, with at most three at infinity. At a discriminant prime $F_t$ has a double and a simple linear factor over $\mathbb F_p$, since a triple root is impossible. Prescribing the two independent linear forms makes the nonzero target attainable. In each case affine solutions have nonzero gradient.

At each $p\mid n$, $p\ge5$, $p\ne7$, choose a **unit** value of $t$ modulo $p$ for which $T^3-9t^2T+4$ has a simple root. It suffices to find any root since a double root leaves a simple rational one. For this choose a point on $y^2=u^3+16$ with $uy\ne0$. At $p\ge13$ Hasse's lower bound exceeds six and at most six points are excluded. At $p=5,11$ the cardinality is $p+1$ by bijectivity of cubing, with only four excluded points. Take $t=y/(3u)$, $T=4/u$. This gives the required root and a lift with $c=1$ using the simple root.

The real condition is immediate. Combine the congruences by CRT. To impose disjointness, given the compositum of previously selected splitting fields, choose a prime $p>3$ away from the congruence moduli and unramified in the compositum, dividing a value of $27t^6-4$. Such primes exist by Schur's elementary theorem, or directly by taking $t=4L$ with $L$ divisible by every prime to be avoided and considering $27\cdot4^5 L^6-1$. The root is nonzero and simple, so one may prescribe $t$ modulo $p^2$ with $v_p(27t^6-4)=1$. Dirichlet's theorem now gives a positive prime in the resulting reduced progression. Its discriminant is nonsquare, so the group is $S_3$ and its quadratic subfield ramifies at $p$. Every nontrivial Galois subextension contains that quadratic field. Thus the new splitting field has trivial intersection with the old compositum. Induction proves the claim.

## The local conditions for three rotations

For $f(a,b)=1+ab(a+b)$ with $a,b\equiv1\pmod3$, the residue restrictions at two and three were proved above. At seven the values of $ab(a+b)$ are precisely $0,\pm1,\pm2$. Conversely these restrictions suffice for approximation modulo every modulus.

* At two take $a=1$, $b$ initially zero, and use the unit $b$ derivative.
* At three take $a=b=1+3s$. Then $(1+2a^3-n)/9$ is integral in $s$ and is affine linear of unit slope modulo three.
* At all $p\ge5$ for $n\equiv1\pmod p$ take $(a,b)=(1,0)$, a simple solution. For $n\not\equiv1\pmod p$ and $p\equiv2\pmod3$ put $a=b$ and extract a cube root. At seven use the listed residues. At the remaining primes $p\ge13$ the cubic $ab(a+b)=(n-1)W^3$ is smooth with three points at infinity. Hasse gives an affine point. Nonzero target implies affine smoothness by homogeneity.

Hensel and CRT prove the simultaneous assertion.

## Squarefree multipliers

Take $M$ enlarged by $6|n|$ so that the congruence $f(a,b)\equiv n\pmod{|n|M}$ ensures $q=f(a,b)/n$ is integral, coprime to $n$, and a unit at all primes of the enlarged $M$. Use one fixed pair of classes modulo $|n|M$ from the local calculation. Take $a,b$ in a fixed small rectangle dilated by $Y$, centered at $(1,2)$ or $(-1,-2)$ according to the sign of $n$, staying inside a cone where all nine coordinates differ. Then $q\asymp_n Y^3>0$. For a threshold $B$ also exclude $p^2\mid f$ for $p\le B$ not dividing $nM$. The number of pairs left is $\gg_{n,M}Y^2$ as $Y$ grows with $B$ fixed, with a lower-bound constant independent of $B$. Indeed each additional CRT factor has density $1-O(p^{-2})$ and is positive. For $p\ge5$ the equation $ab(a+b)=-1$ has at most $2p$ solutions modulo $p$ and they are smooth by homogeneity. Each gives $p$ lifts modulo $p^2$. Pairs with $a=0$ are always permitted.

Here are details ensuring that larger prime squares cost $O(Y^2/B)+o(Y^2)$. Restrict to $B\ge5$. When $p\nmid a$ the quadratic $f(a,b)$ in $b$ has discriminant $a(a^3-4)$. If it does not vanish modulo $p$, at most two classes modulo $p^2$ are possible for $b$. In case of vanishing, a solution requires $a^3\equiv4\pmod{p^2}$, with at most three classes of $a$ and one class of $b$ modulo $p$ for each. If $p\mid a$ there is no solution. Thus the pair count per prime is
$$
       \ll Y(Y/p^2+1)+(Y/p^2+1)(Y/p+1)\ll Y^2/p^2+Y .
$$
Summing to $Y\sqrt{\log Y}$ gives the stated bound by the elementary prime counting upper bound.

In a dyadic interval $P<p\le2P$ above this cutoff and with $P\le Y^{5/4}$ write $|f(a,b)|=p^2 k$ with $k\le K=CY^3/P^2$. For each $a,k$ we must have $kp^2\equiv\pm1\pmod{|a|}$ with the indicated fixed sign. Counting all integers instead of primes in the candidate classes costs $O(P/Y)$ per root class, and then the quadratic determines at most two $b$. We use
$$
 \sum_{1\le k\le K}\#\{z\bmod m:kz^2\equiv\pm1\pmod m\}
       \ll K+\tau(m)\sqrt m\log(2m).
$$
Indeed the two-part gives at most four roots. If $(k,m)=1$, the odd part gives the product of $1+(\frac{\pm k}{l})$ for odd primes $l\mid m$, by simple lifting. This product is still an upper bound when $(k,m)>1$. Expanding and applying the Pólya–Vinogradov bound for each nonprincipal quadratic character gives the inequality. Equivalently each such character has odd squarefree conductor $d\mid m$, and completing the interval gives the bound $O(\sqrt d\log(2d))$ by the quadratic Gauss sum and the harmonic series. Summing over $|a|\asymp Y$ costs
$$
                 \ll P(K+\sqrt Y\log^2 Y).
$$
Summation over the dyadic intervals gives $o(Y^2)$. For $p>Y^{5/4}$, the number of $(p,k)$ is $O(Y^{7/4})$ by summing $CY^3/p^2$. Each allows at most $Y^{o(1)}$ pairs since $a\mid\pm p^2k-1$ and each $a$ gives at most two $b$.

Consequently $\gg Y^2$ pairs survive by taking $B$ large and then $Y$ sufficiently large. To count distinct values, a multiplicity is bounded by $2\tau(|ab(a+b)|)$. Summing this over pairs costs $O(Y^2\log^7 Y)$, by submultiplicativity, Hölder applied to the three factors, and $\tau(m)^3\le d_8(m)$ with $\sum_{m\le T}d_8(m)\ll T\log^7(2T)$. Here $d_8$ counts ordered factorizations into eight positive factors. The inequality follows prime-power by prime-power and the mean bound by summing the first seven factors harmonically. Cauchy–Schwarz now leaves $\gg Y^2/\log^7 Y$ distinct values. One can remove the logarithm by [Stewart and Xiao, Lemma 2.6 and (2.41)](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/ontherepresentationofkfreeintegersbybinaryforms.pdf). Apply their estimate to the homogeneous split cubic $ab(a+b)$ of nonzero discriminant. Among its values of size $O(Y^3)$, the number represented in more than one rational automorphism orbit is $O_\epsilon(Y^{5/3+\epsilon})$. By the divisor bound above these account for $o(Y^2)$ pairs. The automorphism group is finite since it permutes three distinct roots and has finite scalar kernel. Thus $\gg Y^2$ distinct values survive. Taking $Y$ a sufficiently small fixed multiple of $X^{1/3}$ proves the claim.

The first theorem gives local solutions for fixed targets on a restricted family. The second gives actual integer solutions on moving levels. Neither argument forces an integral solution of (1) at a specified $n$.
