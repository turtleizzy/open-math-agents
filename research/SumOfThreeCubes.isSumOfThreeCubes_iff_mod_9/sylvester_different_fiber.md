# Moving an integral mark to an integral triple on another fiber

Every prime $p\equiv7,8\pmod9$ has infinitely many distinct integers $z$ for which $N=p+z^3$ has an integral triple obtained by replacing the marked coordinate. For $p\equiv8\pmod9$, the marked fiber has rank one and never has two integral companions. These switches give actual integral triples on separately specified fibers. For instance,
$$
 5903=(197/43)^3+(-126/43)^3+18^3=(-6)^3+15^3+14^3,
$$
with marked prime 71, and $4139=(7/2)^3+(1/2)^3+16^3=4^3+11^3+14^3$ with marked prime 43. Both marked fibers are also everywhere locally integral. [Verified identities](SylvesterDifferentFiber.lean) · [Rank, local conditions and the prime-pair obstruction](sylvester_integral_coordinate.md)

## Moving pairs by a Pell unit

Start with four integers $a,b,c,e$ of cube sum $p$, with $d=a+b>0$, $-h=c+e<0$ and $dh$ nonsquare. Write $U=a-b$ and $V=c-e$. The equation is
$$
 4p=d^3-h^3+3dU^2-3hV^2.
$$
If $A^2-dhB^2=1$, the matrix with rows $(A,hB)$ and $(dB,A)$ preserves $dU^2-hV^2$. The positive fundamental unit is greater than one. Squaring it gives $A\equiv1\pmod2$, $B\equiv0\pmod2$, which preserves both parities. More generally, given $M\ge1$, raise the matrix to its order in $\mathrm{GL}_2(\mathbb Z/2M\mathbb Z)$ to preserve all four coordinates modulo $M$. After each such step put $z=(h+V)/2$, and get the integer triple $((d+U)/2,(d-U)/2,z-h)$ for $N=p+z^3$. For a nonzero initial difference vector, its projection to the expanding eigenspace is nonzero because the eigenslopes $\pm\sqrt{d/h}$ are irrational. Hence $|V|$ is unbounded along these powers and the output marks include infinitely many distinct integers. This is the classical four-cube Pell recurrence, applied to explicit marked prime fibers. [1936 proceedings, *Note on the four integer cube problem*](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1936.2/ICM1936.2.ocr.pdf#page=28)

For $p=18t+7$ with $t\ge1$, take the coordinates $(t+2,8t-2,6t-1,-9t+2)$. Here $d=9t$, $h=3t-1$. The coprime positive integers $t$ and $3t-1$ cannot have square product, since $3t-1\equiv2\pmod3$ cannot itself be a square. For $p=7$, the seed $(-8,-1,2,8)$ has pair sums $-9$ and $10$.

For $p=18u-1$ the four coordinates are $(2u-14,23-2u,26-3u,3u-30)$. If $u\ge17$, choose the second and fourth for the positive pair, giving $d=u-7$, $h=u-12=d-5$. The product $(u-7)(u-12)$ lies strictly between $(u-10)^2$ and $(u-9)^2$. For all primes in this class, including the smaller ones, one can instead pair the first and fourth against the second and third. The negative product of these pair sums is $m(m+5)$ with $m=5u-49$. A nonpositive product forces $u=9$, giving composite 161. A square positive product would force $(2m+5)^2-4v^2=25$, whence $|2m+5|\in\{5,13\}$ by factoring 25. Of the resulting $m\in\{0,-5,4,-9\}$ only $-9$ is $1\pmod5$, giving $u=8$ and composite 143. The two differences in this pairing are $16-u$ and $u-3$, never simultaneously zero. Swapping the two pairs arranges their signs. All statements here use the primality of $p$ only to discard the indicated exceptions and to apply the rank theorem. [Four-cube polynomial identities](https://swc-math.github.io/aws/2006/06CohenExtract.pdf#page=44)

## A finite test for a prescribed target

For any marked $N=p+z^3$ and proposed pair sums $d,-h$, the switch exists exactly when there is an integer $v\equiv d\pmod2$ satisfying
$$
 3dv^2=4p-d^3+h^3+3h(2z-h)^2.
$$
This tests for all integral points of the marked value on this plane, including Pell orbits other than the seed orbit.

On the first plane $p=18t+7$, $d=9t$, $h=3t-1$, integral coordinates force $t\mid(z+2)(z-1)$. Indeed substitute $b=9t-a$ into $a^3+b^3+(z-3t+1)^3=18t+7+z^3$, divide by three and reduce modulo $t$. Factoring $(z^3+8)(z^3-1)$ gives
$$ t\mid (N+1)(N-8).$$

On the second plane $p=18d+125$, $h=d-5$, replace $b$ by $d-a$ and perform the same calculation. It gives $d\mid5z(z+5)$, and factoring $z^3(z^3+125)$ gives
$$ d\mid 5N(N-125).$$

For every prescribed noncube $N$, both right-hand sides are nonzero. Enumerate their positive divisors $t,d$, respectively. Check that $N-(18t+7)$ or $N-(18d+125)$ is an integer cube, and then apply the parity and square test. Each success gives the exact triple. Primality can be imposed if a rank-one prime mark is required. The finite divisor test and its iff for each plane are kernel-checked. It applies to the two specified planes. Other fibers may give further representations.

These planes switch only marks with $p\ll1+|z|$ for noncube $N$ and positive $t,d$. In the first case, $|z|\le t$ would bound the numerator of the square test by $72t+28-477t^3<0$. In the second,
$$ v^2-(d-2z-10)^2=24-20z(z+5)/d. $$
If $d\ge100(|z|+1)$, the right side is strictly smaller in absolute value than the distance to any other square about $(d-2z-10)^2$; indeed $|d-2z-10|\ge d/2$ and $|z(z+5)|\le3(|z|+1)^2$. Equality of the two squares would force $18d=15z(z+5)$ and $N=(z+5)^3$. In particular these switches cannot consume the large-prime marks $p\asymp |z|^3$ guaranteed by the mean-value theorem at a typical large target. Getting an integral triple there requires a different choice of plane or a different mechanism. For the sources with an individually prescribed prime, varying $z$ along the Pell orbit is what makes the unconditional switch possible.
