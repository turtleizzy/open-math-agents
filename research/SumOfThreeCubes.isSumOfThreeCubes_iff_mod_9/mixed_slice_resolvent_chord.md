# A companion for a prescribed mixed point

Suppose that a given rational point \(P=(x,y,m)\) has cube sum \(n\), where \(n,m\) are integers and \(mD\ne0\) for \(D=n-m^3\). Put \(d=x^2-xy+y^2\). Factor
\[
 f(W)=W^3-3dW-D.
\]
When \(d\) is integral and the cubic has a rational root, all three roots \(r,s,w\) are integers. In fact its discriminant is \([9d(x-y)]^2\), so the other roots are rational too, including in the repeated-root case. Their sum is zero, their product is \(D\), and their pairwise-product sum is \(-3d\). Conversely any three such integral roots produce a mixed point, up to interchange of its first two coordinates. The norm \(d\) is automatically integral if all primes of the reduced denominator \(l\) are prime to the sum of the first two cleared numerators \(I,J\). Indeed, \(l^3D=(I+J)(I^2-IJ+J^2)\).

Choose one root \(r\), put \(e=rd-m^3\), and discard \(e=0\). The companion is computed directly from the supplied point and the chosen root:
\[
 Q=\frac{1}{e}\big(r(dy+m^3),\ r(dx+m^3),\ -m(rd+n)\big).
\]
The norm and sum determine the original pair up to interchange, since \(x+y=D/d\) and \(3xy=(x+y)^2-d\). Choose the order of \(s,w\) so that \(9d(x-y)=-(r-s)(r-w)(s-w)\). The three roots agree modulo three, as \(f(W)\equiv(W-D)^3\pmod3\). Set \(j=w\), \(h=(s-w)/3\), so \(s=j+3h,\ r=-2j-3h\). Then
\[
 d=j^2+3jh+3h^2,\quad
 dx=-j^3-6j^2h-9jh^2-3h^3,\quad dy=-j^3-3j^2h+3h^3 .
\]
The displayed \(d,e\) are therefore clearing denominators. The identity \(e=rd-m^3\) makes them coprime when \(d,m\) are coprime. Interchanging the supplied pair interchanges the first two coordinates in all the subsequent points.

The line from \(P\) to \(Q\) contains
\[
 R=\big(-s+3r(h/m)^3,\ -w-3r(h/m)^3,\ m-3r(h/m)^2\big).
\]
All three points have cube sum \(n\). Degenerate roots, coincident points and lines with vanishing cubic direction are easily tested directly. In particular, on a noncube level three distinct collinear affine rational points give an ordinary third intersection. A rational line contained in the surface would have a direction proportional to a permutation of \((1,-1,0)\) by Fermat's theorem for exponent three, and the quadratic coefficient would force the sum of the two varying coordinates to vanish. This would make \(n\) a cube. [Lean identities for all three points and the isogeny](MixedResolventChord.lean) · [Recovery from the norm and the three roots](MixedSliceHallDescent.lean)

Writing \(b=|m|/\gcd(m,h)\), the exact common denominator of \(R\) is
\[
 \frac{b^3}{\gcd(b^3,3r)}.
\]
The cubic correction in either of the first coordinates has exactly this denominator, since the numerator of \(h/m\) in lowest terms is prime to \(b\). The denominator of the quadratic correction divides the same number. For \(m=\pm1\) every split integral root triple therefore yields an integral output.

The test also runs when only \((n,m)\) is supplied. Enumerate the signed divisors \(r\) of \(D\), solve \(s^2+rs+D/r=0\) for integer roots \(s,w\), and check \(3\mid r^2-sw\), \(b^3\mid3r\), and the two reduced input denominators. This finite computation constructs both marks before intersecting their line. For example, giving it \((-285,1)\) and the first mark \((37/49,-323/49,1)\) gives the following three choices, each with an integral output.

| Chosen root | Other mark | Integral third intersection |
|---|---|---|
| \(2\) | \((-644,76,187)/97\) | \((3061,-3059,-383)\) |
| \(11\) | \((-1771,209,-127)/269\) | \((-4112,4123,-824)\) |
| \(-13\) | \((-2093,247,-461)/319\) | \((1051,-1064,352)\) |

There is no integral pair at the original coordinate \(m=1\). Indeed \(11\mid D=-286\), integral companions would require \(11\mid x+y\), and \(11^3>4|D|\ge |x+y|^3\). The inert-prime test comes from the level-114 handoff. Cubing is injective modulo 11, and the size bound follows from \(4D=(x+y)((x+y)^2+3(x-y)^2)\). The program checks each new intersection by computing the third parameter on the rational line. [Executable search](mixed_slice_chord.py)

## The isogeny and the lattice at a fixed level

Over the rationals the split-resolvent condition is exactly an isogeny image. The curve \(r+s+w=0,\ rsw=D\) is birational to \(Y^2+DY=X^3\) via \(X=-sw,\ Y=s^2w\), with inverse \(s=-Y/X,\ w=(Y+D)/X\). Complete the square via \(u=4X,\ v=8Y+4D\). The degree-three map from \(v^2=u^3+16D^2\) to \(V^2=U^3-432D^2\) is
\[
 U=(u^3+64D^2)/u^2,\qquad V=v(u^3-128D^2)/u^3.
\]
Its degree is three by comparing the two degree-two coordinate projections. It sends the point at infinity and the two points \((0,\pm4D)\) to infinity. A nonconstant morphism of elliptic curves preserving the origin is an isogeny, so these three points give its rational kernel. Substitution gives \(U=12d,\ V=4(r-s)(r-w)(s-w)\). The inverse Fermat coordinate map gives \(x=(36D-V)/(6U),\ y=(36D+V)/(6U)\). Conversely, rational split roots produce such a point by these formulas. Rational isogeny membership alone imposes no integral-root or final denominator condition. [Kernel-checked equations and coordinate substitution](MixedResolventChord.lean)

For a nonsplit cubic, the three conjugate companions lie on the single rational line through $(0,0,n/m^2)$ and $(y+m^3/d,x+m^3/d,-m)$ because every coordinate is fractional linear in the root with the same denominator. On the smooth plane cubic $m^2z+d(x+y)=n$, with its rational flex at infinity as origin, their sum is zero. The group trace of the three residual points is therefore $-3P$. This same-plane trace supplies no new independent rational input; an off-plane conversion for these classes remains open.

At a **cubefree** hard level \(n\equiv\pm3\pmod9\), the precise integral-output condition reduces to \(m\mid h\). If \(3\mid m\), then \(3\mid D\) and all three roots are divisible by three, giving \(27\mid n\), impossible. For any prime \(p\mid m\) that also divides \(r\), we have \(v_p(r)\le v_p(D)=v_p(n)\le2\) since \(p^3\mid m^3\). Thus \(b^3\mid3r\) forces \(b=1\). In this case write \(h=mk\). The level equation becomes
\[
 r^3-9 k^2 r m^2+4m^3=4n,\qquad r\equiv mk\pmod2 .
\]
Conversely this equation and parity recover \(w=(-r-3mk)/2,\ s=(-r+3mk)/2\) and yield the integral endpoint. Here \(d=(r^2+3m^2k^2)/4\) is integral by parity. On this primitive locus the coprimality of the two clearing denominators is automatic. If a prime divides both $m$ and $d$, then $d=j^2+3jmk+3m^2k^2$ implies it divides $j$ and hence all three roots; its cube would divide $n$. The second clearing denominator is nonzero. Otherwise $rd=m^3$ gives $(r/m)^3+3k^2(r/m)=4$. A rational root is a positive integer dividing four, leaving only $r=m$ and $k=\pm1$, which yield $n=-m^3$. Consequently the construction either has an integral input already, or it produces two distinct rational inputs with coprime denominators whose ordinary third point is integral. Thus the missing existence problem is a specific family of integral Thue equations. The height and finiteness argument for this family is separate. [Fixed-target height argument](mixed_resolvent_thue_finiteness.md)

## How often the test succeeds

For \(a,m,t\in\mathbb Z\) take \(r=2a,\ s=-a+3mt,\ w=-a-3mt\). Then
\[
 n=m^3+2a^3-18am^2t^2,\qquad
 R=(a-3mt+48at^3,\ a+3mt-48at^3,\ m-24at^2).
\]
If \(a,m\) are coprime, the two clearing denominators \(a^2+3m^2t^2\) and \(2a(a^2+3m^2t^2)-m^3\) are coprime. At \(t=1,\ m=a+3v\), the resulting binary cubic \(F(a,v)\) takes the squarefree value \(-15\) at \((1,0)\). Its discriminant is nonzero since before the invertible rational substitution the polynomial in \(m/a\) is \(X^3-18X^2+2\), Eisenstein at two. Stewart and Xiao's theorem on squarefree values of binary cubics gives \(\gg N^{2/3}\) **distinct squarefree original levels** of absolute value at most \(N\). They are all divisible by three and hence lie in the two hard classes, in equal counts by negation. Squarefreeness forces \(a,m\) coprime and \(3\nmid a\). For this subfamily the integral output belongs to the fixed plane \(25x+23y+6z=0\). [Stewart and Xiao, Theorem 1.1](https://doi.org/10.4171/rmi/1213)

Both reduced input denominators tend to infinity as the squarefree levels above tend to infinity. Writing \(d=a^2+3m^2\), the mixed sum is \(-6a+8a^3/d\) and \(\gcd(a,d)=1\). For the second denominator \(e=2ad-m^3\), the third numerator after subtracting \(2me\) becomes \(m(m^3-8a^3)\). A polynomial Bézout combination of this last number and \(e\) equals \(756a^6\), and \(a,e\) are coprime. Thus the reduced common denominator is at least \(|e|/756\). For bounded nonzero \(e\) the irreducible cubic Thue equation \(2a^3+6am^2-m^3=e\) has only finitely many integer solutions, and its zero level has no nonzero rational pair. [Lean denominator identities and Bézout certificate](MixedSliceHallDescent.lean)

A second subfamily gives \(\gg\sqrt N\) squarefree levels at which the entire starting integral-coordinate slice lacks an integral pair. Put \(a=m=1,\ t=v\), so that \(n=3-18v^2,\ D=2(1-3v)(1+3v)\). In \(Y<v\le2Y\), count parameters for which a prime \(Y^{3/4}<p<Y^{9/10},\ p\equiv2\pmod3\) divides \(3v-1\). There is at most one such prime once \(Y\) is large. For any fixed finite union of residue classes of density \(\delta\), the Chinese remainder theorem gives
\[
 (\delta Y/2)\log((9/10)/(3/4))+o(Y)
\]
such parameters, by Mertens' theorem in progressions, with total rounding error \(O_{\delta,M}(Y^{9/10})\) for fixed modulus \(M\). Use the classes that avoid all prime squares through a fixed \(K\) in \(3-18v^2\). Their densities are uniformly bounded below by a positive constant. At two and three no square divides this polynomial, while for primes \(l>3\) it has at most two simple roots modulo \(l^2\). Larger square factors cost \(O(Y/K+\pi(CY))\) because there are at most two roots per prime and any possible \(l\ll Y\). Choose \(K\) large then let \(Y\) grow. Each surviving \(p\) exceeds \((4|D|)^{1/3}\) for large \(Y\), excluding every integral pair at \(z=1\). The two input denominators grow because their clearing denominators are \(3v^2+1,\ 6v^2+1\), the mixed pair sum equals \(-6+8/(3v^2+1)\), and the companion's third coordinate equals \(2-7/(6v^2+1)\). [Mertens in progressions](https://arxiv.org/abs/0906.2132) · [Lean denominator formulas](MixedSliceHallDescent.lean)

## A prescribed level outside both displayed counting families

At $n=183$, start with $(361/61,-179/61,1)$. The roots $(-1,14,-13)$ give the companion $(-89/31,181/31,61/31)$ and ordinary third point $(-2201,2200,244)$. The slice $x^3+y^3=182$ has no integral point. Its positive pair sum must divide 182 and have cube at most 728, leaving $1,2,7$. For none of these $d_0$ is $(728/d_0-d_0^2)/3$ an integer square. The preceding $t=1$ binary cubic cannot represent 183 because $X^3-18X^2+2$ has no root modulo 61 and $61$ divides 183 exactly once. The positive levels $3-18v^2$ and their negatives contribute no level greater than 3 congruent to 3 modulo 9. [Kernel-checked example and mod-61 table](MixedResolventChord.lean)

The same test succeeds at every $n=3+9v(v-1)$, with $m=1$ and roots $(-1,3v-1,2-3v)$. It can be recognized directly by checking that $4n-3$ is the square of three times an odd integer. Restrict $v$ to $5$ modulo $61^2$ to obtain the same obstruction to the $t=1$ plane at every specialization. The polynomial on this progression has squarefree value 183 at the base point and nonzero discriminant. Its squarefree values therefore have positive density among its integer parameters. In the inert-prime argument above replace $D$ by $(3v-1)(3v-2)$, which is again $O(Y^2)$ on the dyadic interval. The fixed progression has positive density, and the product for its admissible squarefree classes has a positive lower bound by the simple-root bound and the squarefree seed. Thus $\gg\sqrt N$ of these original hard squarefree levels also exclude every integral point on the starting slice. To see that both inputs genuinely have growing denominators, take $g=2v-1$, so the root gap is $3g$ and $d=(1+3g^2)/4$. Then $d(x+y)=D=3d-1$ and the companion third coordinate is $2-2/(d+1)$, since $r=-1$ and $n=3d$. The reduced input denominators are at least $d$ and $(d+1)/2$.

The density and analytic counting assertions use classical results outside Lean. The tests do not yet establish that every admissible target has a successful integral root triple.
