# Removing every prime by actual divisions on one Fermat curve

Let \(R\ge1\) be arbitrary. Fix a reduced residue class \(r\bmod 3^u\), \(u\ge1\). For some \(C>0\) there are
\[
          \gg_{R,r,u} X^{2/3}/(\log X)^C
\]
distinct primes \(p\le X,\ p\equiv r\bmod 3^u\) with the following properties at \(n=3p\).

* There is one positive integer \(z\) and a positive integral pair \(P\) on \(x^3+y^3=n-z^3\). The point \(P\) has infinite order.
* For **every** divisor \(d\) of \(R\) satisfying \(2\mid d\Rightarrow 3\mid d\), there is a positive pair \(P_d\) on this same curve, each coordinate of exact reduced denominator \(d\). We have \(P_1=P\).
* If \(d\mid e\) among the indicated divisors, \(P_e\) is a positive integer multiple of \(P_d\) in the group law with origin \((1:-1:0)\). Moving back to \(P_d\) divides the given point and deletes precisely the desired denominator factors. All coordinates of all triples can be kept within fixed positive multiples of \(p^{1/3}\).

In particular **every odd \(R\)** supports all orders of prime removal down to one. For **every \(R\) divisible by three**, one can delete its prime factors one at a time down to one in any order that finishes the twos before deleting the last three. A separate construction with two starting points [realizes all divisors, even for \(R\equiv2,4\bmod 6\)](Dec26Endpoint63Progressions.md).

These are unconditional paper proofs. The [index arithmetic](Dec26Endpoint63Indices.lean), [local group calculations](Dec26Endpoint63Local.lean) and [explicit family for six](Dec26Endpoint63Six.lean) have Lean certificates. The elliptic formal groups, approximation and prime-value theorem are used on paper. These results select the prime \(p\) along with the points. No claim about a prescribed individual \(p\) follows.

## Controlling one point at finitely many places

Write \(E_c:x^3+y^3=c\) with \(c\ne0\). The map to \(E'_c:Y(Y+c)=X^3\) with
\[
                    X=-xy,\qquad Y=-x^3
\]
is a homomorphism. It extends to the smooth projective curves, sends the origin to the origin and maps all three boundary points to that origin. For \(c\) integral at \(q\), the poles of either affine coordinate have the same order, since \(x^3+y^3=c\). A pole of depth \(h>0\) is equivalent to the image being in the formal group of \(E'_c\) at depth exactly \(h\), since \(v_q(X)=-2h\). On this integral model multiplication by \(m\ne0\) increases positive depth by \(v_q(m)\). At an odd prime this follows from the formal logarithm. At two the series for doubling starts \(2t+O(t^3)\) because \(a_1=0\), so even depth one increases by exactly one. Multiplication by a local unit preserves depth by the linear coefficient. [Isogeny](https://people.math.harvard.edu/~elkies/euler_14t.pdf#page=7) · [Formal groups, Chapters IV and VII](https://www.math.brown.edu/johsilve/AECHome.html) · [Fermat denominators](https://arxiv.org/pdf/1003.2131#page=5)

First choose the following open conditions on a rational pair \(P^*=(x,y)\), whose residual \(c=x^3+y^3\) is allowed to vary.

* At two and each \(q\ge5\) dividing \(R\), require \(c\) a unit and both coordinates of pole depth one. Take \(x=1/q,\ y=\sqrt[3]{q^3-1}/q\) locally. The unit root lifting \(-1\) exists by Hensel.
* At three require \(c\equiv2\bmod 9\), with \(P^*\) locally equal to a point of order two plus a point whose image has formal depth one. For \(c=2\) start with \(T=(1,1)\) and \(V=(1/3,\sqrt[3]{53}/3)\), and put \(P^*=T+V\). The unit 53 is \(-1\bmod9\), hence a cube in \(\mathbb Z_3\). The image of \(T\) is the finite point \((-1,-1)\) of order two, outside the formal group. These conditions persist near the chosen pair, identifying nearby curves by scaling by a local cube root of \(c/2\) close to one. The cube map is open near one in \(\mathbb Q_3^\times\).
* Over the reals choose \(c>0\) and \(P^*\) close enough to the positive order-two point that \([m]P^*\) is positive for every odd divisor \(m\) of \(R\). Only finitely many open conditions occur, and each odd multiple fixes the order-two point.

Rational approximation in two independent coordinates gives one pair meeting all these conditions. Its image at two has positive formal depth, so no nonzero multiple is zero. At three odd multiples are integral since a nonzero order-two coset remains outside the formal subgroup. Every even multiple of index \(k\) has denominator exponent \(1+v_3(k)\) at three.

## Choosing nested indices with positive coordinates

Write \(d=2^i3^j m\), \((m,6)=1\), so \(j=0\) implies \(i=0\). Use the indices
\[
 k(d)=
 \begin{cases}
 m&j=0,\\
 2^{i+1}3^{j-1}m\,\Lambda_i&j>0 .
 \end{cases}
\]
The positive integers \(\Lambda_i\) will be prime to \(6R\), with \(\Lambda_i\mid\Lambda_{i+1}\). It follows that \(k(d)\mid k(e)\) whenever \(d\mid e\) in this list, including transitions out of the first row.

The real curve is connected. Its affine graph \(y=\sqrt[3]{c-x^3}\) acquires just one point at infinity. The compact smooth real group is therefore a circle, and every arithmetic progression of multiples of a nontorsion point is dense. Choose an open neighborhood of the positive order-two point on which all odd multiples with index dividing \(R\) are positive. Start with \(\Lambda_{-1}=1\). For each \(i\ge0\) in order choose \(\Lambda_i=\Lambda_{i-1}(1+6Rs)\) for a positive integer \(s\) so that
\[
                      [2^{i+1}\Lambda_i]P^*
\]
belongs to this neighborhood. All the \(k(d)\)-multiples are now positive, since \(3^{j-1}m\) is odd and divides \(R\).

## The exact denominator calculation

Scale the coordinates of every selected multiple by one positive integer \(L\). Require \(v_2(L)=2\), \(v_q(L)=1\) for \(q\ge5\) dividing \(R\), and \(L\equiv1\bmod9\). At all other primes except three require enough factors to clear the finitely many selected denominators. These requirements are compatible by CRT. The new integral residual \(A=L^3 c\) is positive and \(A\equiv2\bmod9\). Scaling is an isomorphism of the elliptic curves and preserves every multiplication relation. After scaling the common denominator of \([k]P^*\) for any selected index has the following prime exponents.

| Prime | Exponent |
|---|---|
| \(2\) | \(\max(v_2(k)-1,0)\) |
| \(3\) | \(0\) for odd \(k\), otherwise \(1+v_3(k)\) |
| \(q\ge5\) dividing \(R\) | \(v_q(k)\) |
| Others | \(0\) |

Substitution of \(k=k(d)\) gives \(d\) exactly. Both individual coordinates have that denominator since their cubes sum to an integer. The theorem **exact_index** checks the assembly from these local laws for all \(i,j,m\), and **index_dvd** verifies the divisibility of the actual indices.

## Passing to squarefree levels \(3p\)

Now multiply every chosen pair by the same positive integer \(s\) coprime to \(R\), and take \(z=s+3t\). Then \(z^3+A s^3=3G(t,s)\), where
\[
          G(t,s)=9t^3+9t^2s+3ts^2+\frac{A+1}{3}s^3 .
\]
The binary cubic is primitive because \((A+1)/3\equiv1\bmod3\), and irreducible since neither \(A\) nor \(-A\) is a cube modulo nine. Take \(s\) a unit at three with \(s^3\equiv r\bmod3\). After subtracting \(((A+1)/3)s^3\) and dividing by three, the remaining polynomial in \(t\) reduces to \(ts^2\) with unit derivative. Thus \(G=r\bmod 3^u\) can be prescribed for every \(u\). At two and at \(q\ge5\) dividing \(R\), take \(s=1,z=1\bmod q\), giving \(3G=1\bmod q\) since \(q\mid A\). CRT fixes a translated scalar lattice with these conditions. At every other prime the unit witness \(G(1,0)=9\) is available. No prime divides every value of the translated polynomial.

[Heath-Brown and Moroz, Theorem 2](https://doi.org/10.1112/S0024611503014497) gives the asserted number of distinct primes on this lattice. Their box has the two free variables between \(H\) and \(H(1+(\log H)^{-\delta})\) for a fixed \(\delta>0\). The leading form is positive at \((1,1)\). Take \(H\) a sufficiently small fixed multiple of \(X^{1/3}\). Then \(t,s,z\) are positive and comparable to \(p^{1/3}\), as are all selected coordinates after scaling. [Local polynomial identities](Dec26Endpoint63Local.lean) · [Scope of the analytic input](hbm_translated_formal_progress.md)

## Why the last two cannot always come after the last three

On any fixed slice with an integral triple of hard level \(n\equiv\pm3\bmod9\) and integer third coordinate \(z\), the residual \(D=n-z^3\) is \(\pm2\bmod9\). Every even multiple on \(E_D(\mathbb Q)\) that is affine has a pole at three. Indeed, halve that multiple inside the given cyclic orbit. The half must be affine because the only rational boundary point is the origin. If it already has a pole, the formal calculation preserves the pole. Otherwise clear its coordinates as \((x/w,y/w)\) with \(3\nmid w\). Then \(x^3+y^3=\pm2\bmod9\). The doubled pair has, up to order, numerators \(x(x^3+2y^3),-y(2x^3+y^3)\) and denominator \(w(x^3-y^3)\). The denominator is zero modulo nine, while each numerator is nonzero modulo nine. [Lean residue test](Dec26Endpoint63Indices.lean) · [Doubling formula](https://arxiv.org/pdf/1003.2131#page=5)

Consequently, if two 3-integral pairs on this fixed slice are related by multiplication and both have positive denominator exponent at two, those two exponents are equal. Indeed the multiplication index must be odd, and an odd index preserves positive formal depth at two. In particular a path from denominator four to two by rational division is impossible here. This argument permits a single step directly to a 2-integral pair, and it places no restriction on moving to another cyclic subgroup or changing \(z\).
