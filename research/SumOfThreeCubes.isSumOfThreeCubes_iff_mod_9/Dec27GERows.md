# Near-square rows in progressions at a fixed target

Fix an integer \(n\not\equiv\pm4\bmod 9\). Call \((x,d,v)\) a row if
\[
 d>0,\qquad 3dv=4(n-x^3)-d^3,\qquad v\equiv d^2\bmod4,\qquad x,d,v\in\mathbb Z.
\]
A square \(v\) gives an integral solution to the original equation. We prove two unconditional results on rows with a power saving in the distance to a square and arbitrarily strong finite congruences. The first keeps all coordinates comparable. The second gives an estimate for **each** eligible cubic root at **each** large modulus, at the cost of allowing one smaller coordinate.

Use the integer displacement \(j\) defined by
\[
 v+4j=(2y-d)^2,\qquad
 x^3+y^3+(d-y)^3=n+3dj.                                             \tag{1}
\]
The saving means \(|j|\ll H^{1-\eta}\) for some fixed \(\eta>0\), where the square root is comparable to \(H\). The simple nearest-square bound would be \(O(H)\). These estimates do not give \(j=0\). The proofs even work with the displacement strictly positive or strictly negative at the stated scale.

The [Lean file](Dec27GERows.lean) proves the progression identities, construction from the binary norm, distinctness test, and square decoding. The analytic counts and the local lifting arguments are paper proofs. Compare the [fixed cofactor construction](angular_cubic_cofactors.md) for a single cubic polynomial sequence.

## Results

* Fix an integer \(L\ge20\), let \(T\) be large and set \(H=T^{3L+3}\). For **every** positive integer \(M\le T^{1/100}\) there are
\[
                       \gg_{n,L} T^{2L+9/10}                                   \tag{2}
\]
distinct rows with \(d,|x|,|y|,|d-y|,\sqrt v\asymp H\) satisfying (1), \(M\mid j\) and \(|j|\ll H T^{-1/20}\). For \(L=20\) this gives more than \(H^{0.649}\) rows for large \(H\), with \(|j|\ll H^{1-1/1260}\). Increasing the fixed \(L\) gives exponents in the count arbitrarily close to \(2/3\).

* Fix an integer \(m\ge3\), let \(K\) be large and put
\[
 D=K^{m-2},\quad H=DK^{3/2},\quad \eta=(200m\,2^m)^{-1}.
\]
Suppose \(1\le M\le K^\eta,\ D\le d\le2D,\ (d,3M)=1\). Fix any \(0\le r<d\) with \(r^3\equiv n\bmod d\) and any \(x_0,y_0\bmod 3M\) with
\[
               x_0^3+y_0^3+(d-y_0)^3\equiv n\bmod 3M.                           \tag{3}
\]
There are
\[
                          \gg_{n,m} K^{1-\eta}/M^2                              \tag{4}
\]
distinct rows with \(x=r-kd,\ K\le k\le2K,\ x\equiv x_0\bmod 3M,\ y\equiv y_0\bmod M\), satisfying (1), \(M\mid j\) and \(|j|\ll H K^{-\eta}\). Here \(|x|\asymp DK\) and \(|y|,|d-y|,\sqrt v\asymp H\). The total count over \(d\) is at least \(H^{1-\epsilon}\) for every \(\epsilon>0\) if \(m\) is fixed sufficiently large in terms of \(\epsilon\). The saving exponent in \(|j|\) then also depends on \(m\).

In both results, if \(3\nmid M\) one can replace \(M\mid j\) by any prescribed \(j\equiv J\bmod M\). In (4) use (3) with \(n+3dJ\) on the right. The root condition stays the same.

## Arithmetic of the rows

If \(x^3\equiv n\bmod d\), \((d,3M)=1\), and \(x\equiv x_0\bmod 3M\) with (3), then \(x^3+y_0^3+(d-y_0)^3-n\) is divisible by \(3dM\). Changing \(y_0\) by a multiple of \(M\) preserves this divisibility by expansion. This gives (1) with an integral \(v\) of the required parity and \(M\mid j\), as checked by **progression_row**. For the other progression replace \(n\) by \(n+3dJ\) here and subtract \(4J\) from the resulting row value. In the estimates we use the original \(n\) and the real root
\[
 W=\tfrac12(d+\sqrt v),\qquad
 j=(y-W)(y+W-d),\qquad
 \Phi(t)=\tfrac12+\frac{\sqrt{4t^3-1}}{2\sqrt3}.
\]
Thus \(W=d\Phi(-x/d)+O_n(1/(dH))\) whenever the displayed sizes hold. The two square roots in this approximation have squares differing by \(4n/(3d)\). We produce \(y\equiv y_0\bmod M\) with \(y-W\) in either of the intervals \(\pm[\Delta/2,3\Delta/4]\), for \(\Delta=T^{-1/20}\) or \(K^{-\eta}\).

For (2) use the binary norm and a modular inverse square,
\[
 d=a^3-nb^3,\quad \ell a^2\equiv1\bmod b,\qquad bx=a-\ell d.                  \tag{5}
\]
Here \(x\) is integral, \((b,d)=1\) and \(x^3\equiv n\bmod d\). These are the assertions of **binary_norm**. Two pairs \((a,b),(a',b')\) with positive \(b,b'\) giving the same \(x,d\) satisfy \(d\mid ab'-a'b\), hence coincide if \(|ab'-a'b|<d\), by taking cubes using the common norm. See **binary_unique**.

## Local choices

At every prime \(p\ne3\) and every fixed \(p\)-adic unit \(d\), the equation in (3) has a solution over \(\mathbb Z_p\) for **every** right side \(N\). At two, take \(y_0=0,\ x_0\equiv N-1\bmod2\) to start. The derivative in \(y_0\) is odd. For \(p\ge5\) the equation becomes
\[
             x_0^3+(3d/4)w^2=N-d^3/4,\qquad w=2y_0-d.
\]
If the right side is zero modulo \(p\), take \(x_0=-3d/4,\ w=3d/4\) modulo \(p\). Otherwise the smooth projective cubic has one point at infinity and more than one point in total by [Hasse's bound](https://math.mit.edu/classes/18.783/2015/Lecture1.pdf#page=32). In either case lift a nonsingular affine point.

At three the following table gives an integer \(a_0\). Every \(d\equiv a_0^3-n\bmod9\) is a unit with a solution over \(\mathbb Z_3\) at \(n\).
\[
\begin{array}{c|rrrr}
 n\bmod9 &0&1&2&3\\ \hline
 a_0&1&-1&0&-1
\end{array}
\]
For negative residues negate the choices. Except at residue one take \(y_0=1\) and solve \(x_0^3=n-1-(d-1)^3\), a unit equal to \(1\) or \(-1\) modulo nine. Such units are cubes by expanding \((\pm1+3u)^3\) and lifting after division of the difference by nine. At residue one take \(x_0=0\), start with \(y_0=1\) and lift the equation \(y_0^3+(d-y_0)^3=n\) after dividing the difference by three. The divided polynomial has integral coefficients and unit derivative there.

For (2) choose by CRT a residue \(a_0\bmod 3M\) agreeing with the table at three and giving \(d_0=a_0^3-n\) a unit at every other prime of \(3M\). At those other primes take \(a_0=0\) if \(p\nmid n\) and \(a_0=1\) otherwise. With \(b\equiv1\bmod3M\) and \(a\equiv a_0\bmod3M\), we have \(d\equiv d_0\bmod3M\). Take \(x_0,y_0\) from (3) at \(d_0\), and require
\[
                 \ell\equiv(a_0-x_0)/d_0\bmod3M.                            \tag{6}
\]
The desired \(x\) congruence follows from (5).

For the total count in (4) take \(d\) in the stated class modulo nine. If this class is \(2\bmod3\), use primes there. Otherwise take \(d\) a product of two primes \(2\bmod3\) in fixed classes modulo nine giving the prescribed product, the first of order \(D^{1/3}\) and the second of order \(D^{2/3}\). These primes exceed \(M\) for large \(K\). Cubing is bijective at them, and by the prime number theorem in fixed arithmetic progressions there are \(\gg D/(\log D)^2\) distinct \(d\) in the required interval. This gives the asserted total count using (4). For \(3\nmid M\) the change to right side \(n+3dJ\) affects only the conditions away from three.

## Short exponential sum estimates used below

Use \(e(t)=\exp(2\pi i t)\) and normalize sums by the length of their integer interval. If these normalized sums at all integer frequencies \(1\le h\le U^\rho\) are \(O(U^{-\sigma})\), every interval modulo one of length \(w\gg U^{-\tau}\), \(\tau<\min(\rho,\sigma)\), receives a proportion \(\gg w\). It also receives \(O(w)\) when the length is exactly \(U^{-\tau}\). Indeed use smooth bumps bounded by one supported inside or equal to one on the test interval, with Fourier coefficients \(O_A(w(1+|h|w)^{-A})\), and use rapid decay for the tail.

We use the second derivative bound \(O(\lambda^{1/2}+N^{-1}\lambda^{-1/2})\) for a normalized sum with \(|f''|\asymp\lambda<1\) on an interval of length \(N\). To see it, split where \(f'\) is within \(\sqrt\lambda\) of an integer and on the remaining intervals. There are \(O(1+N\lambda)\) pieces, each costing \(O(1/\sqrt\lambda)\) before normalization. On close pieces use their length. On the others telescope the exponential differences divided by \(e(f(j+1)-f(j))-1\), whose reciprocal has total variation \(O(1/\sqrt\lambda)\) by monotonicity of the increments and integration of the derivative of \(1/(e(t)-1)\) away from the integers. The trivial bound handles \(\lambda\ge1/4\). For each round of differencing with shifts \(1,\ldots,R\ll N\), a bound \(E\) for all normalized differenced sums gives \(O((1/R+E)^{1/2})\) for the original. This follows by averaging the interval sum over the shifts with zero extension, applying Cauchy–Schwarz over at most \(N+R\) positions, and expanding the resulting square. All shifts here together are \(o(N)\).

## Proof for every marked cubic root

Take \(k\in[K,2K]\) in the single class modulo \(3M\) forcing \(x=r-kd\equiv x_0\bmod3M\). In the integer progression parameter the interval length is \(N\asymp K/M\). For \(1\le h\le K^{4\eta}\), consider the phase
\[
                       \frac hM d\Phi(k-r/d).
\]
Its \(m\)-th derivative in that parameter has constant sign and magnitude \(\asymp_m hM^{m-1}K^{-1/2}\), by differentiating the leading power \(t^{3/2}/\sqrt3\) of \(\Phi(t)-1/2\) and its convergent expansion in \(t^{-3}\). After \(m-2\) differences of sizes up to \(R=\lfloor K^{1/(12m)}\rfloor\), the second derivative is the integral of the \(m\)-th derivative over the box of shift lengths. Its absolute value is between constant multiples of \(K^{-1/2}\) and \(K^{-1/3}\). The normalized sum at this stage is \(O(K^{-1/6})\). Iterating the preceding differencing bound yields
\[
                   O_m(K^{-1/(12m\,2^{m-2})}).
\]
The change to \(h(W-y_0)/M\) introduces only a constant phase and an error \(O_n(K^{4\eta}/(dH))\). We can therefore use intervals of length \(K^{-\eta}/(4M)\) for \((W-y_0)/M\) modulo one, giving (4).

## Proof with comparable coordinates

Put \(B=T^L,\ A=BT\), choose \(b\in[B,2B]\) in the indicated class, and first vary \(a\) modulo \(b\) among units. For each such class take the unique \(\ell\in[5b,6b)\) from (5). The number of classes meeting (6) is
\[
                     \frac{\varphi(b)}{3M}+O(b^{1/2+o(1)}).                   \tag{7}
\]
Indeed inversion permutes the units, reducing the count to unit squares modulo \(b\) in an arithmetic progression of length \(b/(3M)+O(1)\) and step \(3M\). The complete unit quadratic sum at frequency \(h\) is \(O(b^{1/2+o(1)}(h,b)^{1/2})\). For a quick proof, insert \(\sum_{u\mid(b,x)}\mu(u)\) in the ordinary sum in \(x\), then use the bound \((2q(q,c))^{1/2}\) at modulus \(q=b/u\) and multiplier \(c=hu\), obtained by squaring and summing the linear phase after differencing. Since \((b/u,hu)\le u(b,h)\), summing over divisors proves the assertion. The progression transform at nonzero frequency costs \(O(1/\|3Mh/b\|_{\mathbb R/\mathbb Z})\). The invertible change \(h\mapsto3Mh\bmod b\) preserves \((h,b)\), and \(\sum_{1\le h\le b}(h,b)^{1/2}/h\ll b^{o(1)}\) by summing over divisors. Orthogonality proves (7).

Each retained class gives a progression of \(a\in[A,2A]\) of step \(3Mb\), using also \(a\equiv a_0\bmod3M\). Its length is \(N\asymp T/M\). We have \(d\asymp H,\ -x/d=\ell/b-a/(bd)\), and all the claimed sizes. The needed Taylor expansion is
\[
 W=d\Phi(\ell/b)-\frac ab\Phi'(\ell/b)+O_n(T^2/H).
\]
Thus \(h(W-y_0)/M\) is approximated on this progression by a cubic polynomial of leading coefficient
\[
                           27h M^2 f_b(\ell),\qquad
                  f_b(u)=b^3\Phi(u/b).                                       \tag{8}
\]
We show that for most classes the leading coefficients allow cancellation simultaneously for all \(1\le h\le T^{1/10}\).

First, for any integer \(1\le r\le 27 T^{0.62}\), the number of \(\ell\) in the entire interval \([5b,6b)\) satisfying \(\|r f_b(\ell)\|_{\mathbb R/\mathbb Z}\le 2T^{-5/2}\) is \(O(BT^{-9/10})\). Indeed
\[
 \Phi^{(4)}(t)=\frac{24\sqrt3\,t^2(t^6-14t^3-5)}{(4t^3-1)^{7/2}}
\]
is bounded above and away from zero on \([5,6]\). At frequencies \(1\le j'\le T\), two rounds of differencing on \(j'r f_b\) with positive shifts \(u,v\le \lfloor T^4\rfloor\) give a second derivative \(\asymp j'r u v/B\). It is \(\gg1/B\) and \(\ll T^{-10}\) since \(L\ge20\). The normalized second derivative bound gives \(O(T^{-5})\), hence the original normalized sum is \(O(T^{-1})\). Use a smooth majorant of width \(O(T^{-9/10})\) as above.

Apply this estimate for \(r=27q hM^2,\ 1\le q<T^{1/2},\ 1\le h\le T^{1/10}\). Since a unit square has at most \(b^{o(1)}\) square roots modulo \(b\) by CRT, this discards at most \(O(BT^{-3/10+o(1)})\) classes of \(a\bmod b\), negligible in (7). On each remaining class, each coefficient (8) has a reduced rational approximant \(c/q\) with
\[
          T^{1/2}\le q\le T^{5/2},\qquad |27h M^2 f_b(\ell)-c/q|\le q^{-2}.
\]
Use Dirichlet approximation with denominator bound \(\lfloor T^{5/2}\rfloor\). A smaller denominator would have been discarded, even after reduction.

Now the cubic Weyl bound for a normalized polynomial sum is
\[
                 \ll N^{o(1)}(N^{-1}+q^{-1}+q/N^3)^{1/4}\ll T^{-0.11}.
\]
For example, two Cauchy–Schwarz differences bound the fourth power before normalization by \(O(N^3)+O(N^{1+o(1)})\sum_{1\le l\le 6N^2}\min(N,1/\|l\alpha\|_{\mathbb R/\mathbb Z})\), where \(\alpha\) is (8). Group the products of two nonzero shifts with the divisor estimate. In each block of length \(\lfloor q/2\rfloor\) the phases have spacing at least \(1/(2q)\), which gives the displayed bound by summing in order of distance to an integer. The Taylor error costs \(O_n(T^{2.1}/H)\), harmless.

Consequently a proportion \(\gg T^{-1/20}/M\) of each of these progressions works by the short interval estimate. Multiplying the counts for \(b\), classes modulo \(b\), progression lengths, and this last proportion gives at least a constant times
\[
                   B^2 T^{19/20-o(1)}M^{-4}\ge T^{2L+9/10}
\]
for sufficiently large \(T\). The determinant in the distinctness test is \(O(AB)=o(H)\), so all the rows counted are distinct. This proves (2).

Both counts leave room for all the displacements to be nonzero. In particular using a large fixed list of congruences or an estimate at this resolution alone cannot certify a square. The main unresolved step is reaching the much smaller interval for the exact integer \(j=0\).

## Every prescribed mark in an angular interval

There is extra freedom in (2) for \(n\ne0\). Fix any nonempty open interval \(I\subset(4^{-1/3},\infty)\). Let \(M\le T^{1/100}\) as in (2), and prescribe **any** \(x_0,y_0,d_0\bmod3M\), with \(d_0\) a unit, satisfying
\[
 x_0^3+y_0^3+(d_0-y_0)^3\equiv n+3d_0J\bmod3M .
\]
Then the same bound (2), with implicit constants also allowed to depend on \(I\), holds with
\[
 -x/d\in I,\quad (x,d)\equiv(x_0,d_0)\bmod3M,\quad
 y\equiv y_0\bmod M,\quad j\equiv J\bmod M .
\]
There is no coprimality condition on \(M\) and three here since the mark is already supplied.

### A local fact about cubes

The [variance proof](Dec27GEVariance.lean) and [coset argument](Dec27GECoset.lean) formalize the following finite-field assertion. For any prime \(p\ge23\) and \(A,C\ne0\bmod p\), the equation \(u^3+A v^3=C\) has a solution in units. For \(p\equiv2\bmod3\) use bijective cubing. Otherwise let \(B\) be the subgroup of cubes in the nonzero field elements and \(b=|B|=(p-1)/3\). Partition \(t\ne0,1\) by the pair of cosets \(tB,(1-t)B\), and let \(N_i\) be the sizes of the nine cells. Then
\[
                   \sum N_i=3b-1,\qquad
                   \sum N_i^2=(p-2)+(b-1)(b-2)=b^2+1 .
\]
Indeed two distinct members \(t,s\) of the same cell give distinct elements \(t/s,(1-t)/(1-s)\) of \(B\setminus\{1\}\). Each ordered pair of such distinct elements recovers \(s,t\) uniquely by two linear equations. If a cell were empty, Cauchy–Schwarz would give \((3b-1)^2\le8(b^2+1)\), forcing \(b\le7\). Thus all cells occur, including \(t\in C^{-1}B,\ 1-t\in AC^{-1}B\).

### A bounded cofactor suffices at all prime powers

Choose a positive integer \(s\) from a finite list depending only on \(n\) so that there exist \(a_0,b_0\bmod3Ms\) with
\[
             a_0^3-nb_0^3\equiv s d_0\bmod3Ms,\qquad (b_0,3Ms)=1.            \tag{9}
\]
To see this, put all primes below 23 and all prime divisors of \(n\) into a fixed finite list. At each listed prime dividing \(3M\) start with \(b_0=1\), and take \(a_0=0\) when \(p\nmid n\), \(a_0=1\) otherwise. Prescribe \(s\equiv(a_0^3-n)d_0^{-1}\bmod p\), working modulo nine at three with any chosen lift of \(d_0\). These are unit classes. Use any unit classes at the other listed primes. Pick \(s\) in the prescribed classes either prime or a product of two distinct primes, all \(2\bmod3\) and outside the list. This is possible by Dirichlet's theorem, factoring the required unit class into two classes \(2\bmod3\) if it is \(1\bmod3\). There are only finitely many prescriptions, so fix the choices once.

At listed primes dividing \(3M\) lift (9) by varying \(b_0\) when \(p\nmid n\), \(a_0\) otherwise. At three use the unit cube criterion modulo nine. At a prime dividing \(s\), take \(b_0=1\) and solve \(a_0^3=n+s d_0\) by bijective cubing and lifting at a unit. This includes primes common to \(s\) and \(M\). At other primes of \(3M\) use the preceding local fact with \(A=-n,\ C=sd_0\), then lift. CRT proves (9).

### Changes in the counting argument

Take an interval \(I'\) of length less than one whose closure is inside \(I\), avoiding \(1\) and the zeros of \(\Phi^{(4)}\). Use
\[
 sd=a^3-nb^3,\quad \ell a^2\equiv s\bmod b,\quad bx=a-\ell d,\quad
 \ell/b\in I'.
\]
Impose \((a,b)\equiv(a_0,b_0)\bmod3Ms\) and \(\ell\equiv (a_0-b_0 x_0)/d_0\bmod3M\). Then \(d\) is integral in the required class, and \(x\) is integral and has the required cube divisibility and mark. The [scaled Lean file](Dec27GEScaled.lean) checks these identities with cofactor and the distinctness argument. To treat \(J\ne0\), the progression argument applies as before after adding \(3dJ\) to the target, while \(W\) still uses \(n\).

In (7) count unit squares multiplied by \(s\), which is prime to \(b\). The main term is multiplied by the length of \(I'\), and the error is unchanged by the invertible frequency substitution. In the fourth derivative estimate take the interval \(bI'\). In (8) the step of the progression in \(a\) is \(3Ms b\) and the cubic coefficient is multiplied by \(s^2\), a bounded factor. The estimates are therefore uniform over the marks. Since \(a/(bd)=o(1)\), the required angle lies in \(I\) for large \(T\). Avoidance of \(1\) keeps both recovered coordinates comparable in absolute value to \(H\). This proves the strengthened result.
