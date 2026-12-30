# Forty rows for the prime octants

The upper bound in [the finite row theorem](Dec30QCKit.md) improves to
\[
                         N_r=\frac{3^{r+1}-1}{2}.
\]
In particular **40** global compatible rows suffice for \(r=3\).
Each set of at most three primes chooses a single row valid at all
moduli on that set, with the same constant \(C\) across the list.
Both the \(Cq^4\) bound on the cubed size and the uniform lower bound
on polar directions hold. This is a Lean-verified theorem, with the
same \(n\ne0\) hypothesis and converse as before.

The count is exact for covering by supports from fixed cubic fields,
as explained below. General rows can use different fields at different
primes. For \(r=1\) one can splice the axes to get **one** global row
satisfying both bounds at every prime power, also checked in Lean.
The simultaneous small-constant hypothesis of the
[three-prime recovery criterion](Dec29ICNOctant.md) remains open.

## Making a linear denominator primitive

Keep the notation of [the first construction](Dec30QCKit.md).
For any nonzero \(n,c\) with \(n\) admissible and any \(M\ge1\),
one can arrange
\[
       W(t)=W_0-W_1t,\qquad
       \gcd(W_0,W_1)=1,\qquad
       0\ne\Delta=W_0^3-cW_1^3,\quad \gcd(M,\Delta)=1.            \tag{1}
\]
This is [primitive_branch](Dec30QCRayPrimitive.lean).
We detail the extra arithmetic.

Start with \(A=(a,b,d)\) and \(D\) as before, requiring \(D\) to be
coprime to \(2Mnc\cdot18!\). Regard the Richmond direction
\[
 B(k)=(1+k^3,3k-1-k^3,3k(1-k))
\]
as a polynomial in \(k\). Define
\[
 E(k)=A\cdot J(B(k)),\quad G(k)=B(k)\cdot J(A),\qquad
 H(k)=1-k+k^2,\quad P(k)=kH(k)G(k).
\]
Let \(R\) be the resultant of \(E,P\) with degree bounds \(6,6\).
It belongs to their generated ideal over \(\mathbb Z[k]\).
The key fact is \(\gcd(R,D)=1\).

Indeed reduce modulo any prime \(p\mid D\), working over a splitting
field. Then \(F(A)=0\), every \(A_i\) is nonzero and \(a+b\ne0\).
In particular \(E\) still has degree six. The two polynomials have
no common root. At \(k=0\) one has \(E=a+b\). At \(H(k)=0\) one has
\(k^3=-1\), \(B(k)=(0,3k,3)\) and \(E=9(bk^2+d)\), whose vanishing
would give \(b^3+d^3=0\) and \(a=0\). In the remaining case,
write \(B=(x,y,z)\) and suppose both polars vanish. The identity
\[
 bd E-(dy+bz)G+yzF(A)=a(bx-ay)(dx-az)
\]
and \(G=F(A)=0\) give \(bx=ay,\ dx=az\). Thus \(F(B)=0\), whereas
\(F(B)=9kH(k)^3\). This proves the claim by the product formula
for the resultant. The proof is in
[polar_nonzero](Dec30QCRayPolar.lean) and
[barrier_ne](Dec30QCRayResult.lean).

Take \(s=a+b\), \(L=|2MsR|\), \(m=L u\), \(K=3ncm^3\). Choose
\(u\) so that \(\gcd(D,P(K))=1\). For each \(p\mid D\), the polynomial
\(P(3ncL^3u^3)\) has degree at most 18 and is nonzero modulo \(p\).
Indeed the coefficient of \(k^2\) in \(G\) is \(-3d^2\). Since
\(p>18\), choose an allowed residue class, then use CRT and make \(m\)
as large as needed for the determinant bound. See
[Initial.specialize](Dec30QCRayPrepare.lean).

Set \(U=3mH(K)\), \(E'=E(K)/s,\ G'=G(K)/s\).
Then \(W_0=D E'\) and \(W_1=U G'\). The determinant argument still
applies, and
\[
       P(K)=ncm^2sW_1,\qquad E'\equiv1\pmod{2MR}.
\]
The first identity shows \(D\) coprime to \(W_1\). Any prime dividing
both \(E'\) and \(W_1\) divides \(R\) by the resultant identity,
contradicting the second congruence. This proves (1).

## Choosing one branch per projective direction

For each \(d\) in the projective set of radicands from the first
construction use one primitive branch, making all \(\Delta_d\)
pairwise coprime and coprime to 3 and all the base primes. Use
as the support of this branch all primes admitting a unit root
\(t^3=c_d\) with \(W(t)\) a unit. The initial test is modulo \(p\),
or modulo 9 at 3. The [lifting and CRT argument](Dec30QCRayLift.lean)
keeps the chosen initial root modulo \(p\). The norm need no longer
be a unit at every supported prime.

At \(p\equiv1\bmod3\) any unit cube has three distinct roots, and
(1) excludes at most one, so the original label at \(p\) still works.
At the other primes the original label suffices if all norms are
units. The remaining case is an inert \(p\equiv2\bmod3\) outside
the base primes dividing just one norm \(\Delta_d\). Every radicand
is then a unit cube. Choose a coordinate \(i\) with \(d_i\ne0\)
and label \(x\in\mathbb F_3^{r+1}\) by \(x_i\). A difference of
equally labeled vectors has \(i\)th coordinate zero and avoids the
exceptional direction. Thus each prime needs only one ternary label.
The collision argument now gives the desired list of \(N_r\) rows.

The Lean declarations are [place_tests](Dec30QCRayTests.lean),
[ray_iff and forty](Dec30QCRayMenu.lean) and
[axis](Dec30QCRayAxes.lean), in namespace `ThreeCubesResearch.QC.Kit`.
The last uses one successful row per prime, combining the axes by CRT
to extend to all positive integers. It gives no height control at a
mixed modulus.

## Sharpness within fixed-field supports

This paragraph uses Chebotarev on paper. Suppose there are \(h\)
fixed cubic number fields and a support of primes for each, such that
every set of at most \(r\) primes is contained in one support. Suppose
each field admits a degree-one place at every prime in its support,
allowing finitely many exceptions. Then \(h\ge N_r\).

Take a common finite Galois closure of the fields and let \(G\) be
a Sylow 3-subgroup of its Galois group. The action on the three
embeddings of each field has transitive image. The image of \(G\)
under that action is a Sylow 3-subgroup of the image, of order three.
Thus the set \(A_i\) of elements of \(G\) fixing some embedding of
field \(i\) is the kernel of that action, with
\(|A_i|=|G|/3\). All \(A_i\) contain the identity.

For any \(r\)-tuple of elements of \(G\), realize their conjugacy
classes by distinct Frobenius primes outside all exceptional sets.
A support containing those primes puts all the chosen elements into
the corresponding \(A_i\), by [Lenstra, Fact 2.1 and Theorem 3.1](https://websites.math.leidenuniv.nl/algebra/Lenstra-Chebotarev.pdf#page=3).
The finite counting step is
[count_lower](Dec30QCRayCount.lean). At \(r=0\) one support is
necessary. At each \(x\in G\) the sets containing \(x\) cover
\((r-1)\)-tuples, so their number is at least \(N_{r-1}\). Its
average over \(x\) is \(h/3\), and its value at the identity is \(h\).
Hence \(h>3N_{r-1}\), giving \(h\ge3N_{r-1}+1=N_r\).

The prime supports used above come from the fixed fields
\(\mathbb Q(\sqrt[3]{c_d})\) by the lifting argument. The lower bound
therefore applies to the number of these supports. It makes no
minimality assertion for unrestricted compatible rows.

## Lean replay

After [the Kit modules](Dec30QCKit.md), the additional files have
prefix `Dec30QCRay` in the following dependency order.

```
Polar Polys Result Select Rational Prepare Body Primitive Unit
Lift Row Tests Menu Count Axes
```

All new declarations named above were checked in Lean 4.33.1 with
axiom reports containing only `propext`, `Classical.choice`, `Quot.sound`
or subsets thereof. Chebotarev and the Galois application of the
counting step are outside this Lean verification.
