# Small rational slopes whose two cubes sum to a prescribed local cube

The purpose of this lemma is to choose a ratio \(a:b\) for the first two coordinates. We need many choices much smaller than the modulus, with \(a^3+b^3\) a unit cube at many primes simultaneously. A complete sum over residues is of little help when the modulus is a large power of the box size.

Let \(K\) be large, \(N\le K^2\) a positive integer and \(M\) a fixed positive integer. Fix any small constant \(\eta>0\) and take \(L\asymp K^\eta\) an integer coprime to \(6MN\). Such a choice follows by inclusion-exclusion, since a dyadic interval of length \(K^\eta\) has \(K^{\eta-o(1)}\) such integers with error \(K^{o(1)}\). Set
\[
 \begin{split}
 a_0&=(3L(x-y)+xy+3L^2)/6,\\
 b_0&=(3L(x-y)-xy-3L^2)/6,\\
 A_0=a_0^3+b_0^3&=L(x-y)(x^2+3L^2)(y^2+3L^2)/12.
 \end{split}
 \tag{1}
\]
Take \(L<x<1.1L\) and \(-3L<y<-2.9L\). Then \(a_0,b_0\) are positive and comparable to \(L^2\).

Put \(W=18\prod_{p\mid M,\ p>3}p\). Prescribe any classes of \(x,y\bmod W\) making \(a_0,b_0\) integers. Write \(P=\prod_{p\mid N,\ p\nmid W}p\).

**Slope lemma.** For \(L^{2-o(1)}\) such pairs, \(A_0\) is a nonzero cube modulo every prime of \(P\). These give at least \(L^{1-o(1)}\) different ratios \(a_0:b_0\). In particular there are that many distinct reduced positive pairs \(a,b\), with \(\max(a,b)\ll L^2\), \(a/b\asymp1\), \(a+b\) prime to \(P\), and \(a^3+b^3\) a unit cube modulo \(P\).

The proof takes Dirichlet GRH from the [December release, family 384](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#family-384) as an external paper input. The [formalization scope](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/384.md) is separate from this deduction. All estimates below allow \(P\le L^{O_\eta(1)}\). The notation \(L^{o(1)}\) denotes a bound by \(O_\epsilon(L^\epsilon)\) for every fixed \(\epsilon>0\), allowing dependence on \(\eta,M\).

## A uniform additive twist estimate

For a Dirichlet character \(\chi\bmod P\) with conductor \(c\), uniformly for real \(\alpha\) and \(X\le 10L\),
\[
 \left|\sum_{1\le n\le X}\chi(n)e(\alpha n)\right|
     \le L^{o(1)}(L^{5/6}+L/\sqrt c),
 \qquad e(v)=\exp(2\pi i v).
 \tag{2}
\]
We give details, especially concerning principal terms from small conductors.

First, for every nonprincipal character \(\psi\) of modulus \(m\le L^{O(1)}\),
\[
       \sum_{1\le n\le Y}\psi(n)\ll \sqrt Y\, L^{o(1)}
       \quad(1\le Y\le10L).
\]
For a primitive character this follows by the usual GRH contour shift. To recall the estimates, in \(\Re s\ge1/2+\epsilon\) and \(|\Im s|\le 2L^3\) the \(L\)-function is bounded by \(L^{o(1)}\). Indeed take the holomorphic logarithm from the Euler product, using GRH and the classical nonvanishing on the line one. Its real part is \(O_\epsilon(\log L)\) there and on the slightly larger half-plane with \(\epsilon/4\), by partial summation with the trivial bound \(m\) for incomplete periods. On discs centered at \(2+it\), the Borel–Carathéodory inequality gives this bound for the absolute logarithm at radius \(3/2-\epsilon/2\), using radius \(3/2-\epsilon/4\) for the real part. At radius \(1/2\) the Euler product gives \(O(1)\). Hadamard's three-circles theorem at radius \(3/2-\epsilon\) therefore gives \(O_\epsilon((\log L)^{1-c_\epsilon})\) with \(c_\epsilon>0\). Use truncated Perron at the half-integer \(\lfloor Y\rfloor+1/2\), initially on \(1+1/\log(2Y)\) with height \(L^3\), and move to \(1/2+\epsilon\). The truncation error is \(O(1+Y\log(2Y)/L^3)\) by bounding the coefficients by one. The horizontal segments cost \(L^{o(1)}\) and the new vertical integral is \(O(Y^{1/2+\epsilon}L^{o(1)})\). Varying \(\epsilon\) proves the stated bound. Removing Euler factors for an imprimitive character costs only the divisor bound.

For (2), inclusion-exclusion over primes of \(P\) not dividing \(c\) reduces us to a primitive character with the same conductor, allowing arbitrary interval length from one to \(10L\) and arbitrary frequency. For that length \(X\), take a reduced \(a/q\) with \(q\ll X^{2/3}\), \(|\alpha-a/q|\ll1/(q X^{2/3})\), by Dirichlet approximation. Split by \(g=(n,q)\), writing \(n=gm,\ Q=q/g\), so \(m\) is a unit modulo \(Q\). Terms with \((g,c)>1\) vanish. On the unit group modulo \(Q\) expand \(e(am/Q)\) in multiplicative characters. The sum of absolute Fourier coefficients is at most \(\sqrt{\varphi(Q)}\) by Cauchy–Schwarz and Parseval. For nonprincipal products of the character with \(\chi\), partial summation to restore the error frequency costs \(O(1+X^{1/3}/q)\). Thus those products together cost at most
\[
  L^{o(1)}\sqrt{qX}(1+X^{1/3}/q)\ll L^{5/6+o(1)}.
\]
A principal product is possible only for \(c\mid Q\). The corresponding Fourier coefficient is bounded by \(\sqrt c/\varphi(Q)\ll L^{o(1)}/\sqrt c\), by the primitive Gauss sum and inclusion-exclusion for its induced character. Indeed opening coprimality outside \(c\) leaves zero unless the remaining additive denominator is exactly \(c\), since the numerator is a unit. For this term simply count at most \(X/g\) summands with the original error frequency. Summing over \(g\mid q\) proves (2).

## The product of local conditions

Let \(\mathcal X\) be the characters modulo \(P\) with cube equal to the principal character, extended by zero on nonunits. The cardinality is \(\prod_{p\mid P}\gcd(3,p-1)=L^{o(1)}\). The indicator we need is the average of \(\chi(A_0)\) over \(\mathcal X\). By (1), each character sum is a constant of absolute value one times
\[
 \sum_{x,y}\chi(x^2+3L^2)\chi(y^2+3L^2)\chi(x-y).
 \tag{3}
\]
The class restrictions are incorporated in the separate \(x\) and \(y\) weights. Using (2) for the Fourier transform of the kernel \(\chi(n)1_{1\le n\le 10L}\), and Cauchy–Schwarz and Parseval on the other two weights, bounds (3) by
\[
             L^{2+o(1)}(L^{-1/6}+c^{-1/2}).
\]
Consequently all characters of conductor \(c>L^\kappa\) cost a power saving for any fixed sufficiently small \(\kappa>0\), say \(\kappa=1/20\).

For the remaining characters, write \(\mu_\chi\) for the product over \(p\mid P\) of their full local averages on \((x,y)\bmod p\), using \(A_0\) in (1). Their restricted sums equal \(\mu_\chi\) times the area of the rectangle divided by \(W^2\), with error \(O(L^{2-\kappa+o(1)})\). To check this when \(P\) itself is large, keep the primitive part modulo \(c\) and expand the other unit conditions by inclusion-exclusion. For \(d\mid P/c\) the condition \(d\mid A_0\) occupies at most \(5^{\omega(d)}d\) pairs modulo \(d\), by (1). For \(d\le L^{2\kappa}\) use ordinary counting in classes modulo \(Wcd\). Each such term has error \(O_M(Lcd+(cd)^2)\), and there are \(L^{o(1)}\) terms. In the product of local averages the omitted absolute tail is \(\ll L^{-2\kappa+o(1)}\). In the original rectangle a pair contributing to an omitted term has either a prime divisor \(p\mid P/c,\ p>L^\kappa\) of \(A_0\), or a divisor \(d\mid(P/c,A_0)\) in \([L^\kappa,L^{2\kappa}]\) by successive multiplication. For a single large prime, (1) gives \(O(L^2/p+L)\) pairs by counting the diagonal or at most two roots in one variable. Each intermediate divisor gives \(O(L^{2-\kappa+o(1)})\) pairs by ordinary counting in classes. Both the number of these tests and the inclusion-exclusion multiplicity are \(L^{o(1)}\). This proves the claimed approximation.

For a nonprincipal local cubic character the absolute local average is \(O(p^{-1/2})\). One quick proof is the same convolution bound over the full field, using the Gauss sum of size \(\sqrt p\) for the difference kernel. Thus \(|\mu_\chi|\le L^{o(1)}c^{-1/2}\), allowing us to restore all omitted large conductors in the product of averages with a power saving.

Finally the average of \(\mu_\chi\) over \(\mathcal X\) factors into local probabilities. Each is \((1+O(p^{-1/2}))/\gcd(3,p-1)\), since the principal local average is \(1+O(1/p)\). Each is strictly positive, even at the small primes. In fact for \(p>3\) set \(X=x/L,\ Y=y/L\) modulo \(p\). For any prescribed \(t\in\mathbb F_p\) with \(t^2+3\ne0\) one may solve
\[
       \frac{XY+3}{X-Y}=t,\qquad
       Y=\frac{tX-3}{X+t}
\]
by choosing \(X+t\ne0,\ X^2+3\ne0\). In particular \(t=-3\) gives \(a_0=0,\ b_0\ne0\) modulo \(p\), so \(A_0\) is a nonzero cube. The product of these positive probabilities is \(L^{-o(1)}\). This proves the pair count. For fixed \(x\) the displayed fractional-linear expression in \(y\) is injective over the reals, since \(x^2+3L^2\ne0\). It determines the ratio \(a_0:b_0\) and conversely. The multiplicity of a ratio is therefore \(O(L)\). Dividing the two coordinates by their gcd preserves the asserted local conditions, proving the slope lemma.
