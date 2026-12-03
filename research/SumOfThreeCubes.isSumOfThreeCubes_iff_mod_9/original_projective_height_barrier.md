# How large the smallest of three cubes can have to be

For each fixed \(0<\theta<1\) and each admissible residue modulo nine, there are at least
\[
 X\exp\big(-C(\log\log X)^3\big)
\]
cubefree integers \(X/2<n\le X\) in that residue for which every integer representation \(n=x^3+y^3+z^3\) satisfies
\[
 \min(|x|,|y|,|z|)>X^\theta .
\]
The threshold for sufficiently large \(X\) may depend on \(\theta\). The integers may be taken squarefree in the six nonzero admissible residues. By symmetry the same assertion holds for negative targets in absolute value. The conclusion includes the possibility that a target has no integer representation. It gives a necessary size for any prospective representation. [Previous \(3/5\) barrier and the progression](split_ruling_height_barriers.md)

The proof below uses Huxley's theorem on rational points near a curve, first on the dual of a nonsingular arc and then directly in a different coordinate system near a flex. The divisor lattice, affine ratio identities and primitive-coordinate calculation have Lean certificates. The counting theorem is a written argument. [Lean certificates](ProjectiveFermatResidueCharts.lean) · [Huxley's Theorem 1](https://www.numdam.org/article/ASNSP_1994_4_21_3_357_0.pdf#page=3)

## The local and real restrictions

Write \(F=x^3+y^3+z^3\), \(Y=(\log\log X)^3\), and let \(P\) be the product of primes \(Y/2<p\le Y\) at which the trace of the projective Fermat cubic is at least \(\sqrt p\). Take \(m=27P^2\). Fix \(r\bmod m\) with \(r\equiv P\bmod P^2\) and with the desired residue modulo nine, fixing \(r\bmod27\) of 3-adic valuation at most two. The earlier CM and lifting calculation gives \(m\le\exp(CY)\) and at most \(\rho m^2\) affine rows \((x_0,y_0,z_0)\bmod m\) with \(F=r\bmod m\), where
\[
  \rho\ll\exp(-c\sqrt Y/\log Y),\qquad \rho\log X=o(1).
\]
There are \(\gg X/m\) cubefree targets in this progression with \(X/2<n\le X\), squarefree in a nonzero admissible class. For some fixed \(D\) the number of such targets admitting a coordinate of absolute value below \(B_0=\sqrt X\exp(-4DY)\) is \(o(X/m)\). This last estimate includes unbounded values of the other two coordinates. [Volume, cusp tail at \(B_0\), and squarefree extraction](split_ruling_height_barriers.md)

Permute coordinates to put \(z\) smallest and \(x\) largest in absolute value. We can take \(x>0\) by counting both \(F\) and \(-F\), with their respective residue rows. Use dyadic blocks \(|z|\asymp U\), \(x\asymp R\), with \(B_0/2\le U\le X^\theta\), \(R\gg U\), and split by the sign of \(z\). Then \(|y|\asymp R\), since \(R^3\gg X\) and \(|z|\le |y|\). Put \(s=z/x\), \(S=U/R\) and \(f(s)=\sqrt[3]{-1-s^3}\) with the real cube root. The feasible \(s\) have \(|s|\asymp S\), \(|f(s)|\asymp1\). Since \(y^3/x^3=f(s)^3+O(X/R^3)\), one has
\[
  |y-x f(z/x)|\ll X/R^2 .
\]
The signed \(s\) range is covered by a bounded number of intervals of length at most \(CS\) inside the open region \(|s|\asymp S,\ |1+s^3|\asymp1\). Choose smooth majorizing cutoffs \(0\le w\le1\) for these intervals, equal to one on the part being counted. Each support has an enlarged interval \(I\) a distance \(\gg S\) from its support boundary to the boundary of \(I\), still inside this region. Such intervals follow by keeping fixed margins on the two absolute-value restrictions and taking a bounded smooth partition at scale \(S\). On \(I\),
\[
 |f''(s)|=2|s|/|1+s^3|^{5/3}\asymp S .
\]
The derivatives of \(f\) of any fixed order are bounded, and those of order \(i\) of the cutoffs are \(O_i(S^{-i})\).

## A uniform count on one residue row

Fix a row modulo \(m\) and representatives \(0\le x_0,y_0,z_0<m\). Write
\[
 t=x/m=j+\sigma,\quad z/m=A+\tau,\quad y/m=B+\nu,\qquad
 \sigma=x_0/m,\ \tau=z_0/m,\ \nu=y_0/m.
\]
Here \(j,A,B\) are integers. Put \(T=R/m\), \(\delta=C_1X/(mR^2)\) for a sufficiently large absolute constant. It suffices to count the triples with \(t\asymp T\), \(s=(A+\tau)/t\) on the specified arc, and \(|t f(s)-B-\nu|\le\delta\). In the application \(T\gg1\), \(ST\gg1\). For \(\delta\ge 1/16\) the number is \(O(ST^2\delta)\) by counting \(B\) directly. For \(0<\delta<1/16\) and \(0<\epsilon<1/4\) the bound we need is
\[
 O(ST^2\delta)+O_\epsilon\!\left((1+S^{-1})^{C_\epsilon}
  \big[T^{1/2+\epsilon}\delta^{-1/2}
       +T^{3/2}\delta^{1/2-\epsilon}\big]\right).                 \tag{1}
\]
The implicit constant in the first term is absolute. In particular it has no curvature or modulus loss. The bound is uniform in the three shifts.

To prove (1), majorize the distance-to-integer condition by a nonnegative constant times the Fejér kernel of order \(H=\lfloor1/(4\delta)\rfloor\), divided by \(H\). It is bounded below by a positive constant for distances at most \(\delta\), and each Fourier coefficient is \(O(\delta)\). The zero harmonic contributes \(O(ST^2\delta)\). For \(1\le h\le H\) bound the signed sum over \(j,A\) of \(w(s)e(htf(s))\), with \(e(v)=\exp(2\pi i v)\). The factor \(e(-h\nu)\) is constant. Poisson summation in \(A\), for each \(t\), gives
\[
  t\sum_{k\in\mathbb Z}e(k\tau)
       \int w(s)e(th[f(s)-(k/h)s])\,ds .
\]
Let \(f^*(v)=f(s_v)-v s_v\), \(f'(s_v)=v\), on \(f'(I)\). The signed second derivative is bounded away from zero there, and \((f^*)''(v)=-1/f''(s_v)\). Write \(L=2+S^{-1}\). Evaluating the stationary integral and summing the geometric progression in \(j\) bounds the original harmonic by
\[
  O\!\left(L^C\sqrt{T/h}
       \left[1+\sum_{k/h\in f'(I)}
            \min\big(T,\|h f^*(k/h)\|^{-1}\big)\right]\right).       \tag{2}
\]
In particular the shifts introduce only the factors \(e(k\tau+\sigma h f^*(k/h))\), independent of \(j\).

Here are details of uniformity in (2). For \(v=k/h\in f'(I)\), change coordinates to \(\operatorname{sgn}(s-s_v)\sqrt{2|f(s)-f(s_v)-v(s-s_v)|}\). The integral form of Taylor's remainder and \(|f''|\asymp S\) bound the derivatives of this change and its inverse to order six by \(L^C\). For instance its derivative away from the stationary point is the ratio of \(|f'(s)-v|\) to the new absolute coordinate, hence comparable to \(\sqrt S\); the integral Taylor formula extends this estimate across the stationary point. The transformed smooth compact weight and its derivatives through order four have \(L^1\) norms \(O(L^C)\). Applying Fourier inversion to the quadratic phase gives a leading term of modulus \((th)^{-1/2}|w(s_v)|/\sqrt{|f''(s_v)|}\), with the usual constant phase depending only on the sign of \(f''\), and error \(O(L^C(th)^{-3/2})\). Indeed the transformed Fourier integral differs from its value at zero phase by at most \((th)^{-1}\int \xi^2|\widehat w_{\rm new}(\xi)|d\xi\). For \(k/h\notin f'(I)\) the derivative on the support is separated from zero by \(\gg S^2\) when \(|k|\ll h\), because of the buffer inside \(I\). For \(|k|\gg h\) the unscaled derivative \(|hf'-k|\) is comparable to \(|k|\). Repeated integration by parts sums the nonstationary contributions within the error in (2). There are \(O(1+h)\) stationary terms. Multiplying the stationary error by \(t\) and summing over \(t\asymp T\) costs \(O(L^C\sqrt{T/h})\). In the leading term partial summation removes the weight \(\sqrt t\) at cost \(O(\sqrt T)\). These steps prove (2).

For \(J\le h<2J\) and \(0<\xi\le 1/2\), Huxley's bound on the dual graph gives
\[
  \#\{(h,k): k/h\in f'(I),\ \|h f^*(k/h)\|\le\xi\}
  \ll_\epsilon L^{C_\epsilon}
        \big(\xi^{1-\epsilon}J^2+J\log(2J)\big).                     \tag{3}
\]
To see the parameter dependence, the dual arc is in a bounded interval and its absolute second derivative is between \(L^{-C}\) and \(L^C\). Split its domain into a bounded number of integer translates of $[1,2]$, translating $k$ by the same multiple of $h$. Extend each piece across its unit interval with the matching quadratic at each endpoint. This gives the fixed scales $M=T=1$ in Huxley’s curvature hypothesis (1.6). Use the explicit curvature dependence in Huxley's bound as recorded by Beresnevich and Zorin. For nearest integer \(b\) to \(h f^*(k/h)\), divide \((k,b,h)\) by its gcd \(d\). The primitive denominator is \(\le2J/d\), and the vertical distance of the rational point from the graph is \(\le\xi/J\). The corresponding width parameter is \(2\xi/d\), up to absolute constants. For width exceeding a fixed constant one can instead count the ordinates directly, and bounded denominators contribute \(O(1)\) per \(d\). Summing the primitive theorem over \(d\le2J\) gives (3). [Huxley, Theorem 1](https://www.numdam.org/article/ASNSP_1994_4_21_3_357_0.pdf#page=3) · [Beresnevich and Zorin, equation (2)](https://arxiv.org/pdf/1002.2803#page=2)

Split the distance into dyadic intervals starting at \(1/T\) and apply (3). The sum of \(\min(T,\|h f^*(k/h)\|^{-1})\) over the block is
\[
 \ll_\epsilon L^{C_\epsilon}
       (T^\epsilon J^2+TJ^{1+\epsilon}).
\]
Multiply by \(\delta\sqrt{T/J}\) from (2), and sum over dyadic \(J\le H\). Both geometric sums are dominated by their largest term, giving (1), including the harmless 1 in (2).

## Summing over scales

First take \(R/U\le C X^\eta\). The main term in (1) is \(O(XU/(m^3R))\) per row. Summing the \(\rho m^2\) rows, then summing \(U/R\) geometrically over \(R\) for each \(U\), gives \(O(\rho X(1+\log X)/m)=o(X/m)\). In the errors we may bound \(T\le R\), \(1/\delta\le X^{O(1)}\) and \(L\ll X^\eta\). Before the factor \(L^{C_\epsilon} X^{O(\epsilon)}\), the two errors per row are bounded by
\[
  R^{3/2}X^{-1/2}+\sqrt{XR}.
\]
Since \(R\ll X^{\theta+\eta}\), take \(\epsilon>0\) sufficiently small in terms of \(1-\theta\), then \(\eta>0\) sufficiently small in terms of \(\epsilon,\theta,C_\epsilon\). Both errors are \(O_\theta(X^{1-c_\theta})\) for some \(c_\theta>0\), even after multiplying by \(m^2\) and the \(O((1+\log X)^2)\) dyadic blocks, since \(m=X^{o(1)}\).

When the largest coordinate exceeds \(X^\eta\) times the smallest one, switch the denominator to \(|x+y|\). For \(u=|z|\asymp U\), \(a=|x+y|\asymp A\), put \(K=\sqrt{U/A}\gg X^\eta\). Huxley's original scaled theorem on \(w/a\) as a function of \(u/a\), where \(w=|x-y|\), bounds each block by \(O_{\eta,\theta}(X^{1-\eta/2}+X^{\theta-\eta/3})\), even without the progression restriction. Cubefreeness bounds the multiplicity of each rational point in this count. There are \(O((1+\log X)^2)\) blocks. [Full flex calculation and the hypotheses of Huxley's theorem](original_cusp_huxley.md)

All excluded ranges together contribute \(o(X/m)\) triples or targets in the chosen progression. Removing the corresponding targets from the \(\gg X/m\) available ones proves the result. In particular the argument supplies no counterexample to the unrestricted three-cubes conjecture, since its coordinate size is unbounded.
