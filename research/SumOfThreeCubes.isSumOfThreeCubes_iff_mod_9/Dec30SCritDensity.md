# How often a rational center misses the critical height

This argument is on paper. Use the maximum norm,
\(F(X)=\sum X_i^3\) and \(J(X)=(X_i^2)_i\). A centered row satisfies
\[
 T(q)\in\mathbb Z^3,\quad T(b)\equiv T(q)\bmod b\quad(b\mid q),
 \qquad F(T(q))\equiv n\bmod q^2,
 \qquad DT(1+Ej)\equiv A\bmod(1+Ej)
\]
for some fixed \(D\ne0,E>0,A\in\mathbb Z^3\) and all \(j\ge0\).

**Theorem.** Suppose \(n\) is a noncube and some prime \(p\mid D\)
misses an entry of \(A\). For each fixed \(C>0\), all sufficiently
large \(X\) satisfy
\[
       \#\{q\le X:\|T(q)\|>C q^{4/3}\}\gg X^{1/3}.                 \tag{1}
\]
The implicit constant can depend on the row and \(C\).
The same count holds if at each \(q\) one takes the smallest
admissible representative of the prescribed residue triple.

The departure here from the [height threshold](Dec29Switch.md)
is the number of violations at one height. The exponent in (1)
agrees with the elementary upper bound from
[the planar anchor construction](Dec30BAAnchor.md) when its center
has prime power denominator. Indeed that construction gives
\(\|T(q)\|\ll q\sqrt{p^{v_p(q)}}\), so failure requires
\(q\ll p^{3v_p(q)/2}\). For \(B=p^e\) the possible multipliers
\(q/B\) then number at most \(O(\min(\sqrt B,X/B))\), with sum
\(O(X^{1/3})\) over all \(e\).

## An elementary inverse sum

Fix \(p\mid E\), put \(B=p^e,N=\sqrt B\), and take any fixed
interval \(I\subset(0,1]\) of positive length. If
\(e\le m\le2e\) and \(p\nmid u\), then uniformly in \(u,m\)
and any real \(\lambda\),
\[
  \sum_{G\in NI,\ (G,E)=1}
   \exp\big(2\pi i(u\overline G/p^m+\lambda G)\big)=o(N),         \tag{2}
\]
where the bar is inverse modulo \(p^m\) and \(e\to\infty\).

To see this, write \(L=E/p^{v_p(E)}\),
\(r=\lfloor e/30\rfloor\), \(a=\lceil(m-r)/5\rceil\).
Split into progressions \(G=b+Lp^a t\) with \((b,E)=1\).
Each contains \(M\asymp Np^{-a}\gg p^{e/10}\) successive terms.
For large \(e\), \(6a\ge m\), so the phase modulo one is a
polynomial of degree five in \(t\), by expanding
\[
 \overline G\equiv \bar b\sum_{j=0}^5(-\bar b L p^a t)^j\bmod p^m .
\]
The leading coefficient has reduced denominator
\(p^{m-5a}\) between \(p^{r-4}\) and \(p^r\).

Four differences with any fixed positive integer steps
\(h_1,\dots,h_4\) give a linear polynomial. Its coefficient is the
leading coefficient multiplied by \(5!h_1\cdots h_4\), hence is
nonintegral for large \(e\) and has denominator at most \(p^r\).
The geometric sum has size \(O(p^r)=o(M)\), uniformly in the
progression. At each step, cancellation for every fixed positive
difference implies cancellation for the undifferenced sum. Indeed
average the sum over shifts from one to any fixed \(H\), losing
\(O(H)\) boundary terms. Cauchy–Schwarz and expansion give limsup at
most \(1/H\) for the squared absolute value of the normalized sum,
by the diagonal terms. Let \(H\) tend to infinity. This proves (2)
on summing the progressions.

Consequently the same estimate with \(\lambda=0\) holds on
inserting any weight \(w(G\theta_e)\), for a fixed continuous
one-periodic function \(w\) and arbitrary real \(\theta_e\).
Use uniform approximation by a trigonometric polynomial and (2).

## The center and the pole

Enlarge \(E\) by a factor divisible by \(3pD\), taking absolute
values. Then \(DT(G)\equiv A\bmod G\) for every \((G,E)=1\),
since \(G\) divides some \(1+Ej\). Also \(F(A)=nD^3\) by reducing
on the progression. Put \(P=A/D\), \(W=J(A)\). Compatibility gives
a fixed \(U\in\mathbb Z_p^3\) with \(U\equiv T(B)\bmod B\) for
all \(B=p^e\) and \(F(U)=n\). For any admissible representative
\(Z\) at \(q=BG\), \((G,E)=1\), expansion at \(P\) and at \(U\)
gives
\[
       G^2\mid 3 W\cdot(DZ-A),\qquad
       3J(U)\cdot(Z-U)\equiv0\bmod B^2.                         \tag{3}
\]
If \(W\cdot(DU-A)\ne0\), fix \(B\) large enough that this value
does not vanish modulo \(B\). At all large \(G\) the first
divisibility and \(\|Z\|\le C(BG)^{4/3}\) would imply
\(W\cdot(DZ-A)=0\), impossible modulo \(B\). This even gives
positive density in (1).

Henceforth \(W\cdot(DU-A)=0\). We have
\[
                       J(U)\cdot(DU-A)\ne0.                       \tag{4}
\]
Otherwise the polynomial \(F(P+t(U-P))-n\) has double zeros at
zero and one, so vanishes identically. Here \(V_*=U-P\ne0\)
because \(P\) has a pole. Group the indices with \(V_{*,i}\ne0\)
according to the values \(P_i/V_{*,i}\). The coefficients of
\(t,t^2,t^3\) give a Vandermonde system saying the sum of
\(V_{*,i}^3\) in each group is zero. Each group thus has at least
two members and contributes zero to \(F(P)\). At most one entry
remains, forcing \(n\) to be a rational cube and hence an integer
cube.

Rotate to \(p\nmid A_0\). Write
\(R_i=A_0^2 U_i^2-A_i^2 U_0^2\) for \(i=1,2\).
They cannot both vanish by (4). Exchange the last two entries if
necessary, so \(r_0=v_p(R_1)\le v_p(R_2)\). Put
\(\beta=R_2/R_1\) and \(s=p^{r_0}U_0^2/R_1\) in \(\mathbb Z_p\).
For each \(B\), pigeonhole on
\(\{0,\ldots,\lfloor\sqrt B\rfloor\}^2\) gives
\[
 0<\max(|x|,|y|)\le N,\qquad y\equiv \beta x\bmod B .
\]
In particular \(x\ne0\) for large \(B\). Let \(z\) be a residue of
\(sx\) modulo \(B\). With \(a_i=DU_i-A_i\), put
\[
             \alpha=3p^{r_0}(x a_1+y a_2)\in\mathbb Z_p .
\]
By (4), \(a_1+\beta a_2=A_0^2 J(U)\cdot(DU-A)/R_1\ne0\), whence
\[
                   v_p(\alpha)\le e/2+O(1).                     \tag{5}
\]

## The two real phases

For a positive integer \(d\) take \(k\equiv dG z\bmod B\) of
least absolute value and form
\[
                   V=kW+dG p^{r_0}(0,x,y).
\]
This vector is proportional to \(J(U)\) modulo \(B\). It is
proportional to \(W\) modulo \(G\), and \(DZ-A\equiv0\bmod G\).
Hence by (3) and tangency,
\[
      J_*:=3V\cdot(DZ-A)/G^2\in\mathbb Z,
       \qquad J_*\equiv d\alpha\overline G\bmod B^2 .            \tag{6}
\]
Indeed the contribution from \(Z-U\) vanishes modulo \(B^2\)
before division, and \(W\cdot(DU-A)=0\) eliminates the \(k\)-term.

Use \(\|t\|_{\mathbb R/\mathbb Z}\) for distance to an integer.
If \(\|Z\|\le C(BG)^{4/3}\), (6) implies
\[
  \left\|\frac{d\alpha\overline G}{B^2}\right\|_{\mathbb R/\mathbb Z}
  \le K\left(
     \|dGz/B\|_{\mathbb R/\mathbb Z}+dG/N
                     \right)(N/G)^{2/3},                         \tag{7}
\]
for a fixed \(K>0\) independent of \(d,e,G\). In real phases a
\(p\)-adic numerator means any residue modulo the denominator.

We show that for all large \(e\) at least a fixed positive
fraction of \(1\le G\le N\), \((G,E)=1\), violate (7) for some
\(d\). Suppose along a subsequence the fraction tends to zero.
Write \(\theta_e=z/B\). After passing to another subsequence we
have one of two alternatives.

* Some fixed \(d>0\) has
  \(N\|d\theta_e\|_{\mathbb R/\mathbb Z}\le K_1\) uniformly.
  Restrict to \(G/N\in[c,2c]\subset(0,1]\). Then the right side
  of (7) is at most \(2K(K_1+d)c^{1/3}\), less than \(1/6\) on
  choosing \(c>0\) sufficiently small. Use weight one.
* For every fixed positive \(d\),
  \(N\|d\theta_e\|_{\mathbb R/\mathbb Z}\to\infty\). Use \(d=1\)
  in (7). Choose \(c>0\) small and then \(\delta>0\) small so
  that \(K(\delta+2c)c^{-2/3}<1/6\). Again restrict to
  \(G/N\in[c,2c]\). Take a nonnegative continuous one-periodic
  weight \(w(G\theta_e)\le1\), positive near zero and supported
  where \(\|G\theta_e\|_{\mathbb R/\mathbb Z}\le\delta\).
  Its sum over the restricted coprime \(G\) is \(\gg N\).
  Indeed on each reduced class modulo \(E\) every fixed nonzero
  Fourier frequency has sum \(o(N)\) by geometric summation
  and the assumption applied to the frequency times \(E\).

In either case the weighted sum of the cosine of \(2\pi\) times
the left phase is \(o(N)\), by (2), (5) after canceling the
common power of \(p\). Yet the cosine exceeds \(1/2\) wherever
the weight is positive and (7) holds. This contradicts the
assumed \(o(N)\) exceptions. Thus \(\gg N\) different moduli
\(BG\le B^{3/2}\) have no admissible representative of the
claimed size. Choosing the largest \(e\) with \(p^{3e/2}\le X\)
proves (1).
