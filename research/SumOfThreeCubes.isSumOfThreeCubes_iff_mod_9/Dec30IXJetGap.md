# One exceptional prime up to exponent 1.388

This paper proof strengthens the single-prime result without assuming balanced successive minima at all scales. It does not cover \(7/5\), and does not construct a suitable centered row. The Lean verification status of individual ingredients is separate.

Use the notation and hypotheses of [the scalar test](Dec30IXBridge.md) with \(\eta_0<97/250\) and \(E\) a power of the denominator prime \(p\). Then \(p\mid D\) is impossible. In particular, if a noncube admits such a row with this exceptional modulus and a reduced rational center, the center is integral. Indeed any prime factor of the reduced denominator must divide \(E\) by reducing the center condition modulo that factor.

We use the following facts from the scalar test and balanced-basis construction there.

* Put \(B=p^h\), \(H=\sqrt B\), \(\Lambda_B=\{(x,y)\in\mathbb Z^2:y\equiv r x\bmod B\}\), \(z(x,y)=s_* x\), with \(r,s_*\in\mathbb Z_p\) fixed. We reserve \(s\) below for a valuation.
* For \(w_0=(x,y)\in\Lambda_B\) with \(x\ne0\), \(G,g>0,\ g\mid G,\ p\nmid g,\ K\equiv Gz(w_0)\bmod B\), it is impossible at arbitrarily large powers to have
  \[
       \max(G\|w_0\|,|K|)\ll (B g)^a,\qquad G|x|\ll B^{1-\epsilon}
                                                               \tag{1}
  \]
  for any fixed \(\epsilon>0\), where \(a=153/250<1-\eta_0\).
* There are infinitely many balanced powers, defined by the lower bound \(H/(4p)\) for the shortest nonzero vector. At consecutive balanced \(B<B'\) there are bases of the respective lattices
  \[
           (u,v),\qquad(Pu,l u+Qv),\qquad B'=BPQ,\quad u\in\Lambda_{BQ},
  \]
  of sizes \(O_p(\sqrt B)\), \(O_p(\sqrt{B'})\). Here \(P,Q\) are powers of \(p\), \(P\asymp_p Q\), \(l\in\mathbb Z,\ |l|\ll_p Q\).
* If all sufficiently large balanced powers admit a linear graph on a sufficiently large fixed number of short samples from a fixed finite menu, the contradiction follows from the linear bridge. We will prove this eventual linearity.

Write
\[
 \eta=97/250,\quad L=\frac{1}{2\eta}-1,\quad
 \sigma=\tfrac12-L,\quad\tau=1-L,\quad c=\eta/a,\quad
 U=(\eta-L)/a,\quad W=(\eta-L)/(a/\eta-\eta).
\]
In particular \(a/\eta=1+2L\) and \(\tau-a=\eta-L\). Put
\[
 \Delta=L-U,\qquad \rho_* = 2U-L,\qquad Z_*=\rho_* /(2c),
 \qquad Z_+=(1+2W)Z_*.
\]
Here are bounds for the comparisons below, all by rational arithmetic.
\[
\begin{aligned}
 .2886<L<.2887,\quad &.7113<\tau<.7114,\quad .6339<c<.6341,\\
 .1623<U<.1624,\quad &.0835<W<.0836,\quad .0359<\rho_*<.0360,\\
 Z_+<.0332<\rho_*,\quad &\Delta>.1263,\quad L-\sigma>.0773,\quad 3U<2L,\\
 \Delta &> (1+2U)W+(1-c)Z_+,\qquad \Delta>2\tau W,\\
 \Delta &> (1+2\tau)\rho_*+(1-c)Z_+,\\
 L-\sigma&>\max\{(2\tau-1)W,2\tau\rho_*\},\\
 \Delta &>\max\{\tau/L,(1-c)/(2c-1)\}\rho_* .
\end{aligned}                                                     \tag{2}
\]
The decimal numbers are strict rational bounds. We use a limiting convention throughout. When analyzing an infinite sequence of edges, pass to subsequences on which all bounded normalized logarithms and valuations in use have limits, and the degrees are constant. Write the same symbols for those limits, so \(o(1)\) errors disappear in the exponent inequalities. Valuations of zero may be \(+\infty\). Strict comparisons in (2) give strict power savings. We use \(v_p(p)=1\).

## Lifts at balanced powers and at a gap

At each balanced \(B\) choose one short basis, with \(w_i=u+i v\) for \(0\le i\le N\) in any fixed finite menu. Then \(x_i\ne0\), since otherwise \(B\mid y_i\) and \(\|w_i\|\ll_N H\). There are integers
\[
       K_i\equiv G_i z(w_i)\pmod B,\qquad 0<G_i\ll B^\sigma,\qquad
       |K_i|\ll B^\tau.                                             \tag{3}
\]
Use the Dirichlet split in the linear bridge with length \(\lfloor B^L\rfloor\) and cutoff \(B^\sigma\). In its large case, the multiplier is coprime to \(E\) and of order \(B^L\), and both costs are \(O_N(B^{1/2+L})\), forbidden by (1). The small case gives (3).

Write \(G_i=p^{t_i}g_i\) with \(p\nmid g_i\). Then \(p^{t_i}\mid K_i\). At the reduced modulus \(B/p^{t_i}\) apply (1) to \(w_i\), multiplier and divisor both \(g_i\), lift \(K_i/p^{t_i}\). The second size condition holds since \(g_i\|w_i\|\ll_N B^\tau p^{-t_i}\). Consequently
\[
                 g_i \ll_N B^U p^{-c t_i}.                          \tag{4}
\]
This use of the entire prime-to-\(p\) part is where the single exceptional prime enters.

For the adapted \(u\) at a gap, repeat the split at \(B S\), \(S\) a power of \(p\) up to \(\min(Q,B^{1/4})\), with length \(\lfloor B^L S^{a/\eta}\rfloor\) and cutoff \(B^\sigma S^{-2L}\). The large case has multiplier \(G\asymp B^L S^{a/\eta}\) coprime to \(E\), and costs \(O(B^{1/2+L}S^{a/\eta})=O((B S G)^a)\), with a fixed power saving against \(BS\) because \(1/2+L+2L/4<1\). The small case gives
\[
       K\equiv Gz(u)\pmod {BS},\qquad 0<G\ll B^\sigma S^{-2L},\qquad
       |K|\ll B^\tau S^{-2L}.                                      \tag{5}
\]
Using divisor one in (1) gives \(S\ll B^W\). Hence \(Q<B^{1/4}\) eventually, and we use \(S=Q\). Write \(w=\log_B Q\), so \(0\le w\le W\) in the limit and \(\log_B P=w+o(1)\). As in (4), the prime-to-\(p\) part \(G_*\) of the multiplier in (5) satisfies
\[
                G_* \ll B^U Q^{-\kappa},\qquad
                \kappa=(a/\eta-\eta)/a>2L .                        \tag{6}
\]
Indeed the cost after division by \(p^{v_p(G)}\) is at most \(O(B^\tau Q^{-2L}p^{-v_p(G)})\), and \(\kappa=(2L+a)/a\).

## A primitive graph and its heights

At a balanced power, let \(S=z(u),\ T=z(v)\) in the chosen basis. We now use \(N=N(B)\to\infty\) sufficiently slowly. Any fixed menu satisfies (3) and (4) eventually. We can thus take \(N(B)\) to grow slowly enough that the implied constants and any fixed powers of
\[
                      C_N=\prod_{0\le i<j\le N}(j-i)
\]
are \(B^{o(1)}\). This is just a diagonal choice, increasing the menu one step at a time.

The seven columns \(G_i i^j\) for \(0\le j\le3\), \(K_i i^j\) for \(0\le j<3\), have all \(7\)-row determinants divisible by \(B^3\) by subtracting \(G_i(S+iT)i^j\) in the last three columns over \(\mathbb Z_p\). The upper bound is \(B^{4\sigma+3\tau+o(1)}=o(B^3)\). Hence there is a rational relation \(G_i A(1,i)=K_i D(1,i)\), with initial degree bounds \(3,2\) in \(i\), respectively. The denominator polynomial cannot vanish identically. Here and below the letters \(A,D\) are **local graph polynomials**, distinct from the fixed center.

Cancel common factors and homogenize to the smallest degrees \(d,d-1\), \(1\le d\le3\), then normalize to a primitive pair of integer binary forms with no common homogeneous factor. At most three indices are lost through cancellation. A zero numerator is allowed with \(d=1,D=1\).

Take the least integer \(0\le z_0\le h\) such that
\[
 A-(SX+TY)D\equiv0\bmod b,\qquad b=p^{h-z_0},\qquad Z=z_0/h,
                                                                    \tag{7}
\]
coefficientwise. Then, with coefficient max norms, we claim
\[
 \|A\|\le B^{\tau-Z+o(1)},\qquad
 \|D\|\le B^{\min(\sigma-Z,U-cZ)+o(1)}.                             \tag{8}
\]

For \(z_0>0\), at least one coefficient of \((A-(SX+TY)D)/b\) is a unit at \(p\). Its values have valuation at most \(v_p(C_N)\) at all but \(d\) indices, by inverting a Vandermonde matrix. Since \(G_i(A-(SX+TY)D)(1,i)\) is divisible by \(B D(1,i)\) in \(\mathbb Z_p\), we have \(t_i\ge z_0-v_p(C_N)\) at those retained indices. This gives \(Z\le\sigma+o(1)\), so \(b>1\) for large \(B\). If \(z_0=0\) the same lower bound on \(t_i\) is automatic. Thus some coefficient of \(D\) is a unit at \(p\) by primitivity and (7). At all but at most \(d-1\) further indices, \(v_p(D(1,i))\le v_p(C_N)\).

Let \(q_i\) be the prime-to-\(p\) part of \(\gcd(A(1,i),D(1,i))\). Each divides the nonzero homogeneous resultant \(R=\operatorname{Res}(A,D)\) up to sign, since the Sylvester matrix gives an integral polynomial combination equal to \(R\) after setting \(X=1\). For \(d=1\) take \(R=D\). For each prime \(\ell\ne p\), at most \(d\) indices can have \(v_\ell(q_i)>v_\ell(C_N)\), by the same Vandermonde argument applied to both polynomials. Hence \(\prod_i q_i\le C_N^{N+1}|R|^d\). At the good indices,
\[
 |A(1,i)|\le q_i B^{\tau-Z+o(1)},\qquad
 |D(1,i)|\le q_i B^{\min(\sigma-Z,U-cZ)+o(1)}.
\]
Indeed \(D(1,i)\) away from \(p\), divided by its common factor \(q_i\), divides \(g_i\) up to sign. Also \(A(1,i)=D(1,i)K_i/G_i\), and the \(p\)-part of \(D(1,i)\) is \(B^{o(1)}\).

Choose \(d+1\) good indices with the smallest \(q_i\). Each is at most \(B^{o(1)}|R|^{O(1/N)}\). Interpolating the coefficients gives (8) with this additional resultant factor. The fixed-degree determinant bound \(|R|\ll \max(1,\|A\|,\|D\|)^{2d-1}\) first gives \(|R|\le B^{O(1)}\), proving (8).

The factor \(b^{d-1}\) divides \(R\) by (7), replacing \(A\) by \(A-(SX+TY)D\) in the resultant. Thus
\[
       (d-1)(1-Z)\le(d-1)(\tau-Z)+d(U-cZ)
\]
in the limit. Since \(3U<2L\), only degrees one and two remain. In degree two write
\[
 R=A_0D_1^2-A_1D_0D_1+A_2D_0^2,\qquad
 \rho=v_p(R/b)/h ,
\]
with subscript \(j\) denoting the coefficient of \(Y^j\) in a homogeneous form. Then
\[
                0\le\rho\le\rho_*-2cZ,\qquad Z\le Z_* .              \tag{9}
\]
A change between two short bases of the same lattice is unimodular with bounded entries by the determinant bound. It preserves primitivity, coprimality and (7), and preserves (8) up to bounded factors. Thus we may use the chosen graphs in the adapted bases at either end of any edge.

## Across an edge

It suffices to treat edges with a quadratic graph on the right. We prove that every such edge at sufficiently large scales has the **same rational function in the original coordinates** at both ends. Suppose otherwise along an infinite sequence, taking limits as above.

Use primes for right-hand quantities, with **both** \(p\)-adic valuations and archimedean logarithms normalized using the left scale throughout. Thus \(\nu=v_p/h\), \(Z'=z'_0/h\),
\[
  \nu(b')=1+2w-Z',\qquad
  \rho'=\nu(R'/b')\le(1+2w)\rho_*-2c Z',\qquad Z'\le Z_+
\]
in the limit. The marks on the right are \(S'=PS,\ T'=lS+QT\). Write \(s=\nu(D_0),\ s'=\nu(D'_0)\). Both \(D_0,D'_0\) are nonzero. For instance \(D_0=0\) forces \(b\mid A_0\), hence \(A_0=0\) by (8), impossible by coprimality.

The lift (5) gives an exact common value
\[
                         M=A_0/D_0=K/G=A'_0/(P D'_0).               \tag{10}
\]
Indeed \(A_0 G-D_0 K\) is divisible by \(b\) and has size at most \(B^{\tau+\sigma-Z+o(1)}=o(b)\) by (5) and (8). Similarly \(A'_0 G-P D'_0 K\) is divisible by \(b'\), since \(K-GS\) is divisible by \(BQ\). Its size is at most \(B^{(1+2w)\tau+\sigma-Z'+o(1)}=o(b')\), using \(1+2\sigma=2\tau\). In particular \(M\in\mathbb Z_p\) by (5).

Form the integer polynomial
\[
 \mathcal E=A(PX+lY,QY)D'(X,Y)-D(PX+lY,QY)A'(X,Y).
\]
Its constant-in-\(Y\) coefficient is zero by (10). For each coefficient, the two products have respective logarithmic upper bounds to base \(B\)
\[
 \begin{aligned}
 E_1&=1-\Delta+(d+2U)w-Z-cZ',\\
 E_2&=1-\Delta+(d-1+2\tau)w-cZ-Z'.
 \end{aligned}                                                       \tag{11}
\]
For the second product we can also use
\[
              \widetilde E_2=1-(L-\sigma)+(d-1+2\tau)w-Z-Z'.        \tag{12}
\]
An integer coefficient must vanish eventually if its limiting lower bound for \(\nu\) strictly exceeds the upper bounds for both products.

Use the residuals \(F=A-(SX+TY)D,\ F'=A'-(S'X+T'Y)D'\). Replacing \(A,A'\) by \(F,F'\) leaves \(\mathcal E\) unchanged. By (10),
\[
                         P F_0 D'_0=D_0F'_0 .                      \tag{13}
\]
Thus all coefficients have valuation at least \(1-\max(Z,Z')\) and the coefficient of \(X^dY\) has valuation at least
\[
                            1+d w-\max(Z,Z').                       \tag{14}
\]
In fact the first product in this coefficient comes from \(P^dF_0D'_1\) and \(P^{d-1}(d l F_0+QF_1)D'_0\). Use (13) for the \(lF_0\) term. The second product has valuation at least \(1+2w-Z'\). By (2), (11) and (12), the coefficient vanishes. Hence the exact derivatives at \(X=1,Y=0\) of the two rational laws agree after change of basis. In notation
\[
 N=(A_1-MD_1)/D_0,\qquad N'=(A'_1-PM D'_1)/D'_0
\]
with \(D_1=0\) for degree one, this reads
\[
                          N'=lM+QN.                                \tag{15}
\]

If \(w\le\rho_*\), the crude lower bound \(1-\max(Z,Z')\) already kills all coefficients. For \(d=2\) compare both products using \(\Delta>(1+2\tau)\rho_*+(1-c)Z_+\) and \(1+2\tau>2+2U\). For \(d=1\) use the same bound for the first product and \(L-\sigma>2\tau\rho_*\) for (12). We therefore take
\[
                             w>\rho_*> Z_+.                         \tag{16}
\]

## The second coefficient and the mixed case

For a quadratic graph the exact identity
\[
             A=D(M X+N Y)+(R/D_0^2)Y^2                             \tag{17}
\]
holds. For a linear graph the last term is zero. The right-hand identity uses \(PM,N'\). By (15) the coefficient of \(Y^2\) in \(\mathcal E\), omitting the homogenizing \(X\), equals
\[
      Q^2 R D'_0/D_0^2-P D_0 R'/(D'_0)^2                            \tag{18}
\]
if \(d=2\), and \(-D_0 R'/(D'_0)^2\) if \(d=1\).

For a quadratic graph with \(s>\rho\),
\[
              \nu(M-S)=1-Z+\rho-s,\qquad
              \nu(N-T)=1-Z+\rho-2s                                 \tag{19}
\]
in the limit. To verify this, \(D_1\) is a \(p\)-unit since \(s>0\) and the coefficients of \(D\) are not all divisible by \(p\). Substituting \(F\) for \(A\) in \(R\) shows \(\nu(F_0)=1-Z+\rho\), because the other two terms have strictly greater valuation. Now \(M-S=F_0/D_0,\ N-T=(F_1D_0-F_0D_1)/D_0^2\), proving (19). The same argument applies on the right with \(1\) replaced by \(1+2w\) and the appropriate primed quantities. If \(s\le\rho\), we only need \(\nu(M-S)\ge1-Z\). For \(s=0\) this follows from (7), and for \(s>0\) from the same resultant substitution.

Suppose first \(d=1\). Then \(s=0\) since \(D\) is a constant unit at \(p\). Both \(M-S,N-T\) have valuation at least \(1-Z\). The nonzero second coefficient has valuation
\[
                          1+2w-Z'+\rho'-2s'.                        \tag{20}
\]
If \(s'\le\rho'\) this is at least \(1-Z'\), since \(\rho'\le(1+2W)\rho_*<2w\). This lower bound also holds for \(s'\le w\). Otherwise \(s'>\max(w,\rho')\). By (19) on the right, (20) is the valuation of \(N'-T'\), strictly below that of \(M-S\) since their difference in valuation is \(w-s'<0\). But
\[
                  N'-T'=l(M-S)+Q(N-T).
\]
Hence (20) is at least \(1+w-Z\). In all cases it is at least \(\min(1-Z',1+w-Z)\). This beats \(E_1\) by (2). For the second product compare \(1-Z'\) with \(E_2\) using \(\Delta>2\tau W\), and \(1+w-Z\) with \(\widetilde E_2\) using \(L-\sigma>(2\tau-1)W\). This is a contradiction. Linear-to-quadratic edges are excluded.

## Two quadratic graphs

We now have \(d=2\). We first obtain a lower bound on \(s\) using the shared value and the resultant. Write \(M=k_0/d_0\) in lowest terms, \(d_0>0\), \(p\nmid d_0\). By (5), (6),
\[
             |k_0|\ll B^\tau Q^{-2L},\qquad
             d_0\ll B^U Q^{-\kappa}.
\]
Write \(D_0=f d_0,\ A_0=f k_0\) with \(f\in\mathbb Z\) and \(\nu(f)=s\). Then \(R/f\) is a nonzero integer with valuation \(1-Z+\rho-s\). Its three terms are \(k_0D_1^2,-A_1d_0D_1,A_2d_0D_0\). Comparing (8) and the last display with this valuation gives
\[
 \begin{aligned}
 1-Z+\rho-s
 &\le\max(\tau-2Lw+2U-2cZ,\ \tau-Z+2U-cZ-\kappa w),\\
 s-\rho &\ge 2Lw+(2c-1)Z-\rho_* .                                 \tag{21}
 \end{aligned}
\]
Here \(\kappa>2L\) and \(c<1\).

The second coefficient always has valuation at least \(1+w-\max(Z,Z')\). Indeed in the first product the only term not visibly gaining \(P\) or \(Q\) is \(l^2F_0D'_0\), for which use (13). The second product gains \(b'\). This lower bound beats \(E_1\) by (2). It also beats \(E_2\) whenever either of the two conditions holds
\[
                   Z'\ge Z \quad\text{or}\quad s\le\rho.              \tag{22}
\]
For the first condition use \(\Delta>2\tau W\). For the second, (21) gives
\[
  2\tau w+(1-c)Z\le
       \max(\tau/L,(1-c)/(2c-1))\rho_*<\Delta .
\]

When \(s>\rho\), (10), (16) and (19) imply \(s'>\rho'\). Indeed
\[
 \nu(PM-S')=1+w-Z+\rho-s<1+2w-Z'
\]
whereas \(s'\le\rho'\) would give at least \(1+2w-Z'\). Thus (19) holds at both ends. Comparing the two values and then the derivatives in (15) yields
\[
          s'-s=w+Z-Z'+\rho'-\rho,\qquad
          s'\le\max(w,s).                                          \tag{23}
\]
For the inequality put \(m=\nu(M-S)\). Then \(\nu(N-T)=m-s,\ \nu(N'-T')=m+w-s'\), and \(\nu(l(M-S)+Q(N-T))\ge\min(m,m+w-s)\).

If \(s>w\), (23) implies \(Z'\ge Z\) since \(w>\rho_*\ge\rho\). If \(s\le w\), the two terms of (18) have valuations
\[
  1+2w-Z+\rho+s'-2s=1+3w-Z'+\rho'-s,\qquad
  1+3w-Z'+\rho'+s-2s',
\]
both at least \(1+w-Z'\) since \(s'\le w\). This beats \(E_2\). We have proved in all cases that the second coefficient vanishes exactly for large edges on the sequence.

## The last coefficient

By the exact vanishing in (18),
\[
          \frac{R'}{(D'_0)^3}=\frac{Q^2}{P}\frac{R}{D_0^3},\qquad
          3(s'-s)=w+Z-Z'+\rho'-\rho .                               \tag{24}
\]
If \(s>\rho\), comparison with (23) gives \(s'=s,\ Z'\ge Z\). In particular we now always have (22).

It remains to prove a valuation lower bound \(1+w-\max(Z,Z')\) for the last coefficient. This suffices by exactly the comparisons in (22). If \(s'\le s\), apply (13) to \(l^2 F_0D'_1\), using
\[
                         \nu(F_0)\ge1+w-Z'+s-s' .
\]
All other terms in the first product gain \(Q\), and the second product gains \(b'\). This handles in particular \(s>\rho\).

If \(s'>s\), then \(s\le\rho<w\). By (17) and (24) the coefficient is
\[
 \frac{Q^2 R}{P D_0^3}
      \big(PD_0D'_1-(lD_0+Q D_1)D'_0\big).
\]
Its valuation is at least
\[
      1+w-Z+\rho-3s+\min(w+s,s+s',w+s')\ \ge\ 1+w-Z,
\]
as desired. Thus \(\mathcal E=0\) at all sufficiently large edges with a quadratic right endpoint, contradicting the choice of sequence.

## Stabilization and conclusion

Since a linear graph cannot be followed by a quadratic one at any sufficiently large edge, all sufficiently large balanced powers are linear, or they are all quadratic. In the latter case all the rational laws in the original coordinates \((x,y)\) are identical by \(\mathcal E=0\). Write that fixed law as \(A_*(x,y)/D_*(x,y)\) in coprime integer homogeneous forms of degrees two and one. At every such balanced power choose one retained sample with \(x\) a unit at \(p\). This is possible since the first coordinates of the basis are not both divisible by \(p\), so at most one residue class of the menu is forbidden. The sample is primitive since its common coordinate divisor divides the basis determinant \(B\). Also its height \(H_0\) is at least \(H/(4p)\).

The common divisor of \(A_*(x,y),D_*(x,y)\) divides the fixed nonzero resultant, using both affine charts and primitivity. By compactness on \(\max(|x|,|y|)=1\) and the absence of a common real projective zero,
\[
       \max(|K_i|,G_i H_0)\gg
       \max(|A_*(x,y)|,|D_*(x,y)|H_0)\gg H_0^2 .
\]
But (3) and \(H_0\ge H/(4p)\) give \(o(H_0^2)\) on the left. Thus the eventual graphs are linear. The original samples in any sufficiently large fixed initial menu have at most three discarded indices, so the hypothesis of the linear bridge holds. Its contradiction finishes the proof.
