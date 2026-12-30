# Bridging the gaps when the local laws are linear

This is a paper argument for the centered-row problem. It allows arbitrary excursions of the two successive minima between balanced powers of a single prime. The additional hypothesis concerns the **degree of the graph at the balanced powers**. Removing that hypothesis remains open.

Use \(F(X)=\sum_{i=0}^2X_i^3,\ J(X)=(X_i^2)_{i=0}^2\), and maximum norms. Let \(n\) be an integer noncube. Suppose integer triples \(T(q)\) for **all** positive integer moduli satisfy
\[
 q\mid r\Rightarrow T(q)\equiv T(r)\pmod q,\qquad
 F(T(q))\equiv n\pmod {q^2},\qquad \|T(q)\|\ll q^{1+\eta_0},
 \qquad \eta_0<2/5 .
\]
Let \(A/D\) be a rational center in lowest terms, \(D>0\), meaning \(DT(q)\equiv A\bmod q\) for \(q=1+Ej\), \(j\ge0\), with \(E>0\) fixed. Suppose there is a prime \(p\mid D\), and permute the coordinates so \(p\nmid A_0\). We enlarge \(E\) by a factor of \(pD\) if needed.

The argument for this prime requires no assumption about any other prime of \(D\) or \(E\). In particular it applies to the case \(D=p^e\).

## The scalar test

Here are the ingredients of the short-vector argument from `Dec29RootBarrier.md` and `Dec29ICNCenter.md`. The center condition implies \(F(A)=nD^3\) and \(DT(g)\equiv A\bmod g\) for every \(g\) coprime to \(E\), by using multiples congruent to 1 modulo \(E\). For each fixed \(a<1-\eta_0\), the following holds for large \(q\):
\[
 v\equiv cJ(T(q))\pmod q,\quad \|v\|\ll q^a
 \quad\Longrightarrow\quad v\cdot(DT(q)-A)=0.                       \tag{1}
\]
Indeed Taylor expansion gives \(q^2\mid3v\cdot(T(qm)-T(q))\). For all \(m=O(\log q)\) the size hypothesis forces this dot product to vanish. For \(m=1+Ei\) this makes the discrepancy divisible by \(m\). The least common multiple of \(1+Ei\), \(2j\le i\le3j\), is at least \(2^j\), as in `Dec29SevenProgression.lean`. Choosing \(j\) a sufficiently large fixed multiple of \(\log q\) proves (1).

Let \(\xi\in\mathbb Z_p^3\) be the compatible limit, \(F(\xi)=n\), and \(W=A-D\xi\). Take \(B=p^h\), \(q=B(1+EB)\), \(v=BJ(A)\) in (1). This gives \(W\cdot J(A)=0\). We also have
\[
                      W\cdot J(\xi)\ne0.
\]
Indeed if it vanished the whole line between \(A\) and \(D\xi\) would have constant cubic sum, by both tangent conditions and equality of the two cubic sums. Write the line as \(A+tW\). Since \(A_0,W_0\) are units, eliminating from \(J(A)\cdot W=A\cdot J(W)=F(W)=0\) gives \(F(A)(F(A)-A_1^3)(F(A)-A_2^3)=0\), as in `Dec29BlockEliminate.lean`. Each option makes \(n\) a cube.

Thus \(R_i=A_0^2\xi_i^2-\xi_0^2 A_i^2\), \(i=1,2\), cannot both vanish. Order them so
\[
 R_1=p^e u,\quad u\in\mathbb Z_p^\times,\qquad
 r=R_2/R_1\in\mathbb Z_p,\qquad s=\xi_0^2/u .
\]
Here \(e\) denotes the valuation of \(R_1\) independently of any denominator exponent. Put
\[
 \Lambda_B=\{(x,y)\in\mathbb Z^2:y\equiv r x\bmod B\},
 \qquad z(w)=s x\quad (w=(x,y)).
\]
The lattice has determinant \(B\). At arbitrarily large \(B\), the following configuration is forbidden, for fixed \(a<1-\eta_0\), \(\epsilon>0\):
\[
 \begin{gathered}
 w=(x,y)\in\Lambda_B,\quad x\ne0,\quad G,g>0,\quad g\mid G,\quad(g,E)=1,\\
 K\equiv G z(w)\pmod B,\qquad
 \max(G\|w\|,|K|)\ll(Bg)^a,\qquad
                  G|x|\ll B^{1-\epsilon}.                          \tag{2}
 \end{gathered}
\]
Use \(v=K J(A)+p^eG(0,x,y)\) at \(q=Bg\). It is a gradient multiple modulo \(g\). Modulo \(B\) it is \(G x A_0^2 J(\xi)/u\), so (1) applies by the Chinese remainder theorem. But modulo \(B\) the discrepancy is, up to sign, \(Gx\) times the fixed nonzero \(p\)-adic number \(A_0^2W\cdot J(\xi)/u\). Its valuation is less than \(h\) by the last size bound. In particular \(r\) must be irrational. Otherwise fix a nonzero pair with \(y=r x\), use one-dimensional pigeonholing to obtain \(1\le G\ll\sqrt B,\ |K|\ll\sqrt B\), and use (2) with \(g=1\).

## Balanced powers and local samples

Set \(H=\sqrt B\) and \(c=1/(4p)\). Call \(B=p^h\) balanced if the shortest nonzero vector of \(\Lambda_B\) has norm at least \(cH\). There are infinitely many balanced powers. Otherwise at every consecutive pair of large powers the respective shortest vectors would have determinant of absolute value at most \(2c^2\sqrt p B<B\), divisible by \(B\). A fixed primitive line would then contain all of them. On such a line with primitive generator \((x,y)\), the required multiplier is divisible by \(p^{h-v_p(y-rx)}\) for large \(h\), a contradiction.

At each balanced power take any basis \(u,v\) of determinant \(B\) and size \(O_p(H)\). Such bases exist by extending a shortest vector, then subtracting multiples of it from the second vector. We explain the precise choices across a gap below. The following scalar lifts exist for each \(w=u+jv\) with \(j\) in any fixed finite set:
\[
 K_j\equiv G_j z(w)\pmod B,\qquad
       0<G_j\ll B^{1/4-\delta},\qquad |K_j|\ll B^{3/4-\delta}          \tag{3}
\]
for a fixed \(\delta>0\). The ratios \(K_j/G_j\) are unique under these bounds because the cross-difference is \(o(B)\) and divisible by \(B\). Every \(w\) here has \(x\ne0\), since otherwise \(B\mid y\) and \(\|w\|\ll H\).

For details take \(a\in(3/5,\min(1-\eta_0,5/8))\) and \(L=(a-1/2)/(1-a)\), so \(1/4<L<1/3\). Given an integer representative \(Z\) of the mark, choose coprime \(d,b\) with \(1\le d\le M=\lfloor B^L\rfloor\) and \(|dEZ-b B|\le B/M\) by Dirichlet approximation. If \(d\ge B^{1/2-L}\), choose \(M\le m<M+d\) with \(\lfloor dZ/B\rfloor+m b\equiv0\bmod d\), and put
\[
   G=g=1+Em,\qquad K=\frac{(dZ\bmod B)+m(d E Z-bB)}{d}.
\]
This gives \(K\equiv GZ\bmod B\). Both \(G\|w\|,|K|\) are \(O(B^{1/2+L})=O((Bg)^a)\), contradicting (2). In the remaining case \(G_j=Ed,\ K_j=d E Z-bB\) have (3) with \(\delta=L-1/4\).

## The local linearity hypothesis and the theorem

Take \(N\) large enough that
\[
                 (1/4-\delta)N/(N-1)<1/4 .
\]
**Hypothesis.** At every sufficiently large balanced \(B\), for some short basis and some fixed finite menu of distinct integer indices \(j\), at least \(N\) of the ratios in (3) lie on one rational line
\[
                         K_j/G_j=\alpha+j\beta .
\]
Both the line and the chosen subset may vary with \(B\). This hypothesis would hold, for instance, if the local interpolation graphs of the ladder argument reduced to linear polynomials on every sufficiently large balanced power, with enough samples after discarding exceptional zeros. One can take larger fixed menus.

**Theorem.** Under this hypothesis the prime \(p\mid D\) is impossible.

We first put the local law in a form independent of the short basis. Let \(L\) be the rational linear form with \(L(u)=\alpha,\ L(v)=\beta\). Let \(D_B>0\) be the smallest integer such that for every \(w\in\Lambda_B\)
\[
        D_B L(w)\in\mathbb Z,\qquad
        D_B L(w)\equiv D_B z(w)\pmod B.                               \tag{4}
\]
It exists by clearing denominators and multiplying by \(B\). Every integer with these properties is a multiple of \(D_B\), since they specify a subgroup of \(\mathbb Z\). Write \(\|L\|\) for the maximum norm of the coefficients in the **original** coordinates \(x,y\). There is a \(\delta'>0\) independent of \(B\) with
\[
       D_B\max(1,\|L\|)\ll B^{1/4-\delta'}.                            \tag{5}
\]

Indeed choose \(N\) successful indices. For each prime \(\ell\) and any two chosen indices \(i,j\), the integer \((i-j)\operatorname{lcm}(G_i,G_j)\) satisfies (4), by taking the two integer linear combinations that recover \((i-j)u,(i-j)v\). Thus at most one chosen multiplier has \(\ell\)-adic valuation less than \(v_\ell(D_B)-v_\ell(C)\), where \(C\) is the least common multiple of the absolute differences in the fixed menu. It follows that
\[
                    D_B^{N-1}\mid C^{N-1}\prod_j G_j.
\]
Set \(M_j=\max(G_j,|K_j|/H)\). All but at most one of the ratios \(M_j/G_j\) are \(\gg\max(1,\|L\|)\). Indeed two values \(\alpha+j\beta\) at distinct indices bound \(\alpha,\beta\) with a fixed constant, and the basis inverse has norm \(O(1/H)\). The product of the \(M_j\) now gives (5) by (3) and the choice of \(N\). In particular the estimates in (4) and (5) hold on **any** other short basis of the same lattice.

## Adapted bases on opposite sides of a gap

Let \(B=p^h<B'=p^{h'}\) be consecutive balanced powers and write
\[
                 H=\sqrt B,\qquad R=\sqrt{B'/B}.
\]
We can take short bases of determinants \(B,B'\), respectively, in the form
\[
                   (u,v),\qquad (P u,a u+Qv),
             \qquad PQ=R^2,\quad P,Q\asymp_p R,\quad |a|\ll_p R,        \tag{6}
\]
with \(P,Q\) positive powers of \(p\), allowing exponent zero, and \(u\in\Lambda_{BQ}\).

If \(h'=h+1\), choose \(u\) from a short basis of \(\Lambda_B\) outside \(\Lambda_{B'}\), since the latter has index \(p\). Set \(P=p,Q=1\). Then \(pu\) is primitive in \(\Lambda_{B'}\), as is seen by writing it in the original basis of \(\Lambda_B\). For a longer gap all shortest vectors at the intervening unbalanced powers are on one line by the determinant argument above. Take its primitive integer generator \(u=(x,y)\). Let \(j=v_p(y-rx)\); the shortest vector on this line in \(\Lambda_{p^i}\) has length \(p^{\max(0,i-j)}\|u\|\). Necessarily \(h<j<h'\). For \(j\le h\) the length at \(h+1\) would be at least \(pcH\). For \(j\ge h'\) the length at \(h'\) would still be below \(c\sqrt{B'}\). Put \(Q=p^{j-h}\), \(P=p^{h'-j}\). Using the first and last unbalanced powers gives
\[
         cH\le\|u\|<c\sqrt p H,\qquad
         cHR\le P\|u\|<c\sqrt p HR .
\]
This proves the scale claims. The chosen first vectors are primitive in their respective lattices by construction.

In both cases extend each first vector to a basis and reduce the second by it. The determinant and the size of the first vector give the required bounds. Expressing the right second vector in the left basis gives exactly (6), by taking determinants and using the size of the left inverse basis.

## One shared value and an upper bound on the gap

For any \(p\)-power \(1\le S\le\min(Q,H^{1/2})\), use the vector \(u\) at modulus \(M=BS\). The scalar argument supplies
\[
        K\equiv G z(u)\pmod M,\quad
        0<G\ll H^{1/2} S^{-1/2},\qquad |K|\ll H^{3/2} S^{-1/2}.        \tag{7}
\]
To see this, use the same Dirichlet split with approximation length \(\lfloor H^{1/2}S^{3/2}\rfloor\) and denominator cutoff \(H^{1/2} S^{-1/2}\). In the large case \(g=G\asymp H^{1/2}S^{3/2}\), and the two costs are
\[
           O(H^{3/2} S^{3/2})=O((Mg)^{3/5}).
\]
Their ratio to \(M\) is \(O(H^{-1/2}S^{1/2})\ll H^{-1/4}\), a fixed power saving in \(M\). This contradicts (2) with \(a=3/5\). The small case gives (7). The first coordinate of \(u\) is nonzero, by the size argument at \(B\).

If \(Q\ge H^{1/2}\), take \(S\asymp_p H^{1/2}\) in (7). This violates (2) with \(g=1\). We may therefore use \(S=Q\). Again by (2) with \(g=1\),
\[
                H^{3/2} Q^{-1/2} \gg (H^2 Q)^{3/5},
                \qquad Q\ll H^{3/11}.                               \tag{8}
\]
All these assertions are for sufficiently large balanced \(B\). In particular \(R\ll H^{3/11}\).

Write the two local laws as \(L,L'\), their multipliers as \(d,d'\), and set
\[
   A_1=d L(u),\quad V=dL(v),\qquad
   A_1'=d'L'(P u),\quad V'=d'L'(a u+Qv).
\]
These letters denote integer coefficients here. The lift (7) at \(S=Q\) gives
\[
                        L(u)=K/G=L'(u).                              \tag{9}
\]
In detail \(A_1 G-d K\) is divisible by \(B\) and is \(O(B^{1-\delta'}Q^{-1/2})\) by (5) and (7). Likewise \(A_1'G-d'P K\) is divisible by \(B'=BPQ\) and is \(O(BR(B')^{-\delta'})\). Both vanish.

## A change costs more than the available gap

Let \(g=\gcd(d,d')\) and \(U=\min(\max(1,\|L\|),\max(1,\|L'\|))\). We first record two integrality points, including at \(p\). Since \(A_1'\equiv d' P z(u)\bmod BPQ\), the integer \(A_1'\) is divisible by \(P\), and
\[
                 A_1'/P=d' L(u)\equiv d' z(u)\pmod{BQ}.
\]
By Bézout with the left mark \(A_1\), the rational number \(gL(u)\) is an integer congruent to \(g z(u)\bmod B\). Thus (2) at \(B\) with multiplier \(G=g\) and coprime divisor **one** gives
\[
                            gU\gg H^{1/5}.                           \tag{10}
\]
Indeed both costs are \(O(gUH)\), so if \(gU\le H^{1/5}\) then both are \(O(B^{3/5})\) and the last size condition is automatic.

Consider the integer
\[
                 \Omega=d(V'-a A_1'/P)-Qd' V .
\]
The quantity in parentheses is congruent to \(Qd'z(v)\bmod BQ\), while \(V\equiv d z(v)\bmod B\). Divide the two integer coefficients \(d,d'\) in \(\Omega\) by \(g\) **before** reducing modulo \(BQ\). This proves \(BQ g\mid\Omega\), even if \(p\mid g\). By (9),
\[
                 \Omega=Qdd'(L'(v)-L(v)).
\]
Consequently a change of law implies \(\Omega\ne0\), since \(u,v\) are independent. On the other hand (5) and \(\|v\|\ll H\) give
\[
 \begin{aligned}
      g U
      &\le \frac{|\Omega|U}{BQ}
       \ll \frac{d d'\max(1,\|L\|)\max(1,\|L'\|)}{H}
       \ll R^{1/2}
       \ll H^{3/22}.
 \end{aligned}
\]
This contradicts (10), since \(3/22<1/5\).

Thus the rational linear law is identical at all sufficiently large balanced powers, regardless of the intervening unbalanced powers. Clear its fixed denominator by writing \(L(x,y)=(a_0 x+a_1 y)/m\) with integer coefficients and \(m>0\). At every balanced power we can use a short basis vector having \(p\)-unit first coordinate, since \(\Lambda_B\) projects onto \(\mathbb Z\) in the first coordinate. By (4)
\[
                   d(a_0+a_1r-ms)\equiv0\pmod B .
\]
Since \(d\ll B^{1/4}\), arbitrarily large such \(B\) give \(a_0+a_1r=ms\) in \(\mathbb Z_p\). Now the same short vector at each balanced \(B\) admits the constant multiplier \(m\) and lift \(a_0x+a_1y=O(H)\), violating (2) with coprime divisor one. This proves the theorem.

The argument only compares local laws that are linear at **both** ends of the gap. A nonlinear rational interpolation graph need not give a common small multiplier valid on the whole lattice. The local linearity assumption has not been derived from the row hypothesis.
