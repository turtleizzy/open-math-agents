# The inverse-tangent quartic at a rational representation of 114

Let \(A=(-36,19,35)\), \(P=A/3\), and \(F(t)=t_0^3+t_1^3+t_2^3\). Then \(F(A)=27\cdot114\). **There is no rational point of the cubic surface \(F(R)=114\) whose tangent line through \(P\) meets the surface twice at \(R\) and once at \(P\).** The plane quartic parametrizing the possible tangent directions has points over \(\mathbb R\) and every \(\mathbb Q_p\), and has no rational point. This result excludes one particular way of constructing an integer representation of 114.

## The curve and the 27 line evaluations

Put \(L(t)=\sum A_i^2t_i\) and \(B(t)=\sum A_it_i^2\). After the known root at \(A\) is removed from \(F(A+\lambda t)-F(A)\), the residual quadratic is \(3L+3B\lambda+F\lambda^2\). A repeated root gives the projective curve
\[
 C:\quad 4LF=3B^2.
\]
Here and below \(F\) without an argument means \(F(t)\). The common zero \(L=B=F=0\) would give a line of the diagonal cubic through \(P\). Over an algebraic closure of characteristic different from 2 and 3, the lines pair the four coordinates into two proportional pairs, with the corresponding cubic terms cancelling. To see this, restrict the four coordinates to linear forms on the line. The cubes of up to four pairwise nonproportional forms are linearly independent by the Vandermonde determinant. Each proportionality class must therefore cancel. None of the three quantities \(A_j^3+A_k^3\) vanish, so no such line contains \(P\).

Use \(K=\mathbb Q(\alpha)\) with \(\alpha^3=114\) and \(M=K(\zeta)\) with \(\zeta^2+\zeta+1=0\). Let \((i,j,k)\) run over the three cyclic permutations of \((0,1,2)\). For \(\eta^3=1,\ \beta^3=114\), set
\[
 b_{i,\eta,\beta}=(A_j+\eta A_k)t_i-(A_i-3\beta)(t_j+\eta t_k).
\]
This is the direction of the plane spanned by \(P\) and the surface line \(X_i=\beta D,\ X_j+\eta X_k=0\), for the projective surface \(F(X)=114D^3\). At a rational point of \(C\) each \(b\) is nonzero. The independence of \(1,\beta\) over \(\mathbb Q(\eta)\) gives \(t_j+\eta t_k=t_i=0\) at any zero. If \(\eta\ne1\) this is impossible. If \(\eta=1\), it gives \(F=0,\ B=(A_j+A_k)t_j^2\ne0\).

We use the squareclass \(b/h\), where \(h=L\) or \(3F\), choosing a nonzero one. The choices agree whenever both exist by \(L(3F)=(3B/2)^2\). Rescaling \(t\) preserves the class. For each \(i\) the classes have two Galois orbits, represented by \(c_i=b_{i,1,\alpha}/h\in K^\times/K^{\times2}\) and \(d_i=b_{i,\zeta,\alpha}/h\in M^\times/M^{\times2}\).

## Product identities

For \(Q(w,r)=3w^2L-3wrB+r^2F\), the curve equation gives \(4LQ=3(2wL-rB)^2\) and \(4FQ=(2rF-3wB)^2\). Each of the following products of three line evaluations divided by \(h^3\) therefore has the stated squareclass:

| Three factors | Squareclass |
| --- | --- |
| Fix \(i,\eta\), run over the three \(\beta\) | \(3(A_j+\eta A_k)\) |
| Fix \(i,\beta\), run over the three \(\eta\) | \(-3(A_i-3\beta)\) |
| Choose \(U_0=1,\ U_1^3=U_2^3=1,\ \gamma^3=114\); use \(\beta_i=\gamma/U_i,\ \eta_i=U_k/U_j\) in the \(i\)-th factor | \(\sum U_iA_i-3\gamma\) |

For the first row the unnormalized product equals \((A_j+\eta A_k)Q(t_j+\eta t_k,A_j+\eta A_k)\). For the second it equals \(-(A_i-3\beta)Q(t_i,A_i-3\beta)\). For the last row replace \(A_i,t_i\) by \(U_iA_i,U_it_i\). This leaves \(L,B,F\) invariant and multiplies the product by \((U_0U_1U_2)^2\). In the transformed coordinates three times the product equals \(WQ(\sum U_it_i,W)\), with \(W=\sum U_iA_i-3\gamma\). The divisions are legitimate at a rational direction because its line evaluations are nonzero and the displayed constants are nonzero. Lean checks the three polynomial identities, both square identities and the implication from a tangent. [Lean file](../InverseTangentBitangents.lean)

## Support of the global classes

The possible odd valuations lie above
\[
 S=\{2,3,17,19,199,307,2341\}.
\]
Indeed the three pair sums of cubes are \(49734=2\cdot3^4\cdot307\), \(-3781=-19\cdot199\), and \(-39797=-17\cdot2341\). At \(p\notin S\) choose primitive local coordinates for \(t\). The same Vandermonde argument in the residue field rules out \(L=B=F=0\), so one can take \(h\) a unit. In the second product row, \(A_i-3\beta\) is a unit for every \(\beta\).

No two factors of that row vanish simultaneously in the residue field. Two zeros would force \(A_jt_i-(A_i-3\beta)t_j=A_kt_i-(A_i-3\beta)t_k=0\), so \(t\) is proportional to \(A-3\beta e_i\). At that direction \(\lambda=-1\) is a simple residual root since the derivative of \(F(A+\lambda t)\) there is \(3(3\beta)^2(A_i-3\beta)\ne0\). This contradicts the repeated-root condition. Thus the entire valuation of the product is the valuation of the only possible nonunit, and the product identity makes it even. The extension from \(K\) to \(M\) is unramified outside 3, so the same parity conclusion holds in \(K\).

PARI/GP's unconditional \(\texttt{bnfcertify}\) gives \(\mathrm{Cl}(K)\cong C_3\) and \(\mathrm{Cl}(M)\cong C_3^2\). For each field take the roots of unity modulo squares, fundamental units, and one generator of the cube of each prime ideal above \(S\). These span every class with even valuations outside \(S\): remove the valuations at \(S\) modulo two using those prime cubes, then the remaining divisor is twice an ideal divisor; its half is principal because the class group has odd order. There are 16 generators over \(K\) and 28 over \(M\). The sextic vectors use the basis \(1,\alpha,\alpha^2,\zeta,\alpha\zeta,\alpha^2\zeta\) and carry an explicit denominator. [PARI certificates](fields.gp) and [generator data](generators.json)

## The finite obstruction

The six unknown squareclasses amount to \(3(16+28)=132\) bits. At each of \(61,181,211,229,313,367,409,457\), both fields split completely. Evaluating the quadratic characters of the three product rows gives affine linear equations over \(\mathbb F_2\). Their common solution space has dimension 27.

At \(199,307,2341,17\), enumerate the projective quartic directions modulo \(p\). For every linear factor which is nonzero modulo \(p\), match both valuation parity and square character of its unit, after division by \(h\). A zero factor imposes no condition. When both \(L,F\) vanish modulo \(p\), try all four rational local squareclasses for \(h\). These choices allow extra classes and therefore preserve all possible rational points. The prime 17 uses the unramified quadratic residue extension as well as its rational factor. Its quadratic character is computed by taking the norm to \(\mathbb F_{17}\). All comparisons with direction data use only first-order reduction modulo the prime. To distinguish valuation parity and unit characters of the fixed field generators, the rational roots of their defining polynomials are Hensel-lifted to \(p^6\), exceeding all required valuations.

| Constraints through | Global candidate count |
| --- | ---: |
| Tritangent equations | \(2^{27}\) |
| 199 | 1,114,112 |
| 307 | 9,248 |
| 2341 | 128 |
| 17 | 4 |

In all four cases \(c_1\) is either \(-3\) or \(-3\epsilon\), where \(\epsilon=61561-13758\alpha+219\alpha^2\).

At 2, every primitive solution of the quartic congruence modulo 8 has \((t_0,t_1,t_2)\equiv(1,0,0)\pmod2\). Lean checks all residues. Thus \(F\) is odd, \(q=t_2+t_0\) is odd, and \(b_{1,1,\alpha}=-t_1-19q+3\alpha q\). The polynomial \(T^3-114\) is Eisenstein at 2, giving the full local integer ring \(\mathbb Z_2[\alpha]\). In its reduction \(\mathbb F_2[\alpha]/(\alpha^3)\), the unit \(b_{1,1,\alpha}/(3F)\) is \(1+\alpha\). Both remaining classes have a unit representative with zero linear coefficient. Every square in this algebra also has zero linear coefficient. Their product cannot equal \(1+\alpha\), a contradiction.

## Local points and verification

Projection from \(P\) gives the blowup of the cubic at \(P\) as the incidence surface of residual quadratic roots over the plane of directions. At primes \(p\notin S\) the cubic and its blowup are smooth, and no entire line through \(P\) is contained in the cubic. Hence the incidence is a finite double cover. Near a repeated root an affine coordinate gives the cover as \(v^2=\text{unit}\cdot(3B^2-4LF)\) by completing the square. Smoothness of the cover gives smoothness of the branch quartic. For \(p\ge37\), the genus-three Hasse–Weil bound \(p+1-6\sqrt p>0\) gives a smooth finite-field point and therefore a local lift. At every prime below 37 and at 199, 307 and 2341 the verifier supplies an explicit projective direction satisfying the strict one-variable Hensel inequality. Over the reals, \(3B^2-4LF\) is negative at \(t=(1,0,0)\) and positive at \(t=(0,35^2,-19^2)\), so there is a projective real point.

Run \(\texttt{python3 verify.py --gp /path/to/gp}\) from this directory with PARI/GP 2.15.4 to regenerate the two field bases and check the sieve. Running without the GP option checks the finite calculation using the stored bases. The verifier uses only Python's standard library. The number-field certificates, sieve, and local-to-global mathematical deduction are outside the Lean kernel. The general use of bitangents in descent on plane quartics is described by Bruin, Poonen and Stoll. [Verifier](verify.py), [Lean identities and congruences](../InverseTangentBitangents.lean), and [Generalized explicit descent and its application to curves of genus 3](https://arxiv.org/abs/1205.4456)

## Tangents starting at the same point

There is also no second point with denominator dividing three on any rational tangent starting at (A/3). In particular, both directions of the tangent operation restrict this seed.

The lattice (sum A_i^2 t_i=0) has basis (U=(-2,-3,3), V=(217,-287,-145)); their cross product equals the primitive integer normal ( (1296,361,1225)). Write a primitive direction (t=uU+vV) with coprime (u,v). If the output has denominator dividing three then (A+kt) is integral, hence (k) is an integer. The cubic equation gives (k=-g(u,v)/f(u,v)) at a distinct third intersection, where
[
egin{split}
 f &= -8u^3-9060u^2v-834630uv^2-16470215v^3,\
 g &= 1026u^2+100548uv+1817046v^2.
end{split}
]
Thus (fmid g), and (f
eq0) for a distinct finite third point. For coprime (u,v) the common divisor of the two values divides their homogeneous resultant. Indeed at each prime either (u) or (v) is a unit, so the usual resultant Bézout identity applies in one of the two projective charts. The absolute resultant is (2^3,3^{15},17,19^3,199,307,2341) with 4096 positive divisors. Negating ((u,v)) if necessary gives (f>0).

In each chart modulo (2^8,3^{10},7^4,19^3), keep a direction if (v_p(g)gemin(v_p(f),k)) modulo (p^k). A unit scaling of the direction multiplies (f) by a unit cube, so retain only resultant divisors in the valuation and unit cube classes actually attained. This leaves four right-hand sides (1,1160767,13655053,2431318121). PARI/GP's unconditional Thue solver finds the equation (f(u,v)=m) has no integer solutions for any of the four values. The certificate runs with (	exttt{gp -fq outgoing.gp}). [Exact sieve and Thue calculations](outgoing.gp)


For the lower bound of 12, the tangent-plane polar at an integral-at-three target is nonzero modulo three. Indeed the center numerator reduces to a permutation of \((0,1,-1)\), and any primitive target of denominator prime to three has three equal nonzero residues in its numerator. Hence every tangent output denominator is a multiple of three. To test denominator dividing \(3s\), replace the condition \(f\mid g\) by \(f\mid sg\); the absolute resultant is multiplied by \(s^3\). For \(s=1,2,3,4\) the same local sieve leaves respectively 4, 4, 4, 8 right-hand sides. The single surviving primitive direction has \((u,v)=(-1,0)\) up to sign, at \(s=4\). Substitution gives the stated point of exact denominator 12. [Checked ternary polar](../SecantsAtThree.lean) and [complete outward calculation](outgoing.gp)
