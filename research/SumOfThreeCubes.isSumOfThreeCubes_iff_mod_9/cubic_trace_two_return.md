# Removing two and three from the rational return

For every integer \(k\) with \(3\nmid k\), the cubic-conjugate construction gives an explicit **ordinary** rational triple of level \(3k\) whose common denominator is coprime to six. When \(k\) is odd it suffices to change the index of the Fermat point in the two-chord return. When \(v_2(k)\) is one or two, one further chord with a rational Richmond triple suffices. Higher valuations reduce by cube scaling. The accompanying algorithm can also remove an arbitrary prescribed finite set of further primes. New denominator primes may enter. [All finite primes](richmond_finite_prime_return.md) · [Exact implementation](cubic_trace_two_return.gp) · [Original return at three](cubic_trace_quadratic_return.md)

## Odd parameters

By negation assume \(k\equiv1\bmod3\), and use the original notation \(d=k-1,\ \delta^2=-6\). At \(k=1\) take the diagonal. Otherwise let \(a=v_3(d)\), \(b=v_2(d)\), \(o=b-1\ge0\). The old finite quadratic mark is \(Q=(x+\delta u,x-\delta u,x+v)\). Here \(x\) is a 2-adic unit and \(v_2(u)=o,\ v_2(v)=o+2\). Indeed, if \(b=1\), the three expressions \(d^2+24,d^2-72,d^2+12d+24\) have valuation two. If \(b\ge2\), they have valuation three. In the numerator of \(x\), the unique term of least valuation is \(9d^2\) at \(b=1\) and 24 at \(b\ge2\). [Explicit finite coordinates](cubic_trace_quadratic_return.md)

For any integer \(t\) take \(j=3^a2^o(1+6t)\) and calculate \((X,Y)=[j](-1,1)\) on \(Y^2=X^3+2\). Put \(m=-1/X\), \(c=\pm X/Y\), \(g=mc\). At three, the original depth calculation and the choice of sign still apply. The residue of \(c/3^a\) for a given sign is unchanged as \(t\) varies: a formal parameter of positive depth multiplied by the group index \(1+6t\) is unchanged modulo its next depth. At two, the odd multiples reduce to the nonidentity smooth point \((1,1)\) of the cuspidal special fiber; the reduction group of smooth points has order two. The double is \((17/4,-71/8)\) of formal depth one. The integral formal doubling series starts \(2z+O(z^3)\), so further doublings increase every positive depth exactly once; an odd multiplier preserves it. Consequently \(v_2(c)=o\), \(v_2(m)=2o\), including when \(o=0\). [Formal group and reduction](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf)

Use the direction \(V=(1+\delta g,-\delta c,-1+\delta g)\) and the residual point \(R=Q+sV\), with \(s=-J/H\), \(J=\sum Q_i^2V_i\), \(H=\sum Q_iV_i^2\). Write \(H=H_0+\delta H_1\), \(J=J_0+\delta J_1\). Direct expansion gives
\[
\begin{aligned}
H_0&=2x+v-6((2x+v)g^2+xc^2)-12ug, &
H_1&=u(1-6g^2+6c^2)-2vg,\\
J_0&=-2xv-v^2-6u^2-12xu(g+c), &
J_1&=(x^2-6u^2)(g-c)+(x+v)^2g+2xu .
\end{aligned}
\]
For \(s=A+\delta B\), write \(R_i=r_i+\delta w_i\). Its imaginary coefficients are \((u+B+Ag,-u-Ac,-B+Ag)\); its real coefficients are \((x+A-6Bg,x+6Bc,x+v-A-6Bg)\). [Checked expansions and modular cases](CubicTraceTwoReturn.lean)

If \(o=0\), \(H_0=0, J_0=2\bmod4\) and both \(H_1,J_1\) are odd. The norm \(H_0^2+6H_1^2\) has valuation one. The real and imaginary numerators of \(J\bar H\) have valuation one too, so \(A,B\) are odd. Therefore \((w_1,w_2,w_3)=(1,0,0)\bmod2\), with integral real coordinates. The last rational chord
\[
 Z=r-3\frac{\sum r_iw_i^2}{\sum w_i^3}w
\]
is integral at two.

If \(o\ge1\), \(v_2(H_0)=1,\ v_2(H_1)=o,\ v_2(J_0)\ge2,\ v_2(J_1)=o\). The last equality follows since \(-x^2c\) is the unique term of valuation \(o\). The norm of \(H\) has valuation two. Hence \(A\) is even and \(v_2(B)=o-1\), using \(J_1H_0-J_0H_1\) in the imaginary numerator. Normalize \(W=w/2^{o-1}\); its first and third entries are odd and the second is even. Since \(w_1+w_3=u+2Ag\), the sum \(W_1+W_3\) has valuation one. An odd cube is equal to its argument modulo four, giving \(v_2(\sum W_i^3)=1\). The numerator \(\sum r_i W_i^2\) is even since \(r_1\equiv r_3\bmod2\). The final chord is unchanged by rescaling \(w\) and is again integral. The argument applies to either choice of the sign of \(c\), so it preserves the previous condition at three.

## Even parameters

Remove \(2^{3\lfloor v_2(k)/3\rfloor}\) from \(k\) and restore this factor by scaling the eventual three coordinates. It remains to handle \(v_2(k)=1,2\). Take the earlier rational 3-integral return \(A\). If it is already 2-integral, stop. Otherwise take the Richmond mark \(B\) at \(r=1\): with \(u=k/3\), its third coordinate is \(1+u\) and its other two have denominator dividing the denominator from \(u\) and \(u^2-u+1\). It is integral at two since the latter polynomial is odd on \(\mathbb Z_2\), and has a pole at three. The mixed-chord theorem therefore makes \(A\star B\) integral at three and in particular affine. [Richmond formula](affine_target_sections.md) · [Mixed chords at three](SecantsAtThree.lean)

The corresponding 2-integral conclusion at \(v_2(n)=1\) was already proved. Here is the missing case \(v_2(n)=2\). At two write the primitive pole as \(P=(a,b,c,d)\), with \(a,b\) odd, \(c,d\) even after permuting coordinates. Write the integral point as \(Q=(x,y,z,1)\) in \(\mathbb Z_2\). Then \(a+b=0\bmod8\) since odd cubes equal their arguments modulo eight. Put
\[
 M_1=a^2x+b^2y+c^2z-nd^2,\qquad M_2=ax^2+by^2+cz^2-nd.
\]
The valuation \(r=v_2(M_1)\) is at most two. Indeed if eight divides it, then \(x+y\) is even, so \(z\) is even; thus \(c^2z=0\bmod8\) and \(x+y=0\bmod8\). Since \(x^3+y^3\) is divisible by \(x+y\), the cube sum would vanish modulo eight. Parity gives \(M_1\equiv M_2\bmod2\). If four divides \(M_1\), then \(x+y=0\bmod4\); the entries \(x,y\) must be odd because otherwise the three original entries are even. This gives \(M_2\equiv a+b=0\bmod4\). In all cases \(v_2(M_2)\ge r\), with the convention \(v_2(0)=+\infty\). The fourth coordinate of the chord vector \(M_2P-M_1Q\) after division by \(2^r\) is a unit. This proves the simultaneous return on the even levels. [Existing modulus-four case](SecantsAtTwo.lean) · [Checked modulus-eight cases](CubicTraceTwoReturn.lean)

The matrix expansions, small residue tests and linear Fermat map were kernel-checked. The formal-group arguments and their application to local integrality are paper proofs. The GP routine independently checks the rational cube sum and the common denominator. [Reproducible implementation](cubic_trace_two_return.gp)
