# Variable external width and rational zeros

**Paper theorem.** Take the setup of [Zero](Dec30IXZero.md) without the condition \(w=2D\), so only the two external half-widths and both middle cubic heights are assumed equal to \(w\). Set \(W=w/D\). We retain the two distinct intervening laws, the degrees of the outer laws, the zero and positive prices of \(P,R\) respectively, and the hypotheses \(j=0,\ 1\le i\le\operatorname{ord}_X\bar D_R\) from [Window](Dec30IXWindow.md). Then
\[
                             2\le W<3-1/(3e).
\]
Choose the scales as in [Angular](Dec30IXAngular.md). For all sufficiently large \(e\), the internal rational direction differs in shared value from each outer law. In particular the nonvanishing assumptions of [Tie](Dec30IXTie.md) hold, so we have the strict side tie \(A=B<Z\) there.

## The width bound

Keep the original degrees \(a=e+l,\ b=e+m+1,\ l+m=e,\ 1\le l\le m\). Measure all orders and logarithms in units of \(D\), using \(N=M_1,\ M=M_2,\ h=\bar c\) as in [Res](Dec30IXRes.md). Thus \(h\ge i\). The lower bound for \(W\) is in Window. By (3)–(6) there, writing \(\rho_1\) for the price at the first shared direction,
\[
\begin{aligned}
 2mW-d+(m-l)+h&\le N<(l+1/2)W-c+(\omega+1)W+\alpha,\\
 c&\ge (2i+\omega)W,\\
 \alpha+\rho_1&<(m+1/2)W-d+b-1/2,\\
 \rho_1&>(e-m/2-3/2+3i/2)W+d/2-(b-1/2)/2 .
\end{aligned}
\]
The last inequality precedes replacement by the outer price \(\beta\ge\rho_1\). Hence
\[
 ((3/4)(e+m-l)+(7/2)(i-1))W+d/2
                      <(9/4)e-(m-l)/4+3/4-h.
\]
Since \(h\ge i\ge1\), this gives the claimed bound. At each fixed degree cutoff \(D_*\) in the limiting setup we may therefore take \(\delta=1/(4D_*)\) in Angular. This is a comparison in the ordered group itself. We impose it also in the finite realizations of [Tie](Dec30IXTie.md).

## Normalized estimates

Suppose there are examples for unbounded \(e\) with at least one of the two rational values in Tie zero. Pass to real limits as in Zero, keeping \(W\) unchanged and dividing degrees and polynomial orders by \(e\). Besides \(a=1+l,\ b=1+m,\ l+m=1\), write
\[
   L=lW,\quad B=mW,\quad I=iW,\quad K=N-b=M-a+h.
\]
Then
\[
\begin{gathered}
 c\ge 2I,\qquad 0\le d\le B,\quad h\ge i\ge0,\\
 M\ge2B-d,\qquad N\ge2L-c,\qquad N=M+m-l+h,\\
 \beta\ge\rho_1\ge W-B/2+3I/2+d/2-b/2,\qquad
 N\le W+b-2I-d-\rho_1 .
\end{gathered}
\]
In particular
\[
     (3+3(m-l)+14i)W+4h+2d\le9-(m-l),
      \qquad l\ge2/7,\quad i\le3/32,\quad d\le3/2.
\]
Thus the prime condition in Angular holds eventually by the prime number theorem. The evaluated order \(\mu_P\) at the internal midpoint equals \(i\) after normalization.

## Two alternatives

At the internal direction write \(E,E'\) for the adapted vectors in frames 1 and 2. The primitive cubic has nonzero integral value of order at least two there, in units of \(D\) without division by \(e\). Its logarithmic size at the vector may be smaller than \(W\), but the loss \(\lambda\) satisfies
\[
                       0\le\lambda\le W-2 .
\]
Equivalently the normalized logarithmic loss for \(Q^e\) is at most \(W-2\).

If \(U(E')=0\), the shared value is that of the outer right law, and \(V(E)\ne0\). Its price is positive on the scale of Switch as in Zero. Indeed the same dominant outer determinant comparison works with a loss of at most \(e\lambda D\) in the original units, which is negligible on that larger scale. In particular the right numerator still has full size on that larger scale. In the cross \(V\), this gives the full gain \(\beta\) from the denominator of the left law, up to the loss \(\lambda\) on dividing by \(Q^e\). The evaluated order bound from the relation for \(S\) in Zero therefore gives
\[
                      K\le L-c-\beta+W-2 .
\]
But \(2K\ge 2W-c-d-3+h\) by adding the extreme bounds. Combining these with the lower bound on \(\beta\) gives \(0\le m-B-c-h-3I<0\).

Suppose next that \(V(E)=0\). Then \(U(E'),U_S(E)\) are nonzero. The direct height bounds on the two integral quotients at these bounded vectors give
\[
                \nu(U(E'))\le B-d,\qquad
                \nu(U_S(E))\le B-d+b .
\]
This uses neither the price of the shared value nor the size of the cubic evaluation. Thus the relations giving (2) of Zero yield
\[
            0\le s,t\le B-d+i-K\le a-B,\qquad 0\le u\le B-d.
\]
In particular \(l\ge1/3,\ s+t\le3-W\le1,\ s+t+i<a,\ s+t<b,\ b+i<2\), and \(s+u\le a<2-2i,\ K>i-2\). With \(n\ge W+\min(A,B',Z)\) the support argument of Zero gives a triple tie. Here \(B'=t+v-i\) denotes the second product order, to distinguish it from \(B=mW\).

## Shifted support

Use \(w_0=s+t,\ r=K+w_0,\ u=t+K-i,\ v=s+K\) as in Zero. We have
\[
                       W+r-i\le n\le2r+w_0 .
\]
In particular \(v<n\). Let \(q\) be the normalized multiplicity of \(V\) at \(E\). The factor comparison (4) of Zero applies verbatim with \(A_1=L-c\), giving
\[
                       v\le L-c+q,\qquad u+i\le L-c+q .
\]
If \(q=0\) in the limit, all inputs (6), (7) of Tie hold, including \(2i\le l\) by the left budget. Hence the triple-tie contradiction there applies. If \(q>0\), then
\[
 \begin{aligned}
 K+w_0/2&\le B-d+i,\qquad 3w_0/2\ge L+d-2i,\\
 q&\ge K+w_0/2-L+c\ge K-w_0+i,\\
 r+i&\le B-d+2i+w_0/2\le a+2i<2.
 \end{aligned}
\]
Set \(y=(W+r-i)/2\). In the support table of Zero shift the first interval by \(-y\), the second by \(y\), and leave the third unchanged. Each union of the third interval with one other has width strictly less than \(y\), by \(r<y,\ w_0<y,\ a<2,\ b+i<2,\ w_0+i<a,\ w_0<b\). The endpoints of the first interval exceed those of the second by \(3-W-w_0\ge0\). The rightmost minus the leftmost endpoint, less \(y\), is therefore at most the larger of a negative number and
\[
              a+b+u+v-3y=(6-3W+K-w_0+i)/2\le q/2<q.
\]
Choose primes tending to \(ye\) up to \(o(e)\), with twice the prime at most the actual multiplicity, as in Zero. The two multiplicities at the shifted rational root used there are unchanged. The [overlap theorem](Dec30IXWrap.md) gives the same contradiction. This proves the paper theorem.

## Verification scope

The [Lean comparison module](Dec30IXWide.lean) checks the finite upper bound for the width and the normalized inequalities through the shifted supports. Its inputs are the stated price, height, order, and support comparisons. The derivation of these inputs, the scale choices and limits, and the application of the earlier results are on paper. The case \(W>2\) with distinct outer values and a strict side tie remains open in this note.
