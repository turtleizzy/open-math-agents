# Carrying the X-order through the preceding run

**Paper theorem.** In the hypotheses of [Relay](Dec30IXRelay.md), define the incoming degree excess on its right by
\[
                             M=a-1-e_-\ge0.
\]
Then
\[
                             2M+4\le3i .
\]
In particular this excludes the changes of Relay for \(i=1\), including the remaining internal half-width interval of [Upper](Dec30IXUpper.md). We use an elimination at the end of the run \(P\), before taking the finer angular leading reductions. No assertion in this note rules out all larger \(i\).

## Notation

Keep \(A,P,R\) and all the parameters of Relay. The run of \(P\) has length \(E\). Write \(k_0\) for the initial \(Y\)-order of its residual and \(u\) for the terminal \(X\)-order. By Switch, \(2k_0\ge a+1\). Its reverse kink argument gives
\[
                \operatorname{ord}_X D_R\ge \lceil2(u-L)\rceil
                              =2u-a+1
\]
in scaled leading reduction. Here \(D_R=\bar D_R\) as in Relay. In fact \(\operatorname{ord}_X D_R=i\) by the term supplying \(X\)-index \(a\) at the outgoing midpoint. Thus \(2u+1\le a+i\). The product comparison giving (3) of Relay is an equality in the relevant orders, since \(u+i<e\). So \(\operatorname{ord}_X D_P=u+i\) in scaled terminal reduction.

At the terminal endpoint of \(P\), write
\[
         r=a-u,\qquad s=\deg_Y F_A
\]
for the residual \(Y\)-degrees of \(P\) and the normalized projection of \(A\) there. We have \(\deg_Y D_P=r-i-1\) and \(\deg_Y D_A=s-i-1\) since the high terms of the projected determinant match.

## The elimination

Work in the scaled leading field, and set \(Y=1\), writing \(X\) for the remaining variable. Remove the initial powers of \(X\) as follows.
\[
\begin{array}{lll}
        F_P=X^u f,& D_P=X^{u+i}g,\\
        F_A=X^{d-s}U,& D_A=X^{d-s+i}V,\\
        F_R=t,&D_R=X^i h.
\end{array}
\]
In particular \(f(0)\ne0,\ U\ne0,\ \deg U\le s\).
By the projected determinant alternatives in Relay and the outgoing cross of Window we have
\[
 \begin{aligned}
       Ug-Vf&=cX^{m_0+n_0},\qquad m_0=e-u-i,\qquad n_0=s+l-1,\\
       fh-gt&=X^{m_0} B(X)
 \end{aligned}
\]
with \(B\) a scalar times a power of a linear polynomial and \(c\) possibly zero.

We make the change of weight to the outgoing midpoint inside this field, followed by the finer leading reduction. More explicitly, the finite elements of order zero on the limiting scale have a finer valuation using their unscaled orders modulo bounded errors. Changing a representative by a term of positive limiting valuation does not affect this value. All nonzero terms in the scaled field have this finer valuation. The midpoint substitution in the affine chart is a rescaling of \(X\) together with scalar factors on the homogeneous forms. In each product identity the transformation factors on the two terms agree.

Take unit-content normalizations for the six polynomials in the finer valuation, using the same letters. In the first equation both products have equal finer orders by Relay, so we can keep this equation by adjusting \(V\) by a unit and the scalar \(c\) to have nonnegative order (or zero value). In the second equation the products tie and have nonzero leading difference, by Window. Adjust \(h\) by a unit and \(B\) by a scalar to keep the second equation. Then \(B\) has unit content and its reduction has nonzero constant term, by the midpoint choice. These adjustments are independent.

Since \(f(0)\ne0\) in the scaled field, we can eliminate \(g\) and remove \(X^{m_0}\). The [resulting divisibility](Dec30IXRelayCarry.lean) is
\[
                         f\mid U B+c X^{n_0} t .
\]
The quotient has nonnegative order by multiplicativity of the coefficient valuation and unit content of \(f\). Hence we may reduce the divisibility. The reduced \(f\) has \(X\)-order \(r-i\) by (2) of Relay. Consequently the reduced \(U\) is divisible by \(X^{\min(r-i,n_0)}\), as the reduced \(B\) is prime to \(X\). Since \(n_0>s\) and \(U\) has nonzero reduction of degree at most \(s\), this proves
\[
                              s\ge r-i.                           \tag{1}
\]

## Returning to the start

Let \(j_0\) denote \(\operatorname{ord}_Y D_A\) just before the start of \(P\), in scaled leading reduction. By Relay the initial denominator of \(P\) is a pure \(Y\)-power, so its product with \(F_A\) has order at least \(h+a-1>e_-\). Thus
\[
                              e_-=k_0+j_0.
\]
For clarity, under forward transport through \(P\) let \(f_*,q_*\) be the scaled orders of \(F_A,D_A\) respectively, computed by substitution alone before the additional factor in \(Y D_A\) and before removal of content. We have
\[
                 sE\le f_*=E+q_*,\qquad q_*\le j_0 E .
\]
The first inequality uses the active terminal term of \(Y\)-index \(s\), and the equality uses both projected components being active. If \(j_0<s\), both inequalities must be equalities. Then the term of initial index \(j_0\) stays active in the terminal projection, contrary to its terminal degree \(s-i-1<j_0=s-1\). Thus \(j_0\ge s\).

Now (1) gives
\[
             M=a-1-k_0-j_0\le u+i-k_0-1\le (3i-4)/2 .
\]
The [order comparisons and final inequality](Dec30IXRelaySlope.lean) use no asymptotic degree normalization.

## Verification scope

The two linked Lean files check elimination and divisibility of the low coefficients over fields, the endpoint inequality and the integer calculation. The deductions of the inputs, weighted substitutions, change of leading field and assembly are paper arguments. The general centered-row and three-cube questions remain open.
