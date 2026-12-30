# Degree cost of a cancelling side tie

**Paper theorem.** Take the setup of [Window](Dec30IXWindow.md) and [Tie](Dec30IXTie.md) together. In particular \(P\) has zero price in the limiting scale, \(R\) has positive price, there are two distinct intervening laws \(S,T\) with full inheritance, both rational cross values in Tie are nonzero, and \(1\le l\le m\). The outer half-widths and the two middle cubic heights equal \(w\). Assume the internal half-width is \(D=w/2\). Use the active slopes of Window, so \(j=0\) and \(1\le i\le\operatorname{ord}_X\bar D_R\) in the leading reduction of Switch.

For all sufficiently large \(e\) the two side products of (3) in Tie must **cancel identically in leading reduction**, and
\[
  \boxed{\quad 7(\deg S+\deg T)>67e+13-20i,\qquad
             5(\deg S+\deg T)>47e+5.\quad}                       \tag{1}
\]
For \(e\ge30\) these conclusions already hold assuming the strict side tie \(A=B<Z\). In particular one of the intervening degrees exceeds \(4.7e+0.5\).

The main step estimates the cost of cancellation along the gap. A large order of the internal cross requires a high multiplicity at a nonzero rational direction. If both products cancel, their agreement persists through changes of the \(p\)-adic weight, or a coefficient active at the new weight must already have paid for all the cancellation at the original one. Applying this observation four times raises the lower bound on the required multiplicity.

## Inputs at the internal midpoint

Use (1)–(5) of Tie with \(D\) as unit, so \(W=2\). In particular the scalar \(K=M_1-b+\bar d\) uses the degrees \(a=e+l,\ b=e+m+1,\ l+m=e\). By (5) of Window,
\[
 p_0=i,\quad q_0=0,\quad \bar d=0,\quad \bar c\ge i,\quad
 c\ge4i,\quad d\ge0,\quad 2i\le l.
\]
Take \(e\ge30\) and assume the side tie, writing
\[
                H=A=B=s+u-1=t+v-i<Z=K+s+t-i.                    \tag{2}
\]
Write \(z=\nu(J')-d_T+d_T^*\) for the actual order after cancellation in (3) of Tie, subtracting the orders of \(G_P,G_R\), so \(z\ge H\). If \(n\) is the rational multiplicity in Tie then
\[
                2e+1/2+z<n\le \deg S+\deg T-3e-1 .               \tag{3}
\]

Let \(\rho\ge0\) denote the price of the internal shared value, measured on the adapted first vector on the left as in (13) of [Cone](Dec30IXCone.md). The same price applies to the first vector on the right. Let \(\beta\) be the unscaled price of \(P\) as in Window, both now in units of \(D\). By (6) of Window,
\[
                     \beta>3l/2-13/4+3i+d/2 .                    \tag{4}
\]
We will use the following bounds.
\[
 \begin{aligned}
 u&<2m+1-d-\rho ,\\
 u+i&<2l+3/2-c-\min(\rho,\beta),\qquad
 v<2l+1-c-\min(\rho,\beta),\\
 3s&<2e+2m+1/2-d+2\rho,\qquad
 3t<2e+2m-1-d+2\rho .
 \end{aligned}                                                   \tag{5}
\]

We detail the payment at this direction. The middle cubic has order at least \(2\) at the first vector of the internal gap in each frame. Hence both the order and absolute logarithm there are exactly \(2\) by integrality and height. In addition to \(U=C(T,\widehat R)/Q_2^e\) and \(V=C(\widehat P,S)/Q_1^e\), take
\[
              U_S=C(S,\widehat R)/Q_1^e,\qquad
              V_T=C(\widehat P,T)/Q_2^e .
\]
All four evaluated values are nonzero by the nonvanishing assumptions and proportionality of the shared pairs at that direction. Write a star for the order of the value. The estimate from (15) of Cone at the internal direction gives
\[
\begin{array}{ll}
 u\le u_*<2m+1-d-\rho,&
 (U_S)_*<2m+1-d+b-1/2-\rho,\\
 v\le v_*<2l+1-c-\min(\rho,\beta),&
 (V_T)_*<2l+1-c+a+1/2-\bar c-\min(\rho,\beta).
\end{array}
\]
Indeed in the crosses with \(R\), the term containing its denominator gains the positive limiting price of \(R\), whereas the other term gains \(\rho\). The smaller gain must be \(\rho\) since the upper bound before these gains is \(o(N)\) in the original units. In the crosses with \(P\) the two terms gain at least \(\rho,\beta\), respectively. All comparisons here are with the bounds for the entire pairs, so no full-size assumption on the evaluations of their numerators is needed.

In the relation for \(T\) in frame 2, after the midpoint substitution, the orders of \(U'\widehat\Phi_P'\) and \(\tau_2\Phi_T'\) are \(u+a-\bar c+i\) and \(M_2+t\), respectively. The first is strictly smaller by (2) and \(K=M_2-a-1+\bar c\). Therefore the substituted \(V_T\) has order \(u+a-\bar c+i\), since the right pair is a unit. This gives the second bound in (5).

Let \(z_S,z_T\) be the orders of the two evaluated denominators at the shared direction. Write \(\mu_S,\mu_T\) for the orders of the evaluated pairs \((Y\bar D,F)\), so \(\mu_S\ge s,\ \mu_T\ge t\). The precision loss of the shared rational value at the midpoint is
\[
                    1+z_S-\mu_S=z_T-\mu_T .
\]
The scalar estimate (13) of Cone applied to this value with each of the denominator size bounds gives
\[
                      3s< z_S+3\rho,\qquad
                      3t< z_T+3\rho-2 .
\]
For example if the common reduced denominator has logarithm \(D_*\), the two bounds on \(D_*+\rho\) are the respective quarter exponents minus \(z_S,z_T\). The second quarter exponent exceeds the first by \(1/2\) in the current units. Substitution into (13) gives the two inequalities.

At the midpoint the right residual has order zero even on the first vector, by its unique active \(X\)-index zero. The right first component has order at least
\[
            K+2e+1-i\ge5m-d+\bar c-i .
\]
This follows from the disjoint products in Window's calculation of (5) and the lower bound on \(K\) from \(M_2\). The evaluated determinant \([T,R]\) has order \(2e+u_*\). Hence
\[
         z_T<2e+2m+1-d-\rho\quad\text{or}\quad
         t<2e-3m+1-\rho-(\bar c-i).
\]
The determinant \([S,R]\) has order \(2e+1-b+(U_S)_*\). The first component of \(S\) has evaluated order \(1+z_S\), giving
\[
         z_S<2e+2m+1/2-d-\rho\quad\text{or}\quad
         s<2e-3m+3/2-\rho-(\bar c-i).
\]
In both alternatives the last line of (5) follows by \(m\ge e/2,\ d<2m+1\).

## Cancellation is necessary

By (5) we have \(s,t<3e+1-i,\ t<3e\). Suppose the two leading products do not cancel identically. The support intervals in (5) of Tie are
\[
                  [a-i-s,a+u],\qquad[-b-v,-b+t].
\]
The term count and the full span respectively give
\[
                    n\le 2H+2i+2,\qquad n\le3e+1+u+v .
\]
Thus \(H>2e-2i-3/2\) and \(u+v>e-2i-2\) by (3). If \(\rho\le\beta\), (5) gives
\[
 H=t+v-i <2e+2(l-m+1)/3-c-i-(\rho+d)/3,
\]
which is too small since \(i\ge1\). If \(\rho\ge\beta\), (4), (5) instead give
\[
                    u+v<l+9-2c-7i-d ,
\]
also impossible. Thus the leading products cancel identically.

Write \(G=3e+1-i\). Overlap requires \(G\le s+t\), and (4), (5) now imply
\[
 \rho>e/4+l+7/8-3i/4+d/2,\quad
 u<e/4+1-17i/4-d/2,\quad
 v<e/4+1/2-13i/4-d/2 .                                         \tag{6}
\]
The [scalar and support calculations](Dec30IXVanish.lean) check the alternatives, the contradiction, and these bounds.

## Recovering the order from both ends

For \(x\in[0,2]\) let \(S(x),V(x)\) be the orders of the respective forms from frame 1 with the substitution \(Y\mapsto p^{xD}Y\), and \(T(x),U(x)\) the analogous orders from frame 2 with \(X\mapsto p^{xD}X\). Use the full pairs for \(S,T\). We have
\[
           S(1)=s,\quad T(1)=t,\quad U(1)=u,\quad V(1)=v.
\]
All these functions are nondecreasing, nonnegative and concave. Write \(P(x)=\phi(2w+xD)-c\), in the same units, so \(P(x)=ix\) on \([0,1]\), \(P(x)\le ix\) throughout, and \(P(2)=\bar c\). The corresponding function for \(R\) vanishes identically.

In the chart \(Y=1\) shift \(X\mapsto p^{-rD}X\) for \(-1\le r\le1\) in (3) of Tie, subtracting \(\deg S\) from the \(X\)-indices as before. The three orders are
\[
\begin{array}{ll}
 A(r)=P(1+r)-ar+S(1+r)+U(1-r)-1,&
 B(r)=T(1-r)+V(1+r)+br,\\
 Z(r)=K+S(1+r)+T(1-r).&
\end{array}                                                       \tag{7}
\]
Here \(A(0)=B(0)=H+i\), since we keep the common \(i\) in these orders. The actual numerator has order \(z+i\) at zero. It suffices throughout to choose the generic linear combination of Tie preserving pair orders at the finite list of weights used in the proof.

Define the capped endpoint gains \(x,y\) by
\[
             x+s=\min(S(2),3e+2-i+v),\qquad
             y+t=\min(T(2),3e+u).
\]
Both gains are nonnegative by (5). Using (7) at \(r=1\), each active midpoint index is at most
\[
       z+i-\min\{S(2)-a+i-1,\ b+v,\ K+S(2)\}
                                  = z+a+1-(x+s),
\]
because \(K\ge i-a-1\) by (1) of Tie. Indeed a coefficient at index \(j\) active at zero has shifted order \(z+i-j\). The calculation at \(r=-1\) bounds the same indices below by
\[
       \min\{a+u-1,\ T(2)-b,\ K+T(2)\}-z-i
                                     =-b+y+t-z-i ,
\]
using \(K\ge-b\). These arguments use the leading polynomial at the **actual** order of the numerator after all cancellation, whether or not the shifted sums themselves cancel. The multiplicity \(n\) of (3) is a lower bound for the multiplicity of a nonzero root in that leading polynomial. Its full span therefore gives
\[
             n\le 2z+3e+2+i-(s+t+x+y).
\]
Put
\[
             \Delta=z-H,\qquad D_0=(s+t-u-v)/2-e-1-i/2 .
\]
The last inequality and (2), (3) imply
\[
                            D_0+x+y<\Delta.                       \tag{8}
\]

## The cost of changing weight

For every \(0<r<1\) that we use,
\[
\begin{aligned}
 x&\ge\min\{r(G-t),\ \Delta-ir-u r/(1-r)\},\\
 y&\ge\min\{r(G-s),\ \Delta-v r/(1-r)\}.                          \tag{9}
\end{aligned}
\]
To see this, first observe that \(A(r)<Z(r)\) and \(B(-r)<Z(-r)\). Indeed
\[
\begin{aligned}
 Z(r)-A(r)&\ge K+1+t(1-r)-i(1+r)+ar-u,\\
 Z(-r)-B(-r)&\ge K+s(1-r)+br-v .
\end{aligned}
\]
The linear expressions on the right are positive at zero by (2), and at one by the two lower bounds on \(K\) in Tie, (5) and \(\bar c\ge i\).

If \(S(1+r)-s<r(G-t)\), then \(A(r)<B(r)\) by (7), using \(T(1-r)\ge(1-r)t\). Thus \(A\) is the unique minimal product. Choose any coefficient of that product active at \(r\) which remains nonzero in leading reduction there, and a contributing active term in each of its three factors. Since the other two products have strictly larger orders, the chosen coefficient in the sum has the same order at this shift. Undoing the shift on that one coefficient gives the sum of the three original term orders, minus one, with no cancellation loss. It is at least \(z+i\).

The first term's original order is at most \(P(1+r)\le i(1+r)\), since weighting the left outer pair further only adds to each term order in its \(Y\)-index convention. The term of \(S\) likewise had original order at most \(S(1+r)\). For the term of \(U\) the active \(X\)-index at weight \(1-r\) is at most \(u/(1-r)\) by integrality and \(U(1-r)\le u\). Hence its original order is at most \(u/(1-r)\). It follows that
\[
          z+i\le i(1+r)+S(1+r)+u/(1-r)-1,
\]
giving \(S(2)-s\ge\Delta-ir-u r/(1-r)\). The proof for \(T(2)-t\) uses \(B(-r)\) when \(T(1+r)-t<r(G-s)\), and has no \(ir\) cost since the right order is zero.

Finally the caps do not spoil the alternatives because
\[
           s+r(G-t)\le3e+2-i+v,\qquad
           t+r(G-s)\le3e+u
\]
by \(s,t<G\), (2) and \(u,v\ge0\). This proves (9).

## Four applications

Suppose \(x+y\ge w_0(2G-s-t)\) for \(0\le w_0\le1\), initially \(w_0=0\). We can increase this bound to \(r(2G-s-t)\) whenever
\[
                 0<r\le6/7,\qquad r/(1-r)\le1+6w_0 .
\]
In fact, put \(P_*=ir+u r/(1-r)\), \(Q_*=v r/(1-r)\). The following elementary estimates suffice.
\[
       P_*\le D_0+r(G-s),\quad Q_*\le D_0+r(G-t),\quad
                           P_*+Q_*\le D_0+\Delta .
\]
For the first two, bound \(r/(1-r)\le7r\) and check at \(0,6/7\) using (2), (6) and \(s+t\ge G\). For the last use \(r/(1-r)\le1+6w_0\) and
\[
    2(u+v)+2i+2e+2\le G,\qquad 6(u+v)\le G
\]
together with (8) and the bound at \(w_0\). If either second bound in (9) holds, combine it with whichever bound holds on the other side. In each case one of these three estimates contradicts (8). Thus both first bounds hold.

Taking successively \(r=1/2,4/5,5/6,6/7\) gives
\[
               s+t+x+y\ge(13/7)G.
\]
Therefore (8), (2) yield \(7z>32e+5/2-20i\). Using (3) now gives the first part of (1), and \(17i<e+4\) by (6) gives the second. The [iteration](Dec30IXRise.lean) and [degree calculation](Dec30IXVanishDegree.lean) check the finite inequalities.

## Scope

The ordered-group comparisons, transfers, evaluations, derivation of the scalar and coefficient inputs and assembly are on paper. As in Tie, only a finite list of comparisons in the ordered group is needed, including the four rational weight changes. The Lean statements check the indicated arithmetic consequences, conditional on their respective inputs. The result imposes a degree cost under the stated equal-height, price, slope and nonvanishing assumptions. It does not exclude all possible higher-degree intervening laws.
