# Prescribed finite denominator chains in every prime progression

Fix positive integers \(R,M\) and a reduced class \(r\bmod M\). There are
\[
                    \gg_{R,M,r} X^{2/3}/(\log X)^C
\]
distinct primes \(p\le X\) in this class with a simultaneous chain of **positive** rational triples of level \(3p\) from exact common denominator \(R\) to one. Every triple on the chain shares the same positive integral third coordinate. Both other coordinates have the indicated exact denominator. All coordinates lie between fixed positive multiples of \(p^{1/3}\). The exponent \(C\) may depend on the data.

To specify the divisors covered by the construction, write
\[
  S=\{q\ge13\text{ prime}: q\mid\gcd(M,R),\ 3r\text{ is a noncube mod }q\}.
\]
Call seven constrained if \(7\mid M\) and \(3r\) is a noncube modulo seven. On each of the indicated prime levels all divisors \(d\mid R\) satisfying the following requirements occur simultaneously.

1. Either every prime of \(S\) divides \(d\), or none does. Exponents within the positive range are completely independent.
2. If seven is constrained and \(7\mid R\), require \(2\mid d\Rightarrow7\mid d\).
3. If seven is constrained, \(7\nmid R\), and \(3\mid R\), require \(2\mid d\Rightarrow3\mid d\).

In particular \(d=1,R\) occur, and one may delete one denominator prime at a time, with the possible exception of the final first powers of \(S\) removed together. To see this, first reduce the exponent at two to zero, reduce each exponent in \(S\) to one, delete those first powers together, and then remove all remaining factors in any order. If \(|S|\le1\) all steps can be single-prime steps. In any reduced progression modulo a power of three, **every** \(d\mid R\) occurs with no restrictions. The points in this theorem are combinations of two chosen points, with no division relation required. [A different construction using genuine divisions](Dec26Endpoint63Chains.md)

These are unconditional written deductions using elliptic curves, weak approximation and a published theorem on prime values. The algebraic parts have Lean proofs for the [rational chart and finite-field iteration](Dec26Endpoint63Affine.lean), [subgroup identities and local checks](Dec26Endpoint63Local.lean), and [explicit case of both routes from six](Dec26Endpoint63Six.lean). The prime \(p\) is selected in its progression. Obtaining the endpoint at any individually specified hard level remains open.

## Two points with independent local prescriptions

Keep the notation \(E_c,E'_c\) and the formal depth calculation from [the division construction](Dec26Endpoint63Chains.md). We will choose \(P,Q\) on \(E_c\) simultaneously, allowing \(c\ne0\) to vary. The affine equal-sums variety
\[
               x^3+y^3=a^3+b^3,\qquad P=(x,y),\quad Q=(a,b)
\]
has weak approximation on its smooth locus by the following elementary parametrization. Put \(N(r,s)=r^2-rs+s^2\),
\[
 A_0=(r+s)N(r,s)-1,\qquad B_0=(r-2s)N(r,s)-1.
\]
The formulas
\[
       a=B_0t,\quad b=-A_0t,\quad x=ra-sb,\quad y=sa+(r-s)b
\]
give the equality since the difference of the two sides factors as \(N(a,b)(A_0a+B_0b)\). Conversely, take
\[
    r=(ax-bx+by)/N(a,b),\quad s=(ay-bx)/N(a,b),\quad t=a/B_0 .
\]
They recover all points where the denominators are nonzero. This open set is nonempty, for instance \(P=(0,1),Q=(1,0)\). The variety is geometrically integral since the projective cubic in four variables is smooth. A neighborhood of a smooth local point is Zariski dense by the inverse function theorem. Thus each finite local prescription can first be perturbed into this open set. Ordinary weak approximation of \(r,s,t\) gives the assertion. The group laws used below are continuous under the deformations, as one can locally identify nearby nonzero residuals by coordinate scaling by a cube root close to one.

At \(q\ne3\), for any \(q\)-adic unit \(c\), let \(V_h\) be the local pair
\[
                 \big(q^{-h},q^{-h}\sqrt[3]{q^{3h}c-1}\big),\qquad h\ge1.
\]
Hensel supplies the root lifting \(-1\). At three the same formula works for \(c=2\), since the unit to be extracted is \(-1\bmod9\). Its image has formal depth \(h\). Write \(T=(1,1)\) for \(c=2\), with image of order two, and \(U=(0,1)\) for \(c=1\), with image of order three. The images are affine and stay outside the formal group. Indeed the images are \((-1,-1)\) and \((0,0)\) respectively, with inversion or tangent line giving the displayed orders.

## Local data for the finite list of combinations

For each desired \(d\) put \(i=v_2(d)\), \(j=v_3(d)\). We shall use the point
\[
                       W_d=[a_d]P+[b_d]Q,
              \qquad a_d=2^{s_d}3^{t_d}.
\]
Take \(t_d=1\) if \(S\ne\varnothing\) and every prime in \(S\) divides \(d\). Otherwise take \(t_d=0\). Write \(a=a_d,b=b_d\) below. The letters \(a,b\) in this part are multipliers, independent of the parametrization above. Only finitely many divisors occur.

The same positive integer \(L\) will scale the coordinates of all \(W_d\). Start with \(v_2(L)=2,\ L\equiv1\bmod9\). At two take \(c=1,P=V_1,Q=V_H\), with \(H>v_2(R)+3\). Set \(s_d=i+1\) if \(i>0\). If \(i=0\) we may use either 0 or 1. Then the first summand has image of depth \(1+s_d\), and the second belongs to a deeper formal subgroup. The scaled exponent is exactly \(i\).

The next three cases specify \(s_d\) for \(i=0\), the parity of \(b\), and the data at three and constrained seven. At three take \(c=2\) and \(v_3(b)=\max(0,j-1)\).

* If seven is unconstrained, set \(s_d=0\) when \(i=0\). If seven is constrained and \(7\mid R\), set \(s_d=1\) when \(i=0,7\mid d\), and 0 when \(i=0,7\nmid d\). In both versions take \(P=T,\ Q=T+V_1\) at three and require \(a+b\) even exactly when \(j>0\). Then \(W_d=[a+b]T+[b]V_1\), giving the desired exponent \(j\). At constrained seven in this case take \(c=2,\ P=T,\ Q=V_1\), \(7\nmid L\). By condition 2, \(a\) is even exactly when \(7\mid d\). Require \(v_7(b)=\max(0,v_7(d)-1)\). The exponent is \(v_7(d)\).
* Suppose seven is constrained, \(7\nmid R,\ 3\mid R\). At seven choose \(c=2,\ P=V_1,\ Q=T,\ 7\nmid L\), and take \(b\) odd. This always gives integrality at seven. At three choose \(P=T,\ Q=V_1\). For \(i=0\) take \(s_d=1\) if \(j>0\), and 0 otherwise. By condition 3, \(a\) is even exactly when \(j>0\), as required.
* Suppose seven is constrained, \(7\nmid R,\ 3\nmid R\). Keep the preceding choices at seven and \(b\) odd. Take \(s_d=0\) for \(i=0\). At three take \(P=V_1,\ Q=T\). The odd multiplier of \(T\) ensures integrality at three.

For every other prime \(q\ge5\) dividing \(MR\) use the following rules, excluding constrained seven.

* If \(q\nmid M\) or \(3r\) is a cube modulo \(q\), choose \(c=1,P=V_H,Q=V_1\) with \(H>v_q(R)+2\). Require \(v_q(b)=v_q(d)\) and \(v_q(L)=1\). The raw depth is \(1+v_q(d)\), as the first summand lies deeper.
* If \(q\in S\), take \(c=1,P=U,Q=V_1\), \(q\nmid L\), \(v_q(b)=\max(0,v_q(d)-1)\). Condition 1 gives \(3\mid a\) exactly when \(q\mid d\). The order-three summand therefore disappears exactly when the required exponent is positive.
* The remaining primes satisfy \(q\mid M,\ q\nmid R,\ q\ge13,\ q\equiv1\bmod3\), with \(3r\) a noncube. Choose \(c\) a unit whose residue is neither a cube nor twice a cube, possible since there are three unit cube classes. There is a smooth affine residue pair for \(E_c\) by Hasse's bound, since \(q+1-2\sqrt q>6\) and at most three points are at infinity. Lift to \(P\) by Hensel, take \(Q=V_1,\ q\nmid L\). The reduction of \([a]P\) stays affine. Indeed the doubling denominator \(x^3-y^3\) cannot vanish as this would make \(c\) twice a cube. In the tripling denominator \(3xy(x^6+x^3y^3+y^6)\), either vanishing coordinate would give a cube, and the last factor vanishing would give \(c=(-x^2/y)^3\). These tests apply after every step, since \(a\) has no prime factors except two and three. They imply integrality also after adding \([b]Q\), whose image reduces to the origin. [Tripling formula](PositivePrimeThreeDivision.lean) · [Iteration proof](Dec26Endpoint63Affine.lean)

The finite conditions on \(b>0\) are simultaneous congruences by CRT. At the real place choose \(c=1\), some affine \(P\) and an affine nontorsion \(Q\). The positive multiples of \(Q\) on any nonconstant arithmetic progression are dense in the real circle. For every \(d\) choose \(b\) in its arithmetic progression so that \(W_d\) has both coordinates positive. One can make any fixed number of distinct choices per \(d\), giving arbitrarily many different positive marks of each desired denominator on the same levels. Distinctness, including after coordinate swaps, can be imposed in the real open conditions.

Weak approximation now produces the rational \(P,Q,c\) simultaneously. We only use open conditions from the reference local data, specifically the indicated unit classes of \(c\), the exact local pole orders of the finitely many \(W_d\) and the real inequalities. At each finite place the reference combinations are affine because their images are either outside the formal subgroup or have finite positive depth. Choose \(L\) as prescribed, clearing all other denominators of the finitely many \(W_d\), with \(L\equiv1\bmod9\). This is possible by CRT. The scaled pairs have exactly the desired denominators. In particular the pair for \(d=1\) is integral, so the common residual \(A=L^3c\) is integral. It is positive and \(A\equiv2\bmod9\).

## The prime progression

Use \(G(t,s)=((s+3t)^3+A s^3)/3\) from [the division argument](Dec26Endpoint63Chains.md). Again we require \(s\) a unit at every prime of \(R\), and we multiply the chosen pairs by \(s\). At three the earlier lift works. At two the number \(A\) is even, so choose \(s=1\) and solve \(z^3=3r-A\) in odd units if \(2\mid M\). At each \(q\ge5\) dividing \(MR\) we need \(z^3+A s^3=3r\) locally when \(q\mid M\), and only a unit right side otherwise.

If \(q\mid A\) among these places, the local choice ensured either \(q\nmid M\) or \(3r\) a cube modulo \(q\). Use \(s=1\) and a unit \(z\), lifting at \(z\) when required. At constrained seven the unit \(A\) lies in the class of 2, and the sum of \(\{0,\pm1\}\) and \(\{\pm2\}\) contains every unit. Thus the equation has a smooth solution with \(s\ne0\bmod7\). In the remaining cases \(q\ge13\) and \(A\) is a unit. Hasse's bound for the smooth cubic \(z^3+A s^3=3r w^3\) leaves a point after excluding the at most six on \(sw=0\). The affine solutions lift by Hensel. The transformation \(z=s+3t\) is invertible away from three. CRT and [Heath-Brown and Moroz, Theorem 2](https://doi.org/10.1112/S0024611503014497) now give the stated count on the positive lattice box, as in the division argument.

## A direct example for all divisors of six

The following table is checked in [Dec26Endpoint63Six.lean](Dec26Endpoint63Six.lean). Its displayed numerators \(x,y\) give \(x^3+y^3=A d^3\) with
\[
 A=17420198834817020468820033293336050470509712687451688.
\]

| \(d\) | \(x\) | \(y\) |
|---:|---:|---:|
| 1 | 254546759189040592 | 97507831140963130 |
| 2 | 210969247317876143 | 506543026132279313 |
| 3 | 769669566601001360 | 243287281490436526 |
| 6 | 535266673052760761 | 1533952143580730503 |

For every positive integer \(s\) prime to six and every positive \(z\), the four triples \((sx/d,sy/d,z)\) realize the denominators at \(z^3+A s^3\). Both orders of deletion are possible, including six to two to one. The positive hard levels are unbounded even with \(s=1\), as follows in Lean by taking \(z=1+3\max(B,0)\) for any proposed bound \(B\).
