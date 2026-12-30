# Comparing the two directions at a balanced power

**Paper result.** Under the hypotheses of the [one-prime argument](Dec30IXJetGap.md), if \(\eta_0<3941/10000\), the primitive rational function at every sufficiently large balanced power has degree at most two. No restriction on the intervening gaps is required. This is a degree bound only. It leaves the transitions between graphs to be analyzed, and gives neither the desired bound at every \(\eta_0<2/5\) nor the construction of an appropriate row.

## A shifted family on each side of every balanced power

Set
\[
 \eta=3941/10000,\quad a=1-\eta,\quad L=1/(2\eta)-1,\quad
 \sigma=1/2-L,\quad \tau=1-L,\quad U=(\eta-L)/a,\quad c=\eta/a,
 \quad \xi=9/500,\qquad E_*=(1-2L)\xi.
\]
Let \(B=p^h\) be balanced and \(H=\sqrt B\), and take a short basis of \(\Lambda_B\) of determinant \(B\). On its **coefficient lattice** the two functionals
\[
             X_0(w)=w_x,\qquad Y_0(w)=(w_y-rw_x)/B
\]
give a matrix in \(\operatorname{SL}_2(\mathbb Z_p)\). Here \(w\) denotes the physical vector specified by its coefficients. Take a short basis \(u,v\) in which \(X_0(v)\) and \(Y_0(v)\) are both units. Indeed choose a nonzero vector modulo \(p\) satisfying both conditions, rescale so one coefficient is \(1\), lift with bounded coefficients, and complete to a basis. We may replace \(v\) by \(v+i p u\) for each \(i\) in any fixed menu. For now keep one such \(v\).

Take \(S=p^k,\ 0\le k\le\lfloor\xi h\rfloor\). Consider the two bases
\[
       (u+jv,Sv)\quad\text{at }BS,\qquad
       ((u+lv)/S,v)\quad\text{at }B/S.
\]
Here \(0\le j,l<S\) are uniquely determined by \(S\mid Y_0(u+jv)\) and \(S\mid X_0(u+lv)\), respectively. In the second frame both coordinates are divisible by \(S\) before dividing, since \(S\mid B\). These are bases of the indicated lattices by their determinants. Consecutive frames for \(S,pS\) are related by an integer matrix of bounded size in the direction from larger modulus to smaller. This uses the fact that the two choices of each residue are compatible.

Write \(\zeta=\log_B S\). For a fixed menu of sums of the first frame vector and multiples of the second, apply the [Dirichlet split and scalar test](Dec30IXBridge.md) at the relevant modulus. The following table gives exponents to base \(B\). The large case uses a multiplier of the indicated length, coprime to \(p\).

| Frame | Modulus | Width | Length | Small multiplier | Small lift |
|---|---|---|---|---|---|
| Up | \(1+\zeta\) | \(1/2+\zeta\) | \(L-\zeta\) | \(\sigma+\zeta\) | \(\tau+2\zeta\) |
| Down | \(1-\zeta\) | \(1/2\) | \(L-(a/\eta)\zeta\) | \(\sigma+2L\zeta\) | \(\tau+2L\zeta\) |

In each row the sum of the width and length exponents is \(a\) times the sum of the modulus and length exponents. It is strictly below the modulus exponent by a fixed margin. Thus the large case contradicts the scalar test and the last two columns apply. The small multiplier cutoff is strictly below the length.

Use the [interpolation and primitive coefficient argument](Dec30IXJetGap.md) with \(2t+1\) columns, \(t=4096\), for every frame. Indeed
\[
 \begin{split}
   (t+1)(\sigma+\xi)+t(\tau+2\xi)&<t(1+\xi),\\
   (t+1)(\sigma+2L\xi)+t(\tau+2L\xi)&<t(1-\xi).
 \end{split}
\]
Both margins hold uniformly throughout the interval by linearity. In particular, at \(\zeta=0\) we can start with this same interpolation. The slowly increasing menus and all the \(B^{o(1)}\) factors in the primitive coefficient proof may be taken uniformly because every fixed menu satisfies the displayed bounds for all sufficiently large \(B\), independently of \(S\). The prime-to-\(p\) price estimate in the primitive argument can be deferred until we return to the original modulus.

At adjacent frames the primitive rational functions, expressed in physical coordinates, coincide. To see this, compose the pair at the smaller modulus with the bounded change matrix. Each product in the cross difference has exponent strictly below that of the smaller modulus, less the sum of the two losses of precision. This follows from the preceding table, since adjacent \(\zeta\)'s differ by \(1/h\). Each coefficient is divisible by the smaller modulus after removing at most the larger of the two losses. Hence all coefficients vanish. The same comparison applies to the different initial choices of \(v\).

## Two contents for each form

At the original basis let \(A,D\) denote the primitive integer graph forms of degrees \(d,d-1\), \(1\le d\le t\). Write the linear mark as \(\mathcal L\), put \(b=B/p^{z_0}\) with \(z_0\) minimal, and put
\[
 F=(A-\mathcal L D)/b,\qquad z=z_0/h.
\]
Then \(D\) has a unit coefficient at \(p\), as does \(F\) if \(z_0>0\). As in the earlier argument \(\|A\|\le B^{\tau-z+o(1)}\), \(\|D\|\le B^{\sigma-z+o(1)}\) in coefficient max norm.

Use \(X_0,Y_0\) as \(p\)-adic coordinates. For a homogeneous form \(C=\sum C_i X_0^{n-i}Y_0^i\) put
\[
       c_+(C)=\min_i(v_p(C_i)+ik),\qquad
       c_-(C)=\min_i(v_p(C_i)+(n-i)k).
\]
These are exactly the contents, measured by valuation, obtained on the sublattices \(S\mid Y_0\) and \(S\mid X_0\). A change of basis over \(\mathbb Z_p\) preserves content. In particular the quantities are independent of \(v\) in the construction. In the down frame the additional division by \(S\) subtracts \(nk\) from the content.

Take \(k=\lfloor\xi h\rfloor\). As usual pass to a subsequence with fixed degree and converging normalized exponents, denoting limits by the same symbols. Write
\[
 x=c_+(D)/h,\quad y=c_-(D)/h,\qquad f=c_+(F)/h,\quad g=c_-(F)/h.
\]
For \(d\ge2\) the residual is nonzero since the graph is nonlinear. If \(z_0=0\), arbitrarily large residual valuations may be truncated above a fixed large constant in the comparisons below, or interpreted by limits.

In the up frame the primitive pair is obtained by dividing the composed pair by \(p^{c_+(D)}\), up to sign. Indeed the normalized denominator has a unit coefficient, and no other prime divides the determinant of the change matrix. The minimal loss of precision in this frame, normalized by \(h\), is consequently
\[
             z_+=\max(0,z+\xi+x-f).
\]
In the down frame multiply the composed pair by \(p^{(d-1)k-c_-(D)}\) instead. The normalized loss there is \(z_-=\max(0,z+y-g)\). These statements use the primitive pair in each frame already obtained from interpolation, which is unique up to sign.

Let \(e\) be the extra saving in the original height bounds, taking the smaller of the savings for the two forms, so
\[
                \|A\|\le B^{\tau-z-e+o(1)},\qquad
                \|D\|\le B^{\sigma-z-e+o(1)},\qquad e\ge0.
\]
Apply the shifted bounds to the **last coefficients**, which evaluate the forms at \(Sv\) and \(v\), respectively. Interpolating in the original \(v+i p u\) gives
\[
 \begin{aligned}
 z+e&\ge (d-2)\xi-x+z_+,\\
 z+e&\ge (d-1-2L)\xi-y+z_- .
 \end{aligned}
\]
For example in the first frame \(|A(v)|S^d p^{-c_+(D)}\le B^{\tau+2\xi-z_++o(1)}\), and likewise for \(D\) with \(S^{d-1}\) and \(\sigma+\xi\). At least \(t+1\) fixed choices of \(v\) suffice.

In particular we obtain four inequalities
\[
 \begin{array}{ll}
    x\ge(d-2)\xi-z-e, & y\ge(d-1-2L)\xi-z-e,\\
    f\ge(d-1)\xi-e,   & g\ge(d-1-2L)\xi-e.
 \end{array}                                                        \tag{1}
\]
For a quadratic graph this implies \(f\ge\xi-e,\ g\ge E_*-e,\ y\ge E_*-z-e\). These bounds apply in particular to the orders at directions lying in the corresponding sublattices. [Lean checks the comparisons](Dec30IXPolarShift.lean).

## Degree at least three costs too much

Suppose \(d\ge3\). If \(z=0\), the unit coefficient of \(D\) gives either \(x=0\) or \(y\le(d-2)\xi\). If \(z>0\), the unit coefficient of \(F\) gives either \(f\le\xi\) or \(g\le(d-2)\xi\). In each case (1) implies \(e\ge E_*\).

Write \(R=\operatorname{Res}(A,D)\) and
\[
              \rho=v_p(R)/h-(d-1)(1-z)
                   =v_p(\operatorname{Res}(F,D))/h .
\]
The last equality follows by subtracting the mark times the denominator and dividing the numerator by \(b\). In the \(X_0,Y_0\) coordinates the determinant of the change is a unit. The first column of the Sylvester matrix of \(F,D\) contains only zeros and their first coefficients, so has normalized valuation at least \(\min(x,f)\). The last column similarly gives \(\min(y,g)\). Thus
\[
        \rho\ge\min(x,f)+\min(y,g)\ge (3-2L)\xi-2(z+e).
\]
[Lean proves the unit-coefficient alternatives and the two-column divisibility](Dec30IXPolarContent.lean) for the stated weighted coefficient divisibilities.

Finally, the scalar test at \(b\) on fixed directions with bounded valuation of \(D\) gives \(\|D\|\le B^{U-cz-e/a+o(1)}\), exactly as in the [dilation argument](Dec30IXWide.md). The archimedean resultant estimate requires
\[
       (d-1)(L+e)+\rho\le d(U-cz-e/a),
       \qquad 2(L+e)+\rho\le 3(U-cz-e/a).
\]
Since \(\rho\ge0\) and \(3c/2<1\), the preceding two-column bound implies
\[
      3U-2L \ge (2+3/a)e + \tfrac{3c}2((3-2L)\xi-2e).
\]
The right-hand side is increasing in \(e\) and at \(e=E_*\) already exceeds \(3U-2L\). [Lean verifies the arithmetic and contradiction](Dec30IXPolarScale.lean). This proves the paper degree bound.

The frame construction, interpolation, use of the scalar test, and asymptotic passage to the displayed exponents remain paper arguments.
