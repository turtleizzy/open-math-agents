# A lower bound on denominators of actual positive rational representations

Fix \(0<\theta<1\), \(0<\varepsilon<1\), and one admissible class modulo nine. For all sufficiently large \(X\) there are \(\gg_{\theta,\varepsilon} X^{1-\varepsilon}\) cubefree integers \(X/2<n\le X\) in that class such that **every** rational representation \(x^3+y^3+z^3=n\) satisfies at least one of
\[
 \min(|x|,|y|,|z|)>X^\theta,\qquad
 \operatorname{lcm}(\mathrm{den}(x),\mathrm{den}(y),\mathrm{den}(z))>
 \exp\!\left(c_{\theta,\varepsilon}\frac{\sqrt{\log X}}{\log\log X}\right).
\]
The same targets work simultaneously for every denominator below the stated bound and for companions of unrestricted height. In each nonzero admissible class the targets can be chosen squarefree.

Every positive integer has a representation by three positive rational cubes, by Richmond. In such a representation all coordinates are at most \(n^{1/3}\). Taking \(\theta=1/2\) proves that on the indicated targets the **least** common denominator of a positive rational representation exceeds the displayed exponential bound. This lower bound concerns a nonempty set at every target. The stronger height alternative for signed triples describes what a denominator reduction would have to accomplish on the same levels. [Richmond, *On Rational Solutions of \(x^3+y^3+z^3=R\)*](https://www.cambridge.org/core/journals/proceedings-of-the-edinburgh-mathematical-society/article/on-rational-solutions-of-x3-y3-z3-r/83C2B18408E842400B434976CE827B32) · [Davenport–Landau and Mordell on positive representations](https://doi.org/10.1112/S0025579300008421)

## Counting all small denominators at once

Use the residue class \(r\bmod m\) of the integral height argument, now with \(Y=\alpha\log X\) for a sufficiently small fixed positive \(\alpha\). Thus \(m=27P^2\le \exp(C_0Y)\), \(r\equiv P\bmod P^2\), and the available number of cubefree targets is \(\gg X/m\) when \(\alpha\) is sufficiently small. We may increase \(\theta\) to at least \(1/2\) in the proof. Put \(D=\exp(c_1\sqrt Y/\log Y)\). For a least positive common denominator \(d\le D\), the numerator tuple \((a,b,c)=(dx,dy,dz)\) is primitive. Indeed a prime dividing the three numerators must be prime to \(d\) by minimality, and then its cube divides \(n\), contradicting cubefreeness. [Lean divisibility lemma](ProjectiveFermatResidueCharts.lean) · [Progression and squarefree estimate](split_ruling_height_barriers.md)

Set \(X_d=d^3X\). The equation on the numerator tuple gives
\[
 0<F(a,b,c)\le X_d,\qquad F(a,b,c)\equiv d^3r\bmod m .
\]
For every \(p\mid P\) keep just the nonzero residue vectors modulo \(p\). The number of lifts of each such vector to \(F=d^3r\bmod p^2\) is exactly \(p^2\), since the gradient has a unit entry. This is true even when \(p\mid d\). The same bound \(\rho m^2\) on the number of allowed rows therefore holds for every \(d\), with \(\rho\ll\exp(-c_0\sqrt Y/\log Y)\). At three the trivial count modulo 27 suffices. The condition \(\min(|x|,|y|,|z|)\le X^\theta\) gives \(\min(|a|,|b|,|c|)\le dX^\theta\le X_d^\theta\).

Apply the proof of the integral height bound at size \(X_d\), retaining these rows and primitivity. Its cusp estimate requires primitivity of the numerator tuple exactly to bound the multiplicity of the rational point \((|c|/|a+b|,|a-b|/|a+b|)\). It does not otherwise require the integer \(F(a,b,c)=d^3n\) to be cubefree. The zero pair sum would give a rational cube target, which in the positive cubefree dyadic interval cannot occur for large \(X\). The constants in the estimates for a row or an arc are independent of the row and of the integer \(d\). [Affine-row and dual-curve estimates](original_projective_height_barrier.md) · [Primitive cusp estimate](original_cusp_huxley.md)

For clarity about uniformity when \(m\) is a small power of \(X\), take the harmonic and central-to-cusp cutoffs \(\epsilon_0,\eta>0\) first, depending only on \(1-\theta\) as in the integral proof. Its errors per central row, times the number of dyadic blocks, are \(O_\theta(X_d^{1-b})\) for some fixed \(b>0\), allowing \(m\le X_d^{1/10}\). Indeed the two leading errors are bounded by \(R^{3/2}/\sqrt{X_d}\) and \(\sqrt{X_dR}\), with \(R\ll X_d^{\theta+\eta}\). The small powers of \(1/\delta=mR^2/(C_1X_d)\) and \(T\le R\) cost \(X_d^{O(\epsilon_0)}\). The cusp error, without row restrictions, also enjoys a fixed power saving. Choose \(\alpha\) so small that \(m^3\le X^{b/2}\), reducing \(b\) if necessary.

In the initial small-coordinate count take \(T_0=\sqrt{X_d}e^{-b_0Y}\), \(B_0=\sqrt{X_d}e^{-4b_0Y}\) with fixed \(b_0>C_0+1\), where \(T_0\) cuts off the two larger numerators in the volume calculation. Decreasing \(\alpha\) ensures \(B_0\gg X_d^{1/3}\), \(B_0\gg m\), and \(X_d^{5/6}e^{b_0Y}=o(X_d/m)\) with a fixed power saving. The errors \(T_0^2\), \(m^2\), \(B_0^4/T_0^2\), \(X_d B_0/T_0\) also have fixed power savings relative to \(X_d/m\). There is thus \(b'>0\) uniform in \(d\le D\) such that the count per denominator is at most
\[
 O\big(\rho X_d(1+\log X_d)/m\big)+O_{\theta,\alpha}(X_d^{1-b'}/m).
\]
These estimates directly count the triples in the small-coordinate region, with the cube line excluded. The same upper bound applies to the number of original targets they can supply.

Since \(\sum_{d\le D}X_d\ll D^4X\) and \(D=X^{o(1)}\), the second error remains \(o(X/m)\) after summation. Choose \(c_1<c_0/5\); then \(D^4\rho\log X=o(1)\), and the first error also sums to \(o(X/m)\). Finally choose \(C_0\alpha<\varepsilon\), retain the \(\gg X/m\) surviving targets, and absorb \(\sqrt\alpha\) into \(c_{\theta,\varepsilon}\). All counting and density arguments in this proof use external analytic theorems.
