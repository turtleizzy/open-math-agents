# Finiteness of the single-denominator skew return

[The skew-return argument](Dec28SkewReturn.md) has a Lean proof in the namespace `ThreeCubesResearch.CubicBalance.SkewAlgebra`. The main result is [`finite_exact`](Dec28SASigned.lean). For fixed $n\in\mathbb Z$ with $|n|>1$, the type `Exact n` of all closed integral row tuples $(k,C,D,r,Y,d,U,M,V)$ is finite. Here $M,V$ are Eisenstein integers, and $M$ is unrestricted. The companion theorem `bound_exact` gives a uniform bound on $k+|r|+|Y|+|d|+|M|^2+|V|^2$ for this fixed $n$.

The hypotheses on the chart are precisely $k>80(|n|+2)$, $\gcd(k^3-n,k)=1$, and all prime divisors of $k^3-n$ congruent to one modulo three. For $g=1$ when $n$ is even and $g=2$ otherwise, the normalized coordinates obey
$$g^2 C=k(k^3+8n),\qquad g^2D=4(k^3-n),\qquad gU=\pm(-k^2,2k,2).$$
[`Normalized.exists_of`](Dec28SAPlain.lean) constructs these coordinates for every such $k$, and `Normalized.data` verifies the auxiliary square, coprimality and root conditions. No further marked congruences or sieve cutoff are assumed.

Write $A=C^3+nD^3$ using these normalized integers. We impose $A\mid r$, [`Row n C D r Y d M V U`](Dec28BalanceRow.lean), and $d=\ell(MV)$. Here $r$ denotes the paper's $r_0$. Replacing $(r,U)$ by $(-r,-U)$ preserves every equation. The proof therefore works first with the positive choice of the displayed vector and an integer $m$ such that $r=Am$.

## Exact algebra

Set $x=n/k^3$, $t=m/g^5$, $\tau=k^{10}t$, $y=1/\tau^2$, $s=\ell(M)$ and $z=M_{\rm re}-M_{\rm im}$. Write $a=1+8x$, $b=1-x$, $\delta=4b$, $u=1+8x^2$, $v=1+88x-8x^2$, $\alpha=uv$ and $h=1+22x+4x^2$.

* [The norm coefficients](Dec28SACoeffs.lean) and [their identification with the actual norms](Dec28SANorm.lean) give the paper's raw norms as $k^{36}\operatorname{evalG}(x,(\alpha\tau)^2)$ and $k^{24}(\operatorname{evalE}(x,(\alpha\tau)^2)+J\alpha\tau\operatorname{evalI}(x,(\alpha\tau)^2))$.
* [Four coefficient cancellations](Dec28SACancel.lean) give an exact remainder for $\lambda$. The last coefficient is
$$f(x)=-\frac{8b^2(64x^4+896x^3-120x^2-112x+1)}{2187a^3u^6v^3}.$$
* [The Padé identity and return coefficients](Dec28SAPade.lean) give $P_0=16ba^2h^2$ and $P_1=-16bah/\alpha$. The same file proves the exceptional expansion through degree two in $x$ with an exact rational remainder.
* [The row equations](Dec28SARow.lean) and [their specialization to these seeds](Dec28SASeed.lean) give $d=H(x,\tau)(z-\lambda(x,\tau)s)$ and $(s^2+3z^2)d=4k^3g(x,\tau)$ where division is valid. The proofs also supply the equations with denominators cleared. The seed range lies in $|x|<1/1000$, where $P_1<0$.

To recover the paper's coefficients, multiply $p,q,c,f$ by $k^{10},k^{-10},k^{-30},k^{-50}$ respectively. The corresponding factors for $g_0,H_0,\gamma,Z,P_0,P_1$ are $k^{63},k^{50},k^{-20},k,k^{21},k$.

## Why the multiplier cannot escape

[Reversing the polynomials](Dec28SASecond.lean) in $\tau^2$ gives [exact identities](Dec28SAPoint.lean) for
$$\rho=\frac{z}{\tau s},\quad z'=z-p\tau s,\quad W=k^9(L\tau z'+Fs),\quad R=\frac{\tau^2 W}{k^9 Ls}.$$
[The lattice calculation](Dec28SALattice.lean) proves integrality of $32t$, $96z'$, $W$, $k^{21}P_0$, and $1536J_*$ where
$$J_*=k^6 B(x)z'-k^7 A_*(x)Wt.$$

An [escaping filter](Dec28SAEscape.lean) either has $k\to\infty$ or fixes $k$ with $|m|\to\infty$. The [initial estimates](Dec28SABounds.lean) use [the integer growth bound](Dec28SkewGrowth.lean) and [the skew estimate](Dec28SkewInner.lean). They imply $k^{21}y\to0$, $k^{45}y^2\to0$ and $1\le1254400 k^4(3\rho^2+y)$. [The coefficient limits](Dec28SACoeffLimits.lean) and [the trace improvement](Dec28SAPhase.lean) then give $\rho-p(x)\to0$.

[The exceptional line](Dec28SAExceptional.lean) is impossible along either filter. If $k\to\infty$ and $z'=0$, then
$$k^3\left(s^3+\frac{27k^3}{80}+\frac{8397n}{400}\right)\longrightarrow-\frac{958581n^2}{1000}.$$
The quantity in parentheses has denominator dividing $400$. For fixed $k$ there is a shorter argument. The integer $s^3$ would tend to
$$-\frac{27k^3(k^3+8n)^2(k^6+8n^2)^2}{16(k^3-n)^3(5k^3+4n)(k^6-44k^3 n+16n^2)}.$$
Its numerator is coprime to $k^3-n>1$, so this limit cannot be integral.

Once $z'\ne0$, [the second cancellation](Dec28SAReturn.lean) shows $R-c(x)\to0$ and $k^{15}(R-c(x))\to0$. In particular $W\ne0$ eventually. [The Padé estimate](Dec28SASpacing.lean) gives a nonzero limit for $k^8 J_* /(Wt)$. The lattice bound for $J_*$ now gives $k^{30} y/W^3\to0$ and hence the first variation of $R$. [Elementary limit rules](Dec28SALimits.lean) combine the variations relative to the moving coefficients. If $x\to x_0$, the [final defect](Dec28SADefect.lean) satisfies
$$\frac{d W^2-k^{21}P_0(x)}{k^{21}y}\longrightarrow P_1(x_0)\ne0.$$
The numerator is an integer that tends to zero and is eventually nonzero. This contradiction excludes both escapes.

[The finite-fiber argument](Dec28SAFinite.lean) bounds $k$ and then $m$ at fixed $k$. At fixed $k,m$, the norm of $M$ divides a fixed nonzero integer, and $M$ determines the remaining entries. [The signed theorem](Dec28SASigned.lean) restores the original inner argument and both orientations.

The proof uses only the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. It yields no numerical cutoff. It does not rule out a finite number of closed rows, address arbitrary $r$ outside $A\mid r$, or decide whether every admissible integer is a sum of three cubes.
